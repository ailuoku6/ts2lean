import { createHash } from 'node:crypto'
import { createReadStream } from 'node:fs'
import { access, mkdir, mkdtemp, readdir, rename, rm, stat } from 'node:fs/promises'
import { homedir, tmpdir } from 'node:os'
import { join, resolve, win32 } from 'node:path'
import { spawn } from 'node:child_process'
import { pipeline } from 'node:stream/promises'
import { createZstdDecompress } from 'node:zlib'
import { inspectLean } from './extension.js'

export const leanVersion = '4.33.1'
type PlatformKey = 'darwin-arm64' | 'darwin-x64' | 'linux-arm64' | 'linux-x64' | 'win32-x64'
interface LeanReleaseAsset {
  name: string
  size: number
  sha256: string
}

const assets: Record<PlatformKey, LeanReleaseAsset> = {
  'darwin-arm64': {
    name: 'lean-4.33.1-darwin_aarch64.tar.zst',
    size: 556491708,
    sha256: '88c45aad985b5d2a8d925fe10bd1296bd35f66f408480ab182d3facccd065a9d',
  },
  'darwin-x64': {
    name: 'lean-4.33.1-darwin.tar.zst',
    size: 559073951,
    sha256: '93c475c1600360df35471bf6ed1c7fe118d7fb42be6915ead67724f7ad58dfaf',
  },
  'linux-arm64': {
    name: 'lean-4.33.1-linux_aarch64.tar.zst',
    size: 576490645,
    sha256: 'f7353a8b2a8741c84558523e450556f9a1c45e3cafcf54399ce68c6a24c55f07',
  },
  'linux-x64': {
    name: 'lean-4.33.1-linux.tar.zst',
    size: 570405234,
    sha256: '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235',
  },
  'win32-x64': {
    name: 'lean-4.33.1-windows.tar.zst',
    size: 583557483,
    sha256: 'f63029c0e1e6daed0f4807481b6fcd8f8b77fbce6d63f205c7f9191072387a7a',
  },
}

export function platformKey(platform = process.platform, arch = process.arch): PlatformKey {
  const key = platform + '-' + arch
  if (Object.hasOwn(assets, key)) return key as PlatformKey
  throw Error(
    'Automatic Lean installation is not available for ' + key + '. Install Lean 4.33.1 and set TS2LEAN_LEAN.',
  )
}

function cacheRoot() {
  const override = process.env.TS2LEAN_LEAN_CACHE
  if (override) return resolve(override)
  if (process.platform === 'win32')
    return join(
      process.env.LOCALAPPDATA || join(process.env.USERPROFILE || tmpdir(), 'AppData', 'Local'),
      'ts2lean',
      'lean',
    )
  return join(process.env.XDG_CACHE_HOME || join(process.env.HOME || tmpdir(), '.cache'), 'ts2lean', 'lean')
}

async function executableUnder(root: string) {
  const name = process.platform === 'win32' ? 'lean.exe' : 'lean'
  const candidates = [join(root, 'bin', name)]
  for (const entry of await readdir(root, { withFileTypes: true }).catch(() => []))
    if (entry.isDirectory()) candidates.push(join(root, entry.name, 'bin', name))
  for (const candidate of candidates) {
    try {
      await access(candidate)
      return candidate
    } catch {}
  }
  return undefined
}

async function validInstallation(root: string) {
  const bin = await executableUnder(root)
  if (!bin) return undefined
  const result = await inspectLean(bin)
  return result.ok && result.version?.startsWith('Lean (version ' + leanVersion) ? bin : undefined
}

async function downloadAsset(url: string, destination: string, asset: LeanReleaseAsset) {
  let lastError: Error | undefined
  for (let attempt = 1; attempt <= 12; attempt++) {
    const code = await new Promise<number | null>((resolveDownload, rejectDownload) => {
      const child = spawn(
        'curl',
        [
          '--fail',
          '--location',
          '--silent',
          '--show-error',
          '--progress-bar',
          '--connect-timeout',
          '30',
          '--continue-at',
          '-',
          '--output',
          destination,
          url,
        ],
        { stdio: ['ignore', 'ignore', 'inherit'], windowsHide: true },
      )
      child.once('error', rejectDownload)
      child.once('close', resolveDownload)
    }).catch((error: Error) => {
      lastError = error
      return null
    })
    if (code === 0) break
    if (code !== null && ![18, 28, 35, 52, 56, 92].includes(code))
      throw Error('Lean download failed with curl exit code ' + code)
    const received = await stat(destination)
      .then((info) => info.size)
      .catch(() => 0)
    lastError = Error('curl ended at ' + received + ' of ' + asset.size + ' bytes')
    if (attempt === 12) break
    process.stderr.write(
      '\nLean download interrupted at ' +
        Math.floor((received / asset.size) * 100) +
        '%. Resuming (' +
        attempt +
        '/12).\n',
    )
    await new Promise((resolveDelay) => setTimeout(resolveDelay, 2000))
  }
  const info = await stat(destination).catch(() => undefined)
  if (info?.size !== asset.size)
    throw Error('Lean download did not complete. ' + (lastError?.message ?? 'Unexpected archive length'))
  const hash = createHash('sha256')
  for await (const chunk of createReadStream(destination)) hash.update(chunk)
  const actual = hash.digest('hex')
  if (actual !== asset.sha256) throw Error('Lean archive SHA-256 mismatch')
}

async function extractArchive(archive: string, destination: string) {
  await mkdir(destination, { recursive: true })
  const child = spawn('tar', ['-xf', '-', '-C', destination], {
    stdio: ['pipe', 'ignore', 'pipe'],
    windowsHide: true,
  })
  let stderr = ''
  child.stderr?.setEncoding('utf8').on('data', (chunk: string) => (stderr += chunk))
  const ended = new Promise<void>((resolveExit, rejectExit) => {
    child.once('error', rejectExit)
    child.once('close', (code) =>
      code === 0 ? resolveExit() : rejectExit(Error(stderr || 'tar exited with ' + code)),
    )
  })
  void ended.catch(() => undefined)
  try {
    await pipeline(createReadStream(archive), createZstdDecompress(), child.stdin!)
    await ended
  } catch (error) {
    child.kill()
    await ended.catch(() => undefined)
    throw error
  }
}

const inFlight = new Map<string, Promise<string>>()
export function elanToolchainPath(platform = process.platform, home = homedir()) {
  const bin = platform === 'win32' ? 'lean.exe' : 'lean'
  const pathJoin = platform === 'win32' ? win32.join : join
  const elanHome = process.env.ELAN_HOME || pathJoin(home, '.elan')
  return pathJoin(elanHome, 'toolchains', 'leanprover--lean4---v' + leanVersion, 'bin', bin)
}

export async function resolveLeanToolchain() {
  const elanLean = elanToolchainPath()
  const elanVersion = await inspectLean(elanLean)
  if (elanVersion.ok) return elanLean
  const onPath = await inspectLean('lean')
  if (onPath.ok) return 'lean'
  const key = platformKey()
  const base = cacheRoot()
  const installRoot = join(base, 'lean-' + leanVersion + '-' + key)
  const existing = await validInstallation(installRoot)
  if (existing) return existing
  const shared = inFlight.get(installRoot)
  if (shared) return shared
  const pending = installLean(installRoot, key, base)
  inFlight.set(installRoot, pending)
  try {
    return await pending
  } finally {
    inFlight.delete(installRoot)
  }
}

async function installLean(installRoot: string, key: PlatformKey, base: string) {
  await mkdir(base, { recursive: true })
  const lock = installRoot + '.lock'
  let locked = false
  const started = Date.now()
  while (!locked) {
    try {
      await mkdir(lock)
      locked = true
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== 'EEXIST') throw error
      const ready = await validInstallation(installRoot)
      if (ready) return ready
      const lockInfo = await stat(lock).catch(() => undefined)
      if (lockInfo && Date.now() - lockInfo.mtimeMs > 45 * 60 * 1000)
        await rm(lock, { recursive: true, force: true })
      if (Date.now() - started > 45 * 60 * 1000)
        throw Error('Timed out waiting for another Lean installation')
      await new Promise((resolveDelay) => setTimeout(resolveDelay, 500))
    }
  }

  const ready = await validInstallation(installRoot)
  if (ready) {
    await rm(lock, { recursive: true, force: true })
    return ready
  }
  const stage = await mkdtemp(join(base, '.lean-install-'))
  try {
    const asset = assets[key]
    const archive = join(stage, asset.name)
    const unpacked = join(stage, 'unpacked')
    process.stderr.write('Downloading Lean ' + leanVersion + ' for ' + key + ' on first use.\n')
    await downloadAsset(
      'https://github.com/leanprover/lean4/releases/download/v' + leanVersion + '/' + asset.name,
      archive,
      asset,
    )
    await extractArchive(archive, unpacked)
    const binary = await executableUnder(unpacked)
    if (!binary) throw Error('Lean archive did not contain the expected executable')
    const toolchainRoot = binary.slice(
      0,
      -('/bin/' + (process.platform === 'win32' ? 'lean.exe' : 'lean')).length,
    )
    await rm(installRoot, { recursive: true, force: true })
    await rename(toolchainRoot, installRoot)
    const installed = await validInstallation(installRoot)
    if (!installed) {
      await rm(installRoot, { recursive: true, force: true })
      throw Error('Downloaded Lean failed its version check')
    }
    process.stderr.write('Lean ' + leanVersion + ' is ready at ' + installed + '.\n')
    return installed
  } finally {
    await rm(stage, { recursive: true, force: true })
    await rm(lock, { recursive: true, force: true })
  }
}
