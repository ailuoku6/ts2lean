import { readFileSync } from 'node:fs'

function packageVersion(url: URL) {
  const metadata = JSON.parse(readFileSync(url, 'utf8')) as { version: string }
  return metadata.version
}

export const version = packageVersion(new URL('../package.json', import.meta.url))
export const typescript = packageVersion(new URL(import.meta.resolve('typescript/package.json')))
