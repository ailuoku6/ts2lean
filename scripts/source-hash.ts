import { readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { join } from 'node:path'

export function sourceHash(root: string): string {
  const hash = createHash('sha256')
  for (const file of ['src/native.ts', 'src/render.ts', 'src/types.ts', 'src/version.ts']) {
    hash.update(file + '\0')
    hash.update(readFileSync(join(root, file)))
    hash.update('\0')
  }
  return hash.digest('hex')
}
