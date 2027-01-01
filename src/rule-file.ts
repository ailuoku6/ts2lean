import { readFile } from 'node:fs/promises'
import { defineRules, type RuleSet } from './rules.js'
import { parseManifest } from './provider.js'

export async function readRules(filename: string): Promise<RuleSet> {
  const text = await readFile(filename, 'utf8')
  if (!filename.endsWith('.json') && !filename.endsWith('.ts'))
    throw Error('Expected a JSON or declarative TS rules file')
  const set = filename.endsWith('.json') ? (JSON.parse(text) as RuleSet) : await parseManifest(filename, text)
  if (set && typeof set === 'object' && 'mode' in set)
    throw Error('Expected a contract manifest. Use check --rules for symbolic JSON.')
  return defineRules(set)
}
