import { normalize, selections } from './symbolic-rules.js'
import type { CompilerOptions as Options, Diagnostic, Source } from '../src/protocol/api.js'
import type { Target, Tag } from './types.js'
import type { Checker, CompilerOptions } from 'typescript/unstable/sync'
import type { RuleRef } from '../src/protocol/rules.js'
interface ProjectContext {
  resolveRule: (ref: RuleRef) => Target | undefined
  ruleSources: Map<string, ts.SourceFile>
  certified: Map<string, Target>
  targets: Target[]
  checker: Checker
  diagnostics: Diagnostic[]
  compilerOptions: CompilerOptions
  config: string
  inputDigest: string
}
import * as ts from 'typescript/unstable/ast'
import { API, SymbolFlags } from 'typescript/unstable/sync'
import { existsSync, readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { resolve, dirname } from 'node:path'

export const abs = (file: string) => resolve(file).replaceAll('\\', '/')
export function at(node: ts.Node) {
  const sf = node.getSourceFile()
  return position(sf, node.getStart(sf))
}
function position(sf: ts.SourceFile, pos: number) {
  const { line, character } = sf.getLineAndCharacterOfPosition(pos)
  return { file: sf.fileName, line: line + 1, column: character + 1 }
}
export class Failure extends Error {
  code: string
  source: Source
  constructor(node: ts.Node, code: string, message: string) {
    super(message)
    this.code = code
    this.source = at(node)
  }
}
export function requireModel(
  test: unknown,
  node: ts.Node,
  message: string,
  code = 'UNSUPPORTED_EXPRESSION',
): asserts test {
  if (!test) throw new Failure(node, code, message)
}
export const keyOf = (fn: ts.Node) => fn.getSourceFile().fileName + '#' + fn.pos
export const tagsOf = (fn: ts.Node): Tag[] =>
  ts.getJSDocTags(fn).map((node) => ({
    tag: node.tagName.text,
    text: ts.getTextOfJSDocComment(node.comment)?.trim() ?? '',
    node,
  }))
const known = [
  'requires',
  'prove',
  'domain',
  'ensures',
  'length',
  'unroll',
  'invariant',
  'initial',
  'decreases',
  'modifies',
  'pure',
  'assert',
  'lemma',
  'external',
]
// Only the virtual contract scopes receive these extra bindings.
const intrinsicTypes = {
  old: '<V>(value:V)=>V',
  equal: '<V,W>(x:V,y:W)=>boolean',
  subset: '<V,W>(x:V,y:W)=>boolean',
  implies: '(a:boolean,b:boolean)=>boolean',
  iff: '(a:boolean,b:boolean)=>boolean',
  forall: '<V>(xs:readonly V[]|ReadonlySet<V>,p:(value:V)=>boolean)=>boolean',
  exists: '<V>(xs:readonly V[]|ReadonlySet<V>,p:(value:V)=>boolean)=>boolean',
}
const virtualOperators = new WeakSet<ts.Node>()
const parameterBindings = new WeakSet<ts.Node>()
export function contractParameter(n: ts.Identifier, checker: Checker) {
  const d = checker.getSymbolAtLocation(n)?.valueDeclaration?.resolve()
  return !!d && parameterBindings.has(d)
}
export function intrinsic(n: ts.Identifier, checker: Checker) {
  const d = checker.getSymbolAtLocation(n)?.valueDeclaration?.resolve()
  return d && ts.isParameterDeclaration(d) && virtualOperators.has(d) && Object.hasOwn(intrinsicTypes, n.text)
}
function open(api: API, config: string) {
  const p = api.updateSnapshot({ openProjects: [config] }).getProject(config)
  if (!p) throw Error('Cannot open ' + config)
  return p
}

export async function withProject<R>(
  options: Options,
  run: (project: ProjectContext) => Promise<R>,
): Promise<R> {
  const config = abs(options.project ?? 'tsconfig.json')
  if (!existsSync(config)) throw Error('Missing project ' + config)
  const api = new API()
  let virtual: API | undefined
  try {
    const { program, checker, compilerOptions } = open(api, config)
    const inputHash = createHash('sha256')
    inputHash.update(readFileSync(config, 'utf8'))
    inputHash.update(JSON.stringify(compilerOptions))
    for (const file of program.getSourceFileNames().slice().sort()) {
      const sf = program.getSourceFile(file)
      if (sf) inputHash.update('\0' + file + '\0' + sf.text)
    }
    const inputDigest = inputHash.digest('hex')
    const diagnostics: Diagnostic[] = [
      ...program.getConfigFileParsingDiagnostics(),
      ...program.getProgramDiagnostics(),
      ...program.getGlobalDiagnostics(),
      ...program.getSyntacticDiagnostics(),
      ...program.getSemanticDiagnostics(),
    ].map((d) => {
      const sf = d.fileName && program.getSourceFile(d.fileName)
      return { code: 'TS' + d.code, message: d.text, ...(sf ? position(sf, d.pos ?? 0) : { file: config }) }
    })
    if (compilerOptions.noCheck)
      diagnostics.push({ code: 'NO_CHECK', message: 'Disable noCheck to verify a project' })
    if ((compilerOptions.strictNullChecks ?? compilerOptions.strict) === false)
      diagnostics.push({
        code: 'STRICT_NULL_CHECKS',
        message: 'Enable strictNullChecks to retain nullable input types',
      })
    const ruleSources = new Map<string, ts.SourceFile>()
    const selected = new Set((options.files ?? []).map(abs))
    const targets: Target[] = [],
      overlay = new Map<string, string>(),
      seen = new Set()
    const requested = new Map(Object.entries(options.induct ?? {}))
    const safety = options.command === 'safety'
    const certifying = options.command === 'certify' || !!options.certificate
    const certified = new Map<string, Target>()
    const active: Target[] = []
    const inline = new Set<ts.Node>()
    const locals = new Map<Tag, string[]>()
    const tagOperators = new Map<Tag, Set<string>>()
    for (const file of program.getSourceFileNames().slice().sort()) {
      if (/\.d\.[cm]?ts$/.test(file)) continue
      const sf = program.getSourceFile(file)
      if (!sf || sf.isDeclarationFile) continue
      if (options.symbolic && !program.isSourceFileFromExternalLibrary(sf)) ruleSources.set(file, sf)
      const include =
        (!selected.size || selected.has(file)) &&
        !file.includes('/node_modules/') &&
        !program.isSourceFileFromExternalLibrary(sf)
      if (!include && !certifying && (safety || !sf.text.includes('@lemma'))) {
        // File filters select roots only. Direct calls still need their
        // resolved implementation, including cross-file import aliases.
        for (const fn of sf.statements) {
          if (
            ts.isFunctionDeclaration(fn) &&
            fn.name &&
            fn.body &&
            !tagsOf(fn).some((t) => known.includes(t.tag))
          )
            certified.set(keyOf(fn), { fn, tags: [], name: fn.name.text, source: at(fn) })
        }
        continue
      }
      if (include) seen.add(file)
      let text = sf.text
      function visit(fn: ts.Node): void {
        if (inline.has(fn)) return
        const tags = tagsOf(fn).filter((t) => known.includes(t.tag))
        const top = ts.isFunctionDeclaration(fn) && fn.parent === sf && fn.body && fn.name
        if (
          options.symbolic &&
          include &&
          tags.length &&
          !tags.some((t) => t.tag === 'lemma') &&
          (!top ||
            !options.symbolic.rules.some(
              (r) => abs(resolve(dirname(config), r.file)) === file && r.name === top.text,
            ))
        )
          return
        // Never discard annotations on an imported dependency. Only truly
        // contract-free helpers may omit a business theorem.
        if (top && !tags.length) certified.set(keyOf(fn), { fn, tags, name: fn.name!.text, source: at(fn) })
        if (!include && (!top || !(certifying ? tags.length : tags.some((t) => t.tag === 'lemma')))) return
        if ((safety && top) || tags.length) {
          const target: Target = {
            fn,
            tags,
            name: 'name' in fn && fn.name ? (fn.name as ts.Node).getText(sf) : '@' + fn.pos,
            source: at(fn),
          }
          if (options.symbolic && top && ts.isFunctionDeclaration(fn)) {
            const matched = options.symbolic.rules.filter(
              (r) => abs(resolve(dirname(config), r.file)) === file && r.name === top.text,
            )
            if (matched.length > 1) throw Error('Duplicate symbolic target ' + top.text)
            if (matched.length) normalize(target, fn, matched[0], checker)
          }
          if (top) certified.set(keyOf(fn), target)
          targets.push(target)
          if (include) active.push(target)
          if (!top) target.error = 'Only top-level named function implementations can be verified'
          else if (tags.some((t) => !['requires', 'prove', 'modifies', 'pure', 'lemma'].includes(t.tag)))
            target.error = 'Unsupported verification tag'
          else if (!safety && !tags.some((t) => t.tag === 'prove')) target.invalid = 'Missing @prove'
          else if (tags.length) {
            // A virtual copy supplies TS7's parser, contextual return type and symbol resolution.
            // The original TS program remains the source of all project diagnostics.
            const init = selections.get(target)?.rule.initial ?? requested.get(target.name)
            if (include && init !== undefined) {
              tags.push({ tag: 'initial', text: init + '()', node: tags[0].node })
            }
            const names: string[] = []
            const hasInline = fn.body!.statements.some((s) => tagsOf(s).some((t) => known.includes(t.tag)))
            for (const st of fn.body!.statements) {
              const annotations = tagsOf(st).filter((t) => known.includes(t.tag))
              if (annotations.length) {
                if (
                  !annotations.every(
                    (t) =>
                      t.tag === 'assert' ||
                      (ts.isWhileStatement(st) && ['invariant', 'decreases'].includes(t.tag)),
                  )
                )
                  target.error = 'Unsupported statement contract'
                inline.add(st)
                for (const t of annotations) {
                  locals.set(t, [...names])
                  tags.push(t)
                }
              }
              if (ts.isVariableStatement(st) && hasInline)
                for (const d of st.declarationList.declarations)
                  if (ts.isIdentifier(d.name)) {
                    const type = checker.getTypeAtLocation(d.name)
                    names.push(d.name.text + ':' + (type ? checker.typeToString(type, fn) : 'unknown'))
                  }
            }
            function checkStatementTags(child: ts.Node) {
              if (
                tagsOf(child).some(
                  (t) => known.includes(t.tag) && t.node.parent.parent === child && !inline.has(child),
                )
              ) {
                target.error = 'Nested verification annotations are unsupported'
                inline.add(child)
              }
              child.forEachChild(checkStatementTags)
            }
            if (fn.body!.getText(sf).includes('@')) fn.body!.forEachChild(checkStatementTags)
            const params = fn.parameters.map((p) => p.getText(sf))
            const generics = fn.typeParameters?.length
              ? '<' + fn.typeParameters.map((p) => p.getText(sf)).join(',') + '>'
              : ''
            const inst = fn.typeParameters?.length
              ? '<' + fn.typeParameters.map((p) => p.name.text).join(',') + '>'
              : ''
            for (const tag of tags) {
              if (['modifies', 'pure', 'lemma'].includes(tag.tag) || (safety && tag.tag === 'prove')) continue
              const name = '__ts2lean_' + targets.length + '_' + tags.indexOf(tag)
              const stateType = 'Parameters<typeof ' + fn.name.text + '>[0]'
              const type =
                tag.tag === 'prove'
                  ? '(r: ' +
                    (fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
                      ? 'Awaited<ReturnType<typeof ' + fn.name.text + '>>'
                      : 'ReturnType<typeof ' + fn.name.text + inst + '>') +
                    ') => boolean'
                  : tag.tag === 'initial'
                    ? stateType
                    : tag.tag === 'decreases'
                      ? certifying
                        ? 'bigint | number'
                        : 'bigint'
                      : 'boolean'
              const extra = Object.entries(intrinsicTypes).filter(
                ([key]) =>
                  new RegExp('\\b' + key + '\\s*\\(').test(tag.text) &&
                  !checker.resolveName(key, SymbolFlags.Value | SymbolFlags.Alias, fn.body!) &&
                  !locals.get(tag)?.some((v) => v.startsWith(key + ':')),
              )
              tagOperators.set(tag, new Set(extra.map(([key]) => key)))
              const scope =
                tag.tag === 'initial'
                  ? ''
                  : [
                      ...extra.map(([key, type]) => key + ':' + type),
                      ...(locals.get(tag) ?? []),
                      ...params,
                    ].join(',')
              tag.start = text.length
              text +=
                '\nfunction ' +
                name +
                generics +
                '(' +
                scope +
                '): ' +
                type +
                ' { return (' +
                tag.text +
                '\n) }\n'
              tag.end = text.length
            }
          }
        }
        fn.forEachChild(visit)
      }
      for (const st of sf.statements) visit(st)
      if (text !== sf.text) overlay.set(file, text)
    }
    for (const rule of options.symbolic?.rules ?? []) {
      if (active.filter((t) => selections.get(t)?.rule === rule).length !== 1)
        diagnostics.push({
          code: 'RULE_TARGET',
          message: 'Expected exactly one selected declaration for ' + rule.id,
        })
    }
    for (const name of requested.keys()) {
      if (active.filter((t) => t.name === name).length !== 1)
        diagnostics.push({
          code: 'INDUCTION_TARGET',
          message: 'Select exactly one annotated transition named ' + name,
        })
    }
    for (const file of selected)
      if (!seen.has(file))
        diagnostics.push({ code: 'FILE_NOT_IN_PROJECT', message: 'Not a project implementation file', file })
    if (!diagnostics.length && overlay.size) {
      virtual = new API({ fs: { readFile: (f) => overlay.get(f) } })
      const v = open(virtual, config)
      for (const file of overlay.keys()) {
        const sf = v.program.getSourceFile(file)!
        const errors = [...v.program.getSyntacticDiagnostics(file), ...v.program.getSemanticDiagnostics(file)]
        for (const target of targets.filter((t) => t.source.file === file)) {
          for (const tag of target.tags) {
            if (tag.start === undefined) continue
            const generated = sf.statements.filter(
              (s): s is ts.FunctionDeclaration =>
                ts.isFunctionDeclaration(s) && s.getStart(sf) >= tag.start! && s.getStart(sf) < tag.end!,
            )
            const stmt = generated[0]?.body?.statements?.[0]
            const problem = errors.find(
              (d) =>
                d.pos !== undefined &&
                d.pos >= tag.start! &&
                d.pos < tag.end! &&
                ![6133, 6198, 6192].includes(d.code),
            )
            if (
              problem ||
              generated.length !== 1 ||
              !stmt ||
              !ts.isReturnStatement(stmt) ||
              generated[0].body!.statements.length !== 1 ||
              !stmt.expression ||
              !ts.isParenthesizedExpression(stmt.expression)
            ) {
              target.invalid = problem
                ? 'TS' + problem.code + ' ' + problem.text
                : 'Expected a complete contract expression'
              target.errorAt = at(tag.node)
              continue
            }
            for (const p of generated[0].parameters) {
              if (ts.isIdentifier(p.name) && tagOperators.get(tag)?.has(p.name.text)) virtualOperators.add(p)
              else parameterBindings.add(p)
            }
            tag.expr = stmt.expression.expression
            tag.checker = v.checker
          }
        }
      }
    }

    function resolveRule(ref: RuleRef) {
      const sf = program.getSourceFile(abs(resolve(dirname(config), ref.file)))
      if (!sf || sf.isDeclarationFile) return
      ruleSources.set(sf.fileName, sf)
      const module = checker.getSymbolAtLocation(sf)
      if (!module) return
      let sym = checker.getExportsOfModule(module).find((s) => s.name === ref.export)
      const aliases = new Set<number>()
      while (sym && sym.flags & SymbolFlags.Alias) {
        if (aliases.has(sym.id)) return
        aliases.add(sym.id)
        for (const declaration of sym.declarations) {
          const file = declaration.resolve()?.getSourceFile()
          if (file) ruleSources.set(file.fileName, file)
        }
        sym = checker.getImmediateAliasedSymbol(sym)
      }
      const decl = sym?.valueDeclaration?.resolve()
      if (!decl || sym!.declarations.length !== 1) return
      return certified.get(keyOf(decl))
    }
    return await run({
      resolveRule,
      ruleSources,
      targets: active,
      certified,
      checker,
      diagnostics,
      compilerOptions,
      config,
      inputDigest,
    })
  } finally {
    virtual?.close()
    api.close()
  }
}
