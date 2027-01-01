// Additional concrete cases from the same expressions.

// 04 插件改名后即使根目录和实际路径相同也不能视作同一插件。仅保留三个身份字段。
/** @prove r => r === false */
export function sameFolder_before() {
  const a = { plugin: "alpha", root: "/plugins", dir: "/real" }
  const b = { plugin: "beta", root: "/plugins", dir: "/real" }
  return b !== undefined && a.root === b.root && a.dir === b.dir
}

// 04 插件改名后即使根目录和实际路径相同也不能视作同一插件。仅保留三个身份字段。
/** @prove r => r === false */
export function sameFolder_after() {
  const a = { plugin: "alpha", root: "/plugins", dir: "/real" }
  const b = { plugin: "beta", root: "/plugins", dir: "/real" }
  return b !== undefined && a.plugin === b.plugin && a.root === b.root && a.dir === b.dir
}

// 06 缓存命中要求目录和摘要都相同。仅保留加载条目的这两个字段。
/** @prove r => r === false */
export function reuseFacet_before() {
  const entry = { digest: "same-build", dir: "/new" }
  const loaded = { digest: "same-build", dir: "/old" }
  if (entry.digest !== undefined && entry.digest === loaded?.digest) return true
  return false
}

// 06 缓存命中要求目录和摘要都相同。仅保留加载条目的这两个字段。
/** @prove r => r === false */
export function reuseFacet_after() {
  const entry = { digest: "same-build", dir: "/new" }
  const loaded = { digest: "same-build", dir: "/old" }
  if (entry.digest !== undefined && entry.digest === loaded?.digest && entry.dir === loaded.dir) return true
  return false
}

// 07 选中当前叶子但将跳到父节点时，不能跳过导航。newLeafId 是解析目标后的叶子。
/** @prove r => r === false */
export function skipNavigation_before() {
  const targetId: string = "user-2"
  const oldLeafId: string = "user-2"
  const newLeafId: string = "parent-1"
  if (targetId === oldLeafId) return true
  return false
}

// 07 选中当前叶子但将跳到父节点时，不能跳过导航。newLeafId 是解析目标后的叶子。
/** @prove r => r === false */
export function skipNavigation_after() {
  const targetId: string = "user-2"
  const oldLeafId: string = "user-2"
  const newLeafId: string = "parent-1"
  if (targetId === oldLeafId && newLeafId === targetId) return true
  return false
}

// 08 替换输入内容后，光标应在新文本末尾。
/** @prove r => r === 5 */
export function prefill_before() {
  const cursor: number = 0
  const value: string = "hello"
  return Math.min(cursor, value.length)
}

// 08 替换输入内容后，光标应在新文本末尾。
/** @prove r => r === 5 */
export function prefill_after() {
  const cursor: number = 0
  const value: string = "hello"
  return value.length
}

// 10 已同步位置落后于日志下界时应请求完整快照。
/** @prove r => r === true */
export function snapshot_before() {
  const synced: number = 7
  const outbox = { floor: 9 }
  if (synced === 0 && outbox.floor > 0) return true
  return false
}

// 10 已同步位置落后于日志下界时应请求完整快照。
/** @prove r => r === true */
export function snapshot_after() {
  const synced: number = 7
  const outbox = { floor: 9 }
  if (outbox.floor > synced) return true
  return false
}

// 11 未处于引号内时，词中撇号应保留，只有参数开头的引号才开启引用。
/** @prove r => r === false */
export function quote_before() {
  const char: string = "'"
  const hasToken = true
  if (char === '"' || char === "'") return true
  return false
}

// 11 未处于引号内时，词中撇号应保留，只有参数开头的引号才开启引用。
/** @prove r => r === false */
export function quote_after() {
  const char: string = "'"
  const hasToken = true
  if ((char === '"' || char === "'") && !hasToken) return true
  return false
}

// 21 有查询时选中首行，清空查询时将原位置限制在列表范围内。
/** @prove r => r === 0 */
export function filterIndex_before() {
  const query: string = "claude"
  const selectedIndex: number = 1
  const filteredModels = { length: 2 }
  return Math.min(selectedIndex, Math.max(0, filteredModels.length - 1))
}

// 21 有查询时选中首行，清空查询时将原位置限制在列表范围内。
/** @prove r => r === 0 */
export function filterIndex_after() {
  const query: string = "claude"
  const selectedIndex: number = 1
  const filteredModels = { length: 2 }
  return query ? 0 : Math.min(selectedIndex, Math.max(0, filteredModels.length - 1))
}

// 32 非 RPC 分支收到管道输入不能把 JSON 模式改为 print。
/** @prove r => r === false */
export function pipedMode_before() {
  const stdinContent: string = "hello"
  const appMode: string = "json"
  if (stdinContent !== undefined) return true
  return false
}

// 32 非 RPC 分支收到管道输入不能把 JSON 模式改为 print。
/** @prove r => r === false */
export function pipedMode_after() {
  const stdinContent: string = "hello"
  const appMode: string = "json"
  if (stdinContent !== undefined && appMode === "interactive") return true
  return false
}

// 35 行溢出时，只有回退后剩余内容和新字形能放下才使用上个断行点。列宽按终端单元计。hasBreak 表示存在断行点，remainingWidth 为回退后的列宽。
/** @prove r => r === false */
export function wrap_before() {
  const hasBreak = true
  const remainingWidth: number = 186
  const gWidth: number = 2
  const maxWidth: number = 187
  if (hasBreak) return true
  return false
}

// 35 行溢出时，只有回退后剩余内容和新字形能放下才使用上个断行点。列宽按终端单元计。hasBreak 表示存在断行点，remainingWidth 为回退后的列宽。
/** @prove r => r === false */
export function wrap_after() {
  const hasBreak = true
  const remainingWidth: number = 186
  const gWidth: number = 2
  const maxWidth: number = 187
  if (hasBreak && remainingWidth + gWidth <= maxWidth) return true
  return false
}

// 39 Google 消息仅有签名不能判为思考内容，必须显式标注 thought。
/** @prove r => r === false */
export function thought_before() {
  const part = { thought: false, thoughtSignature: "opaque-signature" }
  return part.thought === true || (typeof part.thoughtSignature === "string" && part.thoughtSignature.length > 0)
}

// 39 Google 消息仅有签名不能判为思考内容，必须显式标注 thought。
/** @prove r => r === false */
export function thought_after() {
  const part = { thought: false, thoughtSignature: "opaque-signature" }
  return part.thought === true
}
