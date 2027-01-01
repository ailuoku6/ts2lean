# 用 defineRules 验证 TypeScript 业务规则

规则、业务代码、规格函数可分别维护。业务只提供声明和 TypeScript 源文件，工具负责提取类型和函数体、构造规则、核验依赖、生成 Lean 证书和审计公理。要求 Node 24+、Lean 4.33.1 及包含源码的严格 TS 项目。

## 快速运行

仓库执行 npm run build 后运行以下命令。发布包用户可将 node dist/npm-cli.js 换成 npx ts2lean，并将路径换成自己的项目路径。

```sh
node dist/npm-cli.js certify --project examples/rules/tsconfig.json \
  --rules examples/rules/policy.ts --compose --json
```

[TypeScript 规则](../examples/rules/policy.ts) 和 [JSON 规则](../examples/rules/rules.json) 是同一组声明，任选一个。包含库存扣减、计数器归纳、两个库存实现的结果等价性。对照 [业务代码](../examples/rules/orders.ts) 与 [独立规格](../examples/rules/spec.ts)。把扣减改成加法会使库存精确值和等价性证明失败。

独立编译器在相同的项目中解析业务实现和规格谓词。规则以数据形式传入。验证器保留规则校验、摘要检查和证明审计，每个目标都须通过 Core 校验。两边都可以通过别名导入带源码的标量辅助函数。工具按声明解析调用，检查实参和前提，并把实现加入证明依赖。修改辅助函数后需要重新验证。规则的 `apiVersion: 1`、`ref` 路径、CLI 选项和 Node API 保持不变。规则能使用的类型和操作还受对应证书模型限制，详见 [Core 架构说明](core-ir.md#scriptc-接入范围)。

## Node API

```ts
import { contract, defineRules, ref, verify } from 'ts2lean'

const rules = defineRules({
  apiVersion: 1,
  id: 'shop',
  rules: [
    contract({
      id: 'stock',
      target: ref('orders.ts', 'remaining'),
      requires: ref('spec.ts', 'valid'),
      ensures: [ref('spec.ts', 'nonnegative'), ref('spec.ts', 'exact')],
    }),
  ],
})

const report = await verify({ project: 'examples/rules/tsconfig.json', rules, compose: true })
if (!report.ok) throw new Error(JSON.stringify(report.diagnostics))
for (const p of report.proofs) console.log(p.id, p.rule?.theorem, p.rule?.history)
```

- 提供 rules 后默认执行 certify。可传 RuleSet 数组，CLI 可重复 --rules。命令行文件相对当前目录。规则引用相对 **tsconfig 所在目录**，带源码扩展名。TS checker 解析具名导出和别名。每个规则集 ID 唯一，集合内规则 ID 唯一。
- CLI 和 readRules(path) 对 .ts 清单仅静态读取从 ts2lean 具名导入的构造器以及 export default defineRules(...) 中的对象、数组、字符串和整数。支持导入别名。拒绝执行语句、任意函数、变量、展开语法和动态导入。业务模型写在被引用的 TS 文件里。Node 程序直接调用 defineRules 时，调用程序本身仍是受信任代码。
- 所选文件中的原 JSDoc 单独检查。通过具名重导出选择目标时，实现上的 JSDoc 也会单独检查。外部规则使用自己的输入域，还必须在该域上证明目标已有的调用前提。--file 不能静默移除清单里的目标。规则与 --proofs、--induct、--unroll 分开使用。自定义生成回调已移除。
- 每个目标都有独立证明。未匹配、重复、空集合、错误签名、未知字段、未支持的节点都不能通过整次验证。检查 report.ok 和 diagnostics，包括不能绑定到任何函数的清单错误。

## 规则语义

| 构造器 | 约定 |
|---|---|
| contract | requires 接收目标原参数，省略时使用类型域。ensures 接收原参数及末尾的实际返回值。数组表示全部成立 |
| equivalent | source 和 target 对同一输入都须成功并返回相同标量。可选 requires 和 observe: 'result'。不推导副作用或对象身份等价 |
| machine | init() 返回初态，step(state,event) 返回同型状态，invariant(state) 在初态和每个合法状态更新后成立。event 为 bigint 或 boolean。可选 stepEnsures 接收旧状态、事件和新状态 |
| pageInvariant | 针对显式声明的 TSX hook 与组件事件，提取一个串行状态机，可有多个状态槽位。predicate(state) 和 stepEnsures 按状态机规则验证 |
| all、any | 对非空子公式做逻辑合取、析取。any 允许一个成功分支提供证据。JS 的短路求值请在 TS 函数里写 |
| when(guard, then) | guard 是同一参数列表的布尔函数引用，必须有定义。为真时要求后续性质 |
| forall、exists | 第一个参数为 'bigint' 或 'boolean'，第二个为子公式。按从外到内顺序追加绑定参数。数学整数没有展开上限 |

例如 `ensures: forall('bigint', exists('bigint', ref('spec.ts','same')))` 用于签名 `id(x: bigint): bigint` 时，谓词为 `same(x: bigint, result: bigint, q: bigint, z: bigint)`。若谓词返回 q === z，Lean 要为每个 q 证明存在 z。exists 内的 all 要共用同一见证，不能拆成独立证明。

### 数值和资源

在 contract 中增加 `products: [productBound(0, 1, 0, 100)]`，表示建议对第 0、1 个形参应用共同区间 [0,100] 的有符号整数乘积引理。两个参数必须同为 bigint 或同为 number。Lean 先从原始输入域推导两个上下界，任一端点错误都不能证明通过。区间提示不会收窄输入域。

在 contract 中增加 `resources: [resourcePair('take','drop')]` 可检查直线型作用域。目标同一模块中声明无函数体的 take() 与 drop(handle)，用 const 保存句柄和别名，并显式释放。检查身份和退出时无残留。假设获取成功且新鲜、释放同步且不会抛错。不要与全局 --resource 同时使用。任意 Effect、异常清理和宿主调度没有接入该规则。

### TSX 状态和事件映射

```ts
import { defineRules, eventProperty, pageInvariant, ref, stateHook } from 'ts2lean'

export default defineRules({
  apiVersion: 1,
  id: 'ui',
  mappings: [
    stateHook({
      symbol: ref('@anseronui/ui', 'useState'),
      initialArg: 0, valueSlot: 0, setterSlot: 1,
      update: 'functional-or-value', scheduling: 'serial',
    }),
    eventProperty({
      component: ref('@anseronui/ui', 'Button'), prop: 'onClick', payload: 'none',
    }),
  ],
  rules: [pageInvariant({
    id: 'quantity', target: ref('page.tsx', 'Quantity'), predicate: ref('spec.ts', 'bounded'),
  })],
})
```

映射中的 ref 第一个参数匹配页面源码的 import 模块说明符，第二个参数匹配原始具名导出，支持局部别名。页面须为无参数具名导出，函数体为 1 到 8 个 `const [value, setter] = hook(initial)` 和一个静态 JSX 树返回语句。允许文本、静态文本属性、嵌套元素及 1 到 32 个显式声明的事件，例如 `onClick={() => setCount(n => n < 10 ? n + 1 : n)}`。每个事件只允许一次直接更新。动态子树、异步、未声明的回调和 spread 会拒绝。默认拒绝捕获渲染时的旧状态。

按 JSX 前序从 0 给事件分配 bigint ID，其他 ID 保持状态不变。报告的 `rule.events` 记录各事件的位置，`rule.mappingIndices` 列出本页实际使用的映射在清单 mappings 中的下标（从 0 开始）。可在多页之间共享映射。未使用的映射不会产生证明。只对提取的串行状态机证明任意有限事件历史。hook 返回槽位、初值和串行调度是框架给出的假设。真实组件渲染、事件送达、批处理、重入和宿主生命周期不在结论中。

单槽位时谓词接收标量。多槽位时谓词接收按源码顺序组成的记录，例如 `valid(s: { count: bigint, open: boolean })`。每次只允许写一个槽位，其他槽位保持不变。更新器形参读取当前槽位。

- 在 `pageInvariant` 中显式指定 `captures: 'snapshot'`，允许事件读取满足不变量的任意旧状态。旧状态独立于当前状态。模型允许所有这样的快照，因而也可能包括实际未出现的组合。
- `eventProperty.payload` 可选 `none`、`bigint`、`number`、`boolean`。同一组映射至多有一种非空载荷类型，回调须有一个同类型参数。
- 无快照和载荷时事件为 bigint。开启任何一项时，`stepEnsures` 的事件参数按顺序为记录 `{ id: bigint, snapshot: State, payload: T }`，省略未开启的字段。无效 ID、超出安全整数域或不满足不变量的快照保持当前状态。业务断言需要考虑这些情况。

## 直接检查带标注的源码

对于已经有 `@domain`、`@length` 或 `@unroll` 的代码，可使用符号执行和对应的 Lean 证明。只选择清单里的顶层具名声明，另保留所选文件的引理。其他业务函数需要单列。文件路径相对 tsconfig 所在目录，匹配实际声明名。

```ts
import { defineRules, verify } from 'ts2lean'

const symbolic = defineRules({
  mode: 'symbolic', apiVersion: 1, id: 'shop',
  rules: [{ id: 'bill', file: 'orders.tsx', name: 'invoice', syntax: 'expression' }],
})
const report = await verify({ project: 'tsconfig.json', symbolic })
if (!report.ok) throw Error(JSON.stringify(report.diagnostics))
```

相同数据可写为 JSON 交给 `ts2lean check --project tsconfig.json --rules symbolic.json`。用 `syntax: 'expression'` 读取 `@prove result.total <= 30000`，用 `syntax: 'arrow'` 读取 `@prove r => r.total <= 30000`。可用 `initial` 指定同一作用域的无参初始化函数，配合仅引用状态的 `@requires` 检查归纳。状态归纳使用显式状态和事件守卫，不与 `@domain` 混用。

`@domain 0 100` 约束输入展开后的每个 number 分量，包括已结算 Promise 的数值载荷。`@length 3` 为顶层数组形参添加精确长度条件。符号规则的定长数组和符号变量总数各自最多 64。`unroll` 为 0 到 32 的展开预算，与源码声明冲突时拒绝。验证器需要排除所有可达的截断路径。[乘积引理](../formal/ProductRange.lean) 由两个操作数的区间推导四个端点的乘积范围。可行性、溢出、索引与后置条件仍须单独证明。审计范围为符号执行生成的义务，可信边界包括 TS 到逻辑公式的提取。需要逐函数翻译证书时使用前面的 certify 模式。

## 框架提供结构化模型

框架可以通过 Node API 交给 ts2lean 已提取的事件、操作序列和图。模型输入由框架负责正确提取。以下调用会核验别名释放和带环依赖图的处理顺序。

```ts
import { defineRules, verifyModelRules } from 'ts2lean'

const rules = defineRules({
  mode: 'model', apiVersion: 1, id: 'sdk',
  rules: [
    { id: 'listener', kind: 'paths', paths: [[
      { source: ['bind', 10, 1], op: 'acquire', id: 1 },
      { source: ['alias', 11, 10], op: 'use', id: 1 },
      { source: ['dispose', 11], op: 'release', id: 1 },
    ]] },
    { id: 'dirty', kind: 'worklist', root: 0, edges: [[0, 2], [2, 1], [1, 2]], order: [2, 1] },
  ],
})
const report = await verifyModelRules(rules)
if (!report.rules?.ok) throw Error(JSON.stringify(report.diagnostic ?? report.rules))
```

| kind | 业务含义 |
|---|---|
| paths | 比较词法槽指令与句柄轨迹，证明所有列出出口的任意有限组合安全。指定 violation 路径下标时证明该路径违规 |
| lifecycle | slot、collection 或 recurring 模型的任意有限回调历史和最终清理 |
| unsafeRun、lateRegistration | 清理失败见证或销毁后的异步注册保护 |
| capacity | 受保护插入的任意步数容量上界或无保护时的超界见证 |
| reachability | 从根 0 到目标的具体路径或不可达性，根保留对象按违规处理 |
| worklist | 给出根、边和不含根的处理顺序。Lean 核验无重复、每项已被发现，且最终恰好覆盖全部可达节点。允许有环，未规定 FIFO 或宿主线程时序 |
| lowering | 单独成批提交独立抽取的源树和目标后缀指令，检查任意纯解释、栈及后续代码下的执行一致性 |
| library | 独立提交受信任 Lean 库的 SHA-256 和定理清单。宿主通过第二个参数的 library 显式提供源码和模型假设。只允许受信任 SDK，Lean 代码执行没有沙箱 |

[生命周期和工作队列定理](../formal/Lifetimes.lean) 使用 AnseronUI 的 MIT 资源模型和新增的工作队列证明。输入本身的完整性仍依赖提取器。成功证明违规时 `status` 是 `verified`，`rules.ok` 为 false，`rules.violations` 列出违规 ID。失败或仅生成时也不允许通过。模型报告的 `rules.sha256` 对产物中的 `rules.json` 原始字节计算。

## 证书和可信边界

每次运行保存 rules.json、F*.ir.json、Lean 模块、日志及 report.json。rule.sha256 对该规则与映射的 JSON 快照计算，certificate.functions 列出已提取函数的源文件摘要和翻译定理。`report.ruleSources` 列出本次收集的实现、引用文件和具名别名声明的摘要，合并前重读这些文件并检查变更。它不包含完整的模块解析环境。rule.theorem 指向绑定实际返回值的 Checked 定理，rule.history 指向状态归纳。--compose 把规则和历史结论一起导入 Combined.lean。仅在 ok 且对应证书 kernelChecked 时采信。证书模式无法证明时一般返回 unknown，不承诺生成具体反例。

[RuleKernel.lean](../formal/RuleKernel.lean) 用结构归纳证明组合和验证条件。[RuleCertificate.lean](../formal/RuleCertificate.lean) 在生成的模块中复用 TsCert.compile_correct 和 RuleKernel.pipeline，把每个谓词关联到源表达式实际执行的结果。前提安全性、输入域非空、实现翻译和归纳义务单独核验，所有目标接受公理审计。规则 AST、TS 解析、符号绑定和规范化提取仍需信任。

首版规则使用 [certify](certificates.md) 的同步、非泛型、具名函数子集。参数必须有显式类型，谓词形参按序与内部类型及记录字段顺序一致，输出 boolean。返回类型为 any、unknown 或 boolean 与其他类型的联合均无法作为谓词。number 只支持安全整数和精确整除。循环摘要、异步谓词、完整浮点、通用调度器与原生框架证明仍需其他验证路径。规则图没有自动迁移 TSNative 原有领域定理。
