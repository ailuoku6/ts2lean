# Lean 翻译证书与跨模块证明

`certify` 从带有 `@prove` 的函数出发，沿实现、前提和后置条件中的调用检查源码。它会保留 Lean 函数定义，并为每条后置条件生成关于解释器实际返回值的定理。

## 统一前端与证明义务

独立编译器 `@ts2lean/compiler` 读取 TypeScript 节点、绑定调用和契约，返回结构化 Core。验证器通过 `src/core/graph.ts` 生成独立于 TypeScript AST 的 CFG。`src/core/check-graph.ts` 检查类型、来源、输入布局、块边和支配关系，拒绝与原提取表示不一致的缓存快照。`src/proof/execute.ts` 通过 CFG 执行普通标量义务。结构策略从 CFG 提取循环转移、树分支、集合项和引理调用。证书使用同一快照中已检查的结构化定义。详细状态见[Core 架构说明](core-ir.md)。

`src/proof/plan.ts` 将前提求值安全、可满足性、执行安全、各条后置条件、归纳基例、保持性、终止性和可选翻译定理列为证明义务。符号执行按返回路径细化义务，反例搜索只提出候选赋值。带注解的寄存器循环和显式单寄存器尾递归使用 `TsCore.sound`。推断的递推式通过有限求值关系验证，事件序列对可达历史归纳。循环翻译从第一条等式契约提取候选闭式，Lean 必须从实际循环证明这个等式。

| 调用                  | 检查范围                                                                                                    |
| --------------------- | ----------------------------------------------------------------------------------------------------------- |
| `check`               | 根据义务选择符号执行或归纳。可用的反例需要 Lean 独立核验。                                                  |
| `check --certificate` | 同时要求主策略和翻译证书支持整个目标。两个定理清单合并审计。Node API 对应 `verify({ certificate: true })`。 |
| `emit --certificate`  | 生成同一组文件，状态为 `emitted`，`kernelChecked` 为假。                                                    |
| `certify`             | 保留完整的 TsCert 定理族，支持下文的资源、规则、证明脚本与组合模式。报告沿用 `strategy: "certificate"`。    |

普通检查支持标量、受限数组与集合、平坦记录别名和写权限、部分已结算 Promise 操作、受限引理、树递归、多寄存器循环和有限历史归纳。附加证书要求两边都支持，不能和有界展开或符号规则一起使用。多寄存器循环、推断递推式、树折叠、外部对象写入和文本复算暂不提供翻译证书。

所有目标都必须通过统一 Core 校验并建立证明计划。无法建模或没有可用策略的目标返回 `unsupported`。验证器错误、证明失败或审计失败不会触发其他策略重试。

`F*.core.json` 包括已验证程序、摘要和计划。`F*.ir.json` 的标量检查通过 `origin` 回连义务和出口。`F*.bundle.json` 记录候选结论、定理依赖和已解码的见证。`F*.audit.json` 在核对 Lean 输出后记录证据来源及公理清单。TypeScript 解析、绑定和语义提取仍属于可信计算基。

## 验证示例

在源码仓库中构建后运行以下命令。需要 Node 24+ 和 Lean 4.33.1。Lean 路径可以通过 `TS2LEAN_LEAN` 或 `--lean` 指定。

```sh
npm run build
node dist/cli.js certify --project examples/certify/tsconfig.json --json
```

在自己的项目中用 `npx ts2lean certify --file src/main.ts`。可以重复指定相对于当前工作目录的文件。`--file` 只限制入口，依赖仍按当前源码重新验证。Node API 调用如下。

```ts
import { verify } from 'ts2lean'

const report = await verify({ command: 'certify', files: ['src/main.ts'] })
if (!report.ok) throw Error(JSON.stringify(report.diagnostics))
for (const proof of report.proofs) {
  console.log(proof.leanModule, proof.certificate?.functions)
}
```

[main.ts](../examples/certify/main.ts) 的 `parallelogram` 调用 [distance.ts](../examples/certify/distance.ts) 的 `distanceSquared`，后者通过导入别名调用 [algebra.ts](../examples/certify/algebra.ts) 的 `square`。Lean 先证明平方非负和距离的展开式，再用两个不同实参的距离定理证明

```text
(x - y)² + (x + y)² = 2(x² + y²)
```

`magnitude` 只在非负分支上调用要求非负输入的 `twice`。将调用移到条件之前，即便忽略结果，Lean 也必须检查所有输入都满足前提。对于没有任何契约的辅助函数，工具检查翻译与执行安全，调用方可以展开定义。对带契约的依赖，工具要求全部后置条件通过。只有 `@requires` 而缺少 `@prove` 的依赖会被拒绝。

## 证书证明的结论

[Certificate.lean](../formal/Certificate.lean) 定义带类型的表达式 `Expr`。局部赋值转换为依次绑定的新值，函数调用依次求值实参、检查被调用方的前提，再运行函数体。`run` 失败返回 `none`。`value` 给出数学值，`safe` 单独检查该路径上所有必需的运算是否有定义。短路和分支只要求被执行的一侧安全。`bigint` 的除法和取余采用 `Int.tdiv`、`Int.tmod`，零除数会使执行失败。

通用定理 `compile_correct` 通过对表达式归纳得到以下等价关系。

```lean
run e = some x ↔ safe e ∧ value e = x
```

每个函数分别生成规范化源表达式和可调用的 Lean 定义。翻译定理用 `link` 将安全性证明与两者的定义等式连接起来。只改写目标 Lean 函数也会使不一致的证书失效。每条契约再由 `sound` 合成 `Satisfies`，保证源前提返回真时，函数体成功返回某个值，用该值执行源后置条件也返回真。另有独立的前提安全性和可满足性证明，矛盾前提无法获得证书。

| 生成名称示例                 | 含义                                 |
| ---------------------------- | ------------------------------------ |
| `f0_src`、`f0`               | 规范化源表达式和可调用的 Lean 定义   |
| `f0_pre_link`、`f0_feasible` | 前提的翻译和存在合法输入             |
| `f0_safe`、`f0_translation`  | 在前提下安全执行，结果与生成函数一致 |
| `f0_post0_link`、`f0_spec0`  | 第一条后置条件的翻译与数学证明       |
| `f0_correct0`                | 对解释器实际执行结果的最终保证       |

**信任边界**从规范化后的类型化表达式开始。TypeScript 7 解析、类型检查、符号解析、源码与注解到该表达式的提取、对 JavaScript 运算的建模仍需信任。假设模块完成初始化、具名绑定稳定、参数符合模型、整数和执行资源无物理上限。文件摘要用于定位输入，不能代替语义保持证明。当前没有完整 TypeScript 文本到 JavaScript 引擎的形式化等价定理。

## 在其他 Lean 模块里使用

每个入口生成一份独立的 `F<N>.ir.json`、`F<N>.lean` 和 `F<N>.log`。通过 Lean 和公理检查后才发布可导入的 `F<N>.olean`。在 `report.json` 中查看 `leanModule` 和 `certificate`。后者包含源文件文本和 Lean 源文件的 SHA-256、函数与定理的对应关系，以及 `kernelChecked`。状态为 `unknown` 的文件仅供诊断。

下面的命令在 macOS 或 Linux 上重新验证整个示例，再用 [Combined.lean](../examples/certify/Combined.lean) 导入两个已检查的模块，推导 `parallelogram(x,x) = 4 * square(x)`。

```sh
run=$(node dist/cli.js certify --project examples/certify/tsconfig.json --json |
  node -e 'const r=JSON.parse(require("node:fs").readFileSync(0,"utf8")); if (!r.ok) process.exit(1); console.log(r.artifacts)') &&
LEAN_PATH="$run" "${TS2LEAN_LEAN:-lean}" -DwarningAsError=true examples/certify/Combined.lean
```

`F<N>` 按本次入口顺序编号，`f<N>` 按入口内部的依赖顺序编号。选择其他文件或改变依赖图后请从报告中重新读取 `definition`、`translation` 和 `claims`。同一运行的模块可组合，跨次运行不要混用同名产物。外部手写定理由使用方单独检查，不计入本次报告。

## 补充数学证明

通过 `--proofs` 或 Node API 的 `proofFile` 显式指定经审阅的 JSON。每个键由相对于 tsconfig 目录的路径、函数名、从 0 开始的后置条件序号组成。以下是 [division.ts](../examples/certify/division.ts) 的[证明脚本](../examples/certify/proofs.json)。

```json
{
  "division.ts#reconstruct#0": "exact decide_eq_true (Int.tdiv_mul_add_tmod x0 x1)"
}
```

```sh
node dist/cli.js certify --project examples/certify/tsconfig.json --proofs examples/certify/proofs.json
```

脚本只用于指定 `_spec` 的证明体。参数按顺序称为 `x0`、`x1` 等，前提为 `h`。生成器先引入具体调用的条件定理 `fact0`、`fact1` 等，再展开当前定义和规格。可以在上次生成的 Lean 文件中检查上下文。无匹配目标的键会报错。常见的 `sorry`、`admit`、`axiom`、`native_decide` 等会被拒绝，所有生成定理均审计公理。**只加载可信脚本**。Lean tactic 是可执行代码，文本检查不提供沙箱。工具不会自动加载项目中的证明文件。

## 选择证书范围

| 输入                | 校验要求和边界                                                                                                                                                                                                                                                                                            |
| ------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `number`            | 参数和每次算术结果都处于安全整数范围。除法须整除，除数非零。正负零合并。拒绝分数、NaN、Infinity 和位运算。调用方须保证输入域                                                                                                                                                                              |
| `bigint`、`boolean` | 整数无界。检查短路分支、局部绑定、赋值、提前返回和调用前提                                                                                                                                                                                                                                                |
| 结构化数据          | 必填字段类型字面量、具体别名、`Readonly<T>`、元组和稠密标量数组。动态数组下标必须可证在界内。假定普通数据、无原型副作用和外部突变。对象相等、稀疏数组、未知属性和访问器不受支持                                                                                                                           |
| 循环                | 一个整数 `let` 寄存器，带 `@invariant` 和 `@decreases` 的 `while`，循环体为一次赋值，最后返回。首条 `@prove r => r === expression` 提供候选结果。Lean 证明初始化、保持、自然数秩严格下降、退出值和计算安全                                                                                                |
| 递归                | 单整数参数，先用 `if` 返回基例，最后直接尾调用自身。参数投影到自然数作为秩，前提作为不变量。与循环共用 `iterate_correct`，无需固定展开次数。忽略物理栈限制                                                                                                                                                |
| 引用和所有权        | 直线代码中的局部新建记录、标量字段、`const` 别名、读写和标量返回。字段值由提取器按赋值次序转为单赋值形式，Lean 校验槽位、别名、存活、退出释放和返回性质。拒绝输入突变和引用逃逸。可用 `--resource take=drop` 显式指定同文件声明的无参申请和单参释放。假定返回新句柄、同步成功且不抛异常。未证明完整 JS 堆 |
| 异步和异常          | 单个 `try`，首句为 `const x = await p` 或 `return await p`，无绑定 `catch`。按标量 Promise 履行和拒绝两种结果证明。也支持首句为带条件的显式 `throw`。不含 finally、挂起、thenable、调度和任意宿主异常                                                                                                     |
| 事件序列            | `certify --induct step=init` 要求无参初始函数以及同步的 `step(state, event)`，事件为布尔值或 bigint。证明初始状态、任意事件下前提保持、任意有限序列中源解释器与目标 fold 一致。无并发或公平性保证                                                                                                         |

以下命令可在同一批次组合多个入口。仅当所有入口通过核验，工具才会核对当前源码和 Lean 摘要，导入本次生成的模块，并把全部入口后置条件合取为 `ts2lean.allContracts`。在报告的 `composition` 查看 `Combined.olean`。不复用其他运行的缓存。

```sh
ts2lean certify --project tsconfig.json --compose --json
```

### 编译器接入

`verifyLowering` 接收独立提取的源树后序编码和目标栈程序。两侧共享操作符词典，每项为操作符字符串和非负参数个数。支持任意有限有序树的通用定理。单次输入限制为每侧 8192 条指令，受 Lean 资源预算约束。

```ts
import { verifyLowering, type LoweringPair } from 'ts2lean'
const pair: LoweringPair = {
  source: [
    ['left', 0],
    ['right', 0],
    ['add', 2],
  ],
  target: [
    ['left', 0],
    ['right', 0],
    ['add', 2],
  ],
}
const report = await verifyLowering([pair])
if (report.status !== 'verified') throw Error(report.log)
```

Lean 检查每份产物对任意操作解释、初始栈及后续指令保持结果。操作符必须包含区分语义所需的参数、绑定与常量信息。源提取、目标解码和解释约定由接入方负责。可用 `loweringUnit` 嵌入已有的可信扩展。该接口不验证任意优化或完整编译器。

支持直接具名调用、导入别名和命名空间导入。跨模块辅助函数限于受支持的非递归同步实现。每个入口最多 128 个函数和 32 层调用。未建模或未完成证明时不回退到普通检查。
