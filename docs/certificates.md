# Lean 翻译证书与跨模块证明

`certify` 从带有 `@prove` 的函数出发，沿实现、前提和后置条件中的调用检查源码。它会保留 Lean 函数定义，并为每条后置条件生成关于解释器实际返回值的定理。日常的 `check`、`emit`、`safety` 保留原来的语义和支持范围。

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

| 生成名称示例 | 含义 |
|---|---|
| `f0_src`、`f0` | 规范化源表达式和可调用的 Lean 定义 |
| `f0_pre_link`、`f0_feasible` | 前提的翻译和存在合法输入 |
| `f0_safe`、`f0_translation` | 在前提下安全执行，结果与生成函数一致 |
| `f0_post0_link`、`f0_spec0` | 第一条后置条件的翻译与数学证明 |
| `f0_correct0` | 对解释器实际执行结果的最终保证 |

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

## 支持范围

- 顶层同步具名函数，显式 `bigint` 和 `boolean` 参数，返回同一子集的值。支持字面量、同类型严格相等和不等、整数四则与取余、比较、布尔运算、三元表达式以及契约内的 `implies`、`iff`、`equal`。
- 支持有初值的 `const` 和 `let`、局部 `=`、`+=`、`-=`、`*=`，以及两侧都返回或提前返回的 `if`。不支持遮蔽、循环、任意控制流合并、类型断言、对象、数组、`number`、闭包、异常、异步或递归。
- 调用可使用直接函数名、导入别名或命名空间导入。必须解析到实现，拒绝循环依赖、仅声明文件和宿主函数。每个入口最多 128 个函数、32 层调用，另有表达式、输出大小和 Lean 预算。
- 无法完成证明会得到 `unknown`，包括未证实的前提可满足性。未建模的输入会得到 `unsupported`。证书模式不自动降级，不运行用户业务函数，也不搜索反例。需要反例时可另行运行支持相应语法的 `check`。
