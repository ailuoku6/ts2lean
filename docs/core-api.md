# ts2lean-core

这个包只接受 `ts2lean.core/1` 数据。它没有 npm 运行时依赖，不读取 TypeScript 项目，也不启动编译器。使用 Node.js 24 或更高版本。Lean 4.33.1 可以用 `TS2LEAN_LEAN` 指定，未指定时使用 ts2lean 的工具链解析器。

```js
import { readFile } from 'node:fs/promises'
import { verifyCore } from 'ts2lean-core'

const saved = JSON.parse(await readFile(process.argv[2], 'utf8'))
const result = await verifyCore(saved.checked.unit, {
  kind: saved.kind,
  maxLive: saved.maxLive,
  domain: saved.scope.interval,
  unroll: saved.scope.unroll,
})
console.log(result.status, result.coreDigest, result.artifacts)
```

上例接收普通检查保存的 `F0.core.json`。安装完整包时可从 `ts2lean/core` 导入同一函数。也可以直接传入编译器输出中的 `unit`。请使用可信来源的输入并核对预期的验证范围。

- 输入为结构化程序或带完整 CFG 的 Core。验证会冻结输入、检查数据和绑定、核对 CFG、重新生成证明义务并调用 Lean。请勿传入外层计划或报告。旧的状态、摘要、证明脚本和审计结果不会授权新证明。
- 默认检查业务契约。安全目标需传入 `kind`，容量检查还需 `maxLive`。使用 `certificate: true` 单独检查无界业务目标的翻译证书。组合证明、外部证明脚本及项目文件变动检查使用完整包的 `verify`。
- 返回值包含 `status`、`coreDigest`、`scope`、`strategy` 和 `artifacts`。无效 Core、不可用的工具链和无法选择策略的请求会抛出错误。只有 `verified` 表示证明通过。结论仅覆盖输入的 Core 和所选范围。它无法证明输入与某份 TypeScript 源码对应。

## 标量目标的搜索和证明

`formal/Solver.lean` 在每个标量目标最多 4096 个候选输入的预算内组合边界搜索、枚举和分支搜索。分支搜索尝试同时满足多个变量的字面量、区间和标签限制，也会单独尝试违反各个证明义务的路径，包括前提本身的安全检查。字符串长度按候选值的 UTF-16 编码重新计算。每个候选都必须通过原输入域和相应义务的检查，最终由 Lean 核验。搜索失败后，只有 Lean 证明输入域为空才能得到 `vacuous`，否则仍可能返回 `unknown`。

`F0.solver.json` 记录标量搜索的候选行、违反的义务编号、探测次数和区间提示。候选类型 `prove`、`refute`、`empty` 只决定要尝试的定理。求解进程不提供策略脚本，证明检查独立进行。Lean 求解器不可用或超时会中止当前目标，TypeScript 端没有备用搜索。

对于两个整数变量的乘积，Lean 求解器从当前目标的合取前提中提取各自的常量上下界。Lean 先证明这四个界，再通过 `RuleCert.product_box` 限制乘积范围。旧版等区间引理 `RuleCert.product_range` 仍然可用。包含复杂表达式的非线性算术和需要跨分支关联的范围推理仍可能无法自动证明。
