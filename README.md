# ts2lean

`ts2lean` 让 AI 可以用 Lean 检查 TypeScript 业务逻辑。你用自然语言说明规则，AI 将规则写成函数旁边的契约注解，再运行 `ts2lean`。工具把 TypeScript 类型、函数逻辑和契约转换为 Lean 证明义务，由 Lean 检查结论并在可能时给出经过验证的反例。

核心工作流很直接

1. 用自然语言描述业务规则。
2. AI 检查代码并添加契约。
3. Lean 证明实现是否满足契约。
4. AI 根据已验证的反例修复实现，或与你确认业务边界。

`ts2lean` 不会运行你的业务函数来“试几个样例”。Lean 在已建模的输入域上搜索可行输入和反例。搜索有预算限制，找不到反例时仍须证明全部适用的全称性质。

## 适合检查什么

- 库存扣减不能产生负数。
- 价格、余额、配额和计数器符合业务规则。
- 函数输出与输入之间满足明确的数学关系。
- 可空对象访问前已经完成判空。
- 同步创建的 `setInterval` 在正常返回和抛错路径上都被清理。

契约可以调用独立的纯函数，也可以比较两种算法。可以验证任意有限长度列表的部分纯回调、递归树、集合更新、部分 `bigint` 递归和循环、任意有限事件序列上的状态不变量，以及 Promise 成功或拒绝后的业务结果。还可单独检查退出时的对象保留和资源峰值。完整范围见[语言支持表](docs/language-support.md)。

完整包的 CLI 和 `verify()` 使用独立的 `@ts2lean/compiler` 编译源码。验证器只接收 Core 数据，重新校验后生成证明。JSDoc 和[自定义规则](docs/rules.md)共用同一套计算语义、调用图和证明流程。数组边界、别名、资源及归纳等验证模型的分工见[Core 架构说明](docs/core-ir.md)。

已有 `F0.core.json` 时，可以用 [`verifyCore()`](docs/core-api.md) 重新证明，无需打开 TypeScript 项目。运行 `npm run pack:core` 可生成不含源码编译器的独立 npm 包。编译器使用的协议和命令见[编译器说明](compiler/README.md)。

## 安装

需要 Node.js 24 或更高版本。首次运行 `ts2lean` 或 `ts2lean doctor` 时，如果没有找到 Lean 4.33.1，工具会按当前平台从 Lean 官方 GitHub Release 下载并校验完整工具链。不同平台的压缩包约 559–576 MB，下载后缓存在用户目录，后续运行复用。`emit` 不需要 Lean，也不会触发下载。

```sh
npm install --save-dev ts2lean
npx ts2lean doctor
```

若要使用已有 Lean，可通过 `TS2LEAN_LEAN` 或 `--lean /absolute/path/to/lean` 指定。缓存目录默认是 `~/.cache/ts2lean/lean`，Windows 默认是 `%LOCALAPPDATA%\ts2lean\lean`，也可用 `TS2LEAN_LEAN_CACHE` 覆盖。下载内容会按发布时固定的 SHA-256 校验，且只接受 Lean 4.33.1。

项目需要包含目标文件的 `tsconfig.json`。建议开启严格类型检查。

```json
{
  "compilerOptions": {
    "target": "ES2022",
    "module": "NodeNext",
    "strict": true,
    "noEmit": true
  },
  "include": ["src/**/*.ts"]
}
```

## 让 AI 写契约并运行验证

安装随包附带的 AI Skill。

```sh
npx ts2lean skill install
```

在支持 Skills 的 AI 客户端中说明你的规则，例如

> `$ts2lean 为 src/inventory.ts 的 remaining 函数写契约。库存和申请量都是非负整数，申请量不能超过库存，返回扣减后的剩余库存。运行 Lean 验证，如果有反例请解释。`

AI 会检查函数实现、类型和相关代码，添加契约并运行 Lean。Skill 要求 AI 保留原业务规则，不通过添加无根据的前提或弱化结论来伪造通过结果。

日常验证不需要编写 Node.js 调用代码，也不需要传入 `tsconfig.json`。在项目根目录直接运行

```sh
npx ts2lean
```

这会读取当前目录的 `tsconfig.json`，运行 `check`，并检查项目里带有 `@prove` 的函数。需要让 AI 稳定读取结构化报告时，使用

```sh
npx ts2lean --json
```

AI 可以直接通过终端执行命令、读取报告并继续解释失败原因或修改契约，无需先生成 `verify()` 包装脚本。也可以明确写出子命令，行为相同

```sh
npx ts2lean check
```

也可以手动写契约，或审阅 AI 生成的注解。

```ts
/**
 * @requires stock >= 0n
 * @requires requested >= 0n && requested <= stock
 * @prove left => left >= 0n
 * @prove left => left === stock - requested
 */
export function remaining(stock: bigint, requested: bigint): bigint {
  return stock - requested
}
```

`@requires` 声明调用前提。可以有多个前提，它们会合并为合取。`@prove output => expression` 声明正常返回值必须满足的性质，箭头左侧的名字是这条契约中的局部返回值绑定。名称可自选，但不能遮蔽输入参数。多个 `@prove` 会分别检查。

## 运行 Lean 校验

```sh
npx ts2lean --file src/inventory.ts
```

检查整个项目中带契约的函数

```sh
npx ts2lean
```

获取适合 AI 和 CI 读取的 JSON 报告

```sh
npx ts2lean --file src/inventory.ts --json
```

成功输出类似

```text
verified        src/inventory.ts#remaining:business
1/1 verified · .ts2lean/runs/run-abc123
```

### 反例如何帮助 AI 修复代码

如果把函数实现改成 `return stock + requested`，Lean 会提供一个违反契约的输入，例如 `stock = 1, requested = 1`。AI 可解释该输入为什么违反规则，并修改实现。最终是否修复由再次运行 Lean 确认。

标量检查由 Lean 搜索候选反例，结果写在 `F<N>.solver.json`。工具根据原始公式生成存在性定理，交给独立的 Lean 进程检查候选输入确实属于输入域且违反相应性质。只有证明和公理审计通过后，报告才会给出 `counterexample`。

JSON 报告会包含函数和契约文本、反例输入、源码位置、生成的 `.lean` 文件、公理审计日志和覆盖统计。默认产物位于 `.ts2lean/runs/run-*/`，建议把 `.ts2lean/` 加入项目忽略文件。

**破坏性变更**　`check`、`safety`、`emit` 和 `certify` 统一使用 Core IR。报告移除了 `frontend` 字段。读取报告时用 `status` 判断结论，用 `strategy` 查看策略，用 `coreDigest` 关联程序快照与证明清单。无法提取语义或匹配策略的目标返回 `unsupported`，不会生成 Lean 证明。

`check --certificate` 和 `verify({ certificate: true })` 会对同一份核心程序同时检查业务目标和翻译定理。`emit --certificate` 只生成 Lean。需要单独生成可供其他 Lean 文件导入的证书或合并多个入口时，可继续使用 `certify`。各模式的支持范围见[统一前端与证明义务](docs/certificates.md#统一前端与证明义务)。

同一进程可以复用已经通过 Lean 审计的普通证明。缓存摘要绑定项目源码、依赖、解析后的 TypeScript 选项、命令、规则、工具版本和证明 IR。复用前会重新生成 Lean 源码，核对定理清单、原文件和日志摘要，并重新审计公理。命中时 `cache.sourceArtifacts` 指向原产物目录。跨进程调用及带翻译证书的请求会重新运行 Lean。

## 常用命令

### 业务契约

```sh
npx ts2lean
npx ts2lean --file src/pricing.ts
npx ts2lean --json
```

无子命令时默认执行 `check`，读取当前目录的 `tsconfig.json`。它选择项目中带有 `@prove` 的顶层具名函数。`--file` 可以重复。即使只选择单个文件，整个项目仍会进行 TypeScript 类型检查。也可以用 `--project path/to/tsconfig.json` 指定其他项目配置。

### 空值、资源清理和内存保留

```sh
npx ts2lean safety
npx ts2lean safety --check nullSafety
npx ts2lean safety --check resourceLifecycle
```

`nullSafety` 检查受支持的可空记录字段访问。TypeScript 非空断言 `!` 不会被当作安全证明。`resourceLifecycle` 跟踪同步函数里的 interval、timeout 及其清理，覆盖正常返回和显式抛错。可用 `--resource acquire=release` 声明一对外部资源函数。工具假定获取一定成功且产生新句柄，释放同步、幂等且不会抛错。查看报告里的 `model` 确认这些前提符合实际接口。

[对象保留示例](examples/ownership.ts)在 `finally` 中清理定时器。下面的命令检查三个性质。每条退出路径都要清掉句柄，返回值、抛出值和存活的定时器回调不能再引用 `item`，整个过程中同时持有的句柄不能超过一个。

```sh
npx ts2lean safety --project examples/tsconfig.json --file examples/ownership.ts \
  --check resourceLifecycle,heapReachability,capacity --target-object item --max-live 1
```

把上限改成 0 就能看到峰值反例。`heapReachability` 只跟踪指定入口和已建模的根，`capacity` 按句柄数量计量。调用者、模块缓存、宿主队列、GC 时机和进程内存都不在这两项结论中。

### 只生成证明文件

```sh
npx ts2lean emit --out .ts2lean/generated
```

`emit` 只生成 Lean 义务，不运行 Lean，也不会报告证明通过。

## 结果怎么读

| 状态             | 含义                                     | 下一步                             |
| ---------------- | ---------------------------------------- | ---------------------------------- |
| `verified`       | 生成的定理通过 Lean 内核和公理白名单检查 | 查看被检查的前提与结论             |
| `counterexample` | Lean 验证了违反义务的具体输入            | AI 应解释边界，修实现或确认规则    |
| `vacuous`        | 前提不存在满足条件的输入                 | 检查 `@requires` 是否矛盾          |
| `unknown`        | 证明没有完成                             | 检查 Lean 文件和日志，不要视为通过 |
| `unsupported`    | 源码语义超出当前模型                     | 找出具体语法或副作用               |
| `invalid`        | TypeScript 或契约有错误                  | 先修复类型或契约                   |
| `unavailable`    | Lean 或本机原生后端不可用                | 运行 `doctor` 检查版本和路径       |
| `emitted`        | 仅生成文件                               | 仍需运行 Lean                      |

退出码为 `0` 表示所选目标全部通过，`1` 表示有反例、未证明或不支持，`2` 表示参数或配置错误，`3` 表示 Lean 或原生后端不可用。

## 用参考算法和状态不变量校验实现

[示例](examples/contracts.ts)使用相同的 `@requires` 和 `@prove`，分别验证循环与递归算法等价、账户余额不变量、三项求和。业务规则写在普通 TypeScript 函数里。证明策略通过参数选择。

```sh
npx ts2lean --project examples/tsconfig.json --file examples/contracts.ts --induct credit=openAccount --json
```

- `--induct credit=openAccount` 指定无参初始化函数。`credit` 的第一个参数是状态，所有 `@requires` 只引用状态。Lean 检查初始值、每个分支和任意有限次转移后的不变量。省略该参数时只验证单次调用。
- 对部分 `bigint` 尾递归、递归求和和函数末尾的 `while` 循环，工具会尝试生成无界归纳证明。查看报告中以 `_tail0` 等结尾的定理。缺少终止性证明时不会采信推测出的结果。
- 对已有明确输入上界的函数，可单独用 `--unroll 8` 展开循环和递归。Lean 必须证明合法输入不会触及上限。`unknown / UNROLL_LIMIT` 表示找到触及上限的路径，不能据此判断业务逻辑错误。
- 对固定长度数组，使用元组或在前提开头写 `@requires values.length === 3`。把 `===` 换成 `<=` 可以覆盖从空数组到上限的所有长度。工具独立检查索引范围，并按照实际长度处理 `for...of` 和数组回调。

Node API 对应 `verify({ induct: { credit: 'openAccount' } })` 或 `verify({ unroll: 8 })`。详见[支持范围与限制](docs/language-support.md)。

## 验证任意长度的集合、循环和共享对象

例如，业务要求过滤后的每个值都为正数，输入有正数时结果一定非空。可以直接写出这两条规则。

```ts
/**
 * @prove r => forall(r, x => x > 0n)
 * @prove r => iff(exists(xs, x => x > 0n), r.length > 0)
 * @prove r => subset(r, xs)
 */
export function keep(xs: readonly bigint[]) {
  return xs.filter((x) => x > 0n)
}
```

这三条契约对所有有限的稠密列表成立，包括空列表。`subset` 只检查成员归属。如果业务要求顺序和重复次数都保持一致，可用 `equal` 比较结果与参考列表。规格运算符仅在注解中提供，已有同名业务函数按原符号解析。

[结构化验证示例](examples/structural.ts)还包含泛型复制、Map、Set、Record、递归树、分支循环、跨函数引理和对象别名。构建后在源码仓库运行

```sh
node dist/cli.js --project examples/tsconfig.json --file examples/structural.ts --json
```

- 在 `bigint` 局部变量上的 `while` 前写 `@invariant` 和 `@decreases`。Lean 检查初始值、每步保持、严格下降和退出结论。用 `@assert` 检查执行到指定语句时必须成立的条件。
- 用 `@lemma` 标记有契约的直线型 `bigint` 函数。调用方必须满足它的前提。跨文件和 npm 依赖都需要 TypeScript 能解析到带函数体的源码，每次按当前源码重证。
- 用 `@pure` 禁止写入输入对象，或用 `@modifies a.v` 允许写入指定字段。若 `a` 与 `b` 是同一对象，通过 `a` 的写入也会影响 `b`。后置条件中的参数保留入口值，`old(a.v)` 可显式读取入口快照。用返回值观察写入后的结果。
- 结构化证明失败时可能得到 `unknown`。查看报告的 `contracts`、`dependencies`、`model` 和对应 Lean 日志。具体数据类型和可组合的写法见[语言支持表](docs/language-support.md#structural-and-modular-proofs)。

## 当前 TypeScript 支持范围

[业务示例](examples/operations.ts)包括 Promise 失败回退、带标签的联合事件和有界数组过滤。在仓库根目录运行 `npx ts2lean --project examples/tsconfig.json --file examples/operations.ts`。异步函数的 `@prove` 绑定兑现后的值。验证假定原生 Promise 最终完成，并检查成功、拒绝两条路径。未处理的拒绝会违反正常返回要求。

`number` 参数仍按安全整数建模。中间结果支持可精确表示的二进制分数，例如 `x / 2`。另有 `bigint`、字符串比较和长度、可选字段、`switch`、局部闭包共享变量、直接对象别名、具体泛型调用、简单类方法和经典 JSX 工厂调用。

任意递归的自动终止判定、完整浮点运算、任意数组索引与可变遍历、任意共享堆、事件循环调度、通用 TSX 编译器和未经建模的外部调用仍不在支持范围内。语法能被 TypeScript 解析并不代表其运行语义已建模。详见[完整支持表](docs/language-support.md)。

## 可信边界

Lean 证明的是 `ts2lean` 生成的数学命题。[Core.lean](formal/Core.lean) 定义了赋值、断言、顺序、分支和循环的执行关系，证明验证条件成立时执行终止、结果唯一且满足后置条件。带不变量和下降度量的循环已接入这一定理。其他验证路径各自生成证明义务。TypeScript 7.0.2 解析和类型检查、源码子集识别、函数逻辑到 IR 的转换及 Lean 代码生成器都属于可信计算基。当前没有完整的 TypeScript 到 Lean 语义保持定理，因此不能声称任意 TypeScript 程序已被形式化验证。重要结论应检查 `.ts2lean/runs/` 中生成的 IR、Lean 文件和日志。

## CI 与源码开发

`npm test` 包含 P0 正反例回归。使用 `npm run test:p0` 可以只运行这组测试。[分支清单和负例判定规则](docs/p0-testing.md)列出每项能力的测试入口，以及如何单独复查某条规则。

独立编译器通过 npm 依赖使用 `@scriptc/compiler@0.6.0` 的 Typed IR，接入范围见 [Core 架构说明](docs/core-ir.md#scriptc-接入范围)。普通使用无需全局安装 scriptc 或 Zig。上游的可选多平台运行时依赖可能占用数 GB 磁盘空间。npm 包包含 macOS arm64/x64、Linux glibc arm64/x64 和 Windows x64 原生后端。

修改源码或构建后端时，可以运行

```sh
npm ci
npm run setup:scriptc
npm run build:native:all
npm run typecheck
TS2LEAN_LEAN=/absolute/path/to/lean npm run test:all
```

GitHub Actions 会在五个平台构建原生后端并运行原生测试，再运行 Lean 证明、TypeScript 和消费者测试。所有测试通过后才发布对应 npm 版本。发布方式见[平台与自动发布说明](docs/distribution.md)。

## 生成 Lean 翻译证书与跨函数证明

在源码仓库构建后，运行下面的命令可以验证跨模块的平方距离、平行四边形恒等式和带符号整数除法。

```sh
node dist/cli.js certify --project examples/certify/tsconfig.json --json
```

`certify` 沿函数体和契约中的调用找到源码依赖，为每个函数生成 Lean 定义、翻译定理和契约证明。Lean 检查调用前提，工具逐项审计公理。可验证安全整数、只读数据、受限循环和尾递归、局部别名、已结算 Promise 及串行事件。用 `--compose` 合并多入口证明。编译器可以通过 `verifyLowering` 验证有序树到栈指令的转换。复杂定理可用 `--proofs file.json` 显式提供可信的 Lean 证明脚本，命题仍从 TS 契约生成。脚本会执行 Lean 代码，没有沙箱隔离。查看[证书设计、限制和完整示例](docs/certificates.md)。

这条路径中的 Lean 定理证明了规范化类型化语义核心与生成 Lean 定义一致。TypeScript AST 提取、符号绑定和 AST 到核心的映射目前仍属于可信前端，报告会明确列出该边界。

## 用 defineRules 维护独立的业务规则

业务函数可以保持原样，单独用 TS 纯函数写规格，用 [defineRules](docs/rules.md) 关联实现和规则。支持函数契约、状态机归纳、标量结果等价性、受限 TSX 页面事件，以及量词和组合条件。可使用[声明式 TS](examples/rules/policy.ts) 或 [JSON](examples/rules/rules.json)。在仓库构建后执行

```sh
node dist/npm-cli.js certify --project examples/rules/tsconfig.json --rules examples/rules/policy.ts --compose
```

已有 `@domain`、`@length` 的源码可用 `ts2lean check --rules symbolic.json`。框架适配器可使用 `verifyModelRules` 验证所有权、依赖图、工作队列和编译结果。详见[规则及模型输入](docs/rules.md)。

安装后在自己的项目运行 `npx ts2lean certify --rules rules.json`。CLI 静态读取规则声明，不执行应用代码。既有 JSDoc 仍单独检查。Lean 核验规范化语义上的规则和实际执行结果，框架映射及其调度假设需要审阅。

## 领域模型（Node API）

框架将业务数据转换为结构化规则，ts2lean 负责生成证明义务并调用 Lean。例如，验证一个限制为 10 项的缓存。

```ts
import { defineRules, verifyModelRules } from 'ts2lean'

const cache = defineRules({
  apiVersion: 1,
  mode: 'model',
  id: 'example.cache',
  rules: [{ kind: 'capacity', id: 'bounded', limit: 10, guarded: true }],
})
const report = await verifyModelRules(cache)
if (!report.rules?.ok) throw Error(JSON.stringify(report.diagnostic ?? report.rules))
```

将 `guarded` 改为 false，Lean 会核验超界见证，业务检查失败。使用 `{ command: 'emit' }` 只生成文件。运行目录包含 `rules.json`、`Extension.lean`、`report.json` 和实际执行时的 `lean.log`。

此版本移除了自定义证明生成回调。原有扩展应改用声明式规则。需要复用领域定理时，可通过 `library` 显式提供经过审查的 Lean 源码、固定摘要和定理清单。Lean 代码运行没有沙箱，禁止从业务注解中拼接声明。模型输入的完整性仍由提取方负责。
