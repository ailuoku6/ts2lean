# ts2lean

用 TypeScript 7 解析项目和 JSDoc 契约，生成 Lean 4 证明义务。CLI、ESM API 和 AI Skill 随 npm 包一起分发。当前版本面向同步、有限控制流的 TypeScript 子集。

## 平台与运行时

npm 包内置由 scriptc 编译的 macOS arm64/x64、Linux glibc arm64/x64 和 Windows x64 可执行文件。原生程序负责 CLI 启动、证明义务格式检查及 Lean 代码生成。TypeScript 7 前端、符号执行与候选搜索运行在 Node.js 进程中。请保留整个 npm 安装目录。仅复制一个二进制无法执行完整验证。详见[平台构建和验收](docs/distribution.md)。

## 安装和使用

需要 Node.js 24 或更高版本。包已锁定 TypeScript 7.0.2，保留 npm 的平台可选依赖。Lean 4.33.1 需单独安装。安装 [elan](https://github.com/leanprover/elan) 后，可在项目目录运行以下命令。已有其他 Lean 版本的项目可用 `--lean /absolute/path/to/lean` 或 `TS2LEAN_LEAN` 指定可执行文件。

```sh
elan toolchain install leanprover/lean4:v4.33.1
export TS2LEAN_LEAN="$(elan which --toolchain leanprover/lean4:v4.33.1 lean)"
npm install --save-dev ts2lean
npx ts2lean doctor
npx ts2lean skill install
```

本地发布前可用 `npm install --save-dev /path/to/ts2lean-0.1.0.tgz` 安装。Skill 默认放到项目的 `.agents/skills/ts2lean/`，不覆盖已有目录。支持 `skill path`、`skill show` 和 `skill install --dir ~/.codex/skills`。重启或刷新支持 Skills 的客户端后，试着输入下面的请求。

> $ts2lean 为 src/inventory.ts 里的 remaining 写契约。库存和申请数量均为非负整数，申请量不超过库存，返回扣减后的剩余库存。运行验证，解释反例，并保留原业务规则。

## 第一个证明

项目需要 tsconfig.json。建议使用 strict、ES2022 和 NodeNext。将下面的函数放进项目包含的 src/inventory.ts。

```ts
/**
 * @requires stock >= 0n
 * @requires requested >= 0n && requested <= stock
 * @prove left => left >= 0n
 * @prove left => left === stock - requested
 */
export function remaining(stock: bigint, requested: bigint) {
  return stock - requested
}
```

```sh
npx ts2lean check --project tsconfig.json --file src/inventory.ts
npx ts2lean check --project tsconfig.json --json
npx ts2lean safety --project tsconfig.json --check nullSafety,resourceLifecycle
npx ts2lean emit --project tsconfig.json --out .ts2lean/generated
```

`check` 选择带契约的顶层具名函数。`@requires` 可省略或重复，`@prove` 后接一个单参数表达式箭头。箭头绑定返回值，形参名自选且不能遮蔽入口参数。多条结论全部需要成立。若把减法改成加法，CLI 能给出一个经 Lean 检查的反例。前提只限制当前函数的验证域，调用者满足前提需另证。

`safety` 选择顶层具名函数，无需契约。默认检查两项，也可单选。空值检查按路径跟踪普通记录字段的 null 和 undefined，非空断言不会引入证明事实。资源检查仅覆盖同步函数内浏览器标准 setInterval 和 clearInterval，要求正常退出及显式抛错退出时已清理。回调不在本次同步执行范围内。没有泄漏的结论仅限该模型。暂不证明整个 JS 堆、缓存上界、GC 或进程内存。

`--file` 可重复，路径相对当前工作目录。整个项目仍接受类型检查。`--timeout` 控制每个 Lean 进程的毫秒数，默认 120000，最大 600000。`emit` 只生成业务证明文件，不调用 Lean。

## 结果和边界

默认产物位于项目根目录 `.ts2lean/runs/run-*/`。其中包含 report.json、各目标的 F*.ir.json、F*.lean 及实际运行时的 F*.log。建议忽略 .ts2lean/。JSON 中的输入数字用十进制字符串表示，字段按点分隔，`u$tag` 区分 present、null 和 undefined。空值对应的未使用字段是符号占位值。

| 状态 | 含义 |
|---|---|
| verified | 生成的所有定理都经 Lean 和公理白名单检查通过 |
| counterexample | Lean 校验了违反某项义务的具体输入 |
| vacuous | Lean 证明前提没有满足条件的输入 |
| unknown | 求解或展开预算不足、证明失败或校验不完整 |
| unsupported | 语法、类型或效果超出支持范围 |
| invalid | TS 诊断或契约错误 |
| unavailable | Lean 不可用或版本不符 |
| emitted | 只生成了文件 |

退出码 0 表示所选项全部通过或 emit 成功，1 表示未通过、空目标或不完整，2 表示参数或配置错误，3 表示 Lean 或原生后端不可用。CI 应同时核对目标列表与状态。

`number` 的输入假定是安全整数，检查中间算术范围和整除。`bigint` 用无界整数建模。支持简单分支、局部绑定、纯辅助函数和局部不可变闭包等。循环、一般递归、可变堆、任意第三方调用和异步调度等会受限。详见[支持范围](docs/language-support.md)。

程序不会执行被分析的业务代码。有限候选搜索仅用于找证据，无反例时仍要求 Lean 证明全称命题。Lean 检查的是翻译后的性质。TS7 编译器、输入域假设、路径提取和生成器仍在信任边界内，尚无完整 TS 到 Lean 的语义保持证明。

## Node API

```ts
import { verify } from 'ts2lean'

const report = await verify({ project: 'tsconfig.json', command: 'check' })
console.log(report.coverage, report.diagnostics)
process.exitCode = report.exitCode
```

## 从源码构建和验收

```sh
npm ci
npm run setup:scriptc
npm run build:native:all
npm run typecheck
node dist/npm-cli.js doctor
node dist/npm-cli.js check -p examples/tsconfig.json
node dist/npm-cli.js safety -p examples/tsconfig.json --file examples/safety.ts
npm test
npm run test:package
npm pack
```

源码与构建脚本使用 TypeScript，tsc 生成 ESM 和类型声明。五平台交叉编译使用 scriptc 0.4.8、Zig 0.16.0 和 macOS SDK。独立消费测试会打包、安装到临时项目、检查类型声明、安装 Skill 并运行 Lean。发布前钩子运行完整的类型、原生后端与消费者测试。包保留 UNLICENSED，未授予开源许可。
