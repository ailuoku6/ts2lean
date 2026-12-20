# ts2lean

`ts2lean` 让 AI 可以用 Lean 检查 TypeScript 业务逻辑。你用自然语言说明规则，AI 将规则写成函数旁边的契约注解，再运行 `ts2lean`。工具把 TypeScript 类型、函数逻辑和契约转换为 Lean 证明义务，由 Lean 检查结论并在可能时给出经过验证的反例。

核心工作流很直接

1. 用自然语言描述业务规则。
2. AI 检查代码并添加契约。
3. Lean 证明实现是否满足契约。
4. AI 根据已验证的反例修复实现，或与你确认业务边界。

`ts2lean` 不会运行你的业务函数来“试几个样例”。有限搜索只用于寻找候选反例，全称性质仍需要 Lean 独立证明。

## 适合检查什么

- 库存扣减不能产生负数。
- 价格、余额、配额和计数器符合业务规则。
- 函数输出与输入之间满足明确的数学关系。
- 可空对象访问前已经完成判空。
- 同步创建的 `setInterval` 在正常返回和抛错路径上都被清理。

当前支持同步且有限的 TypeScript 语义子集。循环、一般递归、异步调度、Promise、数组、可变堆和任意第三方 API 会被拒绝或报告为不支持。完整范围见[语言支持表](docs/language-support.md)。

## 安装

需要 Node.js 24 或更高版本，以及单独安装的 Lean 4.33.1。

```sh
npm install --save-dev ts2lean@beta
npx ts2lean doctor
```

推荐使用 [elan](https://github.com/leanprover/elan) 安装固定的 Lean 版本。

```sh
elan toolchain install leanprover/lean4:v4.33.1
export TS2LEAN_LEAN="$(elan which --toolchain leanprover/lean4:v4.33.1 lean)"
npx ts2lean doctor
```

`doctor` 应显示 TypeScript 7.0.2 和 Lean 4.33.1。也可以通过 `--lean /absolute/path/to/lean` 指定 Lean 路径。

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

一个输出为 `counterexample` 的反例不是“测试样例碰巧失败”。工具会生成相应的 Lean 存在性定理，并要求 Lean 检查反例确实满足输入域且违反对应性质。

JSON 报告会包含函数和契约文本、反例输入、源码位置、生成的 `.lean` 文件、公理审计日志和覆盖统计。默认产物位于 `.ts2lean/runs/run-*/`，建议把 `.ts2lean/` 加入项目忽略文件。

## 常用命令

### 业务契约

```sh
npx ts2lean
npx ts2lean --file src/pricing.ts
npx ts2lean --json
```

无子命令时默认执行 `check`，读取当前目录的 `tsconfig.json`。它选择项目中带有 `@prove` 的顶层具名函数。`--file` 可以重复。即使只选择单个文件，整个项目仍会进行 TypeScript 类型检查。也可以用 `--project path/to/tsconfig.json` 指定其他项目配置。

### 空指针和同步资源清理

```sh
npx ts2lean safety
npx ts2lean safety --check nullSafety
npx ts2lean safety --check resourceLifecycle
```

`nullSafety` 检查受支持的可空记录字段访问。TypeScript 非空断言 `!` 不会被当作安全证明。`resourceLifecycle` 检查同步 `setInterval`/`clearInterval` 的拥有关系，覆盖正常返回与显式抛错路径。它不代表浏览器所有资源或堆内存均安全。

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

## 当前 TypeScript 支持范围

目前支持 `bigint` 数学整数、安全整数 `number`、布尔值、空值联合类型、小型普通记录、算术和比较表达式、条件分支、局部不可变绑定、同步 `try/finally`、非递归辅助函数和不逃逸的纯闭包。数字模型会检查安全整数范围和整除。

循环、一般递归、异步函数、Promise、数组、可变堆、通用对象身份、外部调用及大多数宿主 API 不在支持范围内。语法能被 TypeScript 解析并不代表其运行语义已建模。详见[完整支持表](docs/language-support.md)。

## 可信边界

Lean 证明的是 `ts2lean` 生成的数学命题。TypeScript 7.0.2 解析和类型检查、源码子集识别、函数逻辑到 IR 的转换及 Lean 代码生成器都属于可信计算基。当前没有完整的 TypeScript 到 Lean 语义保持定理，因此不能声称任意 TypeScript 程序已被形式化验证。重要结论应检查 `.ts2lean/runs/` 中生成的 IR、Lean 文件和日志。

## CI 与源码开发

普通使用无需安装 scriptc 或 Zig。npm 包包含 macOS arm64/x64、Linux glibc arm64/x64 和 Windows x64 原生后端。

修改源码或构建后端时，可以运行

```sh
npm ci
npm run setup:scriptc
npm run build:native:all
npm run typecheck
TS2LEAN_LEAN=/absolute/path/to/lean npm run test:all
```

GitHub Actions 会在五个平台构建原生后端并运行原生测试，再运行 Lean 证明、TypeScript 和消费者测试。所有测试通过后才发布对应 npm 版本。发布方式见[平台与自动发布说明](docs/distribution.md)。
