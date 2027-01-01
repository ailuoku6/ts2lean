# 平台发布与运行协议

| 系统 | 架构 | npm 包内路径 | 格式 |
|---|---|---|---|
| macOS | arm64 | native/darwin-arm64/ts2lean | Mach-O |
| macOS | x64 | native/darwin-x64/ts2lean | Mach-O |
| Linux glibc | arm64 | native/linux-arm64/ts2lean | ELF |
| Linux glibc | x64 | native/linux-x64/ts2lean | ELF |
| Windows | x64 | native/win32-x64/ts2lean.exe | PE32+ |

macOS 目标使用 scriptc 0.6.0 的 macOS 14+ 运行时，Linux 使用 glibc 2.34 ABI，Windows 使用 Windows 10+ x64 运行时。当前未包含 Linux musl 或 Windows ARM64。二进制未做 Apple Developer ID 签名、公证或 Windows Authenticode 签名。

## 启动与验证

源码、构建脚本和测试使用 TypeScript。tsc 7.0.2 生成 ESM 和类型声明。scriptc 0.6.0 关闭 Node islands 后，将 src/native.ts 与 src/render.ts 编译为五个目标的机器码。

npm 入口 dist/npm-cli.js 根据 process.platform 和 process.arch 启动原生程序，通过 TS2LEAN_NODE 传入当前 Node 的绝对路径。直接调用原生程序时默认从 PATH 寻找 node。原生程序以参数数组启动 dist/cli.js，保留标准流和退出码。

Node 24+ 负责项目检查、符号执行、证明义务构造、调用 Lean 及审计。标量求解通过 `lean --run formal/Solver.lean` 运行，求解进程可在多个目标间复用。验证器校验返回数据，通过原生渲染器或固定模板生成定理，再用独立的 Lean 4.33.1 进程检查证明和公理依赖。可用 TS2LEAN_LEAN 或 --lean 指定 Lean。

TS7 编译器 API 依赖 Node。三平台的原生程序都通过独立进程调用 Node 前端。请保留 npm 安装目录及其依赖。执行完整验证仍需 Node.js 与 Lean。emit 可以在没有 Lean 时生成证明文件。

## 原生后端协议

内部参数 --internal-render 从标准输入读取一份 JSON，将完整 Lean 文件写到标准输出。非法输入导致非零退出。任务包含 id、count 和 goals。每项 goal 包含 suffix、formula 和可选 row。formula 使用限定的整数、布尔、变量、条件和资源事件 IR。整数用十进制字符串表示。生成器只接受固定的定理后缀格式与证明策略，不接收业务源码、表达式文本或自定义 tactic。

## 构建和验收

在 macOS 上安装 Zig 0.16.0 与 Xcode Command Line Tools 后，按 [README](../README.md) 的步骤构建。使用 npm run build:native 构建本机目标，或 npm run build:native -- linux-x64 指定单个目标。npm run build:native:all 交叉编译所有目标。开发依赖包含各目标的 scriptc 运行时。`npm run setup:scriptc` 运行项目内 CLI 的 `--version`，首次启动时由官方启动器从当前平台的可选依赖准备原生编译器。可以使用 `npm ci --ignore-scripts`，需要保留可选依赖。使用发布包无需安装 scriptc、Zig 或 C 编译器。

各目标的 manifest.json 记录版本、架构、源文件摘要、产物长度和 SHA-256。prepack 构建 ESM 并核对五个平台的摘要与二进制头。prepublishOnly 运行类型检查、测试和独立消费者验证，需要 Lean 4.33.1。消费者测试安装打包文件，检查 API 类型、Skill 与真实证明，再引入一个业务错误检查反例。

本地验收宿主为 macOS ARM64。其他四个目标已交叉编译并检查格式和架构，仍需在目标系统运行。仓库提供 GitHub Actions 五目标工作流。运行时第三方许可证附在 THIRD_PARTY_NOTICES.txt。
