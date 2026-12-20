# 平台发布与运行协议

| 系统 | 架构 | npm 包内路径 | 格式 |
|---|---|---|---|
| macOS | arm64 | native/darwin-arm64/ts2lean | Mach-O |
| macOS | x64 | native/darwin-x64/ts2lean | Mach-O |
| Linux glibc | arm64 | native/linux-arm64/ts2lean | ELF |
| Linux glibc | x64 | native/linux-x64/ts2lean | ELF |
| Windows | x64 | native/win32-x64/ts2lean.exe | PE32+ |

macOS 目标使用 scriptc 0.4.8 的 macOS 14+ 运行时，Linux 使用 glibc 2.34 ABI，Windows 使用 Windows 10+ x64 运行时。当前未包含 Linux musl 或 Windows ARM64。二进制未做 Apple Developer ID 签名、公证或 Windows Authenticode 签名。

## 启动与验证

源码、构建脚本和测试使用 TypeScript。tsc 7.0.2 生成 ESM 和类型声明。scriptc 0.4.8 关闭 Node islands 后，将 src/native.ts 与 src/render.ts 编译为五个目标的机器码。

npm 入口 dist/npm-cli.js 根据 process.platform 和 process.arch 启动原生程序，通过 TS2LEAN_NODE 传入当前 Node 的绝对路径。直接调用原生程序时默认从 PATH 寻找 node。原生程序以参数数组启动 dist/cli.js，保留标准流和退出码。

TS7 项目检查、符号执行、有限候选搜索与 Lean 调度在 Node 24+ 中执行。原生后端校验中间表示并生成 Lean 源码，再由 Node 调用 Lean 4.33.1，审计每个定理的公理依赖。可用 TS2LEAN_LEAN 或 --lean 指定 Lean。

TS7 编译器 API 依赖 Node，scriptc 0.4.8 的内嵌 Node 模式缺少 Windows libnode 包。三平台统一采用独立进程调用。请保留 npm 安装目录及其依赖。执行完整验证仍需 Node.js 与 Lean。emit 可以在没有 Lean 时生成证明文件。

## 原生后端协议

内部参数 --internal-render 从标准输入读取一份 JSON，将完整 Lean 文件写到标准输出。非法输入导致非零退出。任务包含 id、count 和 goals。每项 goal 包含 suffix、formula 和可选 row。formula 使用限定的整数、布尔、变量、条件和资源事件 IR。整数用十进制字符串表示。生成器只接受固定的定理后缀格式与证明策略，不接收业务源码、表达式文本或自定义 tactic。

## 构建和验收

在 macOS 上安装 Zig 0.16.0 与 Xcode Command Line Tools 后，按 [README](../README.md) 的步骤构建。使用 npm run build:native 构建本机目标，或 npm run build:native -- linux-x64 指定单个目标。npm run build:native:all 交叉编译所有目标。开发依赖包含各目标的 scriptc 运行时。npm run setup:scriptc 显式调用工具自带安装器，适用于 npm 跳过 postinstall 的环境。使用发布包无需安装 scriptc、Zig 或 C 编译器。

`native/<platform>/ts2lean`、`ts2lean.exe` 和 `manifest.json` 都是生成产物，不纳入 Git。`.gitignore` 会忽略这些文件。开发者需要本机原生测试或本地打包时，先运行 `npm run build:native`，需要完整五平台 npm 包时运行 `npm run build:native:all`。CI 的五平台任务会独立构建并上传这些文件，汇总任务下载后再打包，因此 npm 包仍包含所有目标。

各目标的 manifest.json 记录版本、架构、源文件摘要、产物长度和 SHA-256。prepack 构建 ESM 并核对五个平台的摘要与二进制头。prepublishOnly 运行类型检查、测试和独立消费者验证，需要 Lean 4.33.1。消费者测试安装打包文件，检查 API 类型、Skill 与真实证明，再引入一个业务错误检查反例。

本地验收宿主为 macOS ARM64。其他四个目标已交叉编译并检查格式和架构，仍需在目标系统运行。仓库提供 GitHub Actions 五目标工作流。运行时第三方许可证附在 THIRD_PARTY_NOTICES.txt。

## 自动发布

`.github/workflows/publish.yml` 只在推送 `v*` 标签时运行。标签必须与 package.json 版本完全相同。`-beta.*` 版本发布到 npm `beta` 标签，其他预发布版本发布到 `next`，稳定版本发布到 `latest`。

分支推送、PR 和发布标签共用 `.github/workflows/native.yml` 的五平台矩阵。Linux x64、Linux ARM64 和 Windows x64 即使在本机编译也需要 Zig。CI 在调用 scriptc 前安装 Zig 0.16.0 并运行 `zig version`。在本地遇到 `SC3004: spawnSync zig ENOENT` 时，请确认当前终端的 PATH 能找到 Zig。macOS 本机目标使用系统工具链。

五个平台分别编译并运行原生测试。全部通过后，Linux 任务汇总本次构建的产物、恢复可执行权限，运行两个 Lean 示例和 `npm run test:all`。消费者测试在独立目录安装 tarball，验证正常证明及反例。测试通过后，CI 保存这份原始 tarball 为 `npm-candidate`。仅发布工作流有权使用 OIDC 上传该文件。任一构建或测试失败都会阻止发布。

发布使用 npm Trusted Publishing 和 GitHub Actions OIDC，无需在仓库保存 npm token。首次使用前，在 npm 包设置中为 `ailuoku6/ts2lean` 注册 GitHub Actions Trusted Publisher，工作流文件名填 `publish.yml`，环境留空。配置完成后，推送与新版本对应的 `v<package.json version>` 标签即可触发发布。
