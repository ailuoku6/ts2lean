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

独立编译器使用的 `@scriptc/compiler`、构建原生渲染器的 `scriptc` CLI 和五个平台的运行时包统一固定为 `0.6.0`。构建及发布检查会核对这些版本。前端只请求 Typed IR，无需在业务项目中安装全局 CLI。上游编译器的可选依赖包含多平台运行时包，默认 npm 安装可能占用数 GB 磁盘空间。保留当前平台的 TypeScript 和 tsc-ts 检查器二进制依赖。验证时需要可写的系统临时目录。

npm 入口 dist/npm-cli.js 根据 process.platform 和 process.arch 启动原生程序，通过 TS2LEAN_NODE 传入当前 Node 的绝对路径。直接调用原生程序时默认从 PATH 寻找 node。原生程序以参数数组启动 dist/cli.js，保留标准流和退出码。

Node 24+ 负责项目检查、符号执行、证明义务构造、调用 Lean 及审计。标量求解通过 `lean --run formal/Solver.lean` 运行，求解进程可在多个目标间复用。验证器校验返回数据，通过原生渲染器或固定模板生成定理，再用独立的 Lean 4.33.1 进程检查证明和公理依赖。首次验证或执行 doctor 时会按平台下载官方 Lean 4.33.1 压缩包，核对固定 SHA-256 后安装到用户缓存。可用 TS2LEAN_LEAN 或 --lean 指定已有 Lean，也可通过 TS2LEAN_LEAN_CACHE 指定缓存目录。

完整包以 npm workspace 依赖的形式随附 `@ts2lean/compiler`，使用 Node Worker 运行它。构建时请先执行 `npm ci --ignore-scripts` 建立 workspace 链接。单独运行 `npm run pack:core` 则从 `src/core-api.ts` 及其传递依赖重新构建，只分发 Core 验证器、证明库和原生渲染器，详见[独立验证器](core-api.md)。

TS7 编译器 API 依赖 Node。三平台的原生程序都通过独立进程调用 Node 前端。请保留 npm 安装目录及其依赖。完整验证首次需要网络访问 GitHub Release 并预留约 0.6 GB 下载空间，解压期间还需要额外临时空间。Lean 安装完成后可离线复用。emit 可以在没有 Lean 或网络时生成证明文件。

## 原生后端协议

内部参数 --internal-render 从标准输入读取一份 JSON，将完整 Lean 文件写到标准输出。非法输入导致非零退出。任务包含 id、count 和 goals。每项 goal 包含 suffix、formula 和可选 row。formula 使用限定的整数、布尔、变量、条件和资源事件 IR。整数用十进制字符串表示。生成器只接受固定的定理后缀格式与证明策略，不接收业务源码、表达式文本或自定义 tactic。

## 构建和验收

在 macOS 上安装 Zig 0.16.0 与 Xcode Command Line Tools 后，按 [README](../README.md) 的步骤构建。使用 npm run build:native 构建本机目标，或 npm run build:native -- linux-x64 指定单个目标。npm run build:native:all 交叉编译所有目标。开发依赖包含各目标的 scriptc 运行时。`npm run setup:scriptc` 运行项目内 CLI 的 `--version`，首次启动时由官方启动器从当前平台的可选依赖准备原生编译器。可以使用 `npm ci --ignore-scripts`，需要保留可选依赖。使用发布包无需安装 scriptc、Zig 或 C 编译器。

Linux 上可以用 Zig 0.16.0 和项目自带的 scriptc 运行时交叉构建两个 macOS 目标，无需安装 Xcode 或另行下载 Apple SDK。以下命令复现 CI 的交叉构建步骤。

```sh
npm ci --ignore-scripts
npm run setup:scriptc
export SCRIPTC_CHECKER=tsgo
export SCRIPTC_LINKER="$(mktemp)"
printf '%s\n' '#!/bin/sh' 'exec zig cc "$@"' > "$SCRIPTC_LINKER"
chmod +x "$SCRIPTC_LINKER"
for target in darwin-arm64 darwin-x64; do
  npm run build:native -- "$target"
  node scripts/check-release.ts "$target"
done
rm "$SCRIPTC_LINKER"
unset SCRIPTC_CHECKER SCRIPTC_LINKER
```

scriptc 0.6.0 在 Linux 上生成 macOS 14.0 目标参数。CI 用临时脚本为 `zig cc` 提供一个绝对路径，仅在交叉构建步骤中指定链接器和 tsgo 检查器。macOS 本机仍使用系统工具链。

`native/<platform>/ts2lean`、`ts2lean.exe` 和 `manifest.json` 都是生成产物，不纳入 Git。CI 按目标分别上传这些文件，汇总任务下载后再打包，因此 npm 包仍包含所有目标。

各目标的 manifest.json 记录版本、架构、源文件摘要、产物长度和 SHA-256。prepack 构建 ESM 并核对五个平台的摘要与二进制头。prepublishOnly 运行类型检查、测试和独立消费者验证，需要 Lean 4.33.1。消费者测试安装打包文件，检查 API 类型、Skill 与真实证明，再引入一个业务错误检查反例。

本地验收宿主为 macOS ARM64。其他四个目标已交叉编译并检查格式和架构，仍需在目标系统运行。仓库提供 GitHub Actions 五目标工作流。运行时第三方许可证附在 THIRD_PARTY_NOTICES.txt。

## 自动发布

`.github/workflows/publish.yml` 只在推送 `v*` 标签时运行。标签必须与 package.json 版本完全相同。`-beta.*` 版本发布到 npm `beta` 标签，其他预发布版本发布到 `next`，稳定版本发布到 `latest`。

分支推送、PR 和发布标签共用 `.github/workflows/native.yml`。Linux x64、Linux ARM64 和 Windows x64 分别构建并运行本机测试。Linux x64 还会交叉构建两个 macOS 目标，校验 Mach-O 格式、架构和 manifest。三个构建任务都使用 Zig 0.16.0。如果遇到 `SC3004: spawnSync zig ENOENT`，请确认当前终端的 PATH 能找到 Zig。

分支推送、PR、手动运行和 npm 发布都只使用 Linux 和 Windows runner。CI 在 Linux 上静态校验两个 macOS 产物，不执行 Mach-O 文件，因此无法验证它们在 macOS 上的实际运行行为。

三个构建任务全部成功后，Linux 汇总任务下载五个目标的产物、恢复执行权限，检查 Lean 文件并运行 `npm run test:all`。消费者测试在独立目录安装 tarball，验证正常证明及反例。CI 保存这份原始 tarball 为 `npm-candidate`。发布工作流等待汇总任务通过后，才使用 OIDC 将该文件发布到 npm。

发布使用 npm Trusted Publishing 和 GitHub Actions OIDC，无需在仓库保存 npm token。首次使用前，在 npm 包设置中为 `ailuoku6/ts2lean` 注册 GitHub Actions Trusted Publisher，工作流文件名填 `publish.yml`，环境留空。配置完成后，推送与新版本对应的 `v<package.json version>` 标签即可触发发布。
