# @ts2lean/compiler

把 TypeScript 项目编译成可供验证的结构化 Core。编译器依赖 TypeScript 7.0.2 和 @scriptc/compiler 0.6.0。它负责符号解析、Typed IR 转换、契约与专用模型。它不调用 Lean，不签发证明结果。

在仓库根目录执行 `npm ci --ignore-scripts` 和 `npm run build:compiler`。可以用 `npm pack --workspace @ts2lean/compiler` 单独打包。从仓库根目录执行下列命令检查编译器的 JSON 输出。

```sh
node compiler/dist/compiler/cli.js <<'JSON'
{
  "schema": "ts2lean.compiler/1",
  "options": { "project": "verification/pi40/tsconfig.json", "files": ["verification/pi40/cases.ts"], "command": "check" },
  "kinds": ["business"],
  "sets": []
}
JSON
```

独立安装时使用 `ts2lean-compiler`，或从 `@ts2lean/compiler` 导入 `compile(request)`。请求与响应类型分别为 `Request` 和 `Compilation`。规则集应先通过 `defineRules()` 校验。路径按调用进程的当前目录解析，规则内的文件引用按项目配置目录解析。

逐项检查 `diagnostics` 和 `outputs`。每个输出带 `target`，另外包含 `unit`、`error` 或 `invalidProject` 中的一项。可将 `unit` 交给 `verifyCore()`。请传递与请求一致的范围和检查种类。需要核对项目文件、规则摘要、范围以及所有目标的完整结果时，直接调用完整包的 `verify()`。
