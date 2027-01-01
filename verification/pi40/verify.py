"""Run the ts2lean CLI, require the expected contrasts and audit every theorem."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
cases = json.loads((root / "cases.json").read_text())
cli = root.parents[1] / "dist/npm-cli.js"


def require(ok, subject):
    if not ok:
        raise RuntimeError(str(subject))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(report, concrete):
    source = "examples.ts" if concrete else "cases.ts"
    selected = [c for c in cases if not concrete or "example" in c]
    proofs = {p["id"]: p for p in report["proofs"]}
    require(len(proofs) == len(report["proofs"]) == len(selected) * 2, report["coverage"])
    require(report["exitCode"] == 1 and report["command"] == "check", report["coverage"])
    require(all(d["code"] == "CONTRACT_FAILED" for d in report["diagnostics"]), report["diagnostics"])
    count = 0
    pairs = {}
    folder = Path(report["artifacts"])
    for case in selected:
        name = case["name"]
        old, new = [proofs[f"{source}#{name}_{side}:business"] for side in ("before", "after")]
        require(old["status"] == "counterexample" and new["status"] == "verified", name)
        require(old["violation"]["code"] == "CONTRACT_FAILED" and "witness" in old, name)
        require(old["claims"] == new["claims"] and old["assumptions"] == new["assumptions"], name)
        if not concrete:
            require(old["claims"] == ["r => " + case["prove"]], name)
            require(old["assumptions"] == ([case["requires"]] if "requires" in case else []), name)
        for proof in (old, new):
            path = Path(proof["leanFile"])
            log = Path(proof["log"])
            require(path.parent == log.parent == folder, path)
            audit = json.loads(path.with_suffix(".audit.json").read_text())
            bundle = json.loads(path.with_suffix(".bundle.json").read_text())
            require(audit["sourceDigest"] == digest(path) == bundle["sourceDigest"], path)
            require(bundle["coreDigest"] == proof["coreDigest"], path)
            require(audit["outputDigest"] == digest(log), log)
            require(proof["theorems"] and proof["theorems"] == [t["theorem"] for t in audit["checked"]], path)
            for item in audit["checked"]:
                require(set(item["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, item)
                count += 1
        pairs[name] = old, new
    print(f"{source}  {len(pairs)} pairs  {count} audited declarations  {folder}")
    return pairs, count


def collect(index, config):
    if len(sys.argv) == 3:
        return json.loads(Path(sys.argv[index]).read_text())
    process = subprocess.run(["node", cli, "check", "--project", root / config, "--json"],
                             text=True, stdout=subprocess.PIPE)
    require(process.returncode == 1, process.stdout[-1200:])
    return json.loads(process.stdout)


if len(sys.argv) not in (1, 3):
    sys.exit("Usage: python3 verify.py [main-report.json concrete-report.json]")
if len(sys.argv) == 1:
    subprocess.run(["node", root / "coverage.mjs"], check=True)
main, extra = collect(1, "tsconfig.json"), collect(2, "examples.json")
pairs, n = check(main, False)
concrete, m = check(extra, True)
require(len(pairs) == 40 and len(concrete) == 10 and main["tool"] == extra["tool"], "coverage")
primary, secondary = [Path(r["artifacts"]).relative_to(root) for r in (main, extra)]
tool = main["tool"]
lines = [f"""# Pi 的 40 个历史缺陷

从 Pi 的 Git 历史选取 40 个不同的修复提交。每条规则在父提交与修复提交上使用相同的输入类型、前提和后置条件。**40 个旧版都出现了 Lean 核验的契约反例，40 个修复版均通过该契约。** 主检查共 80 个目标，未决、不支持、前提矛盾和无效目标均为 0。

另对其中 10 例用可读的具体输入复核，结果同向。这 10 例不重复计数。主检查和补充检查分别核对了 {n} 和 {m} 条 Lean 声明的定理名、源码与日志摘要及公理白名单。工具为 ts2lean {tool['version']}、TypeScript {tool['typescript']}、{tool['lean']}。

## 如何理解结果

选样范围是本地 Pi 历史中适合独立提取的判断和计算。契约根据提交说明、上下文和可用的回归测试编写。这是针对已知缺陷的回溯验证，不能用来估计自动发现率或当前 Pi 版本的缺陷数。

[提取脚本](extract.py) 从 Git 读取指定行，核对它们分别是删除行和新增行。对分支验证是否进入，对赋值、返回值验证表达式的值。[契约源码](cases.ts) 每个函数上方都保留原行、版本和位置。[清单](cases.json) 记录输入投影、替换、常量及前提。未验证外部调用、状态是否从应用入口可达、整个调用链或 TypeScript 到 Lean 的完整翻译正确性。没有运行 Pi 测试套件。

- 只保留表达式读取的字段，将实例字段改为参数。对象或非空字符串仅被用作真假判断时可用布尔值表示。修复新引入的状态在旧版也作为输入，旧表达式不读取它。数字按安全整数解释，数组按长度建模，字符串按 UTF-16 建模。
- 第 14、29、33、39 项保留源码中的隐式真假判断或 `typeof` 判断。第 32 项的管道内容经过 trim，空输入为 undefined。第 33 项有效 token 名非空，文末为 undefined。
- 第 35 项使用是否存在断行点和回退后的剩余列宽，覆盖局部比较，不建模分词或扫描过程。补充输入取自原回归测试，剩余 186 列加宽度 2 的“你”超过 187 列。
- 全部输入和原始见证见[主报告]({primary}/report.json)。自动搜索可能选取空串、控制字符或大整数，它们未必能直接作为真实路径或 ID。带星号的行改列[补充检查]({secondary}/report.json)中单独核验的具体输入，见[补充源码](examples.ts)。其他行省略了冗余类型标签和字符串长度，数字字符串沿用报告格式。

## 逐项结果

每行的旧版均为 `counterexample`，新版均为 `verified`。提交链接指向本次修复，证明列链接到本次主检查的 Lean 文件。

| 序号 | 修复提交 | 检查的局部规则 | 触发输入 | 证明 |
|---|---|---|---|---|"""]
for i, case in enumerate(cases, 1):
    old, new = pairs[case["name"]]
    if "example" in case:
        data = case["example"]["bindings"]
        mark = "★"
    else:
        witness = old["witness"]
        data = {k.removesuffix("$tag"): v for k, v in witness.items()
                if not (k.endswith("$tag") and v == "present")
                and not (k.endswith(".length") and k[:-7] in witness)}
        mark = ""
    text = json.dumps(data, ensure_ascii=False, separators=(", ", ": ")).replace("|", "&#124;")
    commit = case["commit"]
    links = " / ".join(f"[{label}]({Path(p['leanFile']).relative_to(root)})"
                       for label, p in (("旧", old), ("新", new)))
    lines.append(f"| {i:02}{mark} | [{commit[:10]}](https://github.com/earendil-works/pi/commit/{commit}) "
                 f"| {case['rule'].split('。')[0]} | `{text}` | {links} |")
lines.append("""
## 复现

在已安装依赖的 TSLean 仓库根目录运行以下命令。第一条生成 CLI，第二条用本机 Pi 历史重新提取，第三条先用 [coverage.mjs](coverage.mjs) 确认 80 个函数体均整块编译为 scriptc Typed IR，再调用 CLI、逐对检查状态和审计文件，并重新生成本报告。已有生成的 TS 文件时可跳过第二条。

```sh
npm run build
python3 verification/pi40/extract.py /Users/ailuoku6/source_code/pi
python3 verification/pi40/verify.py
```

复核已有产物时运行 `node verification/pi40/replay.mjs`。它禁止加载源码编译器，用 Core 独立重证两份报告中的 100 个目标，核对状态、摘要、见证及全新的 Lean 审计文件。可将独立安装的 `ts2lean-core/dist/core-api.js` 路径作为第一个参数。

直接运行 ts2lean check 会返回退出码 1，因为项目刻意包含旧版反例。核对脚本要求每一对的旧版失败原因均为 CONTRACT_FAILED 且新版通过，满足时自身退出码为 0。原始报告、IR、Lean 源文件和审计日志在本机的 `.ts2lean/runs/` 内，Git 默认忽略这些产物，重新运行会生成新的目录和链接。
""")
(root / "README.md").write_text("\n".join(lines))
