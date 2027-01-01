"""Render the unsplit run. Keep the previous results.json as an immutable comparison."""
from pathlib import Path
import json
import re
import zipfile

root = Path(__file__).resolve().parent
baseline = json.loads((root / "results.json").read_text())
r = json.loads((root / "optimized.json").read_text())
cases = json.loads((root / "cases.json").read_text())
s, old = r["summary"], baseline["summary"]
assert r["sourceDigest"] == baseline["sourceDigest"]
assert s["matched"] == s["replayed"] == len(cases) == 60
assert r["checked"] == 120
for a, b in zip(r["outcomes"], baseline["outcomes"], strict=True):
    assert a["commit"] == b["commit"]
    for key in ("before", "after"):
        assert a[key]["coreDigest"] == b[key]["coreDigest"]
def cell(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).replace("|", "&#124;").replace(chr(96), "&#96;")

def link(p):
    return f"[{p['status']}]({p['lean']})" if p.get('lean') else p['status']

def row(title, x):
    return f"| {title} | {x['pairs']} | {x['detected']} | {x['accepted']} | {x['matched']} | {x['unresolved']} |"

def unknown(run):
    return sum(p[side]["status"] == "unknown" for p in run["outcomes"] for side in ("before","after"))

def evidence(index):
    item = r["outcomes"][index - 1]
    return f"旧版 {link(item['before'])}，修复版 {link(item['after'])}"

lines = [f"""# pi 历史缺陷回溯验证 · 60 对

**原始案例直接通过 {s['matched']}/60 对，未决目标 {unknown(r)} 个。** 旧版均有违反契约的反例，修复版均通过 Lean 验证。未使用补充分组，也未更改输入类型、前提或后置条件。两次运行的 cases.ts 源文件摘要和 120 个 Core 摘要逐一相同。

| 原始案例 | 缺陷数 | 旧版契约反例 | 修复版通过 | 前后均正确 | 含未决的对数 |
|---|---:|---:|---:|---:|---:|
{row('优化前',old)}
{row('优化后',s)}

- [优化前数据](results.json) 的原始运行有 {unknown(baseline)} 个未决目标。比较时只使用原始运行，不计历史补充结果。
- [复测报告]({r['report']}) 中，{len(r['compilation']['whole'])} 个函数体整块进入 scriptc Typed IR。对 {r['checked']} 份新生成的证明核对了 {r['audited']} 条 Lean 声明、允许的公理、Lean 源码与日志摘要。旧版错误通过 {s['oldVerified']} 个，修复版报告反例 {s['fixedCounterexample']} 个。
- 本次复测由 Lean 搜索候选输入。每个目标的 `F<N>.solver.json` 都核对了 Core 摘要、候选类型和证明清单中的见证行。
- Node 复跑 [自动反例和独立样例](optimized.json) 时，{s['replayed']} 个自动反例和 {s['concrete']} 组独立输入均使旧版违反契约，修复版满足契约。
- 使用 ts2lean {r['tool']['version']} 工作区构建、TypeScript {r['tool']['typescript']} 和 {r['tool']['lean']}。

## 原有未决目标

**42 · 暂存插件条目已失效。** {evidence(42)}。保留 view.layer 的 string 类型。分支搜索同时选择字符串、可选字段标签和代次。自动反例为 `{cell(r['outcomes'][41]['replay']['bindings'])}`。此时旧版漏掉失效条目。

**48 · 空 in() 不应产生索引桶。** {evidence(48)}。组合数范围为 1 到 32，值数量为 0 到 4,294,967,295。Lean 从原前提证明两个乘数的范围，再用四个端点乘积约束结果。最大值 137,438,953,440 小于安全整数上界 9,007,199,254,740,991。修复版在同一份证明中覆盖整个范围。

## 解释范围

这是根据已知修复挑选的局部契约回溯。原有 40 对保留相同提取表达式和契约，新增 20 对选择可独立检查的变更。每个修复提交只计一次。根据提交说明、上下文及可用的回归测试编写契约，父提交与修复提交使用同一前提和后置条件。结果不能用来估计在未知仓库中自动发现任意缺陷的概率。

[提取脚本](extract.py) 从本地 pi Git 历史读取父提交与修复提交，按补丁中的行号核对删除行和新增行。对 if 验证是否进入分支，对赋值与返回验证表达式的值。[cases.ts](cases.ts) 含原行及源码位置，[cases.json](cases.json) 含各项投影、类型、替换、前提和样例。对象仅保留读取的字段，外部状态、调用结果和集合大小作为输入，相关限制见各条说明。第 50 项将终端图像能力投影为布尔值。第 58 项固定“你好”占四列，验证光标空间判断。未运行 pi 完整应用或全套历史测试，也未证明这些状态在完整系统中均可达。

## 逐项结果

下表列出优化后原始案例的结果。提交链接指向实际修复，状态链接指向 Lean 文件。输入和输出取自 Node 对自动反例的回放。&lt;undefined&gt; 表示 JavaScript 的 undefined。

| # | 修复提交 | 局部契约 | 旧版 | 修复版 | 具体输入 | 实际输出（旧 → 新） |
|---:|---|---|---|---|---|---|"""]
for c, item in zip(cases, r['outcomes']):
    assert c['commit'] == item['commit'] and c['name'] == item['name']
    v = item['replay']
    commit = f"[{c['commit'][:10]}](https://github.com/earendil-works/pi/commit/{c['commit']})"
    lines.append(f"| {item['number']:02} | {commit} | {c['rule'].split('。')[0]} | {link(item['before'])} | "
                 f"{link(item['after'])} | `{cell(v['bindings'])}` | `{cell(v['before'])} → {cell(v['after'])}` |")
lines.append("""
## 复现

从已安装依赖的 TSLean 仓库根目录执行以下命令。

```sh
npm run build
node verification/pi60/verify.mjs --primary-only
python3 verification/pi60/report.py
```

验证脚本只检查原始 120 个函数，核对 Core 摘要并回放两版函数。直接运行 CLI 会因预期中的反例返回 1。要复核本地已有运行，可在 --primary-only 后传入该次 report.json 的路径。压缩包包含复测证明，CLI 日志及原始 JSON 保留运行时的绝对路径。
""")
(root/'README.md').write_text('\n'.join(lines))
dest=root/'.ts2lean/pi60-optimized.zip'
files=[p for p in root.iterdir() if p.is_file()]
files.extend(p for p in (root/r['report']).parent.iterdir() if p.is_file())
with zipfile.ZipFile(dest,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for f in sorted(files):
        z.write(f,'pi60/'+str(f.relative_to(root)))
with zipfile.ZipFile(dest) as z:
    assert z.testzip() is None
    assert sum(p.endswith('.audit.json') for p in z.namelist()) == r['checked']
    assert sum(p.endswith('.solver.json') for p in z.namelist()) == r['checked']
    for url in re.findall(r'\]\(([^)]+)\)',(root/'README.md').read_text()):
        assert url.startswith('https://') or 'pi60/'+url in z.namelist(),url
print(dest, len(files),'files')
