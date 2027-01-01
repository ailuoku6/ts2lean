"""Re-express two undecided cases without changing their bodies or postconditions."""
from pathlib import Path
import json

root = Path(__file__).resolve().parent
cases = json.loads((root / "cases.json").read_text())
source = (root / "cases.ts").read_text()


def pair(index):
    return source.split(f"// {index} ", 1)[1].split(f"// {index + 1} ", 1)[0].split("\n", 1)[1]


# Both layer values are already forced by the original precondition.
stale = pair(42)
pre = cases[41]["requires"]
assert pre == ('((view.layer === "app" && view.generation === undefined) || '
               '(view.layer === "file" && view.generation !== undefined && view.generation >= 0)) '
               '&& (staged.against.generation === undefined || staged.against.generation >= 0)')
assert stale.count(pre) == stale.count("layer: string") == 2
parts = ["// 42 Encode the two admitted layer names as a literal union.",
         stale.replace("layer: string", 'layer: "app" | "file"')]

# The combination count is an integer in [1,32]. Keep values.length symbolic.
empty = pair(48)
domain = 'combinations.length >= 1 && combinations.length <= 32'
assert empty.count(domain) == empty.count("function skipEmptyIndex_") == 2
assert cases[47]["requires"] == domain + ' && values.length >= 0 && values.length <= 4294967295'
for k in range(1, 33):
    parts.append(f"// 48 Case {k} of 32")
    parts.append(empty.replace(domain, f"combinations.length === {k}")
                 .replace("function skipEmptyIndex_", f"function skipEmptyIndex{k}_"))
(root / "split.ts").write_text("\n".join(parts))
