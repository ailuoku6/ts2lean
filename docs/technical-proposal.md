# ts2lean 技术方案与协议草案

状态：方案评审稿 v0.5。本地候选包的实际接口见[使用说明](../README.md)。

[当前语言覆盖实测与闭包适配设计](ts-coverage.md) · 本文定义 ts2lean 的目标协议。TSNative 的现有转换器仍使用旧语法。

目标：把带有明确契约的 TypeScript 代码解析为 Lean 4 验证义务，并给出可复现、可定位的机器报告。空值安全、资源生命周期和堆可达性的协议见[安全与内存性质](safety-memory.md)。

## 1. 目标与边界

ts2lean 读取 TypeScript 项目和 JSDoc 契约，使用 TypeScript Compiler API 解析、类型检查与解析符号，再将受支持的函数语义编码成中间表示（IR）。Lean 后端将 IR 转为 Lean 定义与定理，调用固定版本 Lean 检查。工具报告每个契约是已证明、反例、未支持还是工具不可用。

首期聚焦确定性纯函数。核心契约只有 `@requires` 和 `@prove`，借助无界整数与一般递归表达任意部分可计算的规格。独立区分协议的表达能力、当前工具支持的语义和自动证明能力。默认不执行输入程序。空值、堆和资源性质属于扩展执行模型，须有独立语义和覆盖报告。

结论针对给定数值模型和已声明前提。真实宿主、编译器和所有 JavaScript 行为不在保证范围内。

## 2. 组件与数据流

[TypeScript 静态特性兼容方案](static-types.md) 规定工程检查采用锁定版本的官方编译器。按契约目标提取所需的类型、符号和运行时依赖，分别报告项目诊断与 Lean 证明范围。

```text
CLI / Node API
  → 项目发现、tsconfig 与依赖闭包
  → TypeScript parse + type check + 符号解析
  → 契约解析与类型/效果限制
  → ts2lean IR（带源位置）
  → Lean 代码生成
  → 固定 Lean toolchain 检查
  → JSON 报告、Lean 源码、日志
```

建议首期实现模块边界如下：

| 模块 | 职责 |
|---|---|
| `cli` | 参数解析、退出状态、stdout/stderr 约定 |
| `project` | 解析 tsconfig、选择入口、构建本地静态依赖闭包 |
| `frontend` | TypeScript 语法树与类型检查，拒绝错误项目 |
| `contracts` | 解析 JSDoc 标签与契约表达式 |
| `ir` | 规范化类型、表达式、控制流与源位置 |
| `lowering` | IR 到 Lean 定义及证明义务 |
| `lean` | 版本检查、隔离执行、输出解析与超时 |
| `report` | 稳定 JSON 报告和诊断排序 |

## 3. 源码契约协议 `ts2lean.contracts/1`

### 3.1 两个标签

契约绑定到紧邻的顶层具名函数声明。每行一条，表达式沿用 TS 语法。普通业务只需写 `@prove`。

| 标签 | 基数 | 语义 |
|---|---|---|
| `@requires P` | 0 到多条 | 调用前提，可引用入口参数、经验证的稳定外部值和规格辅助函数。缺省为 `true` |
| `@prove r => Q` | 1 到多条 | 箭头唯一形参绑定本次正常返回值，名字自选。出现此标签就选中该函数 |

`@requires` 表达式和 `@prove` 的箭头体必须是布尔表达式。同类多条按源码顺序短路合取，逐条保留位置。只有前提没有结论时，报 `INVALID_CONTRACT`。独立声明前提便于检查输入域非空及验证调用点。

- 每条后置条件必须是同步、非泛型、单参数、表达式体的箭头函数。首版只接受一个标识符，可写 `r => ...` 或 `(r) => ...`，类型由目标返回类型推导。默认参数、剩余参数、解构、块体和裸函数引用不属于首版。复用谓词写 `r => valid(r)`。
- 每条箭头新建词法作用域，不共享绑定。没有保留变量，`result` 可作业务参数，例如 `function f(result: number)` 可写 `@prove next => next === result`。遮蔽入口参数时报 `CONTRACT_BINDING_SHADOWS_PARAMETER`。
- 注释表达式在声明所在模块内绑定，捕获目标入口参数的初值及可证明稳定的外部值。不能访问函数体局部变量。使用 TypeScript 解析整个箭头表达式，禁止按字符串切分 `=>` 或替换名称。保留注释源位置。
- 箭头绑定只描述谓词。实现端的局部闭包另按[捕获规则](ts-coverage.md#closures)处理。

```ts
/**
 * @requires 0 <= stock && stock <= 1000000
 * @requires 0 <= requested && requested <= stock
 * @prove left => left >= 0
 * @prove left => left === stock - requested
 */
export function remaining(stock: number, requested: number): number {
  return stock - requested;
}
```

此契约不约束超额出库。若业务要求超额时返回零，就放宽第二条前提为 `0 <= requested && requested <= 1000000`，并把第二条结论改为 `left => left === (requested > stock ? 0 : stock - requested)`，实现也必须相应修改。

### 3.2 计算能力来自可递归的纯函数

注解只负责绑定，规格计算复用 TypeScript 的纯函数子集。辅助函数用普通函数声明，无需额外标签。下面用递归定义预期结果，用循环实现业务计算。

```ts
function triangle(n: bigint): bigint {
  return n <= 0n ? 0n : n + triangle(n - 1n);
}

/**
 * @requires n >= 0n
 * @prove total => total === triangle(n)
 */
export function sumTo(n: bigint): bigint {
  let total = 0n;
  let i = n;
  while (i > 0n) {
    total = total + i;
    i = i - 1n;
  }
  return total;
}
```

**图灵完备性的依据**。已用 Lean 4.33.1 对契约计算核心的一个小子集完成[图灵机模拟证明](contract-universality.md)。每台二进制图灵机都可以编译为单个有限的递归辅助函数，配合固定谓词 `@prove r => r === run(0n, 0n, input)` 保持停机输出与发散。该定理以无界整数和理想无界存储为前提，覆盖抽象语法与执行语义。实际前端、工具链和宿主资源限制另行验证。

**名字与求值**。在目标声明的词法作用域内解析表达式，通过 TS 符号定位辅助函数，递归收集函数体。允许有显式参数和返回类型的静态纯函数、自递归及互递归。辅助函数按定义解释，禁止读写外部可变状态、I/O、动态调用和隐式类型转换。禁止规格直接或间接调用待验证函数，防止用实现自身充当规格。辅助函数自递归与这种循环依赖分开处理。不执行项目 JS，不将注释文本拼接为 Lean。

**数值与求值顺序**。`bigint` 对应无界整数，除法向零截断，余数符号跟随被除数，除数必须非零。用 `0n`、`1n` 等字面量。`number` 首期仅接受安全整数，所有实际求值的中间运算都必须保留在安全整数范围内，除法要求非零且整除。两种数值类型禁止混算。保留 `&&`、`||`、`?:` 的短路行为。契约和函数体都必须符合各自的类型及效果约束。

### 3.3 终止性和可信结果

规格程序允许描述部分可计算函数。Lean 侧用归纳关系 `Eval(expr, env, value)` 表示存在有限求值推导。递归调用的推导以子调用推导为前提，无限递归没有有限推导。禁止把任意递归直接声明为可归约的 Lean 全函数，或用公理假定它能返回。可证明终止的定义可以优化为普通 Lean `def`，需保持语义一致。

对确定性的纯函数使用全正确性。设 `D` 是类型和模型允许的输入，`P` 是前提合取，`Q` 是结论合取。`↓` 表示按语义安全地在有限步内求出给定的值。三个义务缺一不可。

```text
前提有定义    ∀ x ∈ D, ∃ b : Bool, P(x) ↓ b
前提非空      ∃ x ∈ D, P(x) ↓ true
业务正确      ∀ x ∈ D, P(x) ↓ true → ∃ r, Body(x) ↓ r ∧ Q(x,r) ↓ true
```

因此若 `loop(n)` 永远调用自身，`@prove r => loop(n)` 不能通过。`@prove r => true || loop(n)` 的右侧按短路规则无需执行。超出求解预算给出 `unknown`，禁止将超时当作前提不成立、求值为假或确认不终止。可由归纳、循环不变量、递减度量或外部 Lean 证明完成义务，证明提示单独管理，不增加业务标签。

### 3.4 精简及兼容规则

| 原提议 | 处理 |
|---|---|
| `@domain`、`@length` | 用 `@requires` 和比较表达式。TSNative 兼容导入时按原本的数值范围、数组长度规则展开，不能保真则报错 |
| `@ensures`、`==>` | 统一用 `@prove r => !A || B` |
| `sum`、`sorted`、有限集合上的 `forall` | 作为纯函数库，随对应数据类型支持而开放。无限域量词仍由 Lean 逻辑表达 |
| `@unroll`、`@decreases`、循环不变量 | 展开上限属于求解配置，递减度量和不变量属于证明提示，不改变业务契约 |
| `@modifies`、`@throws`、`@external`、状态不变量 | 当前纯函数模型不承诺这些语义。识别到未支持的验证标签必须报告，普通文档标签不触发验证 |

兼容导入与核心语法分开。显式导入旧版 TSNative 时，为每条原有后置条件生成不冲突的形参，仅按符号替换旧版结果绑定，保留 `obj.result` 等属性名。普通模式拒绝缺少箭头的旧语法。不能将含有旧标签的函数静默按更少的约束验证。图灵完备只描述计算能力，不会自动提供对象、异常、异步或外部环境的语义。

## 4. IR 协议 `ts2lean.ir/1`

IR 是前端到 Lean 后端之间唯一稳定边界。序列化为 UTF-8 JSON，字段顺序固定，安全整数以 JSON 整数表示，所有源码范围使用 UTF-16 offset，与 TypeScript API 对齐。路径相对 project root 并使用 `/`。

每个验证目标由 `declaration`、`parameters`、`body`、`contract`、`helpers` 和 `captures` 组成。契约包含前提表达式列表和后置谓词列表。以下是字段类型摘录，`Expr`、`Stmt` 和 `TypeRef` 由同一套带类型的 IR 提供。

```ts
interface Contract {
  requires: Expr[];
  prove: [Predicate, ...Predicate[]];
}

interface Predicate {
  binderId: string;
  inputType: TypeRef;
  body: Expr;
  span: SourceSpan;
}

interface Capture {
  symbolId: string;
  type: TypeRef;
  mode: "value" | "cell";
  declaration: SourceSpan;
  reads: SourceSpan[];
  writes: SourceSpan[];
}

interface Helper {
  symbolId: string;
  parameters: { symbolId: string; type: TypeRef }[];
  returnType: TypeRef;
  captures: Capture[];
  body: Stmt[];
  span: SourceSpan;
}
```

调用节点按 `symbolId` 引用 `helpers` 中唯一的定义，禁止递归内联到 JSON 树。后置谓词对返回值做一次绑定。`binderId` 与普通变量一样通过符号引用，箭头形参改名不改变规范化语义。自由变量通过 `captures` 关联声明。`value` 指稳定值，`cell` 指共享可变存储位置，纯函数后端未实现存储模型时拒绝 `cell`。大整数字面量存为 `{"kind":"bigint","value":"9007199254740993"}`（省略位置），数值采用规范十进制字符串，禁止经过 JS `Number`。输入摘要覆盖捕获来源、初始化依赖、可达的辅助函数和语义模型，任一变化都会使旧证明缓存失效。

IR 约束：

1. 只包含规范化、已通过类型检查的结构，不保留 TypeScript AST 对象。
2. 每个节点有 `kind`、必要操作数字段和 `span`。数组顺序与源程序求值顺序一致。
3. 名称解析在 IR 中已完成。局部标识符使用唯一 `symbolId`，参数名仅供显示。
4. 数值模型、数组长度约束、对象字段和联合分支都是显式的。省略的类型语义不能由后端推断。
5. IR 的语义版本与 Lean 后端版本分别标记。未知字段拒绝，避免不同版本静默误读。

## 5. Lean 后端协议 `ts2lean.lean/1`

每个目标按第 3.3 节生成前提有定义、非空和业务正确性定理。后端可以拆分子目标，但必须覆盖所有返回路径及规格求值。普通整数分支用 `omega` 等策略，递归使用归纳关系和辅助引理。证明未完成时保留未解目标和源位置。

建议模块结构：

```text
ts2lean/Model/Int.lean       -- 安全整数和溢出义务
ts2lean/Model/Expr.lean      -- 表达式语义
ts2lean/Model/Program.lean   -- 语句与控制流语义
ts2lean/Frontend/IR.lean     -- IR 类型定义/解码
ts2lean/Frontend/Simulation.lean -- IR 语义与 Lean 生成物对应
```

生成文件放在 `.ts2lean/runs/<runId>/`，包含 `input.ir.json`、`Generated.lean`、`lean.log` 和 `report.json`。每次运行目录唯一，不覆盖用户文件。`runId` 由输入文件摘要、配置摘要和工具版本摘要生成，冲突时追加随机后缀。

可靠性边界要求：Lean 只检查生成的 Lean 项。TS 解析器、类型检查器、IR 生成器和 Lean 代码生成器属于可信计算基。每个 Lean theorem 在日志中用 `#print axioms` 检查，拒绝依赖 `sorryAx` 的结果，并采用显式白名单 `propext`、`Quot.sound`、`Classical.choice`。ts2lean 自身还需为 IR 语义和关键 lowering 建立 Lean simulation 定理，不能把“生成代码可编译”写成翻译正确性的证据。

基线为 Lean 4.33.1，版本固定在 `lean-toolchain`。版本不符、超时、Lean 崩溃、日志无法解析，都不能报告 `verified`。

## 6. CLI 协议

建议初版命令：

```sh
ts2lean check --project tsconfig.json --file src/pricing.ts
ts2lean check --project tsconfig.json --json
ts2lean emit --project tsconfig.json --file src/pricing.ts --out .ts2lean/generated
```

参数：

| 参数 | 定义 |
|---|---|
| `--project <path>` | tsconfig 路径，默认为当前目录的 `tsconfig.json` |
| `--file <path>` | 可重复，限定契约入口。项目内依赖闭包仍参与解析 |
| `--json` | stdout 仅输出一份 `ts2lean.report/1` JSON；进度和 Lean 日志写 stderr/产物目录 |
| `--out <dir>` | `emit` 输出目录，必须位于项目根目录内或临时目录 |
| `--timeout <ms>` | Lean 单个任务超时，默认 120000，最高 600000 |
| `--strict` | 将警告提升为错误。未支持契约在所有模式下都会使整体退出码为 1 |

退出码为 `0` 表示 `check` 所选契约全部 verified 且无错误，或 `emit` 成功生成产物（不作证明声明）。`1` 表示契约未通过、未完成、未支持或静态错误，`2` 表示用法或配置错误，`3` 表示 Lean 缺失、版本错误或运行基础设施错误。无契约报 `EMPTY_PROOF`，退出码 1。

## 7. 报告协议 `ts2lean.report/1`

```json
{
  "schema": "ts2lean.report/1",
  "ok": true,
  "tool": {"version": "<package.json version>", "ir": "ts2lean.ir/1", "lean": "leanprover/lean4:v4.33.1"},
  "project": "tsconfig.json",
  "proofs": [
    {
      "id": "src/pricing.ts#remaining",
      "status": "verified",
      "assumptions": ["0 <= stock && stock <= 1000000", "0 <= requested && requested <= stock"],
      "claims": ["left => left >= 0", "left => left === stock - requested"],
      "theorems": ["Generated.F0.defined", "Generated.F0.feasible", "Generated.F0.correct"]
    }
  ],
  "diagnostics": [],
  "coverage": {"selected": 1, "verified": 1, "counterexample": 0, "unknown": 0, "vacuous": 0, "invalid": 0, "unsupported": 0, "unavailable": 0},
  "artifacts": ".ts2lean/runs/…"
}
```

每个目标恰有一个最终状态。只有全部义务通过内核及公理检查才是 `verified`。有经校验的反例才是 `counterexample`，`witness` 必须符合 IR 类型。已证前提无解为 `vacuous`，契约或类型错误为 `invalid`，无法自动证明或证明超时为 `unknown`，未建模为 `unsupported`，工具不可用或校验基础设施失败为 `unavailable`。后六类都不能通过 `check`。

诊断字段为 `stage`（`project|typescript|contract|ir|lean`）、`severity`（`error|warning`）、`code`、`message`、`file`、`line`、`column`、可选 `endLine/endColumn` 和 `proofId`。行列从 1 开始，列以 Unicode code point 计数。至少定义 `TS_ERROR`、`INVALID_CONTRACT`、`UNSUPPORTED_TYPE`、`UNSUPPORTED_EXPRESSION`、`UNSUPPORTED_CONTROL_FLOW`、`VACUOUS_PRECONDITION`、`EMPTY_PROOF`、`LEAN_UNAVAILABLE`、`LEAN_TIMEOUT`、`LEAN_FAILED`、`FORBIDDEN_AXIOM`。

机器消费端依赖 `schema` 版本与枚举，不解析人类可读 message。新增可选字段兼容，改变字段语义、必需字段或枚举含义时升级 schema 主版本。首期 TypeScript 前端建议与 TSNative 当前仓库保持同一个 TypeScript API 依赖版本，锁定精确 package version。TSNative 当前使用 TypeScript 7.0.2 unstable API，升级 API 版本须跑 AST/IR golden tests 并同步更新前端适配层。

## 8. 失败和覆盖策略

解析或类型错误时不对受影响文件生成证明。含契约但不支持的函数必须出现在 `proofs`，并使整体非零。函数体若包含未建模的调用或副作用，整个该函数的证明义务标 unsupported。不得在忽略语句后继续证明其余路径。

报告明确列出被选择的契约、未支持契约与模型边界。无标注函数不被宣称已验证。项目类型检查成功不是业务性质证明。Lean 成功但使用禁用公理也不是 verified。

## 9. 分期落地

1. **契约与有限子集**。实现两标签解析、箭头谓词绑定、分支、安全整数运算、静态常量与不逃逸的纯闭包。未实现的规格明确报 `unsupported`。
2. **图灵完备核心验收**。支持无界 `bigint`、一般递归及其有限求值关系、循环归纳和手写证明接入。必须能表示不终止的程序，不要求自动判定其是否终止。
3. **结构类型与复用**。扩展不可变记录、联合和数组，提供集合规格库与按契约组合验证。
4. **空值安全**。引入 `null` / `undefined` 运行时模型和路径证明，详见[安全与内存性质](safety-memory.md)。
5. **资源生命周期**。先支持同步、显式配对的资源 API，再扩展异常和异步取消，每项独立报告覆盖范围。
6. **堆可达性及其他独立语义模型**。按需求增加根集合、闭包、任务队列、状态机、Promise 和 TSX，每项独立声明覆盖范围。

## 10. 验收标准

- 对通过与刻意注入错误的样例，proof 状态、诊断位置和退出码稳定。
- IR golden test 覆盖每个节点类型、符号解析、求值顺序和拒绝路径。
- Lean 单测验证表达式与控制流语义，simulation 定理连接 IR 与生成代码。
- 同一源码、配置和工具版本产生语义相同且稳定排序的报告。
- `sorryAx` 等禁用公理导致失败。缺少 Lean 与版本错误分别产生 `LEAN_UNAVAILABLE`。
- 测试覆盖名为 `result` 的输入、形参改名、遮蔽诊断、跨模块常量更新、闭包读写及逃逸。另涵盖类型错误、空证明集合、不可满足前提、溢出、除零、未支持副作用、超时和反例。
- 用上文 `sumTo` 验证循环与递归的对应关系，覆盖超出安全整数的 `bigint` 字面量、相互递归、无穷递归、短路跳过递归、前提矛盾和辅助函数修改后的缓存失效。
- 安全义务测试覆盖空值、短路和路径收窄、非空断言、别名写入、异常清理、重复释放、资源逃逸、捕获闭包及任务队列根。
- 复查 [ContractUniversality.lean](../formal/ContractUniversality.lean)，后续验证前端对所用契约子集的语义保持，确认没有固定的整数或递归深度上限。

## 11. 与 TSNative 的对应

沿用 TSNative 的 `@requires` 和 `@prove` 标签名，改用箭头绑定返回值。复用其源码诊断、覆盖报告及 Lean 公理检查。TSNative 的 `@domain` 等便利写法归入兼容导入。其有限展开策略可作为自动证明的一种方法。ts2lean 的递归规格不依赖固定的展开限制。本文定义目标协议，当前实现范围与接口以[使用说明](../README.md)为准。
