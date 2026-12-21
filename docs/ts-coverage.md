# TypeScript 覆盖盘点与闭包适配

本页区分三件事。**AST 可表示**表示解析器能识别语法，**语义可翻译**表示 ts2lean 有保真语义，**可证明**表示指定证明器能够完成义务。前一项成立不推出后一项成立。

## 总览

下表记录业务逻辑的翻译能力。泛型、条件类型等在项目级的检查与证明边界见 [TypeScript 静态特性兼容方案](static-types.md)。

ts2lean 使用 TypeScript 7.0.2 和 Lean 4.33.1。下表的当前实现列记录已交付范围，目标适配列是原路线。详见[使用说明](../README.md)和[语言支持](language-support.md)。

| TypeScript 场景 | ts2lean 当前实现 | TSNative 参考路径 | ts2lean 目标适配 |
|---|---|---|---|
| JSDoc `@requires expr` | 已实现，按源码顺序短路 | 有业务前提支持 | P0 |
| JSDoc `@prove r => expr` 箭头绑定返回值 | 已实现，单参数表达式体 | 当前旧语法用保留名 `result` | P0 |
| TypeScript AST / 类型检查 / 符号解析 | 已接入 TypeScript 7.0.2 | 使用 TypeScript 7.0.2 API | P0 |
| `bigint` 与递归规格函数 | 可归纳验证部分 bigint 尾递归和加法递归，其他标量递归可尝试有界展开 | 未支持 `bigint`，递归采用有限展开 | P0/P1 |
| `number` 安全整数、布尔及条件分支 | 安全整数输入、精确二进制分数、布尔分支及 switch | 有有限子集实测并通过 Lean | P0 |
| 局部 `const` / `let`、赋值 | 支持初始化和局部整数 let 更新 | 支持部分简单绑定与局部赋值 | P0 |
| `for` / `while` 任意迭代次数 | 部分 bigint while 支持无界归纳，也可指定不变量和下降度量，其他循环可尝试有界展开 | 仅有界展开，不等于一般循环证明 | P1，归纳规则 |
| 静态顶层函数调用、跨文件调用 | 支持静态纯调用、部分递归和跨文件或 npm 源码的 bigint 引理重证 | 普通顶层函数体可解析 | P0 |
| 同文件或跨文件模块常量 | 支持标量 const，假定模块完成初始化 | 业务转换器拒绝引用 | P0 |
| 局部闭包/IIFE 捕获稳定值 | 支持局部箭头、局部函数声明、立即调用和返回纯函数的调用契约 | 一般情况拒绝，Promise 回调有特例 | P0 |
| 可变闭包捕获、共享引用、逃逸闭包 | 同步读取和独立调用更新局部数字绑定，支持调用返回的纯闭包 | 一般情况拒绝；专用资源/state 检查有限建模 | P2 |
| 对象与字段读取 | 支持不可变记录、构造和展开 | 简单不可变 record 实测可转 | P1 |
| 对象属性写入、别名与堆 | 局部对象与平坦输入的数值字段写入，显式帧契约下支持多个同形参数的符号地址和别名 | 业务转换器拒绝 | P2 |
| 元组、固定长度数组 | 支持固定槽位及索引安全验证 | 部分形式实测可转 | P1 |
| 动态数组及 `map/filter/reduce` | 支持任意有限列表的部分纯回调和量词，以及有界数组的索引和遍历 | 未支持一般数组参数和高阶数组 API | P1 |
| 字符串、联合、可选值 | 支持 UTF-16 比较和长度、可选字段、相容记录联合与字面量联合 | 仅字符串字面量联合等有限形式 | P1 |
| 空值解引用、非空断言与路径收窄 | 已实现普通记录的路径检查 | JS 值模型区分两种空值 | P1 普通数据，P2 别名 |
| 句柄清理、异常遗漏 | 同步计时器及声明的获取释放协议，支持峰值上限 | 有限轨迹及部分 API 分析 | P2 同步，P3 异步 |
| 闭包和缓存保留对象 | 支持退出值和定时器捕获根，模块缓存仍未接入 | 有显式根集合与堆图模型 | P2 堆，P3 宿主根 |
| 泛型、class、原型、`this` | 单个无约束类型参数的恒等与列表操作、泛型辅助函数具体调用、只读参数属性类和普通方法 | 通用业务语义未支持 | 后续单独评估 |
| 异常、Promise、async/await | 显式 throw、catch、finally 和原生 Promise 结算路径 | 参数 Promise 有特定抽象证明模型 | P3 |
| TSX、页面事件和资源生命周期 | 经典 JSX 局部工厂、事件状态归纳和同步资源模型 | TSNative 有相互独立的专用证明路径 | P3 |
| 任意外部函数、网络、时钟、随机数 | 仅支持显式声明的同步资源配对假设 | 需显式模型；任意外部行为无通用语义 | P3/外部假设 |

目标适配列给出建议优先级，P0 为基础验证，P1 为递归和结构化数据，P2 为共享状态，P3 为异步及宿主模型。图灵完备性手写 Lean 核心仅涵盖自然数编码、有限条件分支、加法、除以 2、取余、函数返回、递归调用，以及 BigInt 对应的有符号整数执行关系。TSNative 实测和源码审查的范围见下文。

[结构化示例](../examples/structural.ts)覆盖集合、两变体递归数据、循环、引理和别名。Map 与 Set 支持 bigint 键，Record 支持字符串键和 bigint 值。集合更新使用副本。[Core 执行语义](../formal/Core.lean)的健全性定理覆盖生成的命令，源码提取和其他证明路径的转换仍需信任前端。以下历史实验和附录仅描述各自采样时的结果。

## TSNative 转 Lean 当前实测

参考 TSNative 提交 `4c2f15b2`，用 TypeScript 7.0.2 严格检查 43 个带契约的顶层函数样例，调用 `scripts/agent/properties.mjs` 的 `properties`，把生成的命题与 `formal/Business.lean` 一起交给 Lean 4.33.1，开启 `-DwarningAsError=true` 并核对 `#print axioms`。16 个样例生成 Lean 定理且 Lean 命令通过，27 个在前端被拒绝。该比例只说明这组定向样例，不能视作 TSNative 全语法覆盖率。[逐例结果见附录](#cases)。本次未运行整个框架测试套件，也未改动 TSNative。

| TS 场景 | 实测结果 | 依据 |
|---|---|---|
| 函数体 `const`、`let`、局部重赋值 | 已转且 Lean 通过 | 支持简单标识符绑定和局部赋值 |
| 参数、字面量、整数算术、比较、除以 2 的精确二进制分数 | 已转且 Lean 通过 | 由参数域、路径条件及算术义务生成定理 |
| `if` 提前返回、有限 `while` 和 `for` | 已转且 Lean 通过 | 控制流按有限路径展开；循环受 `@unroll` 上限约束 |
| `for (const x of tuple)` | 已转且 Lean 通过 | 编译期逐个展开静态数组 |
| 顶层普通函数调用、显式递归 | 已转且 Lean 通过 | 通过 checker 定位函数体；递归受展开上限约束 |
| 简单 record 构造及字段读取 | 已转且 Lean 通过 | 不可变 record 编码为 Lean 产品 |
| 字符串字面量联合、布尔、数值元组和固定长度数组 | 已转且 Lean 通过 | 字符串被编码成有限等价类；数组要求固定长度 |
| 参数 `Promise<T>` 的 `then/catch`、`await`、无参数 `catch` | 部分形式已转且 Lean 通过 | 是特定 Promise 输入模型，并非完整 Promise/微任务语义 |
| 布尔事件 reducer 及 `@initial`、`@invariant` | 已转且 Lean 通过 | `Business.history` 在模型中覆盖任意有限事件序列 |
| 新版 `@prove r => ...`、输入名 `result`、后置条件调用 `positive(result)` | 旧版分别拒绝 | TSNative 保留 `result` 且契约表达式不走函数体调用路径 |
| 局部箭头函数作为被调用的函数值、IIFE | 被拒绝 | 调用翻译只接受可解析的顶层函数声明 |
| 函数体中的局部函数声明 | 被拒绝 | 控制流翻译没有该语句分支 |
| 模块级常量、导入常量、外层 record 捕获 | 被拒绝 | 运行表达式环境只有当前参数和局部绑定 |
| `Promise.then` 捕获入口参数或局部 `const` | 已转且 Lean 通过 | 该内联回调路径能读取已完成的不可变绑定 |
| `Promise.then` 捕获可变 `let` | 被拒绝 | 检测到 `mutable callback capture` |
| 直接返回闭包 | 被拒绝 | Lean 表达式模型没有一等函数值和环境对象 |
| `bigint`、一般 `string`、可选字段配合 `??`、泛型 | 被拒绝 | 不在该业务证明器的输入类型子集 |
| 对象字段写入、数组 `map`、`switch`、`Math.max`、字面量 `0.1` | 被拒绝 | 对应 AST 或语义未实现 |
| 外部回调参数和动态高阶调用 | 被拒绝 | 不能静态选择并解释被调用函数 |

**源码审查补充**。参考 `scripts/agent/properties.mjs` 的 `input`、`evalExpr`、`run` 以及 `scripts/agent/terms.mjs`。还可识别三元表达式、布尔短路、精确整除和 JS 符号规则取余。循环和递归展开默认 8，至多 32，截断处必须证明无法继续。通用类实例、原型分派、任意浮点数、可选链、一般异常和外部 I/O 没有相应的通用业务求值规则。这里的源码判断与附录实测分开。

TSNative 的其他证明入口另有范围。比如 `state-proof.mjs` 对特定单个 `useState` 页面的事件闭包区分当前状态与旧渲染快照，`formal/Compiler.lean` 对 TSX 的结构转换建模，资源检查能分析部分闭包是否持有资源。这些专用结论均不能推广到任意 TS 闭包。

## `@prove` 箭头绑定

`@prove` 应为带一个返回值绑定的表达式体箭头。例如：

```ts
/**
 * @requires result >= 0n
 * @prove next => next === result + 1n
 */
export function increment(result: bigint): bigint {
  return result + 1n;
}
```

这里 `result` 是入口参数，`next` 是函数返回值。箭头形参是普通词法绑定，不是 ts2lean 保留词。每条 `@prove` 独立绑定一次返回值。后端规范化时用唯一 `symbolId` 替换源名字，因此 `next` 改成 `output` 不改变证明命题。

首版只接受一参数、非泛型、同步的表达式体箭头函数。形参必须为一个简单标识符，无默认值、rest 或类型注解。返回类型由目标函数推导。块体、解构模式及裸谓词函数引用先拒绝，等对应 IR 和证明规则落地后再扩展。

建议在项目的虚拟源码副本中，按目标签名和模块作用域构造仅供检查的谓词，让同一份 Program 的 checker 解析别名、返回值类型和自由变量。独立解析出来的注释 AST 不能直接交给原 Program 的 checker 查询。用映射表还原 JSDoc 位置，不写回业务源码。不能在文本上把 `r` 替换成 `result`，也不能按字符串中的 `=>` 切分。箭头参数作用域只覆盖箭头体，捕获规则与函数体内箭头函数相同。

<a id="closures"></a>

## 外部变量和闭包的适配规则

“闭包”可能指多个不同情况，需分开处理。

### 1. 返回值绑定本身

`@prove output => ...` 就是局部绑定。它捕获的入口参数是函数调用入口处的值，不能引用函数体执行到中途才创建的局部变量。若后置规格需要中间量，应把计算关系放进普通规格辅助函数，或直接用输入和返回值表达。

### 2. 局部箭头函数被立即调用

```ts
function f(x: bigint): bigint {
  const addX = (y: bigint) => y + x;
  return addX(2n);
}
```

可实现为闭包转换。编译器把它规范化为函数代码加显式环境参数，调用时传入捕获值。本例入口参数 `x` 未被重新赋值，可以按值传入。若闭包不可逃逸且捕获对象也无写入，Lean 可以直接内联闭包或用局部 `let` 表示。局部函数调用必须由 checker 确认绑定身份，不能按名字猜测。

### 3. 闭包捕获可变局部绑定

```ts
function next(seed: bigint): bigint {
  let n = seed;
  const read = () => n;
  n = n + 1n;
  return read();
}
```

JS 闭包捕获的是绑定所在的 cell，因此返回 `seed + 1`。把闭包创建时的 `n` 复制到 Lean 值会给出错误语义。允许这种代码需要可变 cell / store 模型，或经证明的闭包转换将变量提升为显式状态参数。禁止静默按值捕获。

### 4. 闭包逃逸

```ts
function makeCounter() {
  let n = 0n;
  return () => ++n;
}
```

闭包在创建函数返回后继续存活，并保留 cell。单次纯函数结果模型无法解释之后多次调用及共享状态。需要 Lean 中一等函数值、闭包环境、引用身份和可变堆语义，或把整个调用序列建模成状态机。此前提外不得把该闭包简化成普通 Lean lambda。

### 5. 捕获模块级外部变量

```ts
const LIMIT = 100n;
let current = 100n;
export function clamp(x: bigint) {
  return x > LIMIT ? LIMIT : x;
}
```

`const LIMIT` 可在模块依赖已解析后适配为带初始化证明的值捕获，条件是初始化表达式纯、确定、无环且自身已建模。`const` 不能保证对象不可变，引用对象还需检查可达字段的写入。模块级 `let current` 不可按值处理，因为 JS module binding 可变且导入方观察 live binding，首版应拒绝。跨文件导入使用 checker 符号身份和模块依赖图处理。

调用外部函数时，调用行为仍由函数体或已验证契约确定。来自 `.d.ts`、第三方包或宿主的类型签名不证明其实现。可配置外部模型后，报告要列出对应假设。不要把“读取了外部常量”误当成“外部函数行为已验证”。

## 推荐捕获分类

IR 给每个自由变量分配唯一符号，分析声明和所有读写位置，按最严格的可证类别分类。

| 类别 | 条件 | Lean 表示 | 首版处置 |
|---|---|---|---|
| 值捕获 | 初始化可证明终结且无副作用；捕获后无写入；引用所达对象不可变 | 显式额外参数 | 计划支持 |
| 短生命周期不可变闭包 | 捕获可证明不可变；闭包不逃逸；无动态调用 | 展开为局部函数或内联 | 计划支持 |
| 共享可变 cell | 任一别名能写入，或闭包创建后仍共享绑定 | 共享地址和存储表 | 需状态/堆模型 |
| 可逃逸闭包 | 闭包返回、写入堆、放入集合或传给不透明外部函数 | 函数代码与持久环境 | 需一等函数模型 |
| 动态外部值 | 初始化效果未知、模块初始化循环、不透明 getter/proxy | 环境参数及显式假设 | 首版拒绝或报告 unsupported |

只有确认初始化早于读取、值在使用期间稳定且捕获集合完整，才可降为值捕获。对 `let` 即使闭包体内只读，也须检查定义后到所有调用点之间的写入。对 `const cfg = { offset: 2 }` 要检查别名写入，`readonly` 类型也不能排除其他可写别名。否则使用 cell/heap 语义或拒绝。`const` 只禁止绑定重赋值，不足以证明其指向对象不可变。

### 6. 事件、异步与外部环境

`const before = current` 后用回调读取 `before`，与回调触发时重新读取 `current` 有不同的观察时点。事件、定时器、Promise 回调若能读取可变外部值，必须描述调度与期间允许的写入。读取时钟、随机数、网络响应等也需要环境模型。可先把一次读取移到外壳，将快照作为显式参数传给纯函数。这样能证明所有合法快照下的计算，不能证明快照来源、时效或调用顺序。

## 两个手写 Lean 模型

下列模型经 Lean 4.33.1 校验。第一条证明把不可变捕获提升为额外形参后结果相同。第二条证明共享位置写入后回调读到新值，同时证明它与旧值不同。模型假设单次写入和固定地址，不涉及自动生成或完整的 JS 堆证明。

```lean
import Std
set_option autoImplicit false
namespace Capture

def addEnv (x y : Int) := y + x
theorem lift (x y : Int) :
    (let add := fun (n : Int) => n + x; add y) = addEnv x y := by rfl

abbrev Store := Nat → Int
def read (slot : Nat) (s : Store) := s slot
def write (s : Store) (slot : Nat) (v : Int) : Store :=
  fun i => if i = slot then v else s i

theorem shared (s : Store) (slot : Nat) :
    let callback := read slot
    let s' := write s slot (s slot + 1)
    callback s' = s slot + 1 ∧ callback s' ≠ callback s := by
  simp [read, write]
  omega

#print axioms lift
#print axioms shared
end Capture
```

## 分阶段支持建议

1. 解析箭头后置条件，建立独立绑定及 alpha-equivalent 归一化，拒绝形参遮蔽和不合法箭头形态。
2. 支持 checker 解析的顶层静态纯调用、模块内纯常量，以及捕获不可变值的局部函数/IIFE。闭包不逃逸时显式传环境或内联。为源闭包语义与 Lean lowering 建 simulation 测试。
3. 加入函数值与堆模型后，支持可变捕获、共享别名和逃逸闭包。用不同调用顺序、重复调用、互相别名和闭包跨调用存活的差分测试验证 cell 语义。
4. 增加模块 live binding、模块初始化和循环依赖模型，明示模块级外部状态和库函数假设。

**当前状态**：已支持箭头后置条件、同步局部绑定更新和返回纯函数的调用契约，详细范围按总览表区分。TSNative 当前解析器仍期待 `@prove result ...`，不能直接使用本文的 `@prove output => ...`。

<a id="cases"></a>

## 附录 · 43 个定向样例

所有样例均有 TSNative 的 `@domain 0 3`。`arr` 另加 `@length 2`，`boundedState` 另加 `@initial 0` 和 `@invariant state >= 0`。第二列是 `@prove` 后的原文。第三列列出 Lean 通过或前端首个拒绝原因，省略统一的 `Unsupported proof:` 前缀。某个组合写法被拒绝不代表其中每个语法点都被单独测试过。

```ts
// dependency.ts
export const offset=2;
export function more(n:number) {return n+2;}

// cases.ts 共用声明
import { more, offset as imported } from "./dependency.js";
const OFFSET = 2;
let current = 2;
const config = { offset: 2 };
function positive(n:number) { return n >= 0; }
function plus(x:number) { return x + 2; }
const shifted = (x:number) => x + 2;
```

| 函数 | 后置条件 | 结果 |
|---|---|---|
| `function local(x:number) { const delta = 2; return x + delta; }` | `result === x + 2` | 通过 |
| `function sameFile(x:number) { return plus(x); }` | `result === x + 2` | 通过 |
| `function otherFile(x:number) { return more(x); }` | `result === x + 2` | 通过 |
| `function moduleConst(x:number) { return x + OFFSET; }` | `result === x + 2` | `Unsupported expression OFFSET` |
| `function importConst(x:number) { return x + imported; }` | `result === x + 2` | `Unsupported expression imported` |
| `function moduleLet(x:number) { return x + current; }` | `result === x + 2` | `Unsupported expression current` |
| `function moduleRecord(x:number) { return x + config.offset; }` | `result === x + 2` | `Unsupported expression config` |
| `function contractConst(x:number) { return x + 2; }` | `result === x + OFFSET` | `Unsupported expression OFFSET` |
| `function contractCall(x:number) { return x; }` | `positive(result)` | `calls require statically resolved function declarations in the program` |
| `function contractArrow(x:number) { return x + 2; }` | `r => r === x + 2` | `Unsupported expression r => r === x + 2` |
| `function resultInput(result:number) { return result; }` | `r => r === result` | `required named parameters, result is reserved` |
| `function externalArrow(x:number) { return shifted(x); }` | `result === x + 2` | `unresolved or impure call shifted` |
| `function localArrow(x:number) { const add = (n:number) => n+x; return add(2); }` | `result === x + 2` | `Unsupported expression (n:number) => n+x` |
| `function nested(x:number) { function add(n:number){return n+x} return add(2); }` | `result === x + 2` | `Unsupported statement function add(n:number){return n+x}` |
| `function iife(x:number) { return ((n:number) => n+x)(2); }` | `result === x + 2` | `Unsupported expression ((n:number) => n+x)(2)` |
| `function mutable(x:number) { let n = x; const read = () => n; n++; return read(); }` | `result === x + 1` | `mutable callback capture n` |
| `function escaping(x:number) { return () => x; }` | `result === result` | `Unsupported expression () => x` |
| `function functionArg(x:number, f:(n:number)=>number) { return f(x); }` | `result >= 0` | `Unsupported parameter type (n:number)=>number` |
| `function mapped(x:[number,number]) { return x.map(i=>i+1); }` | `result[0] === x[0]+1` | `Promise.then/catch on a typed async input` |
| `async function thenArg(p:Promise<number>, x:number) { return p.then(v=>v+x,()=>0); }` | `result >= 0` | 通过 |
| `async function thenConst(p:Promise<number>, x:number) { const n=x+1; return p.then(v=>v+n).catch(()=>0); }` | `result >= 0` | 通过 |
| `async function thenLet(p:Promise<number>, x:number) { let n=x; const q=p.then(v=>v+n,()=>0); n++; return q; }` | `result >= 0` | `mutable callback capture n` |
| `async function thenModule(p:Promise<number>) { return p.then(v=>v+OFFSET,()=>0); }` | `result >= 0` | `Unsupported expression OFFSET` |
| `async function caught(p:Promise<number>) { try {return await p;} catch {return 0;} }` | `result >= 0` | 通过 |
| `function branch(x:number, b:boolean) { if(b) return 0; return x; }` | `result >= 0` | 通过 |
| `function record(a:{v:number}) {return {...a,v:a.v+1};}` | `result.v === a.v+1` | 通过 |
| `function union(s:'yes'\|'no') {return s==='yes';}` | `result === (s === 'yes')` | 通过 |
| `function tuple(xs:[number,number]) {let s=0; for(const x of xs) s+=x; return s;}` | `result === xs[0]+xs[1]` | 通过 |
| `function arr(xs:number[]) {let s=0; for(let i=0;i<xs.length;i++) s+=xs[i]; return s;}` | `result === xs[0]+xs[1]` | 通过 |
| `function bounded(n:number) {let i=0; while (i<n) i++; return i;}` | `result === n` | 通过 |
| `function recursive(n:number):number {if(n===0)return 0; return 1+recursive(n-1);}` | `result === n` | 通过 |
| `function half(x:number) {return x/2;}` | `result * 2 === x` | 通过 |
| `function big(x:bigint) {return x+1n;}` | `result >= 0` | `Unsupported parameter type bigint` |
| `function generalString(s:string) {return s.length;}` | `result >= 0` | `Unsupported parameter type string` |
| `function opt(x:{v?:number}) {return x.v ?? 0;}` | `result >= 0` | `operator ??` |
| `function objWrite(x:{v:number}) {x.v++; return x.v;}` | `result >= 0` | `assign only to a local let` |
| `function math(x:number) {return Math.max(x,0);}` | `result >= 0` | `Unsupported expression Math` |
| `function switcher(x:number) {switch(x){case 0:return 1;default:return x;}}` | `result >= 0` | `Unsupported statement switch(x){case 0:return 1;default:return x;}` |
| `function changed(x:number) {let y=x;y++;return y;}` | `result >= 0` | 通过 |
| `function numeric(x:number) {return x*0.1;}` | `result >= 0` | `unsafe or fractional literal` |
| `function dynamic(xs:number[]) {return xs.length;}` | `result >= 0` | `array parameters require @length N or tuple types` |
| `function generic<T>(x:T) {return 1;}` | `result >= 0` | `ordinary function required` |
| `function boundedState(state:number, event:boolean) {return event ? 0 : state;}` | `result >= 0` | 通过 |
