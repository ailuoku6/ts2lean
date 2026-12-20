# TypeScript 静态特性兼容方案

**目标是让工程静态检查与锁定版本的官方 TypeScript 编译器一致**，允许项目使用该版本支持的全部静态特性。Lean 证明按目标函数、规格函数和实际依赖单独判断。本文是可行性评估。0.1.0 已接入 TS7 官方前端，当前范围见[使用说明](../README.md)。

| 层次 | 验收方式 | 边界 |
|---|---|---|
| 工程静态检查 | 同一 TS 版本、项目文件、编译选项和依赖下，对照官方项目检查的诊断编号及源位置 | 保留编译器的限制与诊断。记录 `noCheck`、`skipLibCheck`、文件排除及抑制指令，不能把跳过算成全检查 |
| 类型和符号提取 | 对待证目标按符号及使用位置查询类型、实例化签名和收窄结果 | 复杂类型可以保留符号引用和源位置。显示字符串仅供诊断，禁止按字符串当作类型身份 |
| Lean 证明 | 只对已建模的输入、依赖、执行路径及契约生成义务 | 未建模标 `unsupported`，已建模但未证完标 `unknown`。任何未覆盖的必要依赖阻止该项通过 |

## 静态特性如何进入证明

| 类型或语法 | 交给 TypeScript 的工作 | 进入 Lean 的条件 |
|---|---|---|
| 类型别名、接口、声明合并、模块扩充、类型导入 | 解析完整项目中的符号及成员 | 仅需已使用的值域和结构，声明文件本身不提供实现行为 |
| 泛型、约束、默认类型、重载、调用推断 | 提取所选签名和具体类型实参 | 具体实例单独记入覆盖范围。声明级契约必须对所有允许的实例给出统一证明或证明实例集合穷尽 |
| 类类型、继承、抽象类、静态成员、私有字段 | 解析成员类型、可见性与签名 | 若目标依赖实例身份、初始化顺序、静态可变字段或动态分派，还需对应执行模型 |
| 导入别名、重导出、路径映射、项目引用 | 按项目配置解析模块图和最终声明 | 保留值依赖及初始化副作用，纯类型引用无需生成运行指令 |
| `keyof`、索引访问、映射类型、模板字面量、条件类型、`infer`、工具类型 | 在已实例化的位置取有效类型 | 能化简为已建模的类型即可复用，开放条件保留符号或报告缺口 |
| 递归类型、递归条件类型 | 保留类型图的回边和编译器资源限制 | 区分有限归纳值与可能含环的对象。禁止任意截断后判成功 |
| 联合、交叉、可辨识联合、控制流收窄 | 查询分支内类型及属性 | 从运行时分支条件证明收窄，检查别名写入、可选属性缺失与显式 undefined |
| `satisfies`、`as const`、`readonly` | 静态兼容性、字面量和只读视图 | 保留原始求值和别名关系。只读视图无法证明对象被冻结 |
| `any`、`unknown`、断言、非空断言、类型谓词、`asserts` | 检查官方语法和类型规则 | 由可验证的运行时检查、独立证明或已声明的边界前提支撑，禁止凭断言添加事实 |
| enum、namespace、参数属性、类字段、装饰器、值导入、JSX | 按编译选项分辨类型擦除与运行时行为 | 保留值初始化、求值次序和副作用。涉及未建模行为的目标单独报告 |

## 对证明范围的约定

1. 工程检查按同一套项目配置对照官方 `tsc --noEmit` 或项目引用构建检查结果。原始项目检查与虚拟契约表达式检查分别记录，避免契约引入的引用改变原项目诊断。
2. 证明范围按目标声明或具体调用实例记录。对下文的 `pick(box, "price")`，报告可以写“已覆盖键 price，返回 bigint”。如果另一个允许的键 `name` 尚未证明，禁止汇总为“已证明 pick 的所有调用”。
3. 契约箭头的形参类型随目标签名实例化。命题依赖类型收窄、非空、只读或外部声明时，记录依据来自运行时检查、已证定理还是外部假设。无法确认的事实不得加入 Lean 假设。
4. 证明缓存包含 TS 精确版本、有效编译选项、模块与声明解析结果和类型实例。切换 `strictNullChecks`、`exactOptionalPropertyTypes` 或 `noUncheckedIndexedAccess` 后必须重新判断受影响的目标。

## 实验与复查

使用参考工程中的 TypeScript 7.0.2，在 strict、ES2022、NodeNext 下用下列独立样例测试。十个类型等式检查均通过。同一次实验中，TSNative 的 TS7 checker 在具体调用点读到 `selected: bigint`，在泛型函数体内读到 `pending: Name<T>`。错误样例同时产生 TS2589（类型实例化过深）和 TS2322（赋值类型错误）。

正例末尾有四个用于检查信任边界的表达式。仅运行本次编写的独立样例，得到 `string undefined string 2`。双重断言没有转换字符串，非空断言允许返回 undefined，恒真类型谓词令字符串进入 bigint 分支，可写别名使只读视图的值发生变化。

在临时目录创建 `box.ts`，写入 `export interface Box { name: string; price: bigint }`，随后将下段保存为 `static.ts`。执行 `tsc --ignoreConfig --strict --target es2022 --module nodenext --noEmit static.ts`。可使用支持 TypeScript 类型擦除的 Node 运行该例。

```ts
import type { Box } from "./box.js";
type Keys = keyof Box;
type Get<K extends Keys> = Box[K];
type Name<T> = T extends { name: infer N } ? N : never;
type Handlers<T> = { [K in keyof T as `on${Capitalize<string & K>}`]: (v:T[K])=>void };
type Unwrap<T> = T extends readonly (infer V)[] ? Unwrap<V> : T;
type Event = {kind: "created", value: bigint} | {kind:"removed", value:string};
function pick<K extends Keys>(b: Box, k: K): Get<K> {return b[k]}
function parse(x: string): string;
function parse(x: bigint): bigint;
function parse(x: string | bigint) {return x}
const box = {name:"tea", price: 2n} as const satisfies Readonly<Box>;
const selected = pick(box, "price");
const overloaded = parse(selected);
const literal = box.name;
function narrow(e:Event) {
  if(e.kind==="created") { const amount = e.value; return amount; }
  return 0n;
}
function generic<T>(v: Name<T>) {const pending = v; return pending}
type Equal<X,Y> = (<T>()=>T extends X ? 1:2) extends (<T>()=>T extends Y ? 1:2) ? true : false;
type Check<T extends true> = T;
type Checks = [
  Check<Equal<Keys, "name"|"price">>,
  Check<Equal<typeof selected,bigint>>,
  Check<Equal<typeof overloaded,bigint>>,
  Check<Equal<typeof literal,"tea">>,
  Check<Equal<Name<Box>,string>>,
  Check<Equal<keyof Handlers<Box>, "onName"|"onPrice">>,
  Check<Equal<Unwrap<readonly [readonly [bigint]]>, bigint>>,
  Check<Equal<ReturnType<typeof narrow>, bigint>>,
  Check<Equal<Pick<Box,"name">, {name:string}>>,
  Check<Equal<Parameters<typeof narrow>, [Event]>>
];
const asserted = "tea" as unknown as bigint;
function nonnull(x: string | undefined): string { return x!; }
function isBig(x: unknown): x is bigint { return true; }
function guarded(x: unknown): bigint { return isBig(x) ? x : 0n; }
const view = {a:1};
const ro: Readonly<typeof view> = view;
view.a=2;
console.log(typeof asserted, typeof nonnull(undefined), typeof guarded("tea"), ro.a);
```

将下段单独保存为 `bad.ts`，用同一命令替换文件名。应保留官方的错误诊断。

```ts
type Loop<T> = T extends unknown ? Loop<T> : never;
type Impossible = Loop<1>;
const invalid: bigint = "tea";
```

另一个配置对照样例在 `--strict --target es2022 --noEmit` 下通过。再启用 `--exactOptionalPropertyTypes --noUncheckedIndexedAccess` 后，第一行产生 TS2375，第二行产生 TS2322。即使源码没有修改，证明目标也可能需要重新分析。

```ts
const item: {value?: string} = {value: undefined};
function head(xs: bigint[]): bigint {return xs[0]}
```

这些实验验证了静态检查的可复用性。实际前端验收还要覆盖 tsconfig 继承、项目引用、模块解析、声明文件、TSX、不同严格选项及编译器升级。工程级诊断继续全量报告。与目标无关的合法高级类型无需进入 Lean。对目标的类型影响、调用、捕获、模块初始化和规格依赖必须追踪，无法排除影响时保守报告。
