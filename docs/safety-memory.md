# 空值安全、资源生命周期与堆对象保留

这是 [ts2lean 技术方案](technical-proposal.md) 的安全检查扩展草案。已有[手写 Lean 示例](../formal/SafetyExamples.lean)，当前实现支持空值检查、同步计时器与显式资源配对、指定输入对象在退出根中的可达性，以及同时持有的句柄数上限。下文描述更一般的设计目标，实际支持范围见[语言支持表](language-support.md)。

## 如何选择目标

保留业务标签 `@requires` 和 `@prove r => …`。安全检查由项目配置或独立命令选择，可以检查没有 JSDoc 的函数。无需为每次读取写前提，也无需写 `@prove r => true`。建议命令如下。

```sh
ts2lean safety --project tsconfig.json --file src/page.ts --check nullSafety,resourceLifecycle
ts2lean safety --project examples/tsconfig.json --file examples/ownership.ts --check heapReachability,capacity --target-object item --max-live 1
```

按文件选择顶层函数及模块初始化，追踪实际依赖、闭包和回调。生命周期目标还要指定 owner（如页面实例）、结束事件及外部 API 模型。缺少这些信息时明确列出未覆盖目标。未选择的性质不计入通过数。业务命令 `check` 的契约选择规则保持原样。

| kind | 证明范围 | 需要的证据 |
|---|---|---|
| `nullSafety` | 所有可达执行前缀都不发生空值解引用 | 输入域、分支条件、值来源及修改历史 |
| `resourceLifecycle` | 每个 owner 退出时都已履行清理或移交责任，过程中无非法句柄操作 | API 语义、句柄身份、所有权、控制流和退出事件 |
| `heapReachability` | 到达指定检查点时，指定对象从所有建模的强引用根不可达 | 对象身份、根集合、强引用边及生命周期边界 |
| `capacity` | 在每个指定观察点，某项度量始终不超过约定上界 | 计数或字节度量、初始状态、每次状态转移保持上界的证明 |

安全检查默认使用声明并在报告中列明的入口值域。已选契约的前提需验证有定义、可满足，调用者另证前提。仅证明带前提的函数不能推出所有实际入口都安全。来自网络、JS 或第三方的值需要运行时校验、实现证明或报告中显式列出的假设。类型断言不能缩小运行时值域。

## 空值安全

```ts
type User = { id: bigint } | null | undefined
function asserted(u: User) { return u!.id }
function guarded(u: User) { return u == null ? 0n : u.id }
```

在 TS 7.0.2 的 `--strict --noUncheckedIndexedAccess --target es2022` 下，两者均通过静态检查。Node 运行中，传入 `null` 和 `undefined` 时，前者均抛出 `TypeError`，后者均返回 `0n`。传入 `{id: 42n}` 均返回 `42n`。示例值域只含普通数据对象和两种空值。

为每个实际执行的解引用生成以下义务，其中状态取在操作数求值之后，v 是已经求出的接收值，不重复求值。

```text
∀ input state v, Allowed(input) ∧ ReachesDeref(input, site, state, v)
                 → v ≠ null ∧ v ≠ undefined
```

- `!` 会被擦除，单独的 `return u!` 不会触发解引用。若要保证返回非空，可另写 `@prove r => r != null`。调用值可调用、索引有效和字段存在也都是独立性质。
- 读取普通空数组的 `xs[0]` 通常得到 `undefined`。继续访问 `xs[0].id` 才会因该值出错。按 JS 规则保留空洞、原型、可选字段和 `?.`、`??` 短路。对 `u?.profile.name`，当 u 存在时仍需验证 profile。
- 覆盖读写、调用、解构和回调。检查后发生别名写入、getter、外部调用或 `await` 时，根据可能写入的绑定与堆位置更新事实。未知影响无法保守建模时报告未支持。
- 即便错误被 catch 捕获，也违反“从未发生空值解引用”。只检查正常返回值会遗漏此类错误。无限运行中的每个有限前缀也要安全，业务全正确性另证终止。
- 不论 `strictNullChecks` 如何设置都保留两种空值。JS 层结论不覆盖原生库指针、FFI 或编译器生成的机器码。

## 资源生命周期

```ts
function run(page: Page) {
  const off = bus.subscribe(() => page.refresh())
  try {
    work()
  } finally {
    off()
  }
}
```

假定订阅成功时产生新句柄，失败时不注册，work 为同步操作且不改动订阅，off 同步成功并移除对应监听器。在这些条件下，无论 work 返回还是抛错，退出后订阅集合恢复原状。将 off 移至 try 外并去掉 finally，work 抛错即能绕过清理。若只为页面存活期间订阅，应在页面卸载边界检查，不能要求注册函数返回前立刻取消。

项目中的 API 模型按解析后的符号及版本匹配，记录获取成功和失败效果、释放方法与身份、是否幂等、回调保存与移除、所有权移交及取消规则。每次成功获取分配独立身份，别名共享同一身份。按路径追踪取得、使用、释放、转移及逃逸。检查错误句柄、禁止的重复释放、释放后使用、未授权逃逸及退出时未履行的责任。对合法移交继续跟踪新 owner。

异常、提前返回、清理自身抛错、取消和在途回调均需覆盖。只证明退出时无欠账，仍允许永不退出的执行一直持有资源。声称“最终必释放”还需单独证明进展，例如卸载必发生、任务最终被调度、清理最终完成。报告检查点是否可达，禁止用不可达出口冒充实际清理。

## 堆对象保留与容量

即使 off 成功，模块级缓存也可能通过另一条路径留住页面。以页面卸载完成、局部调用栈已退出为检查点，示例只考虑以下两条强引用路径。

```text
事件总线 → 监听器闭包 → 页面
全局缓存 → 页面
```

以根集合为起点对强引用边取传递闭包。在这个模型中，页面可达当且仅当订阅仍有效或缓存仍持有页面。仅存在循环引用不构成泄漏。只有约定页面此时应不可达，保留路径才构成反例。一般情况还要包含模块绑定、活动栈、词法 cell、其他闭包、宿主注册表及排队任务。保守近似得到的可疑路径应先检查能否实际执行。根来源未知时不能给出无条件结论。

对长生命周期缓存，可用归纳证明初始大小不超过 K，且每个允许的插入、替换、淘汰操作均保持上界。条目数有界仍允许单项数据无限增长。需要字节上界时应单独建模对象大小及共享引用。不可达意味着在所声明的模型中可回收，无法推断 GC 的实际执行时机或进程 RSS 下降。

## 生成、报告与验收

安全目标使用独立的 `ts2lean.safety/1` 草案。输入包含 `entry`、`kind`、`model`、`assumptions`、`checkpoint` 和带源位置的控制流与效果，按需补充 `roots`、`targets`、`owner`、`metric` 和 `limit`。缓存键覆盖这些字段和外部模型版本。不要把无后置谓词的安全目标伪装成业务 IR 的非空 `prove` 列表。

每个入口、性质与检查点单独报告，复用主方案的状态、诊断和退出码约定。结果包含模型版本、假设、源位置、覆盖范围及定理名。反例附经校验的输入与分支、资源事件序列或可达路径。仅有潜在告警不能标为 `counterexample`。未建模为 `unsupported`，已建模但证明未完成为 `unknown`。空目标、未覆盖路径和有限展开耗尽均不得通过。只有模型中的义务全部证明、源路径覆盖及翻译依据满足要求，才能在该范围内报告 `verified`。

参考 TSNative 的 `formal/Memory.lean`（堆和显式根）、`formal/Resources.lean`（有限事件轨迹）、`formal/Ownership.lean`（别名和生命周期）及 `scripts/agent/memory.mjs`（受限源码模式）。不能直接从这些定理推出任意 TS 项目的安全性。

从 ts2lean 根目录复查手写模型。

```sh
../TSNative/.verification/lean/bin/lean -DwarningAsError=true formal/SafetyExamples.lean
```

Lean 4.33.1 检查五个定理。前两个刻画空值保护及断言失败条件，中间两个验证清理与异常遗漏，最后一个刻画双根保留。模型用 Option 的 none 代表解引用故障，句柄列表表示一个同步 owner 的订阅状态，引用图固定为以上两条路径。未包含通用 TS 求值器、异步调度、容量归纳或 TS 到 Lean 的语义保持证明。
