# defineRules 技术方案与 Lean 验证

**状态**　当前源码已实现首版，实际接口和限制见[使用指南](rules.md)。[本地双包验收](#8-tsnative-四条扩展的本地验收)覆盖四条扩展。下文保留目标设计及原型验证记录。尚未实现的目标包括完整效果等价、TSNative 全部领域模型和自动迁移证明。

## 1. 结论与决策

TSNative 可以把“零业务侧 Lean 拼接”作为迁移目标。四条扩展均通过规则接口提交。对每个拟替换的检查，先回答三个可以独立测试的问题。

1. 规则看得到做判断所需的全部信息吗？例如只保留获取次数和释放次数，无法知道释放的是哪个句柄。
2. 从源程序到模型的每个操作能否证明保持所需观察？例如把 React 风格批处理当作即时写入，需要额外证明二者在目标性质上的等价性。
3. 生成的目标能否由 Lean 核验？表达能力、程序终止性和自动证明成功率是三件事。

**关键判据已由 Lean 证明。** 给定抽取函数 `π : S → T` 和源性质 `P : S → Prop`，存在一个只看抽取结果且完全正确的分类性质 Q，当且仅当

```text
∀ s₁ s₂, π(s₁) = π(s₂) → (P(s₁) ↔ P(s₂))
```

见 [factors_iff](../formal/RuleKernel.lean)。必要性来自等值替换。充分性的构造是令 Q(t) 表示存在一个映射到 t 且满足 P 的源对象。这里的存在性属于逻辑层，构造不保证 Q 在有限 DSL 中可写或可判定。工程中要交付能执行或能核验的具体 Q。若只要可靠的单向保证，可以保守地返回 unknown，但不能把信息损失当作 verified。

因此，**不存在一个有损固定投影可以精确覆盖所有能区分被合并状态的性质**。如果要对任意源谓词都满足这个判据，投影必须单射（Lean 定理 `all_predicates_iff_injective`），取 P(s) 为 s 与某个给定对象相等即可看出。只针对具体业务时，可以按性质决定需要保留的观察。

## 2. 面向业务的接口

将常用写法编译为同一个声明文件。声明中只出现符号引用、类型、来源和规则组合。规则模型用受支持的 TS 纯函数定义。扫描器只读取声明 AST，不加载项目 JS。Node API 也可直接接收相同 JSON。扩展 ID 采用包名加版本，规则 ID 在扩展内唯一。

```ts
// API 提案。ref 解析目标模块的实际导出，避免用函数名字符串猜测身份。
export default defineRules({
  id: 'shop.orders',
  apiVersion: 1,
  rules: [
    contract({
      id: 'remaining',
      target: ref('./orders.ts', 'remaining'),
      requires: ref('./spec.ts', 'validRequest'),
      ensures: [
        ref('./spec.ts', 'nonnegative'),
        ref('./spec.ts', 'exactRemainder'),
      ],
    }),
    machine({
      id: 'order',
      init: ref('./orders.ts', 'empty'),
      step: ref('./orders.ts', 'transition'),
      invariant: ref('./spec.ts', 'validOrder'),
      stepEnsures: [ref('./spec.ts', 'cancellationIsFinal')],
    }),
    equivalent({
      id: 'render',
      source: ref('./spec.ts', 'full'),
      target: ref('./render.ts', 'incremental'),
      requires: ref('./spec.ts', 'completeChanges'),
      observe: 'result-and-effects',
    }),
  ],
})
```

普通业务只写 TS 函数。以下约定用元组保留参数顺序。前提接收原始参数，后置条件接收原始参数再加返回值，转移性质接收旧状态、事件及新状态。规则检查器应验证参数个数、实参可赋值性、返回类型和纯度。拒绝 any、未解析重载、外部副作用以及不透明的类型断言。缺少 requires 使用 true，空结论拒绝。已有 JSDoc 与外部规则分别保留，不允许覆盖或暗中加强原前提。

```ts
export function validRequest(stock: bigint, qty: bigint) {
  return stock >= 0n && qty >= 0n
}
export function nonnegative(stock: bigint, qty: bigint, left: bigint) {
  return left >= 0n
}
export function exactRemainder(stock: bigint, qty: bigint, left: bigint) {
  return left === (qty > stock ? 0n : stock - qty)
}
```

框架只需增加声明式映射。例如下面给出受支持的同步状态模型。这里特意声明调度方式，实际宿主若有批量提交、陈旧快照或重入，必须选择相应语义并提供证据。

```ts
defineRules({
  id: 'anseronui.pages',
  apiVersion: 1,
  mappings: [
    stateHook({
      symbol: ref('@anseronui/ui', 'useState'),
      initialArg: 0, valueSlot: 0, setterSlot: 1,
      update: 'functional-or-value', scheduling: 'serial',
    }),
    eventProperty({
      component: ref('@anseronui/ui', 'Button'),
      prop: 'onClick', payload: 'none',
    }),
  ],
  rules: [pageInvariant({
    id: 'quantity', target: ref('./page.tsx', 'Quantity'),
    predicate: ref('./spec.ts', 'quantityInRange'),
  })],
})
```

对框架作者，映射回答哪些源码节点提供值、身份、作用域和顺序。对新领域，模型描述一次操作的含义。对业务作者，性质规定应满足什么。禁止在可认证配置中插入任意 Lean、JS 回调或重写过的表达式文本。需要命令式适配器时，明确记录它为受信任的输入提取器，必须有独立的实现关联证明才能提升保证等级。

## 3. 实现分层与数据流

| 阶段 | 建议落点 | 输入与输出 | 必须拒绝的情况 |
|---|---|---|---|
| 加载清单 | 新增 src/rules/schema.ts | 数据声明 → 规范化 ID、版本、引用表 | 未知字段、循环依赖、重复 ID、空规则 |
| 绑定源码 | 复用 compiler/project.ts 和 TS checker | 模块导出 → 声明身份、实际参数、文件位置、快照摘要 | 同名误匹配、歧义、未解析别名、规则零匹配 |
| 提取语义 | 新增 src/rules/lower.ts | 带类型 AST → 表达式、事件、资源、观察结果 | 未支持分支、隐式副作用、遗漏 throw 或取消 |
| 类型与效果检查 | 复用 src/core/program.ts 的 Term/Sort，增加受控构造器 | 规范化输入 → 封闭、带类型和作用域的 CoreIR | 未绑定变量、混合整数语义、错误句柄、跨域引用 |
| 构建规则 | 新增 src/rules/obligations.ts | 业务构造器 → 一组带 ID 的公式、可满足性目标及依赖 | 隐藏前提、对同一见证错误拆分、引理依赖环 |
| 证明和转换 | 复用 src/certificate-lean.ts、src/lean.ts | 源解释器、目标定义、局部对应证明、公式 → Lean 模块 | 未证明的映射、未完成的义务、未授权公理 |
| 合并与覆盖 | 复用 src/composition.ts、src/index.ts | 清单 + 本次证书 → 规则级报告及迁移报告 | 缺漏、过期模块、弱化结论、仅生成未证明 |

建议入口为 `verify({ command: 'certify', rules: [...] })` 及 `ts2lean certify --rules rules.json`。显式选择清单，旧生成回调已移除。首版只允许显式路径，纯数据可随包发布。命令行的 JSON 清单为唯一规范格式，TS 声明式写法是语法糖。

### 3.1 稳定的中间表示

保持公共接口小，内部用版本化数据表示。不要直接暴露目前包含 Lean 文本、变量名和内部策略的 Term。推荐四个表。

- **Symbol** 记录 tsconfig、模块、导出、声明起止位置、文件摘要、实例化类型和依赖。位置用于定位，身份由符号解析决定。
- **Node** 记录操作码、输入节点、结果类型、分支、绑定深度、可能效果以及原始节点位置。保留 JS 的先后求值、短路、抛错、finally 和对象身份。反序列化后重新检查类型与作用域。
- **Rule** 记录规则 ID、目标 ID、输入域、原子表达式、合取、析取、受保护条件、全称和存在量词。绑定使用局部索引与显式类型。Lean 原型的量词是数学函数族，工程前端还需要有限、可序列化的绑定语法和替换正确性证明。
- **Obligation** 记录目标 ID、来源、前提、结论、观察类型、依赖引理、模型版本、证明名和核验状态。稳定 ID 可以采用“扩展 ID / 规则 ID / 目标符号 / 性质 ID / 义务种类”。数组序号仅用于显示。

按文件固定快照，提交证书时重查摘要。缓存键还要包含工具链、模型选项、依赖摘要、验证器版本及标准库版本。哈希只检测漂移。不要把相同哈希当成语义等价证明。

### 3.2 三种保证等级

| 结果范围 | 最少证据 | 可对外声明 |
|---|---|---|
| 模型 | 规则生成的定理通过 Lean | 指定数学模型满足性质 |
| 规范化程序 | 模型证据 + 每个受支持节点的翻译证明 + 实际结果绑定 | 规范化的源解释器执行满足合同 |
| 生产行为 | 规范化证据 + 生产提取与运行时语义的对应证据 | 仅在证据覆盖的语言、宿主和输入域内声明 |

前端解析、符号绑定和 AST 提取仍受信任时，报告必须明示。TSNative 的原生锚点只能支持源码片段顺序与抽象契约的联合陈述，不能升级为 Swift、Kotlin 或 C 控制流证明。

## 4. Lean 如何保证组合正确

[RuleKernel.lean](../formal/RuleKernel.lean) 提供可直接执行的设计模型。核心只需要六个公式构造器。每个原子返回 Option Bool。失败、真和假相互区分。

| 构造 | 源语义 | 证明义务 |
|---|---|---|
| test a | 求值为 some true | a 有定义且值为真 |
| both p q | p 与 q 都成立 | 两者都证明，可拆顶层 |
| either p q | 至少一个逻辑性质成立 | 证明析取，保留与量词的相对位置 |
| guarded a p | a 必须成功求值，为真时要求 p | 定义性与条件证明 |
| every | 对每个绑定值成立 | 在同一绑定上下文中证明 |
| witness | 存在一个满足要求的值 | 提供共同见证，不能拆开存在量词内部的合取 |

逻辑析取允许一个成功分支独立提供证据。它与 JS 有求值顺序的 `||` 不同，后者作为表达式由源解释器处理。顶层契约还要求至少存在一个合法输入，且所有输入上的前提求值均有定义。普通 guarded 可用于分支，不能代替顶层契约的可满足性检查。

### 4.1 响应“所有 case”的全称定理

```text
局部对应   ∀ a, evalIR(lowerAtom(a)) = evalSource(a)
原子后端   ∀ a v, evalIR(a) = some v ↔ defined(a) ∧ value(a) = v
──────────────────────────────────────────────────────────
对任意规则 r
所有 splitGoals(lower(r)) 的 VC 成立 ↔ 源规则 r 成立
```

Lean 中的 `lower_correct`、`vc_correct`、`batch_correct` 和 `pipeline` 通过结构归纳和定理组合实现该结论。它对任意嵌套和原子类型成立，前提是提供原子对应证明。双向等价描述数学命题的真值，不保证策略一定能找到证明。TS 前端若漏掉某个源操作，它甚至不会出现在规则树中，必须单独检查覆盖。

`simulation` 证明初始关联和逐事件关联可以推广到任意有限事件序列。`history` 再结合目标模型不变量和性质回推，得到源执行结果的安全性质。当前原型使用总的确定性 step，两个模型消费同一事件序列。对异常、拒绝和取消须显式编码结果。对非确定性系统还需证明每个源转移都有对应目标转移，不能只挑一条成功路径。无限执行的公平性和最终完成需要独立的活性证明。

### 4.2 真实 TS 翻译链

脚本对 [algebra.ts](../examples/certify/algebra.ts) 调用当前 certify。随后导入本次构建的 F1.olean，将 twice 的前提、实际函数体和两条后置条件接入 [Certificate.lean.in](../formal/rules/Certificate.lean.in)。

- typed_batch 用 TsCert.compile_correct 具体化原子后端。
- verified 把两个测试绑定到源解释器执行的结果，复用真实翻译与规格定理。
- intended 独立要求对所有 x ≥ 0，执行成功且返回 y ≥ x 和 y = x + x。
- guard_failure 证明失败的守卫不能冒充 false。
- local_link 对三个观察分别建立对应。end_to_end 实例化通用 pipeline。
- 负例把独立解释中的 x ≥ 0 改为 x > 0，保持 TS 产物不变。Lean 在 eligible 分支拒绝局部对应。边界输入是 0。

这是一个手写接合证明原型。还没有基于任意 defineRules 配置自动生成 local_link，也没有形式化证明 TS 编译器本身。原型固定示例的模块名与定理名，示例排序或证书命名变化会触发复核。

### 4.3 可验证的失败边界

| Lean 定理 | 对实现的约束 |
|---|---|
| lost_handle、erased_identity_impossible | 保留释放对象身份。只保留获取 ID 不能区分 release(0) 和 release(1) |
| no_split_witness | x = 0 与 x = 1 各自有见证，无法共用同一个见证 |
| bounded_miss | 任意上限 N 都存在在 0..N 成立而 N+1 失败的性质。展开需要另外证明不会越界 |
| needs_strengthening | 从 0 开始永远停在 0，其他状态跳到 2。性质 n ≤ 1 在可达集为真，却无法从 n = 1 保持。可补强为 n = 0 |
| count_is_not_coverage | [0,1] 与 [0,2] 都无重复且等长，后者可以漏掉唯一错误 |
| zero_projection_impossible | 合并 JS 正负零后无法实现区分它们的 SameValue。需要保留位模式或拒绝此规则 |
| missing_cancel_observation | 正常策略和缺少取消清理的策略在完成路径上相同，取消路径上不同 |
| diagonal | 若程序语言可表达对总判定器取反的对角程序，则该判定器无法对所有自应用停机问题给出正确布尔结论 |

脚本还重验 [ContractUniversality.lean](../formal/ContractUniversality.lean) 的 9 条既有审计目标。这个文件证明一个理想化 bigint 尾递归核心可以模拟确定性二进制图灵机。它没有把机器编码接入当前 TypeScript 前端。diagonal 的可表达性假设是显式条件，两个结果没有合成“任意 TypeScript 都能翻译或证明”的定理。

## 5. TSNative 全量清单和本轮证据

**后续本地集成**　[双包验收脚本](../scripts/check-anseronui.mjs) 用两个未发布的本地安装包检查四条路径，具体调用和边界见[规则指南](rules.md)。原文件上的 invoice 由 symbolic 模式直接处理。框架适配的状态机使用显式初始化函数。TSX lowering、资源轨迹和已有框架库使用 model 模式。框架既有库仍是受信任输入。新的声明式入口与逐条独立迁移 236 个定理需要分开验收。下表保留原型阶段的覆盖分析。

**首版直接验证的业务实例**　运行带 `--tsnative` 的脚本会用公开的 `defineRules` 接口绑定 TSNative 的 `scripts/testing/fixtures/business/pricing.ts#subtotal`。数量和单价均为 [0, 100] 内的安全整数时，Lean 核验乘法安全和小计属于 [0, 10000]。将临时副本改为 `units * price + 1` 后，原规则返回 `unknown`，没有可采信的证书。两个报告分别由 `summary.json` 的 `pricing.original` 和 `pricing.mutation` 指向。此实例覆盖单行小计，三行发票的数组遍历和累计仍需要单独证明。

[基线清单](../formal/rules/tsnative-baseline.json) 固定了框架生成单元的 SHA-256 和有序的 236 个定理名称。读取可信的 TSNative checkout 后脚本先运行其 frameworkProof，包含回放一致性和原生锚点检查，然后对照快照，在同一个 Lean 单元中核验旧定理、规则核心定理以及 [10 条领域衔接定理](../formal/rules/TSNative.lean.in)。以下各行是覆盖分析，**尚未给任何一组签发“已完成迁移”证书**。

| 现有组 | 条数 | 本轮新增证据 | 完全迁移所需补充 |
|---|---:|---|---|
| Replay | 56 | 协议投影使用生产判断对应定理，列表检索使用 Replay.search | 每个判断的 TS 符号、上下文、求值顺序映射 |
| Protocol | 15 | projected_protocol 对任意有限事件序列保持 safe | Wire 重置、代际、分块重放及消息校验假设 |
| Safety | 31 | 复用 eventAgreement 把单步结果提升到任意历史 | Module 删除与回调顺序、Hooks 槽位与清理上界 |
| Layout | 8 | layout_equivalent 在两套 Blocks 表示和足够位宽下推出相同搜索结果 | 构建、更新、位宽和定点值的实现关联 |
| JS | 22 | zero_projection_impossible 给出合并正负零的反例 | 区分 SameValue、严格相等、堆身份、描述符、原型和清扫 |
| Ownership | 20 | lifetime_projection 证明带身份的轨迹足以判定最终为空 | Ref、集合、异步恢复、转移和多轮作用域归纳 |
| Resources | 8 | erased_identity_impossible 在实际资源模型中排除丢弃释放编号的设计 | 全部出口、异常路径和别名提取 |
| Jobs | 35 | settled 使用 stableTurn 证明已结算值对任意有限事件序列保持 | 重入、队列优先级、共享内存语义和交错范围 |
| Dirty | 21 | discovery_projection 证明 discover 输出足以判定可达性 | 依赖收集完整性、拓扑变化和队列排空假设 |
| Business | 3 | invoice 复用 product 证明三项金额的区间 | 通用引理实例化、可满足性与每一步整数安全义务 |
| Translation | 6 | compiler_projection 证明编译产物保留解释结果上的任意逻辑性质 | 独立解码真实产物、动态字段的状态与异常顺序 |
| Native | 11 | missing_cancel_observation 给出请求完成和取消不能合并的证据 | 继续保留宿主锚点、缓冲区转移和成功调用假设 |

每个桥接都给出具体的数学结论。它们复用 TSNative 已有的 Lean 定义和部分引理，不构成 236 个自动转换实例。原项目的应用证明、资源正反例和平台测试应独立验收，本脚本未重跑这些套件。

### 四条扩展的替换顺序

1. **interval**。将 Business.product 作为带符号整数区间引理迁入受审计的数学库。对乘法节点从上下文证明两侧上下界，再用四个端点导出界。保留既有前提可满足性、溢出、索引及每条后置条件。禁止直接编辑生成文件或根据求解失败增加前提。
2. **application**。把旧 @domain、@length、@initial 和页面提取转换成规则声明。保留 event 编号、payload 和快照。TSX 按四种模式对照源树和独立解码的指令，单独证明动态表达式的状态及异常顺序。现有 verifyLowering 只覆盖其中一部分。
3. **ownership**。模型区分作用域实例、获取点、句柄、所有者和别名。跟踪正常返回、异常、清理、取消、销毁后恢复。分别生成退出为空、峰值、根可达性、所有权转移义务。遗漏可达路径应导致严格模式失败。证明违规轨迹成功时业务状态仍为 counterexample。
4. **framework**。从 protocol 和 jobs 的单步保持开始。先并行运行旧模型、新前端与独立规格，再迁移图、堆和编译器模型。允许通用领域库长期保留 Lean 实现。只有在模型假设和证据全部对齐后，TSNative 才能删掉该路径上的调用。

## 6. 迁移门禁

[RuleKernel.migration](../formal/RuleKernel.lean) 将一个旧目标 k 对应到一组新目标 uses(k)。对每个旧输入 x，必须满足下面的条件。

1. uses(k) 非空，且每一条都已核验。必验清单由旧规格独立产生。
2. oldPre(k,x) 蕴含每条对应的 newPre(j,x)。这个方向防止提高门槛。
3. 在 oldPre(k,x) 下，全部 newPost(j,x) 一起蕴含 oldPost(k,x)。这个方向防止削弱结论。
4. 每条已核验的新目标都有 newPre → newPost 的证明。

该定理推出全部旧目标成立。前置和后置要求在同一输入类型上表述。不同表示先用关联关系和模拟定理对齐。实际迁移还需源级身份、非空域、依赖闭包、证据级别和假设变化检查。禁止把旧目标本身作为新规则的引理绕过迁移，CI 应拒绝未经批准的旧证书依赖。当前衔接实验有意复用旧定理来检验建模可行性，因此不能通过这个最终独立性门禁。

建议报告结构如下，字段属于设计稿。

```json
{
  "id": "anseronui.protocol/ack",
  "source": {"symbol": "projectEvent", "snapshot": "..."},
  "scope": "normalized",
  "rules": ["ack.gate", "ack.stale"],
  "observations": ["generation", "pending", "host", "core", "published"],
  "requiredEvidence": ["mapping", "domain", "strength", "history"],
  "missingEvidence": ["mapping"],
  "proofStatus": "verified",
  "migrationStatus": "incomplete"
}
```

报告区分定理通过、业务检查结果与迁移完成。证明失败或超时是 unknown。已验证的违规见证才能标 counterexample。过强的不变量、不可达状态上的反例和展开限额不能直接报告线上缺陷。空域、零匹配、缺失证据和 unsupported 都阻止完整迁移。

在 TSNative 的完整迁移 CI 中还要重跑原有 91 个应用证明条目、14 个错误业务版本、15 个结构化示例、资源正反例和 24 + 12 个观察点。保留反转 ACK、操作数交换、参数个数改变、错误后置条件、算术溢出、取消遗漏和未支持调用等变异。观察点用于回归，不能代替全称证明。历史数量只是对照数据，必须以当前检出的清单为准。

## 7. 复现与验收

在 TSLean 仓库根目录执行，要求 Node.js 24+、已安装项目依赖和 Lean 4.33.1。若 Lean 已在 PATH 上可以省略 export。

```sh
export TS2LEAN_LEAN="$PWD/../TSNative/.verification/lean/bin/lean"
npm run build
node scripts/check-rule-design.mjs
node scripts/check-rule-design.mjs --tsnative ../TSNative
node scripts/check-anseronui.mjs ../TSNative
```

第三条命令会本地打包两个仓库并在临时项目安装，核对实际依赖解析和归档完整性，再执行 CLI 正反例。需要 npm 依赖和 Lean，不发布包。

第一条脚本命令不需要 TSNative 源码。第二条包含第一条的工作，并额外加载指定可信仓库的 JS 和 Lean 代码。检查结果位于输出目录 .work/rules/check-*/。summary.json 指向原始证书和扩展报告，Demo.lean 和 WrongGuard.lean 分别是正负例。负例预期检查失败，其恢复声明不会被采信。脚本需要正式构建产物，未修改 SDK 文件。

本次使用 ts2lean 0.2.7、TypeScript 7.0.2、Lean 4.33.1 执行，两种模式均已跑通。最终完整模式核验了 16 条规则核心定理、6 条 TS 证书衔接定理、236 条框架基线和 10 条 TSNative 衔接定理，并拒绝守卫变异。单元之间复用定理，不能把这些数字相加当作业务覆盖率。扩展产物包含 236 + 16 + 10 个目标。额外复验的计算通用性结果独立计数。

若 SDK 更新造成清单或源摘要变化，先审阅新旧定理的类型、假设和依赖。更新快照和迁移映射应同一次审阅。不要用新源码直接覆盖基线来消除失败。

## 8. TSNative 四条扩展的本地验收

在两个仓库均已安装构建依赖的情况下，从 TSLean 根目录运行 `node scripts/check-anseronui.mjs ../TSNative`。脚本分别执行两个包的 `npm pack`，再把两个归档安装到同一个空项目。它从已安装的 anseronui 解析 ts2lean，核对两个包的 `file:` 来源及完整性，使用安装后的 CLI 创建应用并运行下表用例。不会执行发布，也不会改写 SDK 的业务样本。SDK 的预打包脚本会更新构建目录。

| 扩展 | 通过条件 | SDK 仍负责的工作 |
| --- | --- | --- |
| `anseronui.framework` | 核对固定库摘要，按顺序核验基线的 236 条定理，检查 11 条原生资源契约 | 提供受信任的 Lean 领域库、生产代码锚点和回放数据 |
| `anseronui.application` | 订单样本的 14 条业务性质全部通过，包含下行的发票性质。核验 default、plain、devtools、devtools-plain 四组 TSX 转换 | 9 条业务性质使用原始源码。order、search、Quantity、capped、Snapshot 使用 SDK 适配的状态转移，须有归纳定理。SDK 还提取 TSX 源树和目标指令 |
| `anseronui.interval` | 三行发票的原始实现通过，包含 `RuleCert.product_range`。把小计改成 `units * price + 1` 后仅 invoice 失败，Lean 核验六个输入均为 100 时合计 30003 超过 30000 | 选择计价函数和标注方言。ts2lean 从源码读取长度和区间，生成乘积证明和反例 |
| `anseronui.ownership` | 两组正例分别通过 6、9 项。两组负例各有 8 条已核验的违规见证，另有 1 条循环资源流为 unsupported。严格模式必须返回失败 | 提取资源路径、别名、清理动作及可达图。提取的完整性属于可信边界 |

输出路径为 `.work/rules/packages-*/`。检查 `summary.json` 的 `passed` 和各用例的 JSON。预期失败的用例保留 `ok: false`。所有参与验收的扩展均须记录 `backend: "defineRules"`。对于资源违规，模型定理的 `verified` 表示确认证据有效，仍需检查 `rules.ok` 和应用的 `ok`。

`mixed-wide.json` 对应一个混合 TSX 文件。它同时包含两条 33 项数组契约、数值域为 [0, 10000] 的 Promise 契约和一个组件。只有将长度断言为 32 的契约应产生反例。其余两条性质及四种 TSX 编译模式都应通过，三条性质都必须指向原始源码。

还可用同一归档验证 SDK 的独立安装和升级。使用 `summary.json` 中的 `work` 目录及实际版本号构造 ts2lean 归档的绝对路径，在 TSNative 根目录运行 `TS2LEAN_TARBALL=/absolute/path/to/ts2lean.tgz npm run test:ci -- consumer`。本地报告保存在 `.verification/tests/consumer/local-release/verification.json`。它会核对两个归档的完整性，不能作为注册表依赖的发布凭据。

此处验收的是以上输入及其变异。SDK 要求提供方支持规则接口。定长数组和符号输入各自最多 64，Promise 数值域直接从标注读取。超出模型范围时报告失败，不会回退到 SDK 生成的证明。框架库本身也需继续维护。发布时先发布带新能力的 ts2lean 版本，再更新 TSNative 的精确依赖和锁文件，重新运行双包验收和 SDK 的 `npm run test:ci -- consumer`。相同版本号不能说明注册表中的包已包含本地改动。
