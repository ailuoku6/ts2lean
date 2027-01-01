# Pi 的 40 个历史缺陷

从 Pi 的 Git 历史选取 40 个不同的修复提交。每条规则在父提交与修复提交上使用相同的输入类型、前提和后置条件。**40 个旧版都出现了 Lean 核验的契约反例，40 个修复版均通过该契约。** 主检查共 80 个目标，未决、不支持、前提矛盾和无效目标均为 0。

另对其中 10 例用可读的具体输入复核，结果同向。这 10 例不重复计数。主检查和补充检查分别核对了 205 和 39 条 Lean 声明的定理名、源码与日志摘要及公理白名单。工具为 ts2lean 0.5.0、TypeScript 7.0.2、leanprover/lean4:v4.33.1。

## 如何理解结果

选样范围是本地 Pi 历史中适合独立提取的判断和计算。契约根据提交说明、上下文和可用的回归测试编写。这是针对已知缺陷的回溯验证，不能用来估计自动发现率或当前 Pi 版本的缺陷数。

[提取脚本](extract.py) 从 Git 读取指定行，核对它们分别是删除行和新增行。对分支验证是否进入，对赋值、返回值验证表达式的值。[契约源码](cases.ts) 每个函数上方都保留原行、版本和位置。[清单](cases.json) 记录输入投影、替换、常量及前提。未验证外部调用、状态是否从应用入口可达、整个调用链或 TypeScript 到 Lean 的完整翻译正确性。没有运行 Pi 测试套件。

- 只保留表达式读取的字段，将实例字段改为参数。对象或非空字符串仅被用作真假判断时可用布尔值表示。修复新引入的状态在旧版也作为输入，旧表达式不读取它。数字按安全整数解释，数组按长度建模，字符串按 UTF-16 建模。
- 第 14、29、33、39 项保留源码中的隐式真假判断或 `typeof` 判断。第 32 项的管道内容经过 trim，空输入为 undefined。第 33 项有效 token 名非空，文末为 undefined。
- 第 35 项使用是否存在断行点和回退后的剩余列宽，覆盖局部比较，不建模分词或扫描过程。补充输入取自原回归测试，剩余 186 列加宽度 2 的“你”超过 187 列。
- 全部输入和原始见证见[主报告](.ts2lean/runs/run-UATfZp/report.json)。自动搜索可能选取空串、控制字符或大整数，它们未必能直接作为真实路径或 ID。带星号的行改列[补充检查](.ts2lean/runs/run-QBohdU/report.json)中单独核验的具体输入，见[补充源码](examples.ts)。其他行省略了冗余类型标签和字符串长度，数字字符串沿用报告格式。

## 逐项结果

每行的旧版均为 `counterexample`，新版均为 `verified`。提交链接指向本次修复，证明列链接到本次主检查的 Lean 文件。

| 序号 | 修复提交 | 检查的局部规则 | 触发输入 | 证明 |
|---|---|---|---|---|
| 01 | [46185cb204](https://github.com/earendil-works/pi/commit/46185cb204f7d5da6a08c1ec83bbc02d31f7ca24) | 到期时间已到或已过去的链接不能再次设置定时器 | `{"now": "0", "expiresAt": "0", "next": "1"}` | [旧](.ts2lean/runs/run-UATfZp/F0.lean) / [新](.ts2lean/runs/run-UATfZp/F1.lean) |
| 02 | [46f071c22c](https://github.com/earendil-works/pi/commit/46f071c22c33d67ce3f203059beb4a14be6f6a46) | 尚未开始监听就退出的进程不能按主动重启处理 | `{"ended.code": "75", "ended.listened": false}` | [旧](.ts2lean/runs/run-UATfZp/F2.lean) / [新](.ts2lean/runs/run-UATfZp/F3.lean) |
| 03 | [9ea18e639e](https://github.com/earendil-works/pi/commit/9ea18e639e85f561f59f4fe8576489c8733df152) | 仅有权限判定变化时也应刷新预览 | `{"pending.presence": false, "pending.labels.size": "0", "pending.renamed.size": "0", "pending.judged.size": "1"}` | [旧](.ts2lean/runs/run-UATfZp/F4.lean) / [新](.ts2lean/runs/run-UATfZp/F5.lean) |
| 04★ | [b0b87a42b4](https://github.com/earendil-works/pi/commit/b0b87a42b40b2fe520d44991348bbf078c987315) | 插件改名后即使根目录和实际路径相同也不能视作同一插件 | `{"a": {"plugin": "alpha", "root": "/plugins", "dir": "/real"}, "b": {"plugin": "beta", "root": "/plugins", "dir": "/real"}}` | [旧](.ts2lean/runs/run-UATfZp/F6.lean) / [新](.ts2lean/runs/run-UATfZp/F7.lean) |
| 05 | [1dadc97f38](https://github.com/earendil-works/pi/commit/1dadc97f38a51042fd9844e826cc41f4dc8b4be4) | 握手完成前不能因静默而断开 | `{"ready": false, "elapsed": "30001"}` | [旧](.ts2lean/runs/run-UATfZp/F8.lean) / [新](.ts2lean/runs/run-UATfZp/F9.lean) |
| 06★ | [1f285c9fdd](https://github.com/earendil-works/pi/commit/1f285c9fdd1894591b45be07e12585fde3fac689) | 缓存命中要求目录和摘要都相同 | `{"entry": {"digest": "same-build", "dir": "/new"}, "loaded": {"digest": "same-build", "dir": "/old"}}` | [旧](.ts2lean/runs/run-UATfZp/F10.lean) / [新](.ts2lean/runs/run-UATfZp/F11.lean) |
| 07★ | [12a7ca7ee5](https://github.com/earendil-works/pi/commit/12a7ca7ee5ac9bf84915b47ca97ab3f0c8bfa59f) | 选中当前叶子但将跳到父节点时，不能跳过导航 | `{"targetId": "user-2", "oldLeafId": "user-2", "newLeafId": "parent-1"}` | [旧](.ts2lean/runs/run-UATfZp/F12.lean) / [新](.ts2lean/runs/run-UATfZp/F13.lean) |
| 08★ | [35b9817da6](https://github.com/earendil-works/pi/commit/35b9817da662c81d68c1a9ee12305b4d72aceeac) | 替换输入内容后，光标应在新文本末尾 | `{"cursor": 0, "value": "hello"}` | [旧](.ts2lean/runs/run-UATfZp/F14.lean) / [新](.ts2lean/runs/run-UATfZp/F15.lean) |
| 09 | [0acb1c4a75](https://github.com/earendil-works/pi/commit/0acb1c4a752b75ab662153ec09d01ca33cbdbdf0) | 已暂停的排队加载不能合并新请求 | `{"joinable.queued.last": true, "joinable.turn.suspended": true}` | [旧](.ts2lean/runs/run-UATfZp/F16.lean) / [新](.ts2lean/runs/run-UATfZp/F17.lean) |
| 10★ | [f472efdc1f](https://github.com/earendil-works/pi/commit/f472efdc1f310c7340579db447ef19201c3232ea) | 已同步位置落后于日志下界时应请求完整快照 | `{"synced": 7, "outbox": {"floor": 9}}` | [旧](.ts2lean/runs/run-UATfZp/F18.lean) / [新](.ts2lean/runs/run-UATfZp/F19.lean) |
| 11★ | [96667f342a](https://github.com/earendil-works/pi/commit/96667f342a8da98ec7969caee7f920ace104436f) | 未处于引号内时，词中撇号应保留，只有参数开头的引号才开启引用 | `{"char": "'", "hasToken": true}` | [旧](.ts2lean/runs/run-UATfZp/F20.lean) / [新](.ts2lean/runs/run-UATfZp/F21.lean) |
| 12 | [8a3e163b0d](https://github.com/earendil-works/pi/commit/8a3e163b0de36568b192dd77973c89e22b62350b) | 即使尚未开始流式输出，有提示词正在预处理时也应阻止树导航 | `{"isStreaming": false, "_promptPreflightCount": "1"}` | [旧](.ts2lean/runs/run-UATfZp/F22.lean) / [新](.ts2lean/runs/run-UATfZp/F23.lean) |
| 13 | [bea67d90d1](https://github.com/earendil-works/pi/commit/bea67d90d1a74dde8852c63cac72d476013d3879) | 压缩期间不能报告会话空闲 | `{"_isAgentRunActive": false, "isCompacting": true}` | [旧](.ts2lean/runs/run-UATfZp/F24.lean) / [新](.ts2lean/runs/run-UATfZp/F25.lean) |
| 14 | [b8b873b987](https://github.com/earendil-works/pi/commit/b8b873b9872db04a938fb4357b5e8e824ddc051c) | 接口不支持 max_output_tokens 时必须省略该参数 | `{"options.maxTokens": "1", "compat.supportsMaxOutputTokens": false}` | [旧](.ts2lean/runs/run-UATfZp/F26.lean) / [新](.ts2lean/runs/run-UATfZp/F27.lean) |
| 15 | [d09576def8](https://github.com/earendil-works/pi/commit/d09576def8ccc7774acfd998c051965948c88092) | 只向已启动且与事件同一轮的监听器派发，epoch 为事件入队时的轮次 | `{"state": "started", "epoch": "0", "currentEpoch": "1"}` | [旧](.ts2lean/runs/run-UATfZp/F28.lean) / [新](.ts2lean/runs/run-UATfZp/F29.lean) |
| 16 | [d57e531f5d](https://github.com/earendil-works/pi/commit/d57e531f5dc57974e2f9ce7a618730e5358a45db) | Bedrock 已脱敏的推理块不能追加签名 | `{"delta.reasoningContent.signature": true, "thinkingBlock.redacted": true}` | [旧](.ts2lean/runs/run-UATfZp/F30.lean) / [新](.ts2lean/runs/run-UATfZp/F31.lean) |
| 17 | [11dd14f6ee](https://github.com/earendil-works/pi/commit/11dd14f6ee4a9fa12c085a7fd1f3825fcd6d9a94) | 创建失败只能清理本次占用且尚未初始化的文件 | `{"initialized": false, "reservedFile": false}` | [旧](.ts2lean/runs/run-UATfZp/F32.lean) / [新](.ts2lean/runs/run-UATfZp/F33.lean) |
| 18 | [47b5119d09](https://github.com/earendil-works/pi/commit/47b5119d09f00cb785409d53d74c4950acc7d803) | 非 nextTurn 消息明确禁止触发新轮次时，流式期间也不应投递到跟进队列 | `{"isStreaming": true, "options.triggerTurn": false}` | [旧](.ts2lean/runs/run-UATfZp/F34.lean) / [新](.ts2lean/runs/run-UATfZp/F35.lean) |
| 19 | [32850ef7c5](https://github.com/earendil-works/pi/commit/32850ef7c5edff7a6eee0214516fbb7382bf292d) | length 截止和 error 一样，不能重置溢出恢复标志 | `{"assistantMsg.stopReason": "length"}` | [旧](.ts2lean/runs/run-UATfZp/F36.lean) / [新](.ts2lean/runs/run-UATfZp/F37.lean) |
| 20 | [696a828a4d](https://github.com/earendil-works/pi/commit/696a828a4d4473ba06bb1353d5976c53f78bb43a) | 鼠标移动时即使残留选区锚点，未按下也须忽略拖选 | `{"selectionAnchor": true, "selectionPressActive": false}` | [旧](.ts2lean/runs/run-UATfZp/F38.lean) / [新](.ts2lean/runs/run-UATfZp/F39.lean) |
| 21★ | [f1ea6c0d05](https://github.com/earendil-works/pi/commit/f1ea6c0d05a5707a483268dbd42f8c60f38377ed) | 有查询时选中首行，清空查询时将原位置限制在列表范围内 | `{"query": "claude", "selectedIndex": 1, "filteredModels": {"length": 2}}` | [旧](.ts2lean/runs/run-UATfZp/F40.lean) / [新](.ts2lean/runs/run-UATfZp/F41.lean) |
| 22 | [bc41f612da](https://github.com/earendil-works/pi/commit/bc41f612da8c15c4acc5f7ab7a7178a4fe17c942) | 回找缓存标记位置时工具结果也应作为候选 | `{"message.role": "tool"}` | [旧](.ts2lean/runs/run-UATfZp/F42.lean) / [新](.ts2lean/runs/run-UATfZp/F43.lean) |
| 23 | [2e4ad6a094](https://github.com/earendil-works/pi/commit/2e4ad6a09423002f58b9a5dc2749f7db7929d0f0) | 给定正整数输出预算，Azure Responses 至少发送 16 个 token 的额度 | `{"options.maxTokens": "15"}` | [旧](.ts2lean/runs/run-UATfZp/F44.lean) / [新](.ts2lean/runs/run-UATfZp/F45.lean) |
| 24 | [5b6058c3a7](https://github.com/earendil-works/pi/commit/5b6058c3a7e9669650925683ce4c0380f652bd4d) | 覆盖层左侧只能保留完全落在边界内的字形 | `{"currentCol": "0", "beforeEnd": "1", "w": "2"}` | [旧](.ts2lean/runs/run-UATfZp/F46.lean) / [新](.ts2lean/runs/run-UATfZp/F47.lean) |
| 25 | [9ccfcd7cfc](https://github.com/earendil-works/pi/commit/9ccfcd7cfcacdf593c0b24929d1d847e6cdf6711) | 模型的 off 映射为 null 时不能发送显式 disabled | `{"options.thinkingEnabled": false, "model.thinkingLevelMap.off": "null"}` | [旧](.ts2lean/runs/run-UATfZp/F48.lean) / [新](.ts2lean/runs/run-UATfZp/F49.lean) |
| 26 | [40832d1957](https://github.com/earendil-works/pi/commit/40832d1957ab0649a484735a17f8716502879c75) | 只有模型支持且未开启推理时才发送已指定的温度 | `{"options.temperature": "0", "options.thinkingEnabled": false, "compat.supportsTemperature": false}` | [旧](.ts2lean/runs/run-UATfZp/F50.lean) / [新](.ts2lean/runs/run-UATfZp/F51.lean) |
| 27 | [4faac05419](https://github.com/earendil-works/pi/commit/4faac05419befa45e051c539e8f712b13a76758a) | DeepSeek 格式下接口不支持 reasoning_effort 时不能发送 | `{"options.reasoningEffort": true, "compat.supportsReasoningEffort": false}` | [旧](.ts2lean/runs/run-UATfZp/F52.lean) / [新](.ts2lean/runs/run-UATfZp/F53.lean) |
| 28 | [ce377fc4a1](https://github.com/earendil-works/pi/commit/ce377fc4a1ffeb36e4c1027cc0c615a073685a76) | 会话已回退到 SSE 后不得再次尝试 WebSocket | `{"transport": "auto", "websocketDisabledForSession": true}` | [旧](.ts2lean/runs/run-UATfZp/F54.lean) / [新](.ts2lean/runs/run-UATfZp/F55.lean) |
| 29 | [3e0ee69b5e](https://github.com/earendil-works/pi/commit/3e0ee69b5ead441e4669b123b2f98635fee7da30) | 工具数组存在但为空时应省略 tools | `{"context.tools.length": "0"}` | [旧](.ts2lean/runs/run-UATfZp/F56.lean) / [新](.ts2lean/runs/run-UATfZp/F57.lean) |
| 30 | [e9808b5854](https://github.com/earendil-works/pi/commit/e9808b58547925d7e87b0ecac7712850e242ed2c) | 工具报错时仍应允许 afterToolCall 覆盖结果 | `{"hookResult": true, "isError": true}` | [旧](.ts2lean/runs/run-UATfZp/F58.lean) / [新](.ts2lean/runs/run-UATfZp/F59.lean) |
| 31 | [ec4d413fc9](https://github.com/earendil-works/pi/commit/ec4d413fc973094f644c1dc0360a1d6c261ac656) | 内置提供商可以继承 API，无需自定义模型再指定 | `{"hasProviderApi": false, "hasModelApi": false, "isBuiltIn": true}` | [旧](.ts2lean/runs/run-UATfZp/F60.lean) / [新](.ts2lean/runs/run-UATfZp/F61.lean) |
| 32★ | [127547f2b3](https://github.com/earendil-works/pi/commit/127547f2b33e8f29ce0bcfbf0867fe0ebaab630f) | 非 RPC 分支收到管道输入不能把 JSON 模式改为 print | `{"stdinContent": "hello", "appMode": "json"}` | [旧](.ts2lean/runs/run-UATfZp/F62.lean) / [新](.ts2lean/runs/run-UATfZp/F63.lean) |
| 33 | [962c12444d](https://github.com/earendil-works/pi/commit/962c12444d219f196bfa4ad92e976da3b1ede25f) | 标题位于末尾或后面已有空白时不追加空行 | `{"nextTokenType": "undefined"}` | [旧](.ts2lean/runs/run-UATfZp/F64.lean) / [新](.ts2lean/runs/run-UATfZp/F65.lean) |
| 34 | [ad48b52de4](https://github.com/earendil-works/pi/commit/ad48b52de4a9b5ab3820b9539098fe5b1eef4676) | Codex 流收到 response.incomplete 也要走终止分支 | `{"type": "response.incomplete"}` | [旧](.ts2lean/runs/run-UATfZp/F66.lean) / [新](.ts2lean/runs/run-UATfZp/F67.lean) |
| 35★ | [48e4bd94ef](https://github.com/earendil-works/pi/commit/48e4bd94efe9425dc741860690f2863d35328849) | 行溢出时，只有回退后剩余内容和新字形能放下才使用上个断行点 | `{"hasBreak": true, "remainingWidth": 186, "gWidth": 2, "maxWidth": 187}` | [旧](.ts2lean/runs/run-UATfZp/F68.lean) / [新](.ts2lean/runs/run-UATfZp/F69.lean) |
| 36 | [ed4168bff4](https://github.com/earendil-works/pi/commit/ed4168bff4cf4b26bb44bdcd7db607ea0426927f) | 截断路径时尾段长度 half − 1 必须为正，避免 slice(-0) 返回整串 | `{"half": "1"}` | [旧](.ts2lean/runs/run-UATfZp/F70.lean) / [新](.ts2lean/runs/run-UATfZp/F71.lean) |
| 37 | [898a1a50ea](https://github.com/earendil-works/pi/commit/898a1a50eade1c815cff350f2d64358bfae0d457) | 首次渲染前不应因扩展消息重复重建聊天区 | `{"wasStreaming": false, "message.display": true, "hasRenderedInitialMessages": false}` | [旧](.ts2lean/runs/run-UATfZp/F72.lean) / [新](.ts2lean/runs/run-UATfZp/F73.lean) |
| 38 | [234f367d0d](https://github.com/earendil-works/pi/commit/234f367d0ddbfb6e958e986bf962e02c21d06f4c) | 开启持久化时，新建会话必须分配新文件，即使原会话已有文件 | `{"persist": true, "sessionFile": true}` | [旧](.ts2lean/runs/run-UATfZp/F74.lean) / [新](.ts2lean/runs/run-UATfZp/F75.lean) |
| 39★ | [4f757fbe23](https://github.com/earendil-works/pi/commit/4f757fbe2395f0a8c5c59c591c30a0d834dde6f2) | Google 消息仅有签名不能判为思考内容，必须显式标注 thought | `{"part": {"thought": false, "thoughtSignature": "opaque-signature"}}` | [旧](.ts2lean/runs/run-UATfZp/F76.lean) / [新](.ts2lean/runs/run-UATfZp/F77.lean) |
| 40 | [3d35e7c469](https://github.com/earendil-works/pi/commit/3d35e7c469ebfa5d13fc67785b33df3077696472) | 仅当消息列表为空时自动取消，单条消息仍能选择 | `{"messages.length": "1"}` | [旧](.ts2lean/runs/run-UATfZp/F78.lean) / [新](.ts2lean/runs/run-UATfZp/F79.lean) |

## 复现

在已安装依赖的 TSLean 仓库根目录运行以下命令。第一条生成 CLI，第二条用本机 Pi 历史重新提取，第三条先用 [coverage.mjs](coverage.mjs) 确认 80 个函数体均整块编译为 scriptc Typed IR，再调用 CLI、逐对检查状态和审计文件，并重新生成本报告。已有生成的 TS 文件时可跳过第二条。

```sh
npm run build
python3 verification/pi40/extract.py /Users/ailuoku6/source_code/pi
python3 verification/pi40/verify.py
```

复核已有产物时运行 `node verification/pi40/replay.mjs`。它禁止加载源码编译器，用 Core 独立重证两份报告中的 100 个目标，核对状态、摘要、见证及全新的 Lean 审计文件。可将独立安装的 `ts2lean-core/dist/core-api.js` 路径作为第一个参数。

直接运行 ts2lean check 会返回退出码 1，因为项目刻意包含旧版反例。核对脚本要求每一对的旧版失败原因均为 CONTRACT_FAILED 且新版通过，满足时自身退出码为 0。原始报告、IR、Lean 源文件和审计日志在本机的 `.ts2lean/runs/` 内，Git 默认忽略这些产物，重新运行会生成新的目录和链接。
