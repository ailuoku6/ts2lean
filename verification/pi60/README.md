# pi 历史缺陷回溯验证 · 60 对

**原始案例直接通过 60/60 对，未决目标 0 个。** 旧版均有违反契约的反例，修复版均通过 Lean 验证。未使用补充分组，也未更改输入类型、前提或后置条件。两次运行的 cases.ts 源文件摘要和 120 个 Core 摘要逐一相同。

| 原始案例 | 缺陷数 | 旧版契约反例 | 修复版通过 | 前后均正确 | 含未决的对数 |
|---|---:|---:|---:|---:|---:|
| 优化前 | 60 | 59 | 58 | 58 | 2 |
| 优化后 | 60 | 60 | 60 | 60 | 0 |

- [优化前数据](results.json) 的原始运行有 3 个未决目标。比较时只使用原始运行，不计历史补充结果。
- [复测报告](.ts2lean/runs/run-yhGRoG/report.json) 中，120 个函数体整块进入 scriptc Typed IR。对 120 份新生成的证明核对了 296 条 Lean 声明、允许的公理、Lean 源码与日志摘要。旧版错误通过 0 个，修复版报告反例 0 个。
- 本次复测由 Lean 搜索候选输入。每个目标的 `F<N>.solver.json` 都核对了 Core 摘要、候选类型和证明清单中的见证行。
- Node 复跑 [自动反例和独立样例](optimized.json) 时，60 个自动反例和 60 组独立输入均使旧版违反契约，修复版满足契约。
- 使用 ts2lean 0.5.0 工作区构建、TypeScript 7.0.2 和 leanprover/lean4:v4.33.1。

## 原有未决目标

**42 · 暂存插件条目已失效。** 旧版 [counterexample](.ts2lean/runs/run-yhGRoG/F82.lean)，修复版 [verified](.ts2lean/runs/run-yhGRoG/F83.lean)。保留 view.layer 的 string 类型。分支搜索同时选择字符串、可选字段标签和代次。自动反例为 `{"view":{"layer":"app","generation":"<undefined>"},"staged":{"against":{"generation":0}}}`。此时旧版漏掉失效条目。

**48 · 空 in() 不应产生索引桶。** 旧版 [counterexample](.ts2lean/runs/run-yhGRoG/F94.lean)，修复版 [verified](.ts2lean/runs/run-yhGRoG/F95.lean)。组合数范围为 1 到 32，值数量为 0 到 4,294,967,295。Lean 从原前提证明两个乘数的范围，再用四个端点乘积约束结果。最大值 137,438,953,440 小于安全整数上界 9,007,199,254,740,991。修复版在同一份证明中覆盖整个范围。

## 解释范围

这是根据已知修复挑选的局部契约回溯。原有 40 对保留相同提取表达式和契约，新增 20 对选择可独立检查的变更。每个修复提交只计一次。根据提交说明、上下文及可用的回归测试编写契约，父提交与修复提交使用同一前提和后置条件。结果不能用来估计在未知仓库中自动发现任意缺陷的概率。

[提取脚本](extract.py) 从本地 pi Git 历史读取父提交与修复提交，按补丁中的行号核对删除行和新增行。对 if 验证是否进入分支，对赋值与返回验证表达式的值。[cases.ts](cases.ts) 含原行及源码位置，[cases.json](cases.json) 含各项投影、类型、替换、前提和样例。对象仅保留读取的字段，外部状态、调用结果和集合大小作为输入，相关限制见各条说明。第 50 项将终端图像能力投影为布尔值。第 58 项固定“你好”占四列，验证光标空间判断。未运行 pi 完整应用或全套历史测试，也未证明这些状态在完整系统中均可达。

## 逐项结果

下表列出优化后原始案例的结果。提交链接指向实际修复，状态链接指向 Lean 文件。输入和输出取自 Node 对自动反例的回放。&lt;undefined&gt; 表示 JavaScript 的 undefined。

| # | 修复提交 | 局部契约 | 旧版 | 修复版 | 具体输入 | 实际输出（旧 → 新） |
|---:|---|---|---|---|---|---|
| 01 | [46185cb204](https://github.com/earendil-works/pi/commit/46185cb204f7d5da6a08c1ec83bbc02d31f7ca24) | 到期时间已到或已过去的链接不能再次设置定时器 | [counterexample](.ts2lean/runs/run-yhGRoG/F0.lean) | [verified](.ts2lean/runs/run-yhGRoG/F1.lean) | `{"now":0,"expiresAt":0,"next":1}` | `true → false` |
| 02 | [46f071c22c](https://github.com/earendil-works/pi/commit/46f071c22c33d67ce3f203059beb4a14be6f6a46) | 尚未开始监听就退出的进程不能按主动重启处理 | [counterexample](.ts2lean/runs/run-yhGRoG/F2.lean) | [verified](.ts2lean/runs/run-yhGRoG/F3.lean) | `{"ended":{"code":75,"listened":false}}` | `true → false` |
| 03 | [9ea18e639e](https://github.com/earendil-works/pi/commit/9ea18e639e85f561f59f4fe8576489c8733df152) | 仅有权限判定变化时也应刷新预览 | [counterexample](.ts2lean/runs/run-yhGRoG/F4.lean) | [verified](.ts2lean/runs/run-yhGRoG/F5.lean) | `{"pending":{"presence":false,"labels":{"size":0},"renamed":{"size":0},"judged":{"size":1}}}` | `false → true` |
| 04 | [b0b87a42b4](https://github.com/earendil-works/pi/commit/b0b87a42b40b2fe520d44991348bbf078c987315) | 插件改名后即使根目录和实际路径相同也不能视作同一插件 | [counterexample](.ts2lean/runs/run-yhGRoG/F6.lean) | [verified](.ts2lean/runs/run-yhGRoG/F7.lean) | `{"a":{"plugin":"","root":"","dir":""},"b":{"plugin":"\u0000","root":"","dir":""}}` | `true → false` |
| 05 | [1dadc97f38](https://github.com/earendil-works/pi/commit/1dadc97f38a51042fd9844e826cc41f4dc8b4be4) | 握手完成前不能因静默而断开 | [counterexample](.ts2lean/runs/run-yhGRoG/F8.lean) | [verified](.ts2lean/runs/run-yhGRoG/F9.lean) | `{"ready":false,"elapsed":30001}` | `true → false` |
| 06 | [1f285c9fdd](https://github.com/earendil-works/pi/commit/1f285c9fdd1894591b45be07e12585fde3fac689) | 缓存命中要求目录和摘要都相同 | [counterexample](.ts2lean/runs/run-yhGRoG/F10.lean) | [verified](.ts2lean/runs/run-yhGRoG/F11.lean) | `{"entry":{"digest":"","dir":""},"loaded":{"digest":"","dir":"\u0000"}}` | `true → false` |
| 07 | [12a7ca7ee5](https://github.com/earendil-works/pi/commit/12a7ca7ee5ac9bf84915b47ca97ab3f0c8bfa59f) | 选中当前叶子但将跳到父节点时，不能跳过导航 | [counterexample](.ts2lean/runs/run-yhGRoG/F12.lean) | [verified](.ts2lean/runs/run-yhGRoG/F13.lean) | `{"targetId":"","oldLeafId":"","newLeafId":"\u0000"}` | `true → false` |
| 08 | [35b9817da6](https://github.com/earendil-works/pi/commit/35b9817da662c81d68c1a9ee12305b4d72aceeac) | 替换输入内容后，光标应在新文本末尾 | [counterexample](.ts2lean/runs/run-yhGRoG/F14.lean) | [verified](.ts2lean/runs/run-yhGRoG/F15.lean) | `{"cursor":0,"value":"\u0000"}` | `0 → 1` |
| 09 | [0acb1c4a75](https://github.com/earendil-works/pi/commit/0acb1c4a752b75ab662153ec09d01ca33cbdbdf0) | 已暂停的排队加载不能合并新请求 | [counterexample](.ts2lean/runs/run-yhGRoG/F16.lean) | [verified](.ts2lean/runs/run-yhGRoG/F17.lean) | `{"joinable":{"queued":{"last":true},"turn":{"suspended":true}}}` | `true → false` |
| 10 | [f472efdc1f](https://github.com/earendil-works/pi/commit/f472efdc1f310c7340579db447ef19201c3232ea) | 已同步位置落后于日志下界时应请求完整快照 | [counterexample](.ts2lean/runs/run-yhGRoG/F18.lean) | [verified](.ts2lean/runs/run-yhGRoG/F19.lean) | `{"synced":9007199254740990,"outbox":{"floor":9007199254740991}}` | `false → true` |
| 11 | [96667f342a](https://github.com/earendil-works/pi/commit/96667f342a8da98ec7969caee7f920ace104436f) | 未处于引号内时，词中撇号应保留，只有参数开头的引号才开启引用 | [counterexample](.ts2lean/runs/run-yhGRoG/F20.lean) | [verified](.ts2lean/runs/run-yhGRoG/F21.lean) | `{"char":"\"","hasToken":true}` | `true → false` |
| 12 | [8a3e163b0d](https://github.com/earendil-works/pi/commit/8a3e163b0de36568b192dd77973c89e22b62350b) | 即使尚未开始流式输出，有提示词正在预处理时也应阻止树导航 | [counterexample](.ts2lean/runs/run-yhGRoG/F22.lean) | [verified](.ts2lean/runs/run-yhGRoG/F23.lean) | `{"isStreaming":false,"_promptPreflightCount":1}` | `false → true` |
| 13 | [bea67d90d1](https://github.com/earendil-works/pi/commit/bea67d90d1a74dde8852c63cac72d476013d3879) | 压缩期间不能报告会话空闲 | [counterexample](.ts2lean/runs/run-yhGRoG/F24.lean) | [verified](.ts2lean/runs/run-yhGRoG/F25.lean) | `{"_isAgentRunActive":false,"isCompacting":true}` | `true → false` |
| 14 | [b8b873b987](https://github.com/earendil-works/pi/commit/b8b873b9872db04a938fb4357b5e8e824ddc051c) | 接口不支持 max_output_tokens 时必须省略该参数 | [counterexample](.ts2lean/runs/run-yhGRoG/F26.lean) | [verified](.ts2lean/runs/run-yhGRoG/F27.lean) | `{"options":{"maxTokens":1},"compat":{"supportsMaxOutputTokens":false}}` | `true → false` |
| 15 | [d09576def8](https://github.com/earendil-works/pi/commit/d09576def8ccc7774acfd998c051965948c88092) | 只向已启动且与事件同一轮的监听器派发，epoch 为事件入队时的轮次 | [counterexample](.ts2lean/runs/run-yhGRoG/F28.lean) | [verified](.ts2lean/runs/run-yhGRoG/F29.lean) | `{"state":"started","epoch":0,"currentEpoch":1}` | `true → false` |
| 16 | [d57e531f5d](https://github.com/earendil-works/pi/commit/d57e531f5dc57974e2f9ce7a618730e5358a45db) | Bedrock 已脱敏的推理块不能追加签名 | [counterexample](.ts2lean/runs/run-yhGRoG/F30.lean) | [verified](.ts2lean/runs/run-yhGRoG/F31.lean) | `{"delta":{"reasoningContent":{"signature":true}},"thinkingBlock":{"redacted":true}}` | `true → false` |
| 17 | [11dd14f6ee](https://github.com/earendil-works/pi/commit/11dd14f6ee4a9fa12c085a7fd1f3825fcd6d9a94) | 创建失败只能清理本次占用且尚未初始化的文件 | [counterexample](.ts2lean/runs/run-yhGRoG/F32.lean) | [verified](.ts2lean/runs/run-yhGRoG/F33.lean) | `{"initialized":false,"reservedFile":false}` | `true → false` |
| 18 | [47b5119d09](https://github.com/earendil-works/pi/commit/47b5119d09f00cb785409d53d74c4950acc7d803) | 非 nextTurn 消息明确禁止触发新轮次时，流式期间也不应投递到跟进队列 | [counterexample](.ts2lean/runs/run-yhGRoG/F34.lean) | [verified](.ts2lean/runs/run-yhGRoG/F35.lean) | `{"isStreaming":true,"options":{"triggerTurn":false}}` | `true → false` |
| 19 | [32850ef7c5](https://github.com/earendil-works/pi/commit/32850ef7c5edff7a6eee0214516fbb7382bf292d) | length 截止和 error 一样，不能重置溢出恢复标志 | [counterexample](.ts2lean/runs/run-yhGRoG/F36.lean) | [verified](.ts2lean/runs/run-yhGRoG/F37.lean) | `{"assistantMsg":{"stopReason":"length"}}` | `true → false` |
| 20 | [696a828a4d](https://github.com/earendil-works/pi/commit/696a828a4d4473ba06bb1353d5976c53f78bb43a) | 鼠标移动时即使残留选区锚点，未按下也须忽略拖选 | [counterexample](.ts2lean/runs/run-yhGRoG/F38.lean) | [verified](.ts2lean/runs/run-yhGRoG/F39.lean) | `{"selectionAnchor":true,"selectionPressActive":false}` | `false → true` |
| 21 | [f1ea6c0d05](https://github.com/earendil-works/pi/commit/f1ea6c0d05a5707a483268dbd42f8c60f38377ed) | 有查询时选中首行，清空查询时将原位置限制在列表范围内 | [counterexample](.ts2lean/runs/run-yhGRoG/F40.lean) | [verified](.ts2lean/runs/run-yhGRoG/F41.lean) | `{"query":"\u0000","selectedIndex":1,"filteredModels":{"length":2}}` | `1 → 0` |
| 22 | [bc41f612da](https://github.com/earendil-works/pi/commit/bc41f612da8c15c4acc5f7ab7a7178a4fe17c942) | 回找缓存标记位置时工具结果也应作为候选 | [counterexample](.ts2lean/runs/run-yhGRoG/F42.lean) | [verified](.ts2lean/runs/run-yhGRoG/F43.lean) | `{"message":{"role":"tool"}}` | `false → true` |
| 23 | [2e4ad6a094](https://github.com/earendil-works/pi/commit/2e4ad6a09423002f58b9a5dc2749f7db7929d0f0) | 给定正整数输出预算，Azure Responses 至少发送 16 个 token 的额度 | [counterexample](.ts2lean/runs/run-yhGRoG/F44.lean) | [verified](.ts2lean/runs/run-yhGRoG/F45.lean) | `{"options":{"maxTokens":15}}` | `15 → 16` |
| 24 | [5b6058c3a7](https://github.com/earendil-works/pi/commit/5b6058c3a7e9669650925683ce4c0380f652bd4d) | 覆盖层左侧只能保留完全落在边界内的字形 | [counterexample](.ts2lean/runs/run-yhGRoG/F46.lean) | [verified](.ts2lean/runs/run-yhGRoG/F47.lean) | `{"currentCol":0,"beforeEnd":1,"w":2}` | `true → false` |
| 25 | [9ccfcd7cfc](https://github.com/earendil-works/pi/commit/9ccfcd7cfcacdf593c0b24929d1d847e6cdf6711) | 模型的 off 映射为 null 时不能发送显式 disabled | [counterexample](.ts2lean/runs/run-yhGRoG/F48.lean) | [verified](.ts2lean/runs/run-yhGRoG/F49.lean) | `{"options":{"thinkingEnabled":false},"model":{"thinkingLevelMap":{"off":null}}}` | `true → false` |
| 26 | [40832d1957](https://github.com/earendil-works/pi/commit/40832d1957ab0649a484735a17f8716502879c75) | 只有模型支持且未开启推理时才发送已指定的温度 | [counterexample](.ts2lean/runs/run-yhGRoG/F50.lean) | [verified](.ts2lean/runs/run-yhGRoG/F51.lean) | `{"options":{"temperature":0,"thinkingEnabled":false},"compat":{"supportsTemperature":false}}` | `true → false` |
| 27 | [4faac05419](https://github.com/earendil-works/pi/commit/4faac05419befa45e051c539e8f712b13a76758a) | DeepSeek 格式下接口不支持 reasoning_effort 时不能发送 | [counterexample](.ts2lean/runs/run-yhGRoG/F52.lean) | [verified](.ts2lean/runs/run-yhGRoG/F53.lean) | `{"options":{"reasoningEffort":true},"compat":{"supportsReasoningEffort":false}}` | `true → false` |
| 28 | [ce377fc4a1](https://github.com/earendil-works/pi/commit/ce377fc4a1ffeb36e4c1027cc0c615a073685a76) | 会话已回退到 SSE 后不得再次尝试 WebSocket | [counterexample](.ts2lean/runs/run-yhGRoG/F54.lean) | [verified](.ts2lean/runs/run-yhGRoG/F55.lean) | `{"transport":"auto","websocketDisabledForSession":true}` | `true → false` |
| 29 | [3e0ee69b5e](https://github.com/earendil-works/pi/commit/3e0ee69b5ead441e4669b123b2f98635fee7da30) | 工具数组存在但为空时应省略 tools | [counterexample](.ts2lean/runs/run-yhGRoG/F56.lean) | [verified](.ts2lean/runs/run-yhGRoG/F57.lean) | `{"context":{"tools":{"length":0}}}` | `true → false` |
| 30 | [e9808b5854](https://github.com/earendil-works/pi/commit/e9808b58547925d7e87b0ecac7712850e242ed2c) | 工具报错时仍应允许 afterToolCall 覆盖结果 | [counterexample](.ts2lean/runs/run-yhGRoG/F58.lean) | [verified](.ts2lean/runs/run-yhGRoG/F59.lean) | `{"hookResult":true,"isError":true}` | `true → false` |
| 31 | [ec4d413fc9](https://github.com/earendil-works/pi/commit/ec4d413fc973094f644c1dc0360a1d6c261ac656) | 内置提供商可以继承 API，无需自定义模型再指定 | [counterexample](.ts2lean/runs/run-yhGRoG/F60.lean) | [verified](.ts2lean/runs/run-yhGRoG/F61.lean) | `{"hasProviderApi":false,"hasModelApi":false,"isBuiltIn":true}` | `true → false` |
| 32 | [127547f2b3](https://github.com/earendil-works/pi/commit/127547f2b33e8f29ce0bcfbf0867fe0ebaab630f) | 非 RPC 分支收到管道输入不能把 JSON 模式改为 print | [counterexample](.ts2lean/runs/run-yhGRoG/F62.lean) | [verified](.ts2lean/runs/run-yhGRoG/F63.lean) | `{"stdinContent":"\u0000","appMode":"json"}` | `true → false` |
| 33 | [962c12444d](https://github.com/earendil-works/pi/commit/962c12444d219f196bfa4ad92e976da3b1ede25f) | 标题位于末尾或后面已有空白时不追加空行 | [counterexample](.ts2lean/runs/run-yhGRoG/F64.lean) | [verified](.ts2lean/runs/run-yhGRoG/F65.lean) | `{"nextTokenType":"<undefined>"}` | `true → false` |
| 34 | [ad48b52de4](https://github.com/earendil-works/pi/commit/ad48b52de4a9b5ab3820b9539098fe5b1eef4676) | Codex 流收到 response.incomplete 也要走终止分支 | [counterexample](.ts2lean/runs/run-yhGRoG/F66.lean) | [verified](.ts2lean/runs/run-yhGRoG/F67.lean) | `{"type":"response.incomplete"}` | `false → true` |
| 35 | [48e4bd94ef](https://github.com/earendil-works/pi/commit/48e4bd94efe9425dc741860690f2863d35328849) | 行溢出时，只有回退后剩余内容和新字形能放下才使用上个断行点 | [counterexample](.ts2lean/runs/run-yhGRoG/F68.lean) | [verified](.ts2lean/runs/run-yhGRoG/F69.lean) | `{"hasBreak":true,"remainingWidth":4294967295,"gWidth":4294967295,"maxWidth":4294967295}` | `true → false` |
| 36 | [ed4168bff4](https://github.com/earendil-works/pi/commit/ed4168bff4cf4b26bb44bdcd7db607ea0426927f) | 截断路径时尾段长度 half − 1 必须为正，避免 slice(-0) 返回整串 | [counterexample](.ts2lean/runs/run-yhGRoG/F70.lean) | [verified](.ts2lean/runs/run-yhGRoG/F71.lean) | `{"half":1}` | `true → false` |
| 37 | [898a1a50ea](https://github.com/earendil-works/pi/commit/898a1a50eade1c815cff350f2d64358bfae0d457) | 首次渲染前不应因扩展消息重复重建聊天区 | [counterexample](.ts2lean/runs/run-yhGRoG/F72.lean) | [verified](.ts2lean/runs/run-yhGRoG/F73.lean) | `{"wasStreaming":false,"message":{"display":true},"hasRenderedInitialMessages":false}` | `true → false` |
| 38 | [234f367d0d](https://github.com/earendil-works/pi/commit/234f367d0ddbfb6e958e986bf962e02c21d06f4c) | 开启持久化时，新建会话必须分配新文件，即使原会话已有文件 | [counterexample](.ts2lean/runs/run-yhGRoG/F74.lean) | [verified](.ts2lean/runs/run-yhGRoG/F75.lean) | `{"persist":true,"sessionFile":true}` | `false → true` |
| 39 | [4f757fbe23](https://github.com/earendil-works/pi/commit/4f757fbe2395f0a8c5c59c591c30a0d834dde6f2) | Google 消息仅有签名不能判为思考内容，必须显式标注 thought | [counterexample](.ts2lean/runs/run-yhGRoG/F76.lean) | [verified](.ts2lean/runs/run-yhGRoG/F77.lean) | `{"part":{"thought":false,"thoughtSignature":"\u0000"}}` | `true → false` |
| 40 | [3d35e7c469](https://github.com/earendil-works/pi/commit/3d35e7c469ebfa5d13fc67785b33df3077696472) | 仅当消息列表为空时自动取消，单条消息仍能选择 | [counterexample](.ts2lean/runs/run-yhGRoG/F78.lean) | [verified](.ts2lean/runs/run-yhGRoG/F79.lean) | `{"messages":{"length":1}}` | `true → false` |
| 41 | [6b50e9775b](https://github.com/earendil-works/pi/commit/6b50e9775bba20811156edf2f20aa8656ccd602b) | 文本会话结束后，即使仍有待发编辑也应提前返回 | [counterexample](.ts2lean/runs/run-yhGRoG/F80.lean) | [verified](.ts2lean/runs/run-yhGRoG/F81.lean) | `{"client":{"pending":true},"ended":true}` | `false → true` |
| 42 | [a1427d2833](https://github.com/earendil-works/pi/commit/a1427d2833f86b5c6b7e145fb53ecb2a6541201f) | 插件请求和修订号已匹配时，仍须拒绝失效的暂存代次 | [counterexample](.ts2lean/runs/run-yhGRoG/F82.lean) | [verified](.ts2lean/runs/run-yhGRoG/F83.lean) | `{"view":{"layer":"app","generation":"<undefined>"},"staged":{"against":{"generation":0}}}` | `false → true` |
| 43 | [d4259fac83](https://github.com/earendil-works/pi/commit/d4259fac83019514aab7cfb7768541d6c6859759) | 解析普通引号内的未转义回车或换行时应拒绝跨行 | [counterexample](.ts2lean/runs/run-yhGRoG/F84.lean) | [verified](.ts2lean/runs/run-yhGRoG/F85.lean) | `{"char":"\r","quote":"\""}` | `false → true` |
| 44 | [3108f2e40b](https://github.com/earendil-works/pi/commit/3108f2e40bd160986bb71fe3c60a208470c9559a) | 关闭浮层后请求刷新历史项时，stay 不得阻止刷新 | [counterexample](.ts2lean/runs/run-yhGRoG/F86.lean) | [verified](.ts2lean/runs/run-yhGRoG/F87.lean) | `{"step":"stay","renewAfterSheets":true}` | `true → false` |
| 45 | [e26790d0b0](https://github.com/earendil-works/pi/commit/e26790d0b0a701757d0604ae9dd214f7eee7218c) | 仅有 pick 查询参数时，地址也显式指定了应用 | [counterexample](.ts2lean/runs/run-yhGRoG/F88.lean) | [verified](.ts2lean/runs/run-yhGRoG/F89.lean) | `{"asked":{"app":null,"pick":"","view":null}}` | `false → true` |
| 46 | [f6f6a9520a](https://github.com/earendil-works/pi/commit/f6f6a9520a01ff36f20a3e7d411156a7d92a2e76) | 解析期间曾暂停且结束时无人持有的连接应拒绝 | [counterexample](.ts2lean/runs/run-yhGRoG/F90.lean) | [verified](.ts2lean/runs/run-yhGRoG/F91.lean) | `{"host":{"closing":false},"routed":{"suspended":false,"stoppedDuring":true,"path":{"held":false}}}` | `false → true` |
| 47 | [d2bacc9734](https://github.com/earendil-works/pi/commit/d2bacc973452d5bd6f32351dcf575cda586d1f10) | 窗口只新增行时不能跳过合并 | [counterexample](.ts2lean/runs/run-yhGRoG/F92.lean) | [verified](.ts2lean/runs/run-yhGRoG/F93.lean) | `{"leaving":{"size":0},"entering":{"size":1}}` | `true → false` |
| 48 | [cc821856d3](https://github.com/earendil-works/pi/commit/cc821856d382fa76e9127bde2fc682a3cbbefa5e) | 空 in() 不应产生索引桶 | [counterexample](.ts2lean/runs/run-yhGRoG/F94.lean) | [verified](.ts2lean/runs/run-yhGRoG/F95.lean) | `{"combinations":{"length":1},"values":{"length":0}}` | `false → true` |
| 49 | [32e62836ac](https://github.com/earendil-works/pi/commit/32e62836ac30fb31cf0035516dab526a65ac2cc0) | 链接关闭和解析失败都应在检查 owner 通知时提前排除 | [counterexample](.ts2lean/runs/run-yhGRoG/F96.lean) | [verified](.ts2lean/runs/run-yhGRoG/F97.lean) | `{"error":{"kind":"link_closed"}}` | `false → true` |
| 50 | [a276dabe57](https://github.com/earendil-works/pi/commit/a276dabe57911253350bffb93cb7d7aff6a73261) | 终端支持图像但数据缺失时不能进入图像渲染分支 | [counterexample](.ts2lean/runs/run-yhGRoG/F98.lean) | [verified](.ts2lean/runs/run-yhGRoG/F99.lean) | `{"caps":{"images":true},"data":""}` | `true → false` |
| 51 | [9841914c71](https://github.com/earendil-works/pi/commit/9841914c71a74d81abe07f751aefd271fd924e63) | 列表悬停不得修改选择，只接受左键按下或点击 | [counterexample](.ts2lean/runs/run-yhGRoG/F100.lean) | [verified](.ts2lean/runs/run-yhGRoG/F101.lean) | `{"event":{"type":"move","button":"left"}}` | `false → true` |
| 52 | [e26afb63a4](https://github.com/earendil-works/pi/commit/e26afb63a46c374f4f482f4808317336790abb7a) | 工具结果已经就绪但尚未放置时不得跳过恢复 | [counterexample](.ts2lean/runs/run-yhGRoG/F102.lean) | [verified](.ts2lean/runs/run-yhGRoG/F103.lean) | `{"call":{"status":"outcome_ready"}}` | `true → false` |
| 53 | [10acee6045](https://github.com/earendil-works/pi/commit/10acee6045e9025a22dff7e5220ed0d7538f12aa) | 已从原始响应读取状态后不得再次从元数据派发 | [counterexample](.ts2lean/runs/run-yhGRoG/F104.lean) | [verified](.ts2lean/runs/run-yhGRoG/F105.lean) | `{"observedRawResponse":true,"response":{"$metadata":{"httpStatusCode":100}}}` | `true → false` |
| 54 | [b142504125](https://github.com/earendil-works/pi/commit/b142504125324b6fa0172bc2f5c1309faefc37ed) | 交互模式应延迟刷新目录，启动早期的后台刷新只用于在线 RPC | [counterexample](.ts2lean/runs/run-yhGRoG/F106.lean) | [verified](.ts2lean/runs/run-yhGRoG/F107.lean) | `{"offlineMode":false,"appMode":"interactive"}` | `true → false` |
| 55 | [e38647f376](https://github.com/earendil-works/pi/commit/e38647f376e68f58f2752425d68416b70c202933) | 命令行短选项 -nt 应与 --no-tools 进入同一分支 | [counterexample](.ts2lean/runs/run-yhGRoG/F108.lean) | [verified](.ts2lean/runs/run-yhGRoG/F109.lean) | `{"arg":"-nt"}` | `false → true` |
| 56 | [af12464217](https://github.com/earendil-works/pi/commit/af12464217555fa36d372e6ff1c6203720bf6e93) | 覆盖层高度须由当前内容和终端决定，不能因历史最大行数膨胀 | [counterexample](.ts2lean/runs/run-yhGRoG/F110.lean) | [verified](.ts2lean/runs/run-yhGRoG/F111.lean) | `{"maxLinesRendered":0,"result":{"length":0},"termHeight":1,"minLinesNeeded":0}` | `0 → 1` |
| 57 | [a0396e1f9b](https://github.com/earendil-works/pi/commit/a0396e1f9bbe96ae90fa51cfd4aa3bf1c222b4f1) | 检测到 Wayland 会话但没有显示端时不能调用 wl-copy | [counterexample](.ts2lean/runs/run-yhGRoG/F112.lean) | [verified](.ts2lean/runs/run-yhGRoG/F113.lean) | `{"isWayland":true,"hasWaylandDisplay":false}` | `true → false` |
| 58 | [aaeb2d8208](https://github.com/earendil-works/pi/commit/aaeb2d820831d5e474f630feab9731020126dc9d) | 双宽文本必须给光标留出一列 | [counterexample](.ts2lean/runs/run-yhGRoG/F114.lean) | [verified](.ts2lean/runs/run-yhGRoG/F115.lean) | `{"value":"你好","availableWidth":4,"totalWidth":4}` | `true → false` |
| 59 | [565488fde6](https://github.com/earendil-works/pi/commit/565488fde66da1391d54ff20aeb175916ea9dd83) | 视口顶部应由工作区最大行数和终端高度决定，不能取决于当前光标行 | [counterexample](.ts2lean/runs/run-yhGRoG/F116.lean) | [verified](.ts2lean/runs/run-yhGRoG/F117.lean) | `{"cursorRow":0,"height":1,"maxLinesRendered":2}` | `0 → 1` |
| 60 | [5726770d1f](https://github.com/earendil-works/pi/commit/5726770d1f8917de99a44911e16295676db01cd5) | 当前叶节点即使是出错的助手消息也不能进入过滤分支 | [counterexample](.ts2lean/runs/run-yhGRoG/F118.lean) | [verified](.ts2lean/runs/run-yhGRoG/F119.lean) | `{"entry":{"type":"message","message":{"role":"assistant"}},"isCurrentLeaf":true}` | `true → false` |

## 复现

从已安装依赖的 TSLean 仓库根目录执行以下命令。

```sh
npm run build
node verification/pi60/verify.mjs --primary-only
python3 verification/pi60/report.py
```

验证脚本只检查原始 120 个函数，核对 Core 摘要并回放两版函数。直接运行 CLI 会因预期中的反例返回 1。要复核本地已有运行，可在 --primary-only 后传入该次 report.json 的路径。压缩包包含复测证明，CLI 日志及原始 JSON 保留运行时的绝对路径。
