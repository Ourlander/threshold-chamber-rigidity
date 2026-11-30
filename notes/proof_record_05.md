# 第五轮形式化交接记录：原始路径上的 winning-pair 等价

## 已收到的认证证据
用户提供 v4.1 的全部 38 条 `#print axioms` 输出，均为标准公理 `[propext, Classical.choice, Quot.sound]`，无 sorryAx，且只见策略冗余警告。此前 v2 的 57 条公理报告也正常。这里的计数是定理声明数，包含辅助结果和实例，不是独立主定理数。尚未保存在线编译器版本和独立构建退出码；证据来自用户提供的消息日志。

## 本轮目标
保留原始 ThresholdTarget.Reachable 的定义（有限自然数索引路径、起点零、每步 L1 范数 ≤2、全部获胜行非负、末端全部严格正）。不采用递归式的可达性定义，不假定几何乘积或最终刚性。`ThresholdAccessibility_v5.lean` 独立 import Mathlib，原始 Target namespace 与 v2、v3 相同（诊断命令除外）。26 项候选证明均附公理报告。实际 Lean 内核编译未运行。

## 一般性数学证明（独立于代码）
设 a=(p,q,u)，u 非负，p+q>sum(u)，a0=(p-q,u)。本引理甚至不要求 a0 归一化，也不要求各尾坐标本质；在应用于论文时先排列 p≥q。
对两个前置符号均正的行，权重评价为 p+q+r·u>0；均负的行评价 -p-q+r·u<0。混合行的评价恰为降维行 (epsilon,r) 对 a0 的评价。这些事实只需 |r·u|≤sum(u)。

1. 投影 π(v,w,z)=(v-w,z)。降维获胜行与原混合获胜行的评价相同，故保留闭锥成员及严格终点；由 |δv−δw|≤|δv|+|δw|，每步范数不增加。原路径的投影合法。
2. 反向取任意降维合法路径 y_t=(ξ_t,z_t)，0≤t≤N。三角不等式给出 ||y_t||₁≤2t≤2N。取 B=N+1。前 B 步为 (j,j,0)，0≤j≤B；混合行评价0，正正行评价2j，均合法。
3. 后 N 步为 (B+ξ_t,B,z_t)，0≤t≤N。t=0 与缓冲末点一致。混合行评价保持原路径的合法性和末端严格性；正正行评价 2B+ξ_t+r·z_t≥2B−||y_t||₁≥2。负负行不获胜。提升的相邻增量是 (Δξ,0,Δz)，范数恰等于原降维步长。得到长度 2N+1 的合法原路径。
4. 所以两者可达等价，对任意已选定 winning pair 成立。无需逆分裂唯一性。上界 2N+1 仅为可达性见证，并非最短路径定理。

## 形式化依赖
- eval_cons/eval_head/eval_tail_bounds/mixed_eval：全部符号行的分解。
- project_diff/project_contracts/closed_project/strict_project：投影保持合法性。
- norm_triangle/path_norm_bound/eval_lower：缓冲的统一估计。
- closed_lift/strict_lift/pair_closed/lift_step/pair_step：原锥内单点及单步合法性。
- buffered_before/buffered_after/reachable_lift：真实完整路径的拼接。
- winning_pair_reachable_iff：两方向组合。

## 尚待证明（不可在最终主定理中假定）
- v5 还不是 Theorem 3.3 的全部形式化：仍须证明本质非 dictator 可达锥必有 winning pair，处理 dummy 删除/插入、任意坐标重排、递归终止与归一化。
- v3 的几何候选代码尚未收到用户编译日志。v5 不依赖它的定理。
- 仍须将真实 facets 和递归评价模型（v4.1）连接，并证明真实偶半群完整表示、坐标恢复和完整自然刚性。v5 不能替代这些证明。
- v5 的源文件已经静态检查，但未经过 Lean 编译；失败时应保留所有定理陈述并依据真实错误修正，不增加公理或规避内核。
- 26 页论文保持冻结。本轮未重新编译论文、未执行新的计算样本或外部原创性调查。

## 复现
在 https://live.lean-lang.org/ 中完整粘贴 ThresholdAccessibility_v5.lean，等待全部命令检查；记录实际错误和 26 条公理依赖，尤其 `winning_pair_reachable_iff`。请保存 Lean/Mathlib 版本（若界面提供）及完整日志。正式本地构建时可在具有匹配 Mathlib 的 Lake 项目中运行 `lake env lean ThresholdAccessibility_v5.lean`，记录退出状态。
