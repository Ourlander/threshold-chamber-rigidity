# 第四轮证明完善：signed evaluation 与非抵消的形式化桥梁

## 基线与范围

读取 `/mnt/data/proof_completion_02/paper.tex`（Theorems 3.2、4.1、7.1、9.1、10.5 及相邻引理）及 `/mnt/data/proof_completion_03/proof_record_03.md`、`ThresholdOnlineAudit_v2.lean`；proof_completion_02 的 SHA256SUMS 所列12文件全部匹配。未修改此前论文或 v2/v3 Lean 文件。本轮没有增加论文编号定理，没有运行新的有限格点实验。重点是把数学证明的归纳链写成独立 Lean 候选源码；本地 PATH 没有 lean/lake，不能声称编译成功。

## 1. 真实 facet 公式与递归模型的区别

原论文 Theorem 3.2：本质可达室的 winning-pair split，投影为 (z,p-q)，新 slack h=p+q-D(z)。primitive facet rows 为旧 facet 的 mixed lift 和唯一的新 slack 行（其不可约性来自实线性乘积）。普通分裂的评价表为 (h,r)，其中 r 是旧向量 (p-q,z) 的 facet evaluations。零分裂前先插入 dummy，旧 facet normals 各自附 ±1，故新评价表为 (h,r+(p-q)1,r-(p-q)1)，r 是旧向量 z 的评价表。三维多数基准为 [-a+b+c,a-b+c,a+b-c]。顺序可按生成过程选定，无需规定原来 facet 行顺序。旧坐标可置换以把分裂坐标放在表头。

Lean 的 FacetEvaluation 是列表对上的归纳关系，直接由上述数值公式、基准、坐标重标号构成，不包含 Good、UpperAt 或非抵消作为构造条件。它只需要刻画存在某条评价推导，不要求评价向量唯一。对于真实可达室，需要另证原始 Reachable、Essential、PrimitiveFacets 等定义推出这一关系；这一桥梁在论文解析证明中由可达性分类与 facet 产品公式提供，但在 Lean 中本轮没有完成。不要把 FacetEvaluation 当成原始 Reachable 的替代定义。

## 2. Theorem 9.1 的一般性证明

先对递归模型证明零核：基准三方程相加相减给出零向量；ordinary 全部新评价为0推出旧评价为0，旧核性质给出 z=0,p-q=0，再由 h=0 得 p+q=0；zero 对每个 r_i 同时有 r_i±(p-q)=0，从任意一个旧行得到 p-q=0，全部旧评价为0，归纳给出 z=0，再由 h=0 得 p=q=0。旧评价表非空由基准和每次添加行保持。重标号保持零向量。

Good(x) 表示存在 s=±1，满足 UnitAt(s,x) 或 HighAt(s,x)。UnitAt: sD(x)=1，且每个 sx_i∈{0,1}；等价于只有一个坐标为 s。unit_decomposition 对列表长度归纳：若首项的 s 倍为0，首项为0，尾部仍满足 UnitAt；若首项的 s 倍为1，首项=s，尾部总和的 s 倍为0，每个尾项 s 倍非负且≤尾部总和，所以尾部全零。HighAt: sD(x)≥3 且 2sx_i≤sD(x)-1。两种情况下 s 都是总和的符号，因此精确等价于论文 signed-evaluation 刚性结论。

三维基准从八种行评价组合解线性方程；全同号得到 ±(1,1,1)，其他六种得到 signed units。

ordinary: 整体定向后记 P=sp, V=sq, Z=sD(z), B=P-V, E=s h=±1，旧总和 T=B+Z。新总和 T'=P+V+Z=2(T-B)+E。旧 unit 情况 B=0 或1。四组 (B,E)=(0,1),(0,-1),(1,1),(1,-1) 分别给新 signed 状态：T'=3,P=V=1；T'=1,P=V=0；T'=1,P=1,V=0；T'=-1,P=0,V=-1，最后一组尾部所有定向坐标为0，翻转整体符号。旧 high 情况 T≥3,2B≤T-1，故 T'≥T≥3，旧尾部坐标的上界保持；T'-1-2P=T-2B-1≥0，T'-1-2V=T-1≥0。

zero: 对每个旧行 a，有 a+b 和 a-b 均为±1，其中 b=p-q。四种情况直接给 (b=0, a=±1) 或 (a=0,b=±1)。若 b≠0，非空旧行表给 b=±1，全部 a=0，再由零核得 z=0。新两坐标 (h+b)/2,(h-b)/2 必是 signed unit。若 b=0，旧向量满足 Good，取其定向 s；P=V=(T+E)/2，T'=2T+E。当 T=1，E=±1 给 high 或 unit；当 T≥3，T'≥T，且 T'-1-2P=T-1≥0。任意坐标重标号保持总和与逐坐标条件。

形式化目标：signed_evaluation_exact，定理陈述直接要求 FacetEvaluation x r 与所有 r_i=±1，并输出 signed unit 的确切列表分解或 high 分支。signed_evaluation_rigidity 是其中的算术归纳版本。不存在把目标定理作为假设。

## 3. Theorem 10.5 的难比较

真实半群的旧 relation R 是 free atoms 的前缀和，而 2c 是全部 free atoms 之和，故 R、2c-R∈E，0≤FR≤2；奇偶性给 FR_i∈{0,2}。Fc_i=1。于是 F(c-R) 的每一行评价为±1。relation_row_sign 检查后一标量步骤；从 E、facet slacks、parity 推导 FR∈{0,2} 的几何桥梁仍需 Lean 证明。

设 x=c-R，Q=D(x)。由 Good 得存在 s=±1，sQ≥1 且 sx_i≤sQ。两个晚生 pair 与旧关系零松弛提升的差均写为 birth(x,ε)=((Q+ε)/2,(Q-ε)/2,x)，ε=±1（仅坐标顺序与论文不同）。其定向总和为 2sQ，定向旧坐标≤sQ，新坐标=(sQ±sε)/2≤sQ。因此 signed UpperAt 成立，不要求 x 非负。birth_certificate 实际从 Good 推出这个结论，而非以其为输入。

对任意定向 UpperAt 向量，记定向总和 T>0、定向分裂坐标 B≤T/2。普通 lift 的新定向总和为 2(T-B)≥T，尾部坐标≤T/2≤T-B，新坐标 T/2 与 T/2-B 均≤T-B；zero lift 总和为2T，新坐标均为T/2。重标号保持条件。LiftHistory 只含普通、零、重标号及零次 lift，upper_persistence 对任意有限历史归纳。

对最终差向量 y，分级 γ(y)=αD(y)-Σβ_i y_i，β_i≥0,Σβ_i<2α。按项相乘得到 2sΣβ_i y_i≤(Σβ_i)sD(y)，所以 2sγ(y)≥(2α-Σβ_i)sD(y)>0，故 γ(y)≠0。later_pair_degrees_ne 另用明确的逐项差向量和 grading 线性性将该结论转换为两个次数不相等。

这里的 Lean 前提包含实际 row-evaluation trace、符号评价及差向量确实由 birth 与后续 lifts 构成，尚未自动从真实 relation/atom 的定义推出。Theorem 10.5 的其他比较还需 formalize pairsep、atombound、关系次数为两个正次数之和。不能声称整个 10.5 已认证。

## 4. 源码审查与下一步

`ThresholdSignedEvaluation_v4.lean` 独立 import Mathlib，含38个 theorem declarations（包括辅助引理、具体基准回归），38个 #print axioms。`static_check.log` 的检查只说明源码中无显式 sorry/admit/自定义公理/native_decide/unsafe/内核关闭设置；不保证语法、tactic API、数学陈述覆盖率或 Lean 编译成功。Lean 在错误恢复时可能产生 sorryAx，必须依据实际编译与完整公理报告检查。首次运行建议只使用这个文件，不合并 v2，便于定位错误；保留警告。未更改已经通过的57项。v3 尚无用户提供的编译日志。

建议真实验证：在 live.lean-lang.org 复制全部 v4 文件，运行至末尾；检查 signed_evaluation_exact、evaluation_zero_kernel、birth_certificate、upper_persistence、later_pair_degrees_ne，且全部38个 #print axioms 不含 sorryAx 或非标准公理。若有错误，保留原始日志，逐条修改后再测。然后把已验证的 v3 几何桥与 v4 连接到实际阈值室；优先证明 Theorem 3.3 完整可达性递归与真实 primitive facets，不能仅假设 FacetEvaluation。完整论文主定理仍未通过内核验证。
