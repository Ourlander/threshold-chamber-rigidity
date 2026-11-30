# 第二轮严格证明完善与可接续记录（Proof completion 02）

## 0. 基线、范围与状态

基线：`proof_completion_01/paper.tex`，SHA-256 `69fb561110af72142866cb6fc60567a64134edeaa0da9b25cfb3cd1b50c19fc3`。实际读取并核对基线 SHA256SUMS 全部通过。本轮不增加编号定理，保留定理的原假设和结论，重点补全 4.1、4.2、6.2、7.1、9.1 的一般性证明细节及 11.3 后的构造性坐标恢复。上轮八项重点定理的详细记录见 `proof_record_01.md`。新版 `paper.tex` 已两次编译，26页，无第二次编译中检测到的 overfull、undefined 或 rerun 警告；实际查看改动部分代表页的缩略图。没有完成全文 Lean 认证，也没有独立人类审查。本轮未重新检索原创性或运行历史大规模实验。

## 1. Theorem 4.1：规范点、dummy facets、平移

假设归一化 complete threshold chamber，旧 core K 的 primitive facets F 是 sign rows。删除 dummy 后旧 winning rows 完全决定全体获胜行；插入 k>0 个 dummies 后的锥为所有 r z >= ||w||_1 (r winning)。若 r' 为非 facet 获胜行，r'=sum lambda_r r, lambda_r>=0；从任一坐标的绝对值1得到 sum lambda_r>=1。因此 r z >= ||w||_1 的旧 facet 条件充分。对指定 (r,s), s∈{±1}^k，取旧 facet 相对内部点 z0 与内点 a。对其他 facets r' 有 r'z0>0；取足够小的 eps>0, z=z0+eps a 有 0<rz<r'z。令 w_j=-s_j rz/k，||w||=rz。对于指定 s，sw=-rz；任意 s'≠s 有 s'w>sw，因全部 w_j≠0。于是仅指定的保留不等式紧，支持超平面存在相对开邻域，确为 facet。k=0 无需插入。新 primitive normals 均仍为符号行。

归纳：dictator core c=1；dummy 插入 c→(c,0)；ordinary pair split 以投影规范点 (z,xi) 与新 h=1 反解 v=(1+sum z+xi)/2,w=(1+sum z-xi)/2。旧规范点的 sign facet 评价为1，所以 sum z+xi 奇，反解整数。新所有 facets 评价为1，非facet 是非零非负组合，故严格。pointedness 给 normals 满列秩，故 c 唯一。essential coordinate 非负由 pivotal rows 加和；内点该坐标严格正（否则非负半空间中的点不能是全维内点）。对于每个 dummy canonical 坐标，旧 facet equations 中相反符号相减得到该坐标0。整数内点等价于 Fc>=1，故 interior lattice points=c+S。该证明仅依赖可达性递归、facet/product 几何及标准多面锥事实，独立于刚性。

## 2. Theorem 4.2：最优路径

最短路径此前各点必为偶范数，否则任何 winning sign row 的非负奇整数评价必为正，已达终点。非零非末步范数只能为2；若末步范数2，则终点为偶，删除末步任意一个 signed unit 后所有正偶 slacks 仍≥1。故可取最短标准路径。若非末双步同一坐标同号两次，整数中点由凸性可行且奇，提前达到严格内部，矛盾。标准路径长度 t，总移动量2t−1。由 c+S 与 essential 非负性、dummy 投影，c 是唯一最小范数整数内点，L=||c|| odd，t≥(L+1)/2。

归纳上界：旧无抵消标准路径长 T=(L0+1)/2；被分裂坐标规范权重 b≥0，恰 b 个 distinct steps 使用该坐标（双步不重复）。先做 T-b 个 pair increments，slack=2(T-b)，后提升旧路径，merged units 放第一新坐标。普通 double 不使用 merged coordinate 时 slack 减2，使用时不变。若 final unit 使用 merged，则 b−1 个 double 使用，T−b 个 double 消耗2，最后加1；否则 b 个 double 使用，T−b−1 个 double 消耗2，最后减1。两种情况所有前缀 h≥0，末 h=1；投影为旧合法路径。新 endpoint 规范坐标为 (T,T−b)，保留旧其余坐标；总长 2T−b，正等于新 norm 的静态下界。dummy insertion 取零，zero split 取 b=0。所有最短标准路径总移动量必等于 c 的范数，因此无抵消且终点 c。本轮在正文明确两个末步分支。

## 3. Theorems 6.2、7.1：完整半群表示

S=K∩Z^d，E 为 even part，M=2c。奇点严格，由 c+S 得 S=E ⊔ (c+E)。奇 atom 仅 c；偶内点能拆为 c+(x−c)；E atom 与 S even atom 唯一潜在差异是2c（若偶元素拆为两个 odd，使用 parity partition 后若仍 indecomposable in E 则只能为2c）。非 dictator 由最短路径的首双步 u，0≤Fu≤2，故 2c−u∈E 且非零；dictator 带 dummy 用 c±e_j。d=1 例外 E=2N，不误用该 atom 结论。

普通 split 的 Φ 将 S' 精确送入 (x,h)∈S×N with h≡χ(x) mod2，原新向量 parity=χ(x)。因此 additive bijection E⊕N→E' : (x,m)↦Φ^{-1}(x,2m)，整数性由 congruence，逆显式给出。标记 M'=M+g。

插一 dummy 后 even point (y,w) 满足 Fy≥|w|1，故 x=y−|w|c∈S 且 parity 为 χ(y)−|w|≡χ(y)+w=0。p=(c,1),q=(c,−1)。正规形 x (w=0) 或 x+mp (w=m>0) 或 x+mq(w=−m<0) 唯一，由 w 和 residual x 确定。所有表达式通过 p+q=M 化为此正规形；因此不是仅有 relation 成立，而是 relation list 完备。新 pair 是 atom：其 projection=c 为 S atom，projection of nonzero even point 不为零；旧 even atoms 在 S 中 indecomposable，故 projection 保证保持。zero split 先 dummy 插入再 free 扩张。

多数三 base E 自由，三个 (0,1,1) 的置换，M=sum g；普通增一 free 并更新标记，zero 先引入 p_i+q_i=prefix 再更新标记。最后 full S 由 adjoin c and 2c=M 给出：把 c 的系数化为0或1，两个表示相等时 parity 强制该系数相同，整数格 cancellation 给 even residual 相同，然后用已证明的 even relations。没有额外 mixed parity relations。

## 4. Theorem 9.1：signed-evaluation rigidity

实数 x 亦适用。多数三 F=J−2I，inverse=(J−I)/2，8个符号评价的 inverse images=±e_i,±1。普通 split slack eps=±1，Q=D(x)，p=(Q+eps)/2,q=p−x_j,Q'=2(Q−x_j)+eps。sign symmetry 下 unit x=e_i：i=j 时 eps=+1→(1,0)，eps=−1→(0,−1)；i≠j 时 eps=−1 保留单位，eps=+1 得三单位。非unit 可取 Q≥3 且 2x_i≤Q−1，Q'≥Q+1+eps≥Q；保留坐标上界保持，Q'−1−2p=Q−2x_j−1≥0,Q'−1−2q=Q−1≥0。

zero split 前插 dummy w，rx±w∈{±1} 蕴含 w∈{−1,0,1}。w=±1 时所有 rx=0，满秩给 x=0；新 pair ((eps+w)/2,(eps−w)/2) 是 signed unit。w=0 时旧 induction applies，p=q=(Q+eps)/2,Q'=2Q+eps；unit 情形保留 unit 或三单位，非unit Q'≥Q, Q'−1−2p=Q−1≥0。负 Q 用整体换号。没有利用待证坐标恢复。结论 sign-evaluation set 中 D=1 恰为正轴，允许分级下 absolute gap 见上轮记录 11.3。

## 5. 构造性 group completion 与坐标恢复（增补 11.3 后的段落）

已知完整 presentation 及其 degree；消去 q_i=sum_{j≤ell_i}g_j−p_i 与 g_n=2c−sum_{j<n}g_j。证明 L=(g_1,...,g_(n−1),p_1,...,p_z,c) 真正为 integral basis：对生成元的自由 abelian group 映射到 Z^{n+z}，上述保留符号送标准基、被消去符号送公式右端；所有 relations 被满足，故下降到 group completion。反向标准基送保留符号，两个复合对所有 generators 恒等。因原 S 的 group completion 是全环境格（v=(Nc+v)−Nc），不存在 index 或 torsion 问题。与仅取 E 的基不同，不误将指数二子格当作完整格。

用 L 写全部 generators 的整数 columns，取其 cone。任意 facet 由落在支持超平面上的列生成（非负组合的 normal evaluation 为0 时每个正系数项也为0），故包含 d−1 independent columns。枚举这些 subsets、精确求 nullspace，保留支持所有列的 hyperplanes，orient inward，clear denominators and divide gcd；反向这些 hyperplanes 所切面维数恰 d−1，故都是 facet。选择 d independent rows B，遍历 B^{-1}σ for σ∈{±1}^d，并过滤 F x∈{±1}^f。自然分级选 D(x)=1 的 d 个列；admissible graded 情形选 d opposite pairs of least absolute degree，由 c 在这些轴方向坐标的正性定向。11.3 保证得到 unimodular basis。将 c 和 facets 转回即可重建 chamber。没有输入原始权重、维数或分裂历史。算法仅对承诺类保证成功，不主张 polynomial-time，不是任意输入的完整成员判定器。

## 6. 本轮真实端到端实验（不充当证明）

`inverse_from_prefix.py` 只接受一个 JSON 整数系数数组 H（到至少 first odd degree L+1）；按13.1恢复 t、dummy k、Euler signature、所有 atom half-degrees、paired count z、prefix cuts。然后按上述 integral basis、exact rational nullspaces、primitive normals、sign evaluations 恢复坐标；检查 selected axes integral and det=±1，并比较输出 facet signs 与 slack-one sign rows。L=1 单独恢复 dictator 与 dummies。对 arbitrary invalid coefficient list 不保证返回错误而非结果，适用范围是已知可达类。

`check_end_to_end.py` 正向用小整数权重（1..6，维数1..6）的 winning rows 直接枚举 lattice points。essential 坐标非负（独立的 pivotal-row elementary lemma），dummy 非零坐标枚举两种符号，逐点检查 ALL winning rows；未使用 split formulas、atom labels、Hilbert product。NumPy int64 用于小范围整数点积，无溢出（总范数≤19，sign entries ±1）。要求 first odd point 唯一，并直接搜索至该点的合法 monotone unit/double path；实际路径保存在 run.log。只将 coefficient list 传给 decoder；decoder 不能读到原始 W、c 或路径。解码后比较规范向量及经过对应置换后的 ALL winning rows；路径长度实际核对 (L+1)/2。正向和逆向均由 AI 辅助编写，不声称第三方独立实现。正向使用基本 essential nonnegativity，不声称完全不依赖任何已证明的数学事实。

实际结果：21个 sampled essential truth tables；14个直接路径证书通过（d1:1,d3:1,d4:1,d5:3,d6:8），7个无直接单调路径 witness 的样本跳过，不将 bounded failure 当作不可达；9个 dummy 扩展，1个显式 d7 两级 paired stage (1,1,1,2,2,4,4)；总计24通过，其中21个非dictator执行 full lattice-basis test，6例含 paired atoms；最大已读自然次数18。d7 输入 [1,0,1,0,2,0,2,0,6,0,6,0,12,0,14,1,26]，输出 L=15, d=7, free half-degrees [4,4,4,2,1], pairs [[6,6],[7,7]], cuts [3,4], 15 facets, det=1, canonical weights [1,1,1,2,2,4,4]。注意这是直接系数恢复，不是把已知 weights 用来求 facets 的旧程序。没有对任意 admissible weighting 进行这次端到端测试；仅自然 norm。也未重做历史 54,818/164,454 实验。

运行：`python check_end_to_end.py > run.log`（Python 3, NumPy, SymPy），或 `echo '[1,0,1,0,2,0,2,0,6,0,6,0,12,0,14,1,26]' | python inverse_from_prefix.py`。

## 7. 依赖、范围、接续顺序

2.1 parity + 2.2 essential/dummy → 3.2 product → 3.3 accessibility → 4.1 canonical → 4.2 optimum. 4.1+product+index → 6.1 parity partition → 6.2 lifts → 7.1 nested presentation. 3.2+recursive essential classification → 9.1 signed evaluation → 10.1 admissibility, 10.2 persistence, 10.3 atom bounds, 10.4 pair separation, 10.5 noncancellation, 10.6 free separation → 11.1 abstract reconstruction. 7.1+11.1→11.2 full graded monoid; full group + 9.1 + admissible gap→11.3 coordinate recovery; then 11.4 rigidity, 12.1 dummy extension, 13.1 finite identification. 13.4 upper via 13.1/4.2, lower via free ordinary lifts+FIFO independent of rigidity. 5.1 unique reduction is not required for accessibility equivalence or FIFO non-equivalence.

本轮补全的是论证细节，不改变主结论。原正文称 strict degree separation indispensable 过强（上轮记录已证明三个 strict order 可弱化）；本轮改为充分条件，不声称必要。下一位研究者应以当前 tex 和两份记录为基线，优先检查原假设与定理陈述的精确一致性，特别是归一化与维数1/2、dummy 与 weighted grading 的范围。核心数学证明已在当前两轮给出，但独立人类评审与完整 Lean proof 仍缺失；不要把代码成功、24例或之前57条 Lean 辅助结果当作完整定理认证。下一阶段可冻结正文并执行独立反例导向阅读/形式化（先对 v3 真正编译；尚未收到 v3 的验证日志），再作投稿前最终决策。未解决：抽象 degree separation 的全部必要性、最优复杂度常数、加权端到端检查、系统优先权调查；不应以它们为借口无限扩张论文。
