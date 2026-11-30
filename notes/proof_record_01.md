# 严格证明推进记录 01（第9.1版冻结基线）

## 范围、版本及验收标准

- 基线：`submission_review_01/revised/paper.tex`，SHA-256 `cae776147985d841cd9ad264220b50e1ac464b580e4891f0b802d2436a7acc0e`。未改动基线。
- 本包 `paper.tex` 是保留原编号的候选修订稿；`revision.diff` 是完整差异；`revise.py` 是产生修订稿的脚本（需原基线文件）。`paper.pdf` 为两次编译生成的24页稿件。
- 逐项结果是本轮对纸面证明的数学推导及检查，不是 Lean 全文认证、人类审稿或优先权认定。
- 以正整数维数、generic 非负权重的 complete threshold chamber、步长至多2为基本定义。带符号等价需另加坐标符号翻转；加权刚性仅在本质维数至少3的类中成立。零维不在本文范围。

## 1. Theorem 3.3（access）——显式提升补全

定义 $W(a)=\{r\in\{-1,1\}^d:ra>0\}$，$K(a)=\{x:rx\ge0\ (r\in W(a))\}$。所有本质坐标非负：取仅在第$i$坐标符号不同的 pivotal 行 $r^+,r^-$，使 $r^+a>0>r^-a$；获胜行 $r^+,-r^-$ 的不等式相加即 $2x_i\ge0$。删除 dummy 是投影与零填充，两者保持可达性，路径最短长度相等。

去除初始零步，第一个非零步在本质锥内只能是 $e_i,2e_i,e_i+e_j$。前二者意味着所有获胜行的第$i$符号为正；由于一般位置与反足性，两集合均有 $2^{d-1}$ 个元素，故是 dictator，与多本质坐标矛盾。后者合法等价于不存在双负获胜行；非负权重下双负行最大评价为 $\sum_{k\ne i,j}a_k-a_i-a_j$，一般位置排除等号，因此等价于 winning pair 条件。

对任意 winning pair，按较大权重在前写 $a=(u,p,q)$，$a_0=(u,p-q)$。混合行的评价等于降维行，故一般位置保持；未合并本质坐标的 pivotal witness 必发生于混合层，故其降维坐标仍非负。双正行均获胜，双负行均失败，所以 $K(a)$ 等价于 $(z,\xi)\in K(a_0)$ 且 $v+w\ge\|z\|_1=\sum z_i$，其中 $\xi=v-w$。令 $h=v+w-\sum z_i$，则 $\Phi$ 为实线性同构至 $K(a_0)\times\mathbb R_{\ge0}$。逆式 $v=(h+\sum z_i+\xi)/2$、$w=(h+\sum z_i-\xi)/2$，整数像由 $h+\sum z_i+\xi$ 偶性精确描述。内点对应降维内点和 $h>0$。

投影 $\pi(z,v,w)=(z,v-w)$ 对任意增量范数不增，故保持合法路径及终点严格性（允许删去零步）。反向取任意降维路径 $y_0=0,\ldots,y_t$，$\delta_k=(\Delta z_k,\Delta\xi_k)$，$U=\sum_k\|\delta_k\|_1$。先做 $B=\lfloor U/2\rfloor+1$ 次 $(0,1,1)$，每步合法，投影为零，末端松弛量 $2B>U$。再逐步加整数向量 $(\Delta z_k,\Delta\xi_k,0)$；其范数等于降维增量范数，投影精确，松弛增量绝对值不超过 $\|\delta_k\|_1$。任意前缀松弛量至少 $2B-U\ge1$，投影是对应降维点，故合法；最后投影严格且松弛量正，故终点严格。总步数 $B+t\le2t+1$，不声称最优。无需拆分双步使其在中间合法，无需无抵消或坐标单调，无需逆分裂唯一性。

结论：每个 winning pair 都独立给出可达性等价，维数严格降低，递归终止。已将完整英文证明写入论文。

## 2. 后续基础依赖（Theorems 4.1、4.2、6.2、7.1、9.1）

- 规范点：基准 dictator 为1；dummy 插入的 facet 为 $(r,s)$，其中 $r$ 是旧 facet，$s$ 遍历 dummy 符号行。对非 facet 获胜行的非负组合，系数和至少1（取任意一坐标的绝对值），所以旧 primitive facets 的 dummy 约束充分。相对内部 facet 点略向内扰动后，选全非零 dummy 向量，符号与指定 $s$ 相反、范数等于该 facet 新松弛量，使仅指定不等式取等号；这证明其确为 facet。规范点附加零坐标。普通分裂使用旧规范点及 $h=1$，由旧 sign facet 松弛量1得旧坐标和为奇数，故逆像整数，所有 primitive facet 值1。满秩保证唯一性。内点整数 slack 至少1，故 interior lattice points 正是 $c+S$。
- 路径最优：最短路径的非末点均偶，否则已严格；非末步范数2，最后可取范数1（若终点偶且所有行至少2，去掉一 signed unit 仍严格）。同坐标双步中点为合法奇点，会导致提前终止。静态最小范数 $L$ 来自 interior translation 和非负本质坐标，dummy 非零会增加范数。上界归纳：旧最短无抵消标准路径长 $T=(L+1)/2$，被分裂坐标的 $b$ 个单位分布于不同步。先加 $T-b$ 个 pair step，旧坐标出现时提升到第一新坐标；未遇该坐标的双步使 h 减2，遇到则 h 不变。末步若遇该坐标，负双步恰为 $T-b$ 且末步加1；否则负双步为 $T-b-1$ 且末步减1。于是所有前缀非负、终点 h=1，长 $2T-b$，恰等于新规范点范数下界。零坐标分裂可取 b=0。原稿逆生成中新坐标本质性的理由已补明：除分裂 dictator 的唯一坐标外，剩余权重和大于 $|b|$，两混合层的全负余坐标行均失败，翻转负 pair sign 即获胜；分别给出两新坐标的 pivotal witness。
- 奇偶半群：$S=E\sqcup(c+E)$。奇原子仅 c；偶内点可减 c 两次。$2c$ 可分成非零偶元素：非 dictator 的第一双单位步 facet slack 在0,2间，减自 $2c$ 后仍可行且不为0；带 dummy dictator 由 $c\pm e_j$ 分解。维数1例外 $E=2\mathbb N$，不能宣称其偶原子属于 S 的原子集。普通分裂 $E'=E\oplus\mathbb N g$，$M'=M+g$（旧元素用零松弛 lift）。dummy 插入唯一正规形由 $y-|w|c\in E$ 和 dummy 坐标符号/大小给出，新关系 $p+q=M$；零分裂随后自由扩张。归纳得到本质维数至少3的嵌套表示及 $2c=\sum g_j$。本文这项维数限制已显式写入 theorem statement。
- Signed-evaluation rigidity：多数三基准 $F=J-2I$，逆 $(J-I)/2$；8个 sign evaluations 对应6个 signed units 和 $\pm\mathbf1$。普通 split 时旧总量 Q、新 slack $\epsilon=\pm1$，新坐标 $(Q+\epsilon)/2,(Q+\epsilon)/2-x_j$，新总量 $Q'=2(Q-x_j)+\epsilon$。旧单位向量若被分裂，成为 signed unit；若未被分裂，或仍是 unit，或三个坐标为1（整体符号对称）。非单位取 Q≥3，旧坐标 $x_i\le(Q-1)/2$，故 $Q'\ge Q$，且 $Q'-1-2p=Q-2x_j-1\ge0$、$Q'-1-2q=Q-1\ge0$。零 split 前 dummy w 使 $rx\pm w\in\{\pm1\}$，故 $w\in\{-1,0,1\}$；若 $w=\pm1$，则 $Fx=0$，满秩给 x=0，split 后 signed unit；若 w=0，旧 x 满足归纳，两个新坐标均 $(Q+\epsilon)/2$，新总量 $2Q+\epsilon$，同样保持界。故非单位有 $|Q|\ge3$ 与 $\operatorname{sgn}(Q)x_i\le(|Q|-1)/2$。整个归纳允许实数 x；没有借助待证坐标恢复。

## 3. Theorem 10.5（nocancel）——签名方向及保持

定义 $D(x)=\sum_i x_i$、$\mathcal U=\{x:D(x)>0,2x_i\le D(x)\}$、$\mathcal B=\{x\ge0,2x_i\le D(x)\}$。允许分级 $\gamma=\alpha D-\beta\cdot x$，$\alpha>0,\beta_i\ge0,\sum\beta_i<2\alpha$，在 U 上严格正，因为 $\gamma(x)\ge(\alpha-\sum\beta_i/2)D(x)>0$。普通 lift $A_j x=(x_{\ne j},D(x)/2,D(x)/2-x_j)$，零 lift $A_0x=(x,D(x)/2,D(x)/2)$。对 U 中向量，普通 lift 新总量 $2(D-x_j)\ge D>0$；每个旧坐标不超过 $D/2\le D-x_j$，两个新坐标也不超过 $D-x_j$，零 lift 类似。故保持 U；对 B 额外保持非负。线性性使差向量同样 lift。严格平衡非负偶向量每个坐标至多 w-1，lift 减去新自由 atom 后半次数仍至少 w、坐标均非负且至多该半次数，且至少两个未分裂旧正坐标保留；因此支配新 atom。此为 Lemma 10.2 的独立理由。

Atom bounds：归纳中旧 h 的 facet 值为0或2，且 $0\le h\le c$。$x=c-h\ge0$ 为 signed-evaluation 向量，Q 为正奇数。第9.1定理（包括 unit 情形）给 $x_j\le(Q+1)/2$，所以规范点与 lift h 的新坐标差均非负。新 free atom 与新 paired atoms 直接检查。于是新 pair 与旧 h 的差 $(c-h,(Q+1)/2,(Q-1)/2)$（或交换最后两项）属于非零 B，因为旧非负坐标至多 Q。该 pair 自身严格平衡，并支配同生 free atom；以后由严格平衡持久性支配未来 free atom。故 pair over free 和 later pair over earlier pair 成立。自由 stage 分离：零 lift 旧 h 减新 free atom 得 $(h,w-1,w-1)$，半次数 $2w-1\ge w$，属于非零 B；旧 h 的零 lift 本身严格平衡，支配以后 free atoms。

固定关系 $R_i=p_i+q_i$。其正次数和严格 pair separation 立即处理所有自由 atom、同 stage pair 以及更早 pair。只剩比 $R_i$ 晚出生的 pair。晚 split 前，旧 R 仍为 free prefix，且 $2c=\sum g_j$，故 $R,2c-R\in E$。因此 $0\le FR\le2\mathbf1$，且 FR 各项是偶整数，故 $FR\in\{0,2\}^f$。取 $x=c-R$，$Fx=\mathbf1-FR\in\{-1,1\}^f$，$Q=D(x)$ 奇数非零。第9.1定理给 $\sigma x_i\le|Q|$（$\sigma=\operatorname{sgn}(Q)$；unit 例也成立）。**不假设 x 非负。** 新 pair 减 $A_0R$ 得 $y=(x,(Q+1)/2,(Q-1)/2)$ 或交换最后两坐标。$D(\sigma y)=2|Q|$，最后两 signed 坐标为 $(|Q|+\sigma)/2,(|Q|-\sigma)/2$，均至多 $|Q|$；其余亦满足。于是 $\sigma y\in U$，不要求 B。此向量经任何后续 lift 仍在 U，终局分级严格正，故 $\sigma(\gamma(p)-\gamma(R_i))>0$。所有关系–原子比较已覆盖，不以无抵消作为归纳前提。

## 4. Theorem 11.1（abstract-reconstruct）——正规形、唯一性及条件弱化

对 generator 表达式的 multiplicities $(A_j,B_i,C_i)$，令 $m_i=\min(B_i,C_i)$。正规形的 free multiplicity 为 $A_j+\sum_{i:j\le\ell_i}m_i$，pair multiplicities 为 $(B_i-m_i,C_i-m_i)$。正反关系替换均保持此数据；任意表达式通过正向替换达到该正规形。因此 congruence classes 与正规形一一对应，而非仅仅形式表达式一一对应。由 pair 中至多一个指数非零，得到 Hilbert product $(\prod_i(1-u^{J_i}))/(\prod_j(1-u^{a_j})\prod_i(1-u^{b_i})(1-u^{c_i}))$。

有限 Euler signature $\eta$ 唯一：若两个指数序列最早在 k 不同，商在 $u^k$ 的系数为非零整数差，因为 $(1-u^k)^{-m}=1+mu^k+O(u^{2k})$，更晚因子无影响。由完全不抵消，正项给所有 generator multiplicities，负项给 relation degrees。$J_i$ 严格增（嵌套前缀严格增长，free degrees 正），故 z 和 chronology 唯一。排序后 top 2z 给 paired degrees，按两项一组取 reverse chronology；余下 sorted free degrees $a_j$，其严格增 prefix sum 唯一确定 $\ell_i$。两原表示可在每个 free stage 内排序而不改变任何 defining relation，随后按位置匹配；每 pair 允许交换同次数或适当按次数匹配。该匹配双向保持 defining relations 和 degrees，故诱导互逆 graded monoid isomorphisms。z=0 为自由半群，仍成立。

### 四项分离条件：充分而非已证必要

在保留无抵消、正次数、严格嵌套的前提下，三项排序条件可同时由 > 弱化为 ≥：
1. pair degree ≥ every free degree；
2. 两个 later pair degrees 均 ≥ 每个 earlier pair degree；
3. 跨 free prefix boundary 的早期 degree ≥ 后期 degree。

证明：top 2z 的**次数多重集**仍是 paired degrees，因为 cutoff 处的 ties 值完全相同；pair 的两个数值在各 blocks 仍由非递增序列确定（相邻 blocks 同值不改变多重集）；free stages 可分别排序，整体非递增，包括边界 ties。prefix sums 仍严格增（单个次数 >0），因此 cut lengths 唯一。按原 stage 内排序后的位置构造 graded isomorphism，避免实际跨 boundary 交换不等价的 generators。三个弱序条件足以支撑原算法，不要求唯一识别等次数 generator 标签。论文正文保留已证明的严格分离版本；此弱化作为补充结论留在本记录，未另加编号定理。

无抵消并非另外三条排序假设的推论：free degrees (2,2,2,1,1,1,1,1,1,1)，前缀长度3、10，paired degrees (3,3)、(6,7)，relation degrees 6、13。全部三项严格排序成立，6 处却发生抵消。此例只证明不能无条件用正负号分离并计数 z，不证明去掉无抵消之后不存在其他恢复算法，也不证明原刚性结论在该宽泛类上失败。真正必要条件的完整分类未完成。

## 5. Theorem 11.3（weightedbasis）——环境整数格而非抽象子格

对于任何 $v\in\mathbb Z^d$，取整数 $N\ge\max(0,\max_{r\in\mathcal F}(-rv))$，有 $r(Nc+v)=N+rv\ge0$，故 $v=(Nc+v)-Nc\in\operatorname{gp}(S)$，所以 gp(S) 为整个环境格。给 monoid iso $\varphi$，定义 $U(s-t)=\varphi(s)-\varphi(t)$，若 $s-t=s'-t'$ 则 $s+t'=s'+t$，应用 $\varphi$ 即 well-defined。逆由 $\varphi^{-1}$ 构造，故等维、整数可逆、unimodular，且延拓唯一。实锥由 primitive integral extreme ray generators 生成（标准 rational polyhedral cone 事实），故 $U(K)=K'$。grading preservation 先延拓到差，再实线性延拓。

Facet 由实锥同构双射。将 $K'$ 的 primitive inward normal 沿 U 拉回，得到同一旧 facet 的 positive normal，且因为 $U^{-1}$ 整数，该 normal 仍 primitive；同正射线 primitive integral normal 唯一，故适当 row permutation 后 $F'U=F$。于是 U 保持 sign-evaluation set 的双射与绝对分级。

若 $x=\pm e_i$，则 $|\gamma(x)|=|\alpha-\beta_i|\le\alpha$；若 x 非 unit，则整体换符号令 $Q\ge3$，9.1 给 $x_i\le(Q-1)/2$，从而 $\gamma(x)\ge\alpha+(Q-1)(\alpha-\sum\beta_i/2)>\alpha$。因此 sign-evaluation set 中最小绝对 degree 的 d 个 opposite pairs 恰为 axes。允许 unit degrees 相等、为零或带负号；无需知道两个 admissible parameter sets。F 满秩保证 sign-evaluation set 有限。U 因而是 signed permutation；由于 c 全正，$Uc\in K'\subset\mathbb R_{\ge0}^d$，不可能含负号。故 U 是 positive permutation。非本质锥不能直接套此步骤。此证明未使用 Hilbert-series rigidity。

## 6. Theorem 11.4（main）——闭合组合

嵌套表示、无抵消与分离先由几何递归建立；11.1 从 even series 恢复 graded E；标记 M 是所有 free atoms 的和，故由恢复的数据确定。原几何类的 full S 由 adjoining c with $2c=M$ 得到，c 的 degree 是 free degree sum 的一半。实际类保证这是整数，不声称任意 index-2 扩张唯一。于是11.3 给 coordinate permutation。反向由格点双射。自然分级在本质锥上为坐标和即范数，偶部分等于 F。没有使用待证主定理来建立其前置引理。

## 7. Theorem 12.1（all-rigidity）——任意 dummy 数

设本质 core 规范点 c0、norm L（奇数），k 个 dummy。固定 $w\in\mathbb Z^k$，所有 primitive core facets 的 slack 至少 $\|w\|_1$，且它们足够（非facet组合系数和≥1），所以该 section 精确为 $\|w\|_1c_0+S(K_0)$。本质坐标非负，故总范数为 $D(x)+(L+1)\|w\|_1$。逐 dummy 求和给 $H_K=H_{K_0}((1+q^{L+1})/(1-q^{L+1}))^k$。第一非零奇次系数为 L，dummy factor 仅偶次且常数1。设 $u=q^2,t=(L+1)/2$，even signature 的变化为 $2k\delta_t-k\delta_{2t}$。本质维数≥3 时 atom half-degree ≤$\lfloor L/2\rfloor$，relation half-degree 是 $2c_0$ 的 proper free prefix half-degree，≤L-1；dictator 时 even signature=$\delta_1$。所以 core signature 在 $L+1$ 处为0，$k=-\eta(L+1)$ 唯一。消去已知 dummy factor，dictator 唯一或调用11.4恢复 core，再插入 k dummies。即使 dummy 贡献在其他位置和 core contribution 抵消，该指定位置仍有效。此处用完整 series，不涉及有限 cutoff。

## 8. Theorem 13.1（finite-exact）——精确 cutoff

对于任意可能的另一维数 chamber，若系数一致至 L+1，则第一非零奇次相同 L。偶系数已知至 $u^t$；按 k=1,…,t 逐次乘以前面已知的 $(1-u^j)^{\eta(j)}$，残余在 $u^k$ 的系数为 $\eta(k)$。只读取原系数至 t。若 L=1，core dictator，$\eta(1)=1+2k$ 恢复 dummy 数。否则 core atoms half-degree ≤t-1，关系次数因 nested prefixes strictly increase，故 $\eta_0(t)\in\{0,-1\}$。从 $\eta(t)=2k+\eta_0(t)$ 得 $k=\lceil\eta(t)/2\rceil$，兼容 k=0 且 $\eta(t)=-1$。消去 $2k\delta_t$ 后，所有 core atom degrees 都由已知正项恢复（无抵消）。排序 $a_1\ge\cdots\ge a_b>0$，由 free total 的 half-degree=L，唯一解 $\sum_{j>2z}a_j=L$ 确定 z；严格正保证不同 z 的尾和不同，实际存在由几何类保证。将头部 2z 个次数按2分组，pair sums 恢复所有 relation degrees，即使它们超出 t。11.1 的解码及11.3坐标恢复适用，重新插入 k dummies，故 cutoff ≤L+1。另加一个 dummy 保持可达却变维，因子 $1+2q^{L+1}+\cdots$ 首次改变系数恰 L+1，故 cutoff ≥L+1。结合4.2 得 N(K)=L+1=2τ₂(K)。这里不是给定维数时的逐个最优 cutoff。

## 9. Theorem 13.4（depth-sharp）——上下界与 FIFO

上界：T=(L+1)/2；多数三 T=2；普通 split 正权 b≥1，$T'=2T-b$，$T'-1\le2(T-1)$；零 split 加两维，$T'=2T$，$T'-1\le4(T-1)$（T≥2）。Dummy 保持 T，dictator T=1。归纳 $T-1\le2^{d-3}$；对不等价对，$\Delta(K,K')\le N(K)=2T$，所以 $M_d\le2^{d-2}+2$。

下界：五维种子从多数三经 $(1,1,1,2)$ 的权重1或2分裂得到 $c_A=(1,1,2,2,3),c_B=(1,1,1,1,3)$。偶半群自由。对两者固定相同 FIFO label schedule，每步删除队首，尾部 append $w,w-b$，其中 $w=(D+\kappa)/2$，偶原子 κ=0、规范点 κ=1。$w'=2w-b\ge w$，且坐标非负、≤w、总和 $2w-\kappa$ 的不变量保持。连续 k≥2 次移除该区间开始时已存在的不同坐标，$w_{end}=2^kw-\sum 2^{k-i}b_i\ge2^{k-2}w$，因为 $0\le b_i\le w,\sum b_i\le2w$。最初5步得 $w_5\ge8w_0$。出生步 t 的两个坐标再次移除步为5+2t、6+2t（初始标签0..4，之后每步产生两连续标签），中间等待4+t、5+t步，且全是出生后队列中位于该坐标前的旧标签。出生值≤w_t；等待 k 步后 w≥$2^{k-2}w_t$。损失 $\epsilon=b/(2w)\le2^{1-k}$，所有第5步及以后损失和≤$\sum_{t\ge0}(2^{-3-t}+2^{-4-t})=3/8$。有限积不等式 $\prod(1-\epsilon)\ge1-\sum\epsilon$ 给 $w_r\ge(5/32)2^rw_0$（r≥5）。

所有新 atom 出生向量相同且以后 lift 相同，故 even Hilbert product 共享新 atoms 因子。初始 atoms 的 half-degree ≥$(5/32)2^r$，所以全 series 在自然 degree 严格低于 $(5/16)2^r$ 时偶部分一致。规范点 T0≥4，同估计得两个第一奇次 $2T_r-1>(5/16)2^r$。规范点差初始 $\delta T=1$，坐标差 $(0,0,1,1,0)$；同步 split 保持 $\delta T>0$、$0\le\delta b_i\le\delta T$（新差为 $\delta T$、$\delta T-\delta b$，新参数差≥旧），所以规范点范数始终不同，独立于逆向刚性。故 $\Delta\ge(5/16)2^{d-5}=(5/512)2^d$，d≥10。与上界合并得 Θ(2^d)。常数最优性及 $M_d/2^d$ 是否收敛不是本文结论。

## 10. 依赖图与本轮状态

```
基本 parity / essential / dummy / polyhedral facts
  -> 3.2 product + 3.3 accessibility
  -> 4.1 canonical -> 4.2 path optimum
  -> essential recursion + 6.2 lifts -> 7.1 nested monoid
  -> 9.1 signed evaluation
  -> atom bounds / pair + free separation -> 10.5 noncancellation
  -> 11.1 abstract recovery -> 11.2 graded S reconstruction
  -> 11.3 lattice/coordinates -> 11.4 full weighted rigidity
  -> 12.1 dummy natural rigidity -> 13.1 exact finite identification
  -> 13.2 upper + independent FIFO lower -> 13.4
```

11.3 also depends directly on canonical point + 9.1, not 11.4. 11.1 is abstract and independent of all geometric results. FIFO lower uses forward monoid/geometric structure, not 11.4 or 13.1. Theorem 13.4 upper uses13.1. Path optimum is separate from finite buffer proof; the buffer only proves existence.

| 项目 | 本轮状态 |
|---|---|
| 3.3 | 补全任意 pair 投影及显式有限缓冲，英文源码改写 |
| 10.5 | 补全 FR 偶性、signed U 和 lift 持久性，英文源码改写 |
| 11.1 | 显式 normal form invariants、graded iso，英文源码改写；三排序条件弱化见本记录 |
| 11.3 | 完整环境格、well-defined extension、primitive normals、度数间隙，英文源码改写 |
| 11.4 | 补全 E 到 S 再到坐标的连接 |
| 12.1 | 检查 dummy multiplier 与指定签名位置，补充说明 |
| 13.1 | 检查最优 cutoff、截断消元和所有 relations 恢复，补充说明 |
| 13.4 | 检查上界与 FIFO 独立下界，补明 seed 和 M_d≤N 的使用 |
| 全文 Lean | 未完成；本轮未运行 Lean，v3 用户日志尚未提供 |
| 独立人类证明审查 | 未完成 |
| 条件必要性的完整分类 | 未完成，不影响原充分条件定理 |

## 11. 实际有限实验

`check_accessibility.py` 独立从 3–6 维取1–6整数权重的非递减多重集，直接建立全 sign inequalities；筛选 generic 和 essential 后按相同 W 去重。它不使用 canonical split generation，不调用前代验证器。测试 pair legal 的精确判据，检查盒 $[-1,2]^d$ 中各点闭锥及严格锥的乘积等价；分别用所有 signed norm≤2 moves 做 norm≤23 BFS，找到路径时用实际原不等式检查投影和缓冲提升，不找到时仅记录 bounded failure。结果见 run.log：20个不同 W，31个 winning pair，81856个格点，30条缓冲路径与30条投影路径通过；各有1组未在界内找到路径，不推断不可达。未覆盖所有真值表、所有权重或任意维数，也没有对 10.5–13.4 重新跑完整独立几何枚举。`search_abstract.py` 是补充有限搜索（自由度1–4、n≤8、三个严格排序条件、允许抵消），6030 组有序数据未见签名碰撞；这不证明无抵消可删除。该结果仅用于记录搜索范围。

## 12. 交接建议（不把建议当完成）

优先让下一审查者逐项复核4.1 dummy facets、4.2 shortest paths、9.1 signed-evaluation induction 与7.1 monoid presentation，再核验这里的新增段落。若希望形式化，先证明3.3显式 buffer lift 及10.5 signed U invariance，并核对 v3 Lean 几何模块的实际内核日志。再做独立从真值表/格点 series 到实际环境坐标的端到端重建。现有有限实验不是这些一般证明的替代。未重新核验外部书目、投稿政策或原创性，不声称独立人类审查已经完成。原9.1仍保留，当前稿件是证明完善候选稿而非已经正式可投的认证版。
