# Bessel 幺幂群的 Haar 坐标与紧积分域

记 $\mathcal U$ 为实位 Bessel 幺幂群，$\mathcal U^0$ 为固定框架的子群，$\mathcal S=\mathcal U\mathcal H$，其中 $\mathcal H$ 作用于正定中间块。先证明幺幂群在自由矩阵项中的 Haar 测度就是 Lebesgue 测度，再构造开胞腔估计所需的紧积分域。 [数学证明 · 幺幂矩阵的显式坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean)

### L23 mem_besselU0_iff_apply

$u\in\mathcal U$ 的条件是 $\operatorname{lev}(j)\le\operatorname{lev}(i)$ 时，第 $(i,j)$ 项等于单位阵对应项。属于 $\mathcal U^0$ 还要求每个框架列被固定，即这些列全都与单位阵相同。合并两项条件即得所述逐项刻画。 [Lean 源码 · 将层级条件和固定框架列合在一个逐项条件中](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=24#L23)

### L26 continuous_embedH

紧块的嵌入由固定的列矩阵 $W$ 写成 $I-WW^*+WhW^*$。底层矩阵依赖 $h$ 仿射线性，故连续，因而群值映射也连续。 [Lean 源码 · 用显式矩阵公式验证紧块嵌入连续](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=27#L26)

### L31 IsUnimodularHaar

这个条件要求 $\nu$ 是子群上的左 Haar 测度，也在右平移和反演下保持，且 $\sigma$ 有限。另要求一个可测权用于沿该子群的轨道积分，每条轨道上的权积分为一。 [Lean 源码 · Haar、右平移、反演与截断的各项条件](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=32#L29)

### L36 exists_dilation

令 $o=\varrho$，$r$ 为整个矩阵的阶。对 $T\ge1$ 取对角矩阵 $d$，第 $i$ 项为 $T^{o-\operatorname{lev}(i)}$。一对双曲基向量的层级之和为 $2o$，对应对角项乘积为一。中间层上指数为零，因此 $d$ 保持 Hermitian 形式，且 $\|d\|\le T^o$。共轭 $d^{-1}ud$ 的第 $(i,j)$ 项是 $T^{\operatorname{lev}(i)-\operatorname{lev}(j)}u_{ij}$。

若 $u\in\mathcal U$，则 $d^{-1}ud-I$ 的非零项只出现在 $\operatorname{lev}(j)>\operatorname{lev}(i)$，缩放因子至多 $1/T$。每项的模至多 $\|u\|/T$。由矩阵项的算子范数界，$\|d^{-1}ud-I\|\le r^2\|u\|/T$，故 $\|d^{-1}ud\|\le1+r^2\|u\|/T$。 [数学证明 · 矩阵项界给出算子范数界](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l88-l2_opnorm_le_of_apply) · [Lean 源码 · 构造对角伸缩并计算每个矩阵项](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=47#L34)

### L54 measurePreserving_conj_bessel

设 $S$ 由指定若干矩阵项等于单位阵对应项定义，并由 $\mathcal S$ 正规化。$S$ 是闭子群。对正规化 $S$ 的元素 $g$，共轭推前的 Haar 测度与原 Haar 测度 $\mu$ 相差正因子 $\chi(g)$，且 $\chi$ 乘法相容。取 $B=\{v\in S:\|v\|\le2\}$。它是含单位元邻域的紧集，故 $0<\mu(B)<\infty$。 [Lean 源码 · 定义正规化作用的 Haar 比例并取正有限的范数球](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=63#L51)

对任意 $s\in\mathcal S$，写成 $s=u\iota(h)$，其中 $u\in\mathcal U$。取 $T=\|u\|\ge1$，用 L36 的 $d$。对角共轭把每个非对角条目乘以非零标量，并保持对角项，故 $d$ 正规化 $S$。所以 $u'=d^{-1}ud$ 与 $u$ 的 $\chi$ 值相同。$\|u'\|\le1+r^2$。左乘关于 Euclidean 内积的酉矩阵 $\iota(h)$ 保持范数，且 Hermitian 对合矩阵 $J_1$ 给出 $g^{-1}=J_1g^*J_1$，故群元及其逆的算子范数相等。因此 $s'=\iota(h)u'$ 满足

$$
\chi(s')=\chi(s),\qquad \|s'\|=\|(s')^{-1}\|\le1+r^2 .
$$

共轭映射 $v\mapsto s'v(s')^{-1}$ 的 $B$ 原像包含于 $\{v\in S:\|v\|\le2(1+r^2)^2\}$。这个范数球紧。因此 $\chi(s)\mu(B)$ 有与 $s$ 无关的有限上界。正乘法特征在整个群上有界，必恒为一，因为若某个值大于一，其正整数幂无界，而小于一则其逆元值大于一。故 $\mathcal S$ 的共轭保持 $\mu$。 [Lean 源码 · 用对角伸缩和紧块给 Haar 比例统一上界](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=73#L64)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=73#L54)

### L75 exists_measurePreserving_freeEntries

设 $S$ 由位置条件 $P$ 规定。第一块第 $a$ 行的自由复项条件为 $P(a,i)$ 不成立且 $\operatorname{lev}(i)<2o-a$。再保留对偶对角位置的虚部。对固定 $g\in\mathcal U$，展开

$$
ug=u+g-I+(u-I)(g-I).
$$

在第 $a$ 行、第 $j$ 列的最后一项中，可能贡献的中间指标 $i$ 必须满足 $P(a,i)$ 不成立且 $\operatorname{lev}(i)<\operatorname{lev}(j)$。当 $j$ 是自由复项位置时，这些 $i$ 都是本行的自由位置，且处在更低层。因而自由复项只经历一个对角为一的三角线性变换再加常量，实 Jacobian 为一。若 $j=e_a^*$，其层级为 $2o-a$，虚部的变化同样只依赖这些复自由项，形式为原虚部加上线性函数与常量。这是保持 Lebesgue 测度的逐纤维平移。合起来得到所需的保测变换。 [Lean 源码 · 用层级约束将右乘改写成三角变换与纤维平移](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=86#L75)

### L91 IsUnimodularHaar.of_freeEntries

另设 $S\le\mathcal U$ 并由 $\mathcal S$ 正规化，自由项映射 $f$ 单射且将 $\nu$ 推为 Lebesgue 测度。闭子群 $S$ 局部紧且为标准 Borel 空间，单射可测的 $f$ 是可测嵌入，因此 $\nu$ 是 $\sigma$ 有限的。对 $g\in S$，L75 给出 $f(ug)=T_g(f(u))$，且 $T_g$ 保 Lebesgue 测度。两份测度 $\nu$ 与右平移后的 $\nu$ 沿 $f$ 的推前相同，由可测嵌入可知它们相等。 [Lean 源码 · 用自由坐标推前的单射性证明右不变性](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=101#L91)

取 $S$ 上的左 Haar 测度。L54 使它也在 $S$ 的共轭下保持，而右平移可写成先共轭再左平移，故它也是右 Haar 测度。由右不变测度的唯一性，$\nu$ 是它的比例倍数。把自由坐标中的归一化 Gaussian 拉回，$\nu$ 下的积分为一，所以该比例因子严格为正且有限。于是 $\nu$ 为双侧 Haar 测度，反演也保测。闭子群对 $G_1$ 的左作用是 proper 的，因为 $(s,g)\mapsto(sg,g)$ 的像由 $xg^{-1}\in S$ 刻画，这个映射是闭嵌入。沿此作用应用截断存在引理，得到所需的轨道归一化。 [适当作用的截断函数存在性](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l43-hascutoff_of_proper) · [Lean 源码 · 比较 Haar 测度、用 Gaussian 确认正比例并取得轨道截断](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=104#L94)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=104#L91)

### L108 continuous_unipotentOf

幺幂元的矩阵由 $A,B$ 的实线性项和二次项 $AA^*$ 构成。各矩阵项连续，故群值映射连续。 [Lean 源码 · 展开显式幺幂矩阵并用矩阵运算的连续性](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=109#L108)

### L111 continuous_liftUnitri

框架提升的公式使用上三角坐标、矩阵乘法和伴随矩阵。伴随矩阵的各项是多项式，故整个提升连续。 [Lean 源码 · 用上三角提升的矩阵公式验证连续性](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=112#L111)

### L121 besselHaar₀_spec

在参数 $(A,B)$ 中，自由项由全部 $A$ 项、$C=S(B)-AA^*/2$ 的严格上三角项和对角虚部组成。把实矩阵 $B$ 变为 $S(B)$ 的这些独立坐标，是保测实线性同构。对于每个非对角指标对，两个实参数经带 $1/\sqrt2$ 的正交变换成为一个复数的实部和虚部，对角参数直接成为虚部。固定 $A$ 后，换用 $C$ 只平移这些坐标。故参数到自由项是保测且单射的。参数化 $U(A,B)$ 覆盖 $\mathcal U^0$，所以自由项确定群元素，并将坐标测度 $\nu_0$ 推前为 Lebesgue 测度。 [斜 Hermitian 矩阵的实坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l27-skewofreal) · [Lean 源码 · 验证坐标平方和保持，并将二次项处理成纤维平移](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=143#L116)

### L145 isUnimodularHaar_besselHaar₀

固定框架子群由 L23 的矩阵项条件给出，位于 $\mathcal U$ 中，且由 $\mathcal S$ 正规化。L121 给出单射且保测的自由项映射。将这些条件代入 L91，即得 $\nu_0$ 是带截断的双侧 Haar 测度。 [Lean 源码 · 将固定框架子群代入自由项的 Haar 判据](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=147#L145)

### L151 injective_freeEntries_besselU

若 $u,v\in\mathcal U$ 有同样的自由项，对两者同时右乘 $v^{-1}$。由 L75，$uv^{-1}$ 的自由项与单位阵相同。自由项含框架矩阵的全部严格上三角坐标，其余框架项由幺幂条件规定，因此 $uv^{-1}$ 固定框架。它在 $\mathcal U^0$ 的自由项也与单位阵相同。L121 的单射性给出 $uv^{-1}=1$，即 $u=v$。 [Lean 源码 · 右乘逆元后用固定框架坐标的单射性](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=157#L149)

### L162 exists_tube

记 $\nu_0$ 为 $\mathcal U^0$ 的 Haar 测度。设 $T\ge8r$，要找正有限测度的 $\Omega\subset\mathcal U^0$ 和紧集 $B\subset G_1$，使 $\Omega\{z:\|z\|\le T\}\subset B$，并对每个 $y$ 有 $\nu_0\{u:uy\in B\}\le T\nu_0(\Omega)$。还要求 $B$ 内范数至多 $T^{20(o+1)}$。 [Lean 源码 · 紧集、包含关系和各轨道上的统一积分界](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=165#L159)

**选体积增长缓慢的一层。** 对 $T^6$ 使用 L36，记 $j(u)=d^{-1}ud$，并令

$$
A_i=\{u\in\mathcal U^0:\|j(u)\|\le i+2\},\qquad M=10r^2.
$$

因 $M+2\le T^2$，范数球覆盖公式可取 $D=1$、$R=M+2$、$K=T^5$，因为 $3R^2\le3T^4\le T^5$。又 $\|j(u)-I\|\le1$ 蕴含 $u\in A_0$，所以

$$
\nu_0(A_M)\le T^{5\cdot 2r^2}\nu_0(A_0)=T^M\nu_0(A_0).
$$

若每相邻一层的体积都严格增至 $T$ 倍以上，则与此不等式矛盾。故有 $i<M$ 满足 $\nu_0(A_{i+1})\le T\nu_0(A_i)$。取 $\Omega=A_i$。它是紧范数球沿闭子群和共轭的原像，因此紧。它还包含单位元邻域，故 $0<\nu_0(\Omega)<\infty$。 [数学证明 · 范数球的有限覆盖公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering) · [Lean 源码 · 比较首尾体积并选取相邻层](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=180#L166)

**构造紧集并控制任意轨道。** 令 $B=\Omega\{z:\|z\|\le T\}$。这是两个紧集的乘积像。由于 $\|d\|\le T^{6o}$ 及 $i+2\le T^2$，每个 $uz\in B$ 满足

$$
\|uz\|\le \|d\|\,\|j(u)\|\,\|d^{-1}\|\,\|z\|
\le T^{12o+3}\le T^{20(o+1)}.
$$

固定 $y$。若轨道纤维非空，选一个 $u$ 使 $uy=sz$，其中 $s\in\Omega$、$\|z\|\le T$。另任取纤维中的 $v$，写 $vy=qw$，其中 $q\in\Omega$、$\|w\|\le T$。则

$$
q^{-1}vu^{-1}s=wz^{-1}\in\mathcal U^0,\qquad
\|wz^{-1}\|\le T^2.
$$

伸缩公式使这个元素在 $j$ 下的范数至多 $1+r^2/T^4$。因此

$$
\|j(vu^{-1}s)\|\le(i+2)(1+r^2/T^4)\le i+3.
$$

末步用 $i+2\le T^2$ 与 $r\le T$。所以 $v\in A_{i+1}s^{-1}u$，整个纤维包含在一个右平移内。右 Haar 不变性给出其测度至多 $\nu_0(A_{i+1})\le T\nu_0(\Omega)$。空纤维的测度为零。 [Lean 源码 · 用轨道上的两个表示相除，再将纤维吸收到下一层](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=190#L179)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=190#L162)

### L197 measurePreserving_freeEntries_besselHaar

将框架坐标 $x$ 的 Lebesgue 测度与固定框架的测度的乘积沿 $(x,u_0)\mapsto u_0\widetilde x$ 推前，得到 $\mathcal U$ 的坐标测度。因 $u_0$ 固定框架，矩阵在框架上的自由项恰好恢复 $x$。其余自由项对应固定框架子群的坐标条件。对固定 $x$，L75 表明从 $u_0$ 的自由项到 $u_0\widetilde x$ 的这些项是保测变换。先在每个纤维上用 L121，再对 $x$ 积分，得到全体自由项的 Lebesgue 测度。 [Lean 源码 · 将自由项拆成框架部分与固定框架部分，并逐纤维推前](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=207#L192)

### L209 整个 Bessel 幺幂群的 Haar 测度

$\mathcal U$ 由逐项上三角条件给出，且 $\mathcal S$ 正规化它。L151 给出自由项单射，L197 给出保测性。应用 L91，得到 $\mathcal U$ 上选定测度的双侧 Haar 性和轨道截断。 [Lean 源码 · 用自由项判据得到整个幺幂群的 Haar 实例](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=211#L209)

### L213 sigmaFinite_G₁

$G_1$ 在有限维矩阵空间中是闭嵌入，可由可数个增大的紧范数球覆盖。Haar 测度在这些紧集上有限，所以是 $\sigma$ 有限测度。 [Lean 源码 · 由实位群的拓扑结构得到 Haar 测度 σ 有限](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=214#L213)
