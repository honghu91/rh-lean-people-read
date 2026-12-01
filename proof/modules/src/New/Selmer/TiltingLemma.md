# 用辅助位点的线性关系缩短 Selmer 模

### L18 evalConjPair

给定群元素 $g$，将余循环函数 $c$ 送到一对值 $(c(g),c((g^c)^{-1}))$。两项都是线性求值。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=19#L17)

### L21 mem_selmerZ1_of_mem_selmerModule

将用全局关系定义的 Selmer 余循环看成带局部条件的余循环。它连续、满足余循环公式，并因允许分歧集合包含在 $P\cup Q$ 而在其外非分歧。对每个指定局部分解群，限制来自原余循环，故落入由较小关系集 $K\subseteq L$ 定义的局部余循环模。全虚域不再有实位点条件。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=25#L21)

### L33 IsPencil.char_tame_gen

$h_w$ 在 $w$ 的温和生成元上取加法值 $1$。若 $w\ne v$，辅助性保证 $v$ 和 $\bar v$ 均在它的分歧模数外，所以 $h_w(\gamma_v)$ 为平凡值。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=35#L33)

### L40 IsPencil.pointChar_idOrConjInv

将各 $h_w$ 乘入 $\chi=\prod_w y_w^{h_w}$。在 $\gamma_v$ 处只剩第 $v$ 项，得 $\chi(\gamma_v)=y_v$。当 $v\ne P_0$ 时，在 $\phi_v$ 处只剩辅助位点那一项，得 $y_{P_0}$。反圆分特征在共轭后取逆，所以再取共轭逆元时值相同。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=44#L37)

### L50 IsPencil.length_le_of_drop_ties

设 $u^{\ell^k}=1$，参数沿直线取 $y_v=1+t_{v,i}(u-1)$，指定的辅助位点参数为 $u$。由 $k+2M\le N$，这些参数模 $\ell^M$ 是 $\ell^N$ 次单位根，故定义扭转表示 $R$。删除一条系绳时，新增长度是无线性关系与有关系两个模的相对长度，即线性映射 $c\mapsto c(\gamma_v)-t_{v,i}c(\phi_v)$ 在放宽后模上的像长度。共轭逆元侧同样处理，多条关系的总成本至多各项之和。 [直线参数模幂的单位根性质](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l88-dvd_one_add_mul_pow_sub_one) · [Lean 源码 · 约化为逐关系估计](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=74#L46)

基表示在新位点非分歧，所以 $R(\gamma_v)=y_v I$。范数在模 $\ell^N$ 下为 $1$，而系数模和扭转的阶满足温和仿射作用引理的整除条件。因此 Frobenius 和惯性生成元的仿射作用交换。比较它们的两种复合在原点的值，得到

$$
(R(\phi_v)-1)c(\gamma_v)=(y_v-1)c(\phi_v).
$$

对普通辅助位点，当 $t_{v,i}\ne0$，系绳配置保证基表示的 $\phi_v$ 模 $\ell^M$ 为恒等，故 $R(\phi_v)=u I$。又 $y_v-1=t_{v,i}(u-1)$，上式说明系绳差被 $R(\phi_v)-1$ 消去。若 $t_{v,i}=0$，右边直接为零。若移去指定辅助位点的系绳，假设 $u=1$，所有扭转参数都等于 $1$，仍得同样的核条件。共轭逆元侧亦然。将 Frobenius 换成约化相同的给定元素 $w$，这个乘法核的长度至多 $v(\det(u\rho(w)-1))$。对所有被移去的关系相加。 [温和仿射作用](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean#l44-tame_affineaction) · [行列式控制约化核的长度](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l136-length_ker_le_addval_det) · [Lean 源码 · 仿射交换和核长度](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=87#L75)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=87#L50)

### L94 IsPencil.length_le_of_unseen_class

设已有带系绳的 Selmer 模 $X(J)$，模数 $a\mid\ell^M$，且包含一个有单位坐标的余循环 $y$。假设对每个可以加入的辅助素数，旧余循环的 Frobenius 成对取值都能由放宽该位点分歧后的惯性成对取值实现。要证明在这种条件下，旧模长度已至多平衡预算 $\beta$。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=99#L89)

令 $U$ 为模 $\ell^M$ 的表示核与模 $\ell^{M+1}$ 的圆分特征核的交。取由 $\gamma$ 和其共轭逆元生成的正规子群，与全群作交换子，再同 $U$ 及共轭条件相交，得到用于计数的正规子群 $H$。指定辅助位点的温和生成元 $z$ 及其共轭均在 $U$ 中。整余边界满足原关系和旧系绳，因为新增允许分歧处的惯性作用平凡，且非零斜率对应的 Frobenius 在模数内也作用平凡。分裂素数关系定理给出 Selmer 对偶关系族、在 $U$ 上的扩展，以及将关系数与局部长度联系起来的基数不等式。 [分裂素数的 Selmer 关系定理](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean#l56-selmerz1exists_split_primes_relations) · [Lean 源码 · 定义子群和构造对偶关系](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=134#L100)

核对该对偶关系族满足共轭计数引理。对每个 $zh\in zH$，用辅助素数选择定理使新 Frobenius 接近 $zh$，保持旧特征值和共轭值，并避开关系定理的例外集。假设给出一个放宽的余循环，其新惯性成对取值等于 $y$ 的 Frobenius 成对取值。若另一温和生成元为互反公式所用，可取适当整数倍使两处取值匹配。把所得余循环代入新位点及其共轭的互反和，得到对偶关系在 $zh$ 和 $(zh)^c$ 上与 $y$ 的配对相等。由此满足共轭计数所需的陪集等式。 [Lean 源码 · 选择新位点并应用互反律](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=198#L168) · [对偶同态的共轭计数](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l19-card_le_torsion_of_isotropic)

因此对偶关系个数至多某个标量挠子模的基数，标量为 $\alpha-\chi(g^c)\alpha'$。把基数比较换成长度。对 $\gamma$ 求值在余边界上满射，因为 $s-1$ 是单位，故可从长度中扣除这部分，留下在 $\gamma$ 上为零的模。在旧辅助位点，系绳使惯性值由 Frobenius 值决定，两值都为零时局部余循环为零，所以每处的局部长度至多一个系数模的长度。扣除这些项后，基数不等式剩下的正是平衡条件中的局部长度和标量差成本，故 $\operatorname{length}X(J)\le\beta$。 [Lean 源码 · 从关系计数到平衡预算](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=167#L135)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=198#L94)

### L206 tilting

设 $O$ 为离散赋值环，$O/I$ 为 Artin 商模。给定 $O$ 线性映射 $\Phi_0,\Phi_1:B\to(O/I)^m$ 和子模 $Y$。令 $Z$ 为随 $s$ 变化的 $Y\cap\ker(s\Phi_0-\Phi_1)$ 之和。每个这样的子模上有 $\Phi_1=s\Phi_0$，故 $\Phi_1 Z\subseteq\Phi_0 Z$。将 $\Phi_0 Z$ 拉回自由模 $O^m$ 得子模 $D$，它是秩至多 $m$ 的有限自由模。用自由模的投射性选 $\sigma:D\to Z$ 提升约化映射 $D\to\Phi_0 Z$，再把 $\Phi_1\sigma$ 沿同一个约化映射提升为 $D$ 上的端同态 $T$。 [Lean 源码 · 提升到自由模](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=217#L204)

$T$ 的剩余特征多项式至多有 $m$ 个根。若 $s$ 的剩余类避开这些根，$s-T$ 可逆。对任一 $\Phi_0 Z$ 的元素，先在 $D$ 提升，经 $(s-T)^{-1}$ 后再用 $\sigma$，可写成 $(s\Phi_0-\Phi_1)$ 在 $Z$ 上的值。因此该映射的像至少与 $\Phi_0 Z$ 一样长。比较两映射的核长度，得 $Y\cap\ker(s\Phi_0-\Phi_1)$ 的长度至多 $Z\cap\ker\Phi_0$ 的长度。后者包含于 $Y\cap\ker\Phi_0\cap\Phi_1^{-1}(\Phi_0Y)$，得到结论。 [Lean 源码 · 避开剩余根并比较长度](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=224#L218)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=224#L206)
