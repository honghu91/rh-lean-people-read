# 驯分歧局部特征和各向同性直线的稳定子

### L29 SplitTameChar

记录 $[U(1)]$ 的特征 $\nu$ 及其权 $e$、驯分量 $\psi$，并给出非空有限集 $S$。$S$ 与其共轭不交，$\psi_w$ 恰在 $w\in S$ 时非平凡，并且所有无限处上的权 $e(v)$ 均为正。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=35#L29)

### L44 ReadsAt

$\pi$ 读取 $A$ 处的分量需满足三项条件。$A$ 与其共轭不交；$\pi(x)$ 整当且仅当 $1_Ax$ 是整有限阿代尔；$\pi$ 连续，并有连续加法截面 $\sigma$，使 $\pi\sigma=\mathrm{id}$ 且 $\sigma\pi(x)=1_Ax$。此处 $1_A$ 为在 $A$ 取 $1$、别处取 $0$ 的幂等元。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=49#L44)

### L53 localChar

在乘积域的单位群上，把 $t$ 的每个分量 $t_i$ 嵌成只在 $i$ 处取该值的有限伊代尔。取 $\xi_{\rm fin}(\operatorname{locIdele}_i(t_i))\,(\sqrt{\|t_i\|})^k$ 对所有 $i\in P$ 的积。每个分量非零使平方根范数为正，范数乘法性保证这是单位群同态。用 `MulChar.ofUnitHom` 将其在非单位上延拓为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=54#L53)

### L61 ReadsAt.star

设 $\pi$ 有给定截面 $\sigma$。共轭是对合，所以共轭处集合仍与其共轭不交。由 `v_star_apply`，$\overline x$ 在 $A$ 各处整恰好当 $x$ 在共轭处集合整，这给出 $\pi\circ\mathrm{star}$ 的整性条件。连续性由复合得到。新截面取 $\sigma'(y)=\overline{\sigma(y)}$，它连续且可加；两次共轭互消，故 $(\pi\circ\mathrm{star})\sigma'=\mathrm{id}$。另一方面，$\sigma'(\pi(\overline x))=\overline{1_A\overline x}=1_{\mathrm{star}^{-1}(A)}x$，其中用 `star_idem`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=64#L61)

### L67 SplitTameChar.readsAt

由 $\mathfrak c$ 的 `star_notMem`，其有限集 $S$ 与共轭不交。取连续投影 $\operatorname{evalPlaces}_S$ 和以零延拓的连续加法截面 $\operatorname{adeleOfLocal}_S$。先延拓再投影还原原来的 $S$ 分量，先投影再延拓则给出 $1_Sx$，分别由 `evalPlaces_adeleOfLocal` 与 `adeleOfLocal_evalPlaces`。局部乘积环的整性逐分量检查，等价于 $1_Sx$ 全局整。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=69#L67)

### L75 residueAt

先投影到 $i$ 处。整局部乘积环的每个分量都在相应整数环中，所以可将投影限制到 $\mathcal O_i$。再与 $\mathcal O_i\to k_i$ 的剩余映射复合。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=77#L75)

### L81 namedVector

把有限阿代尔向量还原成矩阵，对条目应用 $\pi$，再由 $\Psi$ 取值。用这个函数在 $A$ 处的 Schrödinger 模型中对真空向量施加命名算子，得到相应的 Schwartz 向量。`ReadsAt` 记录 $\pi$ 所读取的分量。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L81)

### L85 localDatum

用 `integrated` 将给定的实坐标真空模型向量 $v$ 与 `namedVector` 给出的有限处向量合在一起。有限部分在 $A$ 处由 $\Psi$ 与 $\pi$ 指定，其余处用真空。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L85)

### L88 thetaIntegral

对固定的 $g\in U(S)(\mathbb A)$，将由 $a,b,f$ 决定的双变量 theta 核 $h\mapsto\theta_{a,b,f}(g,h)$ 按 $T$ 的商测度在 $[U(T)]$ 上积分，定义该函数在 $g$ 的值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L88)

### L92 evalPlaces_mem_O

若 $x$ 是整有限阿代尔，则 $x_w$ 对每个有限处均整。投影到 $P$ 仍逐分量整，故在局部乘积的整数环里。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L92)

### L94 isUnit_iff_residueAt_ne_zero

$\mathcal O=\prod_{i\in P}\mathcal O_i$ 中的元素可逆当且仅当每个分量可逆，分量逆元可组装成全局逆元。局部环中元素可逆当且仅当它不在极大理想，也就是它的剩余类非零。逐分量应用即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=95#L94)

### L97 residueAt_eq_zero

由 `residue_eq_iff_valuation_sub_lt_one`，$u_i$ 与 $0$ 有相同剩余类当且仅当 $v_i(u_i-0)<1$，化简即可。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=98#L97)

### L100 isIntegralUnit_iff_v_eq_one

若 $t$ 是整单位，其每个分量值至多为 $1$，而 `isUnit_iff_residueAt_ne_zero` 与 `residueAt_eq_zero` 又给出每个值至少为 $1$。所以各值等于 $1$。反过来，值均为 $1$ 保证 $t$ 整且各剩余类非零，由 `isUnit_iff_residueAt_ne_zero`，$t$ 在整环中可逆。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=102#L100)

### L108 SplitTameChar.χ

将 $\nu$ 的基变换特征作为 `localChar` 的输入，取 $k=0$ 及 $P=S$。所以单位上的值是支撑在 $S$ 的伊代尔 $t$ 的 $\nu(t/\overline t)$，而在非单位上由构造取零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L108)

### L110 SplitTameChar.localChar_apply_of_isUnit

由 `isIntegralUnit_iff_v_eq_one`，整单位 $u$ 的每个分量的赋值为 $1$，所以其局部绝对值为 $1$，范数幂因子消失。对 $i\in S$，其共轭处不在 $S$；这既保证 $i$ 分裂，也给出共轭处的驯特征平凡。用 `HasWeight.baseChange_finPart_locIdele`，得到第 $i$ 个基变换特征在该分量上的值就是 $\psi_i(\operatorname{res}_i u)$。取积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=115#L110)

### L117 SplitTameChar.nu_apply_of_integral

对有限部分整的范数一阿代尔 $u$，`HasWeight` 把 $\nu(u)$ 写成无限处权因子乘有限处剩余特征积。`finprod_tame_eq_prod_reduceU1` 用处外驯特征平凡把后者缩为 $S$ 上的积。由 `isUnit_reduceAt_unitary`，$u$ 在 $S$ 各处的剩余类可逆，因而 $S$ 分量由 L94 是整单位。用 `localChar_apply_of_isUnit`（$k=0$），$S$ 上的积恰为 $\chi(\operatorname{evalPlaces}_S u_{\rm fin})$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=120#L117)

### L123 SplitTameChar.tameLocalChar

取有限剩余环 $\prod_{i\in S} k_i$、逐分量归约和剩余特征 $\eta(r)=\prod_{i\in S}\psi_i^{-1}(r_i)$。乘法及 $1$ 逐项保持，任何非单位至少一处为零，所以 $\eta$ 在它上面为零。归约逐项满射；其核由各个分量都在相应极大理想刻画，等于 $\varpi\mathcal O$，其中 $\varpi$ 在每个分量是一致化元。

证 $\eta$ 本原。任取非零 $a$，选一个分量 $a_i\ne0$。因 $\psi_i$ 非平凡，取 $x\in k_i^\times$ 使 $\psi_i(x)\ne1$。令 $y_i=(x-1)/a_i$，其余分量 $y_j=0$。此时 $1+ay$ 在第 $i$ 项是 $x$，其余为 $1$，故 $\eta(1+ay)=\psi_i^{-1}(x)\ne1$。记 $\chi_k$ 为对 $\nu$ 作基变换后以指数 $k$ 构造的局部特征。若 $u$ 是整单位，由 `localChar_apply_of_isUnit` 取逆，得到 $\operatorname{invOnUnits}(\chi_k)(u)=\eta(\operatorname{res}(u))$。若 $u$ 是整环中的非单位，至少一个剩余类为零，两边均为零。这验证了 `TameLocalChar` 的其余条件。 [局部特征在整单位上的取值公式及证明](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean#l110-splittamecharlocalchar_apply_of_isunit) · [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=129#L123)

### L140 componentsAt

先取阿代尔的有限部分，再用 `evalPlaces` 投影到 $\mathfrak c.S$。两个环同态的复合就是所需的分量映射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L140)

### L143 atPlaces

先将有限酉群中的元素视作有限阿代尔上的可逆矩阵，然后沿环同态 $\operatorname{evalPlaces}_P$ 逐项取像。该映射保乘法及逆矩阵，给出所述群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=145#L143)

### L150 IsEquivariantLift

这组条件要求 $M$ 中的函数为支撑在有左逆矩阵上的 Schwartz–Bruhat 函数，$\mathcal D$ 把它们送到 $X$ 上的自守函数。对支撑在 $S$ 的 $g$，将 $\Psi$ 的矩阵自变量由 $\operatorname{atPlaces}_S(g)$ 左乘所得的 $\Phi$ 仍在 $M$；并要求 $\mathcal D\Phi(xg)=\rho(\det\operatorname{atPlaces}_S(g))\,\mathcal D\Psi(x)$。对标准层中在 $S$ 处平凡的 $k$，要求 $\mathcal D\Psi(x(1,k))=\mathcal D\Psi(x)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=156#L150)

### L163 atRealPlace

逐条目取阿代尔的无限部分在 $v$ 处的复坐标，形成同样行列指标的复矩阵。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L163)

### L167 RepresentedBy

对每个无限处 $v$，要求存在复方阵 $c$，使 $c^\ast\operatorname{diag}(t)c$ 恰为 $T$ 在该处的分量。见证 $c$ 可以依赖 $v$，这里只要求存在相应的合同表示。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L167)

### L171 gram_map_real

无限处分量映射同时保环运算和共轭，因此逐项作用与矩阵乘法及共轭转置交换。标准形式 `stdForm` 在该处的分量正是 $\operatorname{signMatrix}(s)$。对 $x^\ast\operatorname{stdForm}(s)x$ 逐项取分量便得左边。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=172#L171)

### L179 lineRadical

给定 $q=(c,b)$，先把 $c$ 经阿代尔标架变成 $V.x^{-1}c$，并以 $2b$ 作为第二坐标。将两者传给分裂 $D$ 的幺幂根基元素构造 `radicalElt`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=180#L179)

### L184 lineLevi

第一个分量将伊代尔 $a$ 送到标量矩阵 $a^{-1}$，第二个分量取 $U(V)(\mathbb A)$ 上的恒等同态。两个同态取积再复合 $D$ 的 Levi 映射，得到在直线上作用为 $a^{-1}$、在 $V$ 上作用为给定酉元素的同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=185#L184)
