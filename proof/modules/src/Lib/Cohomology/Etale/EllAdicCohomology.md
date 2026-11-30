# 几何 ℓ 进上同调及其有限系数

### L22 ellAdicCoeff

对测试环 $A$ 先取 $\operatorname{Spec}A$ 上的局部常值 $\mathbb F_\ell$ 函数环，再取其 $\ell$ 典型 Witt 向量。把得到的 $\mathbb Z_\ell$ 模函子视为阿贝尔群值系数。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source#L22)

### L26 ellAdicPull

对 $M\to N$ 先作 Ext 第一变量的 $\mathbb Z_\ell$ 线性拉回，再把标量延到 $\mathbb Q_\ell$。拉回由零次态射的 Yoneda 复合给出，对该态射可加。张量延拓同样保持加法，故这些拉回对 $M\to N$ 加法依赖。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=27#L26)

### L31 ellAdicPull.comp

对纯张量，两次拉回等于沿 $\alpha$ 后接 $\beta$ 的复合一次拉回，这是 `H.map_comp`。两端为加法映射，张量归纳给所有 $x$ 的等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=32#L31)

### L36 geomPoints

对 $\operatorname{Spec}R$ 上的 $X$，其测试环 $B$ 上的几何点由 $x\in X(B)$ 及 $\omega:\Omega\to B$ 组成，要求两者给出的 $R$ 结构相同。概形态射把 $x$ 后复合，并保留 $\omega$。因为该态射在底上，兼容条件保持。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=38#L36)

### L42 ellAdicCohom

对 $X$ 取几何点函子的自由阿贝尔化 $N_X$，再取 $\mathbb Q_\ell\otimes_{\mathbb Z_\ell}\operatorname{Ext}^n(N_X,F)$，其中 $F$ 是 L22 的系数。概形箭头诱导测试点函子间的箭头，随后用 L26 拉回，因此所得函子是反变的。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=43#L42)

### L47 ellAdicCohom.galoisAction

给定 $\Omega$ 的 $R$ 代数自同构 $g$，在几何点上取 $\tau_g(\omega,x)=(\omega\circ g,x)$。恒等自同构给恒等映射，且 $\tau_{gh}=\tau_h\circ\tau_g$。拉回再逆转一次复合次序，故 $\tau_g^*$ 给出表示。若 $\Gamma$ 在 $\Omega$ 上按 $R$ 代数自同构作用，沿该作用同态复合，得到 $\Gamma$ 的表示。 [连续两次上同调拉回的复合公式](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean#l31-elladicpullcomp) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=50#L47)

### L52 ellAdicCohom.map_galoisAction

概形箭头改变 $x$ 分量，$g$ 的过渡映射改变 $\omega$ 分量，二者在点上交换。应用自由阿贝尔群函子，再按 L31 将复合的拉回写成拉回的复合，得所述等变性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=54#L52)

### L59 exists_ellAdicCoeff_modShortExact_pow

对测试环 $A$，记 $C$ 为其谱的局部常值 $\mathbb F_\ell$ 函数环。$C$ 完美，因为 Frobenius 在 $\mathbb F_\ell$ 上为恒等。将 $W(C)$ 截取前 $k$ 个坐标。长度 $k$ 有限，因此这些坐标可组装成一个局部常值的 $W_k(\mathbb F_\ell)$ 值函数。这个组装 `unflip` 与逐坐标取回互逆；截取和组装对测试环自然，并可在每个谱点用 Witt 截断同态验证其加法性。

由 `truncate_surjective`，任意截断向量可提升为完整的 Witt 向量，故截断满射。其核是前 $k$ 个坐标均为零的向量。由 Witt 向量的约化引理，此核为 $\ell^kW(C)$，且乘 $\ell$ 单射，从而乘 $\ell^k$ 也单射。`modShortExact_of_isReductionMod` 由逐对象的满射、核与单射给出系数函子的短正合列。 [Witt 向量的约化与坐标判据](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l218-witt_reduction_spec) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=66#L59)

### L71 exists_ellAdicCoeff_modShortExact

用第零 Witt 坐标作 $q$。Witt 约化引理表明它满射，核是 $\ell$ 的倍数，且 Witt 系数无 $\ell$ 挠。由 `modShortExact_of_isReductionMod`，逐对象的这些条件给短正合列。Witt 约化引理还给逐对象的 $\ell$ 进完备性，因而由 `IsCompleteTorsionFree.isDerivedComplete` 得导出完备性。上同调的导出完备性引理将其传到任一 $N$ 及次数的 Ext。 [系数约化给出短正合列](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l94-modshortexact_of_isreductionmod) · [导出完备性传到上同调](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l81-isderivedcompletecohomology) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=76#L71)

### L81 finite_H_ellAdicCoeff

令 $H$ 为整数系数 Ext，$q_*$ 为 L71 给出的约化映射。短正合列的长正合序列给 $\ker q_*=\ell H$。对有限群 $H^n(N,\mathbb F_\ell)$ 中每个在 $q_*$ 像内的元素选一个提升，其他元素可任取提升用的向量，例如零。以这个有限集合为指标构造有限自由 $\mathbb Z_\ell$ 模 $D$，令 $f:D\to H$ 把基向量送到所选向量。

对每个 $x\in H$，减去 $q_*(x)$ 对应的基向量的像后落在 $\ker q_*$，故 $x\in f(D)+\ell H$。$D$ 由 $\mathbb Z_\ell$ 的完备性和有限乘积而导出完备，$H$ 由 L71 导出完备。用导出完备模的逼近引理把模 $\ell$ 的逼近提升为精确原像，于是 $f$ 满射，故 $H$ 有限生成。 [导出完备模中由逼近求原像](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=86#L81)

### L91 IsCohomEquiv.bijective_ellAdicPull

在源、目标使用 L71 给出的同一短正合系数列。比较用系数恒等映射，故与约化交换。两边的整数系数 Ext 均导出 $\ell$ 完备，且题设给出模 $\ell$ 系数逐次比较双射。由导出完备情形的模参数比较引理，整数系数拉回也是逐次双射。把这些同构张量到 $\mathbb Q_\ell$，得到 L26 的拉回双射。 [导出完备时从模参数比较提升双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l109-comparisonisbijectiveof_mod) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean&view=source&end=94#L91)
