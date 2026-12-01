# 除幂包络、Witt 提升与一般纤维

### L18 frobModPd

在 $S/pS$ 上取 Frobenius 并与商映射 $S\to S/pS$ 复合，即 $x\mapsto\overline{x^p}$。若 $x\in\mathfrak d(S)$，则 $p!\mid x^p$ 且 $p\mid p!$，因此像为零。由商环泛性质，该环同态下沉为 $S/\mathfrak d(S)\to S/pS$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=19#L18)

### L25 IsCompleteTorsionFree.p_mem_pdIdeal

固定 $n\ge0$，写 $n!=p^v m$，其中 $v=v_p(n!)$ 且 $m$ 与 $p$ 互素。由 $p$ 进完备性，$pS$ 包含于 $S$ 的 Jacobson 根。Bézout 等式给出 $m$ 在 $S$ 中为单位，因为其一个倍数是 $1$ 加上 $pS$ 中的元素。故 $n!\mid p^v$。再用 `padicValNat_factorial_le` 的 $v\le n$，得 $n!\mid p^n$。这对每个 $n$ 成立，即 $p\in\mathfrak d(S)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=28#L25)

### L30 IsCompleteTorsionFree.isLocalHom_pdQuotientMk

若 $x\in\mathfrak d(S)$，则 $x^p\in pS$，因为 $p\mid p!\mid x^p$。由完备性 $pS$ 在 Jacobson 根内，且该根是根理想，故 $x$ 也在其中。把 $\mathfrak d(S)\subseteq\operatorname{Jac}(S)$ 代入 `isLocalHom_of_le_jacobson_bot`，商映射反映单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=32#L30)

### L37 IsCompleteTorsionFree.monoidHom_lift_bijective

设 $S$ 无 $p$ 挠且 $p$-进完备，$M$ 是交换幺半群，且取 $p$ 次幂是双射。若 $S$ 为零环，两边各有一个幺半群同态。其余情形由完备性知 $p$ 非单位。将约化分为 $S\to S/pS$ 与 $S/pS\to S/\mathfrak d(S)$，后者因为 $p\in\mathfrak d(S)$ 而有定义。乘法完美化是沿反复取 $p$ 次幂的逆极限。由于 $M$ 上该幂映射为双射，从 $M$ 到一个幺半群的同态唯一提升到其乘法完美化。完备性给出 $S$ 与 $S/pS$ 的乘法完美化之间的同构，因此第一个约化诱导同态集合之间的双射。第二个约化的逆把 $f:M\to S/\mathfrak d(S)$ 送到 $m\mapsto\mathrm{frobModPd}(f(m^{1/p}))$。在商的代表元上，Frobenius 映射与两商之间的约化按任一次序复合都给出 $p$ 次幂，因此 $f(m^{1/p})^p=f(m)$ 验证了两个逆律。复合这两个双射即得结论。 [除幂商上的 Frobenius 映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l18-frobmodpd) · [除幂理想包含 p](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l25-iscompletetorsionfreep_mem_pdideal) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=45#L37)

### L50 IsCompleteTorsionFree.existsUnique_witt_lift

设 $b$ 是满足 $p=0$ 的完美环，且给定环映射 $f:b\to S/\mathfrak d(S)$。当 $S$ 是零环时，所求提升是唯一的环映射。否则由 $p$-进完备性知 $S/pS$ 非零，因此复合 $b\to S/\mathfrak d(S)\to S/pS$ 也迫使 $b$ 非零，故 $b$ 的特征为 $p$。由 $b$ 完美，$\mathrm{frobModPd}\circ f$ 通过完美化的泛性质提升到 $S/pS$ 的完美化 $S^\flat$，再在该完美化中取 $p$ 次根，得到 $\tau:b\to S^\flat$。定义提升为
$$
g=\theta\circ W(\tau)
$$
其中 $\theta$ 是 Fontaine 映射。模 $p$ 时，$\theta$ 读出第零 Witt 坐标的完美化第零分量。因此若 $r^p=x_0$，则 $g(x)$ 模 $p$ 为 $\mathrm{frobModPd}(f(r))$，进一步模 $\mathfrak d(S)$ 为 $f(r)^p=f(x_0)$。

若两个环映射都满足约化条件，则在 Teichmüller 代表元上限制得到的两个乘法幺半群同态有相同的模 $\mathfrak d(S)$ 约化。由幺半群提升的唯一性，这两个同态相同。Witt 向量到 $S$ 的环映射由 Teichmüller 代表元上的值确定，因为这些值决定各有限 Teichmüller 展开式上的值，且 $S$ 为 $p$-进分离的。因此两提升相同。 [幺半群同态的唯一提升](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l37-iscompletetorsionfreemonoidhom_lift_bijective) · [Witt 环同态的外延性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l33-witt_hom_ext) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=60#L50)

### L67 IsBijOnCompletion.comp_bijective

设 $\kappa:C\to W$ 是在每个 $p$ 幂模下都诱导双射的 $S$-代数映射，且 $X$ 为 $p$-进完备的 $S$-代数。将 $X$ 的完备性沿 $S\to X$ 读作其 $S$-模的完备性。线性延拓定理给出沿 $\kappa$ 前合的 $S$-线性映射双射，特别给出代数映射的唯一性。对 $S$-代数映射 $f:C\to X$，取其线性延拓 $G:W\to X$。由 $\kappa(1)=1$ 得 $G(1)=1$。对固定 $t\in C$，映射 $y\mapsto G(\kappa(t)y)$ 与 $y\mapsto G(\kappa(t))G(y)$ 在 $\kappa(C)$ 上相等，因为 $f$ 保乘法。线性延拓的唯一性使二者在 $W$ 上相等。再固定任意 $x\in W$，利用交换律得到 $G(x\kappa(t))=G(x)G(\kappa(t))$ 对每个 $t$ 成立。对 $G(xy)$ 与 $G(x)G(y)$ 再用同一唯一性，得对所有 $y$ 相等。故 $G$ 是所求代数映射。 [完备目标的线性延拓定理](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l152-isbijoncompletionlinearmap_comp_bijective) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=74#L67)

### L76 类型类实例 L76

把晶体测试对象 $E$ 读作类型时，取其底层交换 $S$ 代数的元素类型。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source#L76)

### L78 类型类实例 L78

对正整数 $n$，`p_mem_pdIdeal` 给出 $n!\mid p^n$，又 $n\mid n!$。若 $nx=ny$，写 $p^n=nc$，将等式乘以 $c$ 即得 $p^n x=p^n y$。测试代数中 $p$ 正则，故 $p^n$ 正则，消去后得 $x=y$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=79#L78)

### L81 CrysTest.p_eq_zero_mod_pdIdeal

对 $E$ 使用 `p_mem_pdIdeal` 得 $p\in\mathfrak d(E)$，故 $p$ 在 $E/\mathfrak d(E)$ 中为零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=82#L81)

### L88 preEnvelope

在 $T\otimes_{\mathbb Z}\mathbb Q$ 内，对每个 $x\in J$ 及 $n\ge0$ 取 $x^n\otimes (n!)^{-1}$。这些元素与 $T$ 的像生成的 $T$ 子代数定义为 `preEnvelope`。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source#L88)

### L92 Envelope

令 $E$ 是 `preEnvelope` 的 $p$ 进完备化。$p$ 在环境环 $T\otimes_{\mathbb Z}\mathbb Q$ 中为单位，故若其子代数中的 $p x=p y$，可在环境环消去 $p$，再由包含单射得到 $x=y$。所以完备前 $p$ 正则，应用 `isCompleteTorsionFree_completion`，得到 $E$ 的完备性及其无 $p$ 挠性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=94#L92)

### L99 Envelope.existsUnique_lift

用 $h:T\to B$ 给 $B$ 一个 $T$ 代数结构。对 `preEnvelope` 的生成元 $x^n\otimes (n!)^{-1}$，假设给出 $h(x)^n=n!c$，其中 $c\in B$。它在 $B\otimes_{\mathbb Z}\mathbb Q$ 的像于是为 $(n!c)\otimes(n!)^{-1}=c\otimes1$。故整座预包络的像落在 $B\to B\otimes\mathbb Q$ 的像内。由 `HasUniqueDiv`，此包含是单射，取其到像的逆，得到延拓 $h$ 的代数映射 $F:\mathrm{preEnvelope}\to B$。`IsBijOnCompletion.comp_bijective` 将 $F$ 唯一延拓到 $p$ 进完备化，得到包络到 $B$ 的映射。

若另一映射也延拓 $h$，则它在预包络上的限制与 $F$ 相同。事实上，任一预包络元素 $x$ 都在 $T\otimes\mathbb Q$ 内，由 `IsLocalizedModule.surj` 存在非零整数 $m$ 使 $mx$ 来自 $T$。两映射在 $mx$ 上相同，故由 $B$ 无整数挠性可消去 $m$。最后应用完备延拓的唯一性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=109#L99)

### L113 Envelope.algebraMap_mem_pdIdeal

对 $x\in J$ 和任意 $n$，预包络中含生成元 $y_n=x^n\otimes(n!)^{-1}$。在张量积内核对 $n!y_n$ 等于 $x^n$ 的像，故 $x$ 的像属于预包络的除幂理想。`pdIdeal_le_comap` 把此整除条件传到完备化，得到结论。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=115#L113)

### L117 powers_le_comap_powers

若 $x\in\operatorname{powers}(p)$，则 $x=p^j$。环同态 $f$ 保持自然数及幂，故 $f(x)=p^j$ 属于陪域的 $p$ 幂子幺半群。等价地，$x$ 属于该子幺半群的原像。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=118#L117)

### L121 PadicTest.GenericRing

对测试对象 $c$，`GenericRing` 定义为乘法闭集 $\{1,p,p^2,\ldots\}$ 上对 $c.\mathrm{ProdRing}$ 作局部化，即 $c.\mathrm{ProdRing}[1/p]$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source#L121)

### L123 PadicTest.eq_zero_of_algebraMap_genericRing

若 $x$ 在 $c.\mathrm{GenericRing}$ 中为零，局部化的等式判据 `IsLocalization.Away.exists_of_eq` 给出某个 $j$ 使 $p^j x=0$。因 $p$ 在测试环中左正则，其每个幂也左正则，故 $x=0$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=125#L123)
