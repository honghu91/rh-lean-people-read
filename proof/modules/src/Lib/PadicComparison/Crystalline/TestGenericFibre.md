# 除幂包络、Witt 提升与一般纤维

### L18 frobModPd

在 $S/pS$ 上取 Frobenius 并与商映射 $S\to S/pS$ 复合，即 $x\mapsto\overline{x^p}$。若 $x\in\mathfrak d(S)$，则 $p!\mid x^p$ 且 $p\mid p!$，因此像为零。由商环泛性质，该环同态下沉为 $S/\mathfrak d(S)\to S/pS$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=19#L18)

### L25 IsCompleteTorsionFree.p_mem_pdIdeal

固定 $n\ge0$，写 $n!=p^v m$，其中 $v=v_p(n!)$ 且 $m$ 与 $p$ 互素。由 $p$ 进完备性，$pS$ 包含于 $S$ 的 Jacobson 根。Bézout 等式给出 $m$ 在 $S$ 中为单位，因为其一个倍数是 $1$ 加上 $pS$ 中的元素。故 $n!\mid p^v$。再用 `padicValNat_factorial_le` 的 $v\le n$，得 $n!\mid p^n$。这对每个 $n$ 成立，即 $p\in\mathfrak d(S)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=28#L25)

### L30 IsCompleteTorsionFree.isLocalHom_pdQuotientMk

若 $x\in\mathfrak d(S)$，则 $x^p\in pS$，因为 $p\mid p!\mid x^p$。由完备性 $pS$ 在 Jacobson 根内，且该根是根理想，故 $x$ 也在其中。把 $\mathfrak d(S)\subseteq\operatorname{Jac}(S)$ 代入 `isLocalHom_of_le_jacobson_bot`，商映射反映单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=32#L30)

### L37 IsCompleteTorsionFree.monoidHom_lift_bijective

若 $S$ 为零环，两边各有一个幺半群同态。其余情形可由完备性知 $p$ 非单位。把约化分为 $S\to S/pS$ 和 $S/pS\to S/\mathfrak d(S)$，后者由 `p_mem_pdIdeal` 定义。对第一个约化，用 `liftMonoidHom` 将来自完美幺半群 $M$ 的映射识别为到乘法完美化的映射，再用 `quotientMulEquiv` 识别 $S$ 与 $S/pS$ 的乘法完美化，得到同态集合的双射。对第二个约化，其逆把 $f:M\to S/\mathfrak d(S)$ 送到 $m\mapsto\mathrm{frobModPd}(f(m^{1/p}))$。在商代表元上，`frobModPd` 与两商之间的约化按任一次序复合都给出 $p$ 次幂，所以由 $f(m^{1/p})^p=f(m)$ 检验两个逆律。两步复合即所求。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=45#L37)

### L50 IsCompleteTorsionFree.existsUnique_witt_lift

零环 $S$ 的情形由唯一的常值环同态解决。否则 $S/pS$ 非零，$b\to S/\mathfrak d(S)\to S/pS$ 迫使 $b$ 非零，且 $p=0$ 给出特征 $p$。将 $\mathrm{frobModPd}\circ f$ 由 `Perfection.lift` 提升到 $S/pS$ 的完美化，再施加其中的 $p$ 次根自同构，得到 $\tau:b\to S^\flat$。定义
$$
g=\theta\circ W(\tau)
$$
，其中 $\theta$ 是 `fontaineTheta`。由 `mk_fontaineTheta`，模 $p$ 时 $\theta$ 读出第零 Witt 坐标的完美化第零分量。因此若 $r^p=x_0$，则 $g(x)$ 模 $p$ 等于 $\mathrm{frobModPd}(f(r))$，进而模 $\mathfrak d(S)$ 等于 $f(r)^p=f(x_0)$。

若两环映射都满足此条件，则在 Teichmüller 代表元上限制得到的两个乘法幺半群同态有相同的模 $\mathfrak d(S)$ 约化。由 `monoidHom_lift_bijective` 的单射性，它们相同。由 $p$ 进分离性，Witt 向量环到 $S$ 的环映射由其 Teichmüller 值确定，故两提升相同。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=60#L50)

### L67 IsBijOnCompletion.comp_bijective

把 $X$ 的完备性沿 $S\to X$ 读作其 $S$ 模的 $p$ 进完备性。`IsBijOnCompletion.linearMap_comp_bijective` 给出沿 $\kappa$ 预合成的 $S$ 线性映射双射。它的单射性已经给出代数映射的唯一性。给定 $S$ 代数映射 $f:C\to X$，取线性延拓 $G:W\to X$。由 $\kappa(1)=1$ 得 $G(1)=1$。对固定 $t\in C$，线性映射 $y\mapsto G(\kappa(t)y)$ 和 $y\mapsto G(\kappa(t))G(y)$ 在 $\kappa(C)$ 上相等，因为 $f$ 保乘法。由线性延拓的唯一性，它们在 $W$ 上相等。再固定任意 $x\in W$，利用交换律得到 $G(x\kappa(t))=G(x)G(\kappa(t))$ 对每个 $t$ 成立。对 $G(xy)$ 与 $G(x)G(y)$ 再用同一唯一性，得所有 $y$ 上相等。故 $G$ 是所需代数映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean&view=source&end=74#L67)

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
