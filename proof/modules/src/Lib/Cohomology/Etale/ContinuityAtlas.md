# 上同调连续性与仿射图

### L22 HV.map_comp

上同调的映射在空间变量上反变。把复合 $s\circ u$ 代入 `H.map` 的复合法则，先沿 $s$ 拉回 $x$，再沿 $u$ 拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source#L22)

### L24 baseChangeOf.ext

基变换的点由原点与一条相容的环映射组成。第一分量由 $h$ 相等，第二分量由 $e$ 的逐元素等式和环映射外延性相等。纤维积的相容性是命题，故两点相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=25#L24)

### L31 pullbackOver

对 $E\to Y$，取 $X\times_Y E$ 及其到 $X$ 的第一投影。对 $E\to E'$ 取纤维积上的映射 $(x,e)\mapsto(x,f(e))$。因 $f$ 在 $Y$ 上，新的点对仍满足纤维积条件。恒等与复合逐分量成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=32#L31)

### L34 类型类实例 L34

标准基变换是与沿 $s$ 后复合相伴随的右伴随，见 `mapPullbackAdj`。由 `isPullback_fibreProd`，L31 的逐点纤维积与标准拉回自然同构。把右伴随结构沿此自然同构传过去。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=35#L34)

### L39 IsCohomContinuous

取任意小滤过指标上的逆系统，各项到 $X$ 的结构态射相对仿射，并给出忘却到点函子后为极限的锥。要求局部常值系数上同调的正向系统到极限上同调的比较满足每个级别的 `ContinuousUpTo`。等价地，每个次数的余极限比较都是双射。 [按次数规定的连续性条件](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean#l31-continuousupto) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=41#L39)

### L49 IsCohomContinuous.of_isRelAffine

把给定的 $X$ 上的逆系统视为 $Y$ 上的系统，也就是把所有结构态射同 $q$ 复合。忘却到点函子的底层锥相同，仍是极限。各结构态射由相对仿射态射的复合稳定性仍相对仿射，于是可用 $Y$ 上的连续性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=50#L49)

### L54 HV.antitoneFamily

若 $a\le b$，递减性给 $V_b\hookrightarrow V_a$。先把这条包含当作反范畴中的箭头，再限制到测试环并应用上同调。因此正向系统的箭头是从 $H^n(V_a)$ 到 $H^n(V_b)$ 的限制。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=55#L54)

### L57 IsCohomContinuous.isFilteredColimit_antitoneFamily

余锥在预序中给从每个 $D(j)$ 到顶点的箭头，所以 $V(m)$ 包含在每个 $V(D(j))$ 中。假设 $e$ 给反向的逐点包含。因此 $V(m)$ 是这些子函子的交，也是子函子逆系统的极限。经子函子和单态射上范畴的等价，以及相应的忘却函子，把它视为 $Y$ 上相对仿射逆系统的底层极限。应用连续性，并用 `isFilteredColimit_iff_bijective` 把次数 $n$ 的比较双射写成所需的滤过余极限性质。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=63#L57)

### L67 baseChangeFunctor

把 $R$-代数 $S$ 先反变地变为 $h_S\to h_R$，再沿 $s:X\to h_R$ 拉回。忘却到 $X$ 的投影，就得到点函子 $X\times_{h_R}h_S$。在代数映射上相应地用所诱导的反向代表函子映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source#L67)

### L71 baseChangeTransition

把 $f:S\to T$ 连同 $f\circ a=b$ 看成 $R$ 下范畴中的箭头。将它取反并应用 L67，得到底层点不变、$T$-结构映射先同 $f$ 复合的态射 $X_T\to X_S$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=72#L71)

### L77 IsCohomContinuous.isFilteredColimit_adjoin

对每个有限子集 $t\subset T$，取 $S[t]$。这些子代数按包含构成滤过系统。每个元素已在其单点生成的项中，映到 $T$ 的映射又都是单射，因此在集合上给出余极限。用 `isColimitOf'` 和忘却函子反映滤过余极限，将其提升到 $R$-代数。代表函子反变地把这个余极限送成极限，沿 $s$ 拉回也保持极限。每个 $X_{S[t]}\to X$ 是代表函子间态射的基变换，故相对仿射。对 $X_T$ 所得的极限应用 $X$ 上的连续性，取次数 $n$ 的双射，再用 `isFilteredColimit_iff_bijective`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=85#L77)

### L92 IsCohomContinuous.of_atlas

设 $D_j\to Y$ 是给定的相对仿射逆系统，$D_\infty$ 为底层极限。对所有这类系统同时归纳连续性的级别。级别零没有单射或满射条件。归纳步中，先将各 $D_j$ 沿 $q:h_T\to Y$ 拉回。相对仿射性使每项由环 $B_j$ 代表，这些环可按原逆系统反向组成正向系统。其余极限 $B_\infty$ 代表 $D_\infty$ 的相同拉回，因为代表函子及基变换将该余极限送成所需极限。

用 `Envelope.exists_functorial_test` 同时给 $B_j$ 和 $B_\infty$ 取函子性的测试包络 $B\to E(B)$。对测试环的映射都可经包络分解。记 $p_j:h_{E(B_j)}\to D_j$ 为包络所给的态射。$D_j$ 上落在 $q$ 像中的测试点可以选取一份到拉回的提升，因而经该包络提升。由 $q$ 的上同调稠密性和稠密性对原像的性质，每个 $p_j$ 是上同调覆盖。对顶点同样得到稠密的 $h_{E(B_\infty)}\to D_\infty$。由包络的自然性，$\operatorname{colim}_j E(B_j)\to E(B_\infty)$ 诱导反向态射，前一稠密图由此经过极限箭头 $\lim_j p_j$。可对每个投影到 $D_j$ 检验两个复合相同。故极限箭头的像也上同调稠密。

覆盖源由测试环 $E(B_j)$ 代表，故 `continuousUpTo_locConstCoeff` 给出源在当前级别的连续性。对每个正整数 $m+1$，取 $p_j$ 的 $(m+1)$ 重纤维幂。逐点取纤维幂是从 $m+1$ 点到一点的箭头所余表示的函子，故保持极限。每个 $p_j$ 由可表态射、同构及 $q$ 的基变换复合得到，因而相对仿射。各纤维幂到第一因子的投影也由逐次基变换而相对仿射，所以这些纤维幂到 $Y$ 均相对仿射。归纳假设给每个纤维幂在低一级的连续性。由 Čech 连续性引理，覆盖源及各纤维幂的结果给出 $D_j$ 在当前级别的连续性，完成归纳。 [由覆盖及其 Čech 项推出连续性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean#l48-continuousuptoof_cech) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean&view=source&end=120#L92)
