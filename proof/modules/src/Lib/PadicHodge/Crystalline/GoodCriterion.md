# 由惯性作用判别晶性

### L15 IsPotCrys.isCrystalline_of_inertia_fixes

设 $j:\Gamma\to G_p$ 具有开像，表示潜在晶体，且每个指数零的惯性 Weil 对都满足 $\beta_{s,0}=1$。取 $y\in D_{\mathrm{pcris}}(T)$，即被单位元某邻域固定的周期向量。由开像和 `nhds_one_le_map_nearOne`，固定 $y$ 的群元素在 $G_p$ 中的像含单位元的一个邻域。用 `is_nonarchimedean` 在其中取开子群 $V$，令 $U=I\vee V$，其中 $I$ 是惯性群。$U$ 开且有限指数。惯性群正规，因此每个 $j(g)\in U$ 都可写成 $iv$，其中 $i\in I,\ v\in V$。选固定 $y$ 的 $t\in\Gamma$ 使 $j(t)=v$，则 $j(gt^{-1})=i$。由 `linearFrob_apply` 和指数零时的假设，$gt^{-1}$ 也固定 $y$，所以 $g$ 固定 $y$。

为应用 `mem_span_fixed`，取 $\mathbb Q_p$ 在 $B_{\mathrm{cris}}$ 中的整闭包 $L$ 作系数域。要验证固定 $L^U$ 的元素属于 $U$，把开子群 $U$ 代入 `Lift.exists_kummer_chart`。图的 Witt 系数环在 $\mathbb Z_p$ 上有限，故其像包含在 $L$，且 $U$ 固定它。任一逐点固定 $L^U$ 的元素因此固定该系数环在 $B_{\mathrm{cris}}$ 中的像，由 `injective_BPlus_Bcris` 也固定图中的同一系数。又 $I\subseteq U$，图是非分歧情形，$E=z+p$ 且 $\theta(E)=0$，故 $\theta(z)=-p$ 自动固定。`chart_isChartOf` 由这两个固定性条件判定该元素属于 $U$。

现在对 $\Gamma$ 的半线性张量作用用 `mem_span_fixed`，得 $y$ 属于全群固定向量的 $L$ 张成，从而属于它们的 $B_{\mathrm{cris}}$ 张成。所有这样的 $y$ 由潜在晶性张成整个模，故全群固定向量也张成，得到晶性。 [半线性下降的固定向量张成引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l22-mem_span_fixed) · [线性 Frobenius 在周期上的作用公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l129-linearfrob_apply) · [开子群对应的 Kummer 图](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean#l173-liftexists_kummer_chart) · [从 Kummer 图恢复对应的开子群](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean#l167-liftkummerchartchart_ischartof) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FGoodCriterion.lean&view=source&end=34#L15)

### L40 IsFiniteTypeAt.aeval_eq_zero_of_roots

设 $A(\ell)=1$，$r$ 在 $A$ 处满足有限型条件，且 $s$ 是被 $P$ 消去的惯性元素。$s$ 的所有正幂仍在惯性群中。`mapClusterPt_one_atTop_pow` 说明 $1$ 是幂序列沿趋向无穷的聚点。因此可找到 $n\ge1$，使 $s^n$ 在作用平凡的邻域中，故 $r(s)^n=1$。代入 $X\mapsto r(s)$ 的环同态满足 `map_eq_zero_of_roots` 的有限阶假设。它消去 $P$，且 $p$ 在 $P$ 的每个根处消失，故也消去 $p$。 [有限阶算子的根消去引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l38-map_eq_zero_of_roots) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FGoodCriterion.lean&view=source&end=43#L40)

### L45 PolyKillsAt.of_dvd

令 $Q=PH$。在 $\ell$ 为单位的分支，多项式代入是环同态，所以 $P$ 消去矩阵时 $Q$ 也消去它。在每个允许的 $\ell$ 进嵌入及 Weil 对上，潜在晶性由 $P$ 的条件给出。由 `commute_coefEnd_linearFrob`，系数算子与线性 Frobenius 交换，故 `Polynomial.eval₂_mul_noncomm` 将 $Q$ 的代入写成两因子代入的积，其中 $P$ 的代入为零。 [系数算子与线性 Frobenius 交换](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l158-commute_coefend_linearfrob) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FGoodCriterion.lean&view=source&end=47#L45)

### L51 isGoodAt_iff

由好约化推出有限型。在 $\ell$ 为单位的情形，全体惯性作用平凡因而在单位元附近平凡。沿每个允许的 $\ell$ 进嵌入，晶性蕴含潜在晶性。对惯性元素，$r(s)=1$ 给出矩阵上 $X-1$ 消去它。在 $\ell$ 进分支，惯性已给一个指数零的 Weil 对。若同一元素又是指数 $k$ 的 Weil 对，则 `eq_pow_of_isFrob` 及 $\ell$ 的素性给 $k=0$，`IsCrystalline.linearFrob_eq_one` 给出该线性 Frobenius 为恒等，故 $X-1$ 也消去它。

反之，在 $\ell$ 为单位时，$X-1$ 消去惯性元素直接给出 $r(s)=1$。沿允许的 $\ell$ 进嵌入，有限型给潜在晶性，$X-1$ 的消去条件给每个指数零的惯性线性 Frobenius 为恒等。由 L15 得晶性。 [指数零的 Weil 对恰对应惯性元素](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l74-padicplaceembeddingisweilpair_zero_iff) · [晶体表示的惯性线性 Frobenius 为恒等](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l185-iscrystallinelinearfrob_eq_one) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FGoodCriterion.lean&view=source&end=57#L51)
