# 真概形的仿射覆盖与赋值提升

### L17 exists_finiteType_atlas

设 $s:X\to\operatorname{Spec}R$ 为真态射。由 $s$ 真且 $\operatorname{Spec}R$ 拟紧，$X$ 拟紧，故取有限仿射开覆盖 $U_i$。有限个仿射的无交并仍仿射，记为 $\operatorname{Spec}T$。各开浸入局部有限型，因此它们给出的 $a:\operatorname{Spec}T\to X$ 也局部有限型。

给定比较环 $O$ 和 $z:\operatorname{Spec}O\to X$。对每个素理想 $\mathfrak p$，选包含它的极大理想 $\mathfrak m$，再选 $z(\mathfrak m)$ 所处的 $U_i$。在 $z^{-1}U_i$ 中取含 $\mathfrak m$ 的基本开集 $D(g)$。比较条件由 `exists_idempotent_dvd_of_notMem` 给出幂等元 $e\notin\mathfrak m$ 且 $g\mid e$。于是 $\mathfrak p\in D(e)\subseteq D(g)$，$D(e)$ 开闭。对这些开闭集取有限子覆盖，再逐个减去先前各块的并，得到开闭分拆。每块上的 $z$ 经相应开浸入提升到 $U_i$，再包含进无交并。用分拆的余积性质粘合这些提升，得到 $\operatorname{Spec}O\to\operatorname{Spec}T$，与 $a$ 复合为 $z$。最后用仿射谱的反变对应取得环同态 $T\to O$。 [比较环的幂等元整除引理](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l99-exists_idempotent_dvd_of_notmem) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProperSchemes.lean&view=source&end=32#L17)

### L36 isProperOver_pointsToBase

先证等值条件。$s$ 真意味着它分离，加上 $\operatorname{Spec}R$ 分离，$X$ 的对角闭。给定同一环 $C$ 上的两点 $(x,y)$，沿 $\operatorname{Spec}C\to X\times X$ 拉回闭对角，得到由某理想 $I\subseteq C$ 定义的闭子概形。故对 $C\to B$，两点的像相同恰当 $I$ 落入核。这是 `exists_ideal_le_ker_iff_factors` 的应用。

再取 L17 的统一仿射图 $a$。若一个代数闭域 $K$ 上的点的结构映射 $R\to K$ 落在给定赋值环 $O\subset K$，则该映射限制到 $O$ 形成赋值交换方块。真态射的赋值判据给出 $\operatorname{Spec}O\to X$ 的提升。赋值环满足比较条件，故该提升沿 $a$ 分解为环同态 $T\to O$。复合 $O\hookrightarrow K$ 恢复原点，这给出 `IsProperOver` 的第二个条件。 [闭浸入分解的理想判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean#l22-exists_ideal_le_ker_iff_factors) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProperSchemes.lean&view=source&end=43#L36)
