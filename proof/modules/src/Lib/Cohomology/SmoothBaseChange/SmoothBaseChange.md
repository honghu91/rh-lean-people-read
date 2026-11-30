# 光滑基变换与标准 étale 图

### L30 ComparedTheory.mem_of_isClosedClass_of_isCharting

选取为 $X$ 作图的子函子 $V$。把它限制到 $A$ 上的测试代数后，仍局部覆盖 $X$。包含映射是单射，且离开闭纤维的条件对两者都只取决于测试代数。由 `ComparedTheory.isGood_iff_of_locally_bijective` 和 $P$ 的刻画 $b$，只需证明 $P$ 对 $V$ 的自由阿贝尔群值函子成立。按 `IsCharting` 的第二项，沿限制函子拉回闭类后，只需对每张图做这件事。

若图的坐标环为 $B_0$，基变换泛性质 `pointMap_algBaseChange_unit_bijective` 将图在测试上的点与 $B=A\otimes_k B_0$ 所表示的点一一对应。由 `exists_isStandardEtale_mvPolynomial`，每个素点 $x$ 有一个基本开邻域 $D(a_x)$，使 $B[1/a_x]$ 在一个有限变量的 $A$ 上多项式环上标准 étale。由谱拟紧性取有限子覆盖。进一步局部化为 $B[1/(a_x f)]$ 后仍是标准 étale。标准呈现先添一个变量，再除以一条关系并局部化。相应单位开函子由该局部化表示。利用 `MvPolynomial.finSuccEquiv`、结构点上已成立的 $P$ 及 `ComparedTheory.isGood_standard_etale`，得 $P$ 对这些单位开函子成立。 [图在基变换后的点对应](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l52-pointmap_algbasechange_unit_bijective) · [标准 étale 图上的比较](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean#l510-comparedtheoryisgood_standard_etale)

这些单位开的交可写成 $D(a_x(fa_y g))$，仍在同族内。由 `IsClosedClass.freeAb_iSup`，$P$ 对有限子覆盖 $D(a_x)$ 的并成立。在测试点的任一极大理想处，收缩到 $B$ 的素理想落入子覆盖某项。对应 $a_x$ 成为单位后，测试点进入这个并。因此由同一个割除引理将 $P$ 从并推至整个基变换后的图，再用图表条件和前一步割除推至 $X$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FSmoothBaseChange%2FSmoothBaseChange.lean&view=source&end=47#L30)

### L55 algToBaseChange

对 $A$-代数 $C$，将 $Y$ 的一个 $R$-点与结构映射 $A\to C$ 配对。两者由该点的结构等式在 $R$ 上相容，故定义一个 $Y_A$ 的 $C$-点。沿任意 $A$-代数映射，两分量分别是原点的基变换和 $A\to C$ 后复合，由该映射保标量及纤维积外延性得自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FSmoothBaseChange%2FSmoothBaseChange.lean&view=source&end=57#L55)

### L59 isBijective_algToBaseChange

用 `HasUnivPoints.isBijective`。给定测试环 $C$ 上的 $Y_A$ 点 $y$，从它的第二分量读出 $A\to C$，把原环作为带此结构的测试对象，并用第一分量得到 $Y$ 的 $R$-点。它在恒等环映射下送到 $y$。任一把 $y$ 送到另一测试点的环映射，由第二分量的等式可知保 $A$-结构，由第一分量的等式可知把该 $Y$ 点送到指定点。因其底层环映射已给定，因子唯一。系数映射是 $F$ 在恒等上的像，故双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FSmoothBaseChange%2FSmoothBaseChange.lean&view=source&end=64#L59)

### L71 isCohomEquiv_generic_fibre

设 $A$ 为 $\Omega$ 的赋值子环，素数 $p$ 在其极大理想中，另有素数 $\ell$ 在 $A$ 可逆。由此取 `InvertsPrime`，并复合 $\Omega\to\overline{\mathbb Q}_\ell\to\mathbb C_\ell$，使 $A$ 在 $\mathbb C_\ell$ 上忠实作用。由 `hasLineFormula_locallyConstant` 得局部常值系数的直线公式。以 $\kappa$ 表示把 $\Omega$ 测试上的上同调与 $A$ 测试上的上同调相比的限制。由 `Comparison.devissage`，$\kappa$ 在每个次数双射的函子组成闭类 $P$。

先把 $P(\mathbb Z[X])$ 改写为离开闭纤维的相对消没条件。因 $p$ 属于 $A$ 的极大理想，在 $\Omega$-代数上 $p$ 成为单位，所以每个这种测试点位于 $\mathrm{offClosedFibre}(X)$。反向用 `exists_comap_intQpBar_eq` 从 $v(p)<1$ 得到 $A$ 由秩一的 $p$-进赋值限制而来，因此对任意 $0\ne a\in A$，极大理想包含于 $\sqrt{(a)}$。若测试点离开闭纤维，极大理想在测试环中生成单位理想，于是 $(a)$ 的根理想之像也生成单位理想。由像的根理想包含关系，$a$ 的像是单位。故 $A$ 的结构映射唯一延至分式域 $\Omega$。由 `hasUnivPoints_structurePt` 和分式环映射的唯一性，这样取出的测试点满足 `HasUnivPoints.isBijective` 的普遍性质。将比较与 $\mathrm{offClosedFibre}(X)\hookrightarrow X$ 的包含复合，得到原限制的比较。

由 `relFreeAb.isCohomEquiv_iff_subsingleton`，包含诱导上同调等价恰当相对自由阿贝尔群值函子在所有次数的上同调为零。取比较族为空的局部常值理论，此时 `ComparedTheory.IsGood` 的条件正是这些上同调为零。各次数都为零则总和为零，空直和映向总和双射。反过来，各次数单射进总和，故总和为零使各次数为零。这样得到 L30 所需的刻画。对结构点，代表点的比较由 `isBijective_of_repr` 计算。$A$ 与 $\Omega$ 均为整环，故两边的局部常值系数由同一常数给出，比较双射。由 $Y$ 的 `IsCharted` 条件和 L30，$P$ 对它的点函子成立。最后分别使用 L59 把两侧在 $A$、$\Omega$ 测试上的上同调同几何基变换 $Y_A,Y_\Omega$ 的上同调对应起来。该方块在点上交换，故基变换态射 $Y_\Omega\to Y_A$ 诱导的上同调拉回 $H^n(Y_A)\to H^n(Y_\Omega)$ 在每个次数双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FSmoothBaseChange%2FSmoothBaseChange.lean&view=source&end=99#L71)
