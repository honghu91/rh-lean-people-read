# PEL 数据与群概形的基变换

### L21 xiForm

对有限阿代尔向量 $x,y$，逐坐标共轭 $y$，与 $x$ 取点积，再乘 $\xi$ 在有限阿代尔中的像。这给出 $\xi\sum_j\overline{y_j}x_j$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=22#L21)

### L26 HasPadding

给定代数整数 $c$，要有以 $\mathrm{Fin}(r-3)$ 编号的代数整数族 $a$。其整数线性组合须张成 $\mathcal O_E$，且 $\bar c c+3+\sum_j\overline{a_j}a_j=r$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=27#L26)

### L32 PEL

给出 $\beta,\mathfrak N\in\mathcal O_E$、$\xi\in E$、秩、$r$、截断次数指标 $i$，以及阿代尔挠模的两个加法子群 $T$ 和 $\Lambda$。要求 $\bar\beta=1-\beta$，$r\ge3$，$\mathfrak N\ne0$ 且秩的指标集非空。$T$ 满足以 $\mathrm{thetaRanks}(T,r)$ 为计数界的 `IsCutDegree` 条件。若 $j\le i$ 且 $r^j y\in T$，则 $\mathfrak N y=0$。还要求 $\#T$ 为奇数。 [有限次数条件](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean#l20-iscutdegree) · [theta 秩的定义](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean#l25-thetaranks)

用 $\psi_f(\xi\sum_j\overline{z_j}y_j)$ 检验对偶。$y$ 的挠类属于 $T$ 当且仅当它与任意挠类为零的 $z$ 配对为 $1$。它属于 $\Lambda$ 当且仅当它与任意挠类属于 $\Lambda$ 的 $z$ 配对为 $1$。$\Lambda$ 包含所有被 $r$ 杀掉的类。要求 $1,\beta$ 都有 L26 的补齐。对每个指定的复嵌入 $\Phi_v$，$\Phi_v(\xi)$ 的实部为零、虚部为正。若 $v\ne v_0$，则 $\Phi_v(\beta)=\Phi_{v_0}(\bar\beta)$，并且 $\Phi_{v_0}(\bar\beta)\ne\Phi_{v_0}(\beta)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=49#L32)

### L53 PEL.Index

用 $\mathrm{Fin}(D.\mathrm{rank})$ 为向量和矩阵的坐标编号，即从 $0$ 到秩减一。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source#L53)

### L56 PEL.levelTorsion

在 $D$ 的阿代尔挠模中取所有被层整数 $\mathfrak N$ 杀掉的元素。这是单个标量作用映射的核，构成 $\mathcal O_E$-子模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source#L56)

### L63 PEL.T_le_levelTorsion

将次数规格 `D.degree_spec` 的第二项用于 $j=0$。因 $r^0=1$ 且 $0\le i$，每个 $T$ 中元素都被 $\mathfrak N$ 杀掉，故属于层挠模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=64#L63)

### L68 PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT

按 `Nat.card_pos_iff`，类型的自然数基数为正蕴含有限。$T$ 的基数为奇数，因而为正，得到所需实例。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=69#L68)

### L74 PEL.IsGoodAt

要求 $r$ 和 $\#T$ 在 $w$ 之外。还要求存在素数 $p$ 和整数 $b$，使 $p,\beta-b$ 同在 $w$，且 $\beta-b$ 与 $\bar\beta-b$ 互素。层理想 $(\mathfrak N)$ 与乘积 $w(p,\bar\beta-b)$ 的和为单位理想。最后存在另一个有限素位 $v\ne w$，也有 $p,\beta-b\in v$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=76#L74)

### L81 PEL.HasClassLaws

要求 Picard 类 $c$ 满足平行四边形律。对任意测试概形及其两点 $x,y$，配对须满足 $\langle\beta x,y\rangle_c=\langle x,(1-\beta)y\rangle_c$，而在 $y$ 的拉回为 $\langle\beta y,y\rangle_c+c(0)$。 [Picard 类的平行四边形律](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l113-picparallelogramlaw) · [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=83#L81)

### L87 IsGroupBaseChange.pointEquiv

设 $T$ 是 $S'$ 上的测试概形。将 $A'$ 的 $T$-点后接 $p$，得到 $A$ 在复合结构映射下的 $T$-点。基变换条件使这一步为 $O$-线性的。反过来，将 $A$ 的 $T$-点与 $T$ 到 $S'$ 的结构映射配对，用拉回泛性质唯一提升到 $A'$。投影等式和唯一性说明两映射互逆。 [群基变换的定义](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l41-isgroupbasechange) · [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=88#L87)

### L92 IsGroupBaseChange.pullSection

沿 $b$ 预合成 $A$ 的截面，得到定义在 $S'$ 上且取值在 $A$ 的点。预合成保持加法和标量作用。再施加 L87 的逆线性等价，得到 $A'$ 的截面。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=93#L92)

### L95 IsGroupBaseChange.pullSection_comp

展开 L92，所得截面是 $b$ 后接 $z$ 所定义的点在 L87 下的逆像。把它与 $p$ 复合，等于该点本身。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=96#L95)

### L100 IsGroupBaseChange.atPoint_picClass_pull

在点 $x$ 处取类是沿该点拉回。先沿 $p$ 再沿 $x$ 拉回，等于沿复合点拉回，而 L87 正把 $x$ 送到这个复合点。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=101#L100)

### L105 IsGroupBaseChange.smul_id_comp

在 L87 中取测试对象 $A'$。它把 $\mathrm{id}_{A'}$ 送到 $p$，线性性把 $m\,\mathrm{id}_{A'}$ 送到 $mp$。后一态射也等于先用 $p$、再在 $A$ 上乘 $m$。取底层态射得到等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=106#L105)

### L108 IsGroupBaseChange.nsmul_id_comp

将 L105 用于自然数 $m$ 在 $O$ 中的像。沿自然数的标准强制转换作标量作用，等于对加法对象施行 $m$ 次加法。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=109#L108)

### L111 IsGroupBaseChange.translation_comp

平移可在 $A'$ 的点函子上写成恒等点加从底空间得到的截面点。L87 保持加法，把前者送到 $p$，把截面点由 L95 送到 $z$ 在 $A'$ 上的取值，故映到先经 $p$ 后平移 $z$ 的点。取底层态射即得结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=113#L111)

### L118 IsGroupBaseChange.exists_hom_baseChange

设 $A'$ 与 $B'$ 分别是 $A$ 沿 $b$、$B$ 沿 $c$ 的基变换，而 $F$ 将 $c$ 所给的结构自然地映到 $b$ 所给的结构。用 $B'$ 的点等价，把 $F$ 在 $A'$ 上的分量后接 $p$ 和 $\chi$ 的复合唯一提升为 $\psi:A'\to B'$。对任意测试概形 $T$ 与点 $u$，$u$ 后接 $\psi$ 在 $B$ 中的像为 $F_T$ 后接 $h$ 所给的对应点，再后接 $\chi$，由自然性与提升的定义。右式由预合成、点对应和 $\chi$ 的线性性保持加法及 $O$-标量，故点对应的单射性使 $\psi$ 成为线性态射。取 $T$ 为底空间、$u$ 为 L92 拉回的 $z$，利用 $F$ 与结构态射相容及 L95，两截面在 $B$ 的像相同，故两截面相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FGroupBaseChange.lean&view=source&end=124#L118)
