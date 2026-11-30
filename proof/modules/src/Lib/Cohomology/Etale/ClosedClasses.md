# 封闭类的同构、有限并与正合拉回

### L13 IsClosedClass.of_bijective

逐对象双射的自然变换 $g:E\to Y$ 由 `isoOfAppBijective` 给出自然同构。自由阿贝尔群函子把这一同构变成同构，所以 `IsClosedClass.iff_of_isIso` 将 $P(\mathbb Z[E])$ 传到 $P(\mathbb Z[Y])$。 [闭合类沿同构不变](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l155-isclosedclassiff_of_isiso) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FClosedClasses.lean&view=source&end=14#L13)

### L18 IsClosedClass.freeAb_iSup

设 $S$ 对两两交封闭，且对每个 $V\in S$ 都有 $P(\mathbb Z[V])$。对所取有限族的指标数作归纳。空并的自由阿贝尔群函子是零，满足 $P$。添入一个成员 $V$，令 $U$ 为旧的并。交 $V\cap U$ 是各个 $V\cap U_i$ 的并，这些交仍属 $S$，故归纳假设给出 $P(\mathbb Z[U])$ 和 $P(\mathbb Z[V\cap U])$。由直和的分裂短正合列以及 $P(\mathbb Z[V])$，得 $P(\mathbb Z[U]\oplus\mathbb Z[V])$。再对 `mayer_vietoris_shortExact` 的短正合列应用封闭类公理，从交项和中间直和项得到 $P(\mathbb Z[U\cup V])$。 [子函子并集的 Mayer–Vietoris 短正合列](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l19-mayer_vietoris_shortexact) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FClosedClasses.lean&view=source&end=24#L18)

### L29 IsClosedClass.comap

给 $N$ 且 $\operatorname{id}_N=0$。正合函子 $\Phi$ 保持恒等映射及零映射，故 $\operatorname{id}_{\Phi N}=0$，由 $P$ 的零对象条件得 $P(\Phi N)$。对任意源范畴的短正合列，$\Phi$ 送成目标范畴的短正合列（`map_of_exact`），在首项的像有 $P$ 时应用封闭类公理，就得到中项的像与末项的像满足 $P$ 的等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FClosedClasses.lean&view=source&end=31#L29)
