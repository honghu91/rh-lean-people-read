# 稠密子函子、幂等分割与 Zariski 下降

### L14 mono_of_app_injective

在集合范畴，单态射等价于单射（mono_iff_injective）。所以各分量为单态射，由 mono_iff_mono_app 推出自然变换是单态射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=15#L14)

### L19 mayer_vietoris_shortExact

逐点，$U(A)\cap V(A)$、$U(A)$、$V(A)$、$U(A)\cup V(A)$ 的包含方块既拉回又推出。由 of_forall_isPushout_app 得函子方块为推出，再由自由阿贝尔群函子保持推出得到其加法版本。加法推出给出从交到直和的 $(x,-x)$ 与从直和到并的求和之间的正合性。第一箭头的第一分量为自由基的包含，因而单射，末箭头由并集的生成元可从至少一侧取得而满射。这就是 mayer_vietoris_shortExact。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=23#L19)

### L25 isCohomEquiv_iff_range

$g$ 通过其逐点像分解。$g$ 为单态射，故到像的第一箭头逐点双射，是同构。用给定等式识别该像为 $U$。自由阿贝尔群函子保持同构，且 isCohomEquiv 对与一个等价的复合可消去（comp_iff），故所述两个条件等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=26#L25)

### L34 IsCohomDense.isCohomEquiv

对 $Y$ 的每个点 $y$，将包含 $U\hookrightarrow Y$ 拉回到 $h_A\to Y$。拉回的投影为单态射，其像是定义密度所用的子函子 $U_y$。由 isCohomEquiv_iff_range 和 $h$，这些逐点拉回均为上同调等价。对恒等的系数映射应用 isBijective_of_fibres，由纤维上的等价推出原包含在每阶的双射性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=36#L34)

### L40 IsCohomDense.preimage

对 $E$ 的任意点 $x$，沿其点映射拉回 $p^{-1}U$，等价于沿 $p(x)$ 的点映射拉回 $U$（pointMap_comp）。后者在定义中已给出上同调等价，故 $p^{-1}U$ 稠密。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=41#L40)

### L44 IsCohomDense.of_top_le

由 top_unique，从 $\top\le U$ 得 $U=\top$。其沿任一点的反像仍是整个可表函子，包含为同构。应用 IsCohomEquiv.of_isIso。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=45#L44)

### L49 IsCohomDense.trans

对任意 $y\in Y(A)$，把 $U,V$ 的沿点反像记为 $U_y,V_y\subseteq h_A$。将 $k$ 沿 $V_y\to V$ 拉回，由稠密的包含给上同调等价，得 $U_y\cap V_y\to V_y$ 为等价。再由 $h$，$V_y\to h_A$ 是等价，故交到 $h_A$ 的包含为等价。另一方面，将 $h$ 沿 $U_y\to Y$ 拉回得 $U_y\cap V_y\to U_y$ 为等价。这些拉回与交的识别可经 isCohomEquiv_iff_range 逐点核对。对后一路复合消去左箭头，得 $U_y\to h_A$ 为等价，满足密度定义。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=53#L49)

### L57 IsCohomDense.mono

当 $U\le V$ 时，$V$ 在 $U$ 中的反像为整个 $U$，由 of_top_le 稠密。对已经稠密的 $U$ 和这个反像应用 IsCohomDense.trans。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=58#L57)

### L60 IsCohomDense.of_preimage_le

先将 $U$ 的稠密性沿 $p$ 拉回，再用密度的单调性，从 $U.\mathrm{preimage}(p)\le W$ 得 $W$ 稠密。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=61#L60)

### L64 IsCohomDense.inf

沿 $U$ 的包含拉回 $V$，由 preimage 得其在 $U$ 中稠密；它在此处就是 $U\cap V$ 的反像，因为点已属于 $U$。与 $U$ 的密度用 trans 合并。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=65#L64)

### L71 H.map_map

上同调 map 在第一变量反变。先沿 $\mathbb Z[v]$ 拉回再沿 $\mathbb Z[u]$ 拉回，等同沿 $\mathbb Z[v]\circ\mathbb Z[u]=\mathbb Z[v\circ u]$ 拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=72#L71)

### L74 IsCohomDense.isCohomEquiv_of_fromPreimage

在 $u$ 与 $W\hookrightarrow Y$ 的拉回方块中，经 $W$ 到 $Y$ 的复合为上同调等价，由题设 $h$ 和 $W$ 的密度。经 $X$ 的另一路复合与它相等（fromPreimage_ι）。由拉回稠密性，到 $X$ 的包含也是等价。以 comp_iff 消去它即得 $u$ 的等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=76#L74)

### L86 H.push_bijective_of_points

把系数推前 H.push 写成态射恒为 $Y$ 的恒等时的 Comparison.pull（pull_id_eq_push）。对每个 $y\in Y(A)$，其上的通用点可取 $(y,\mathrm{id}_A)$。任意兼容点由它沿给定的 $A\to B$ 唯一得到。在这个通用点上的系数映射是 $\beta_A$，按假设双射。由 HasUnivPoints.isBijective 得各阶结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=88#L86)

### L92 pointMap_bijective_of_existsUnique

对 $y\in U(D)$，它在 pointMap 下的原像恰是满足 $a\circ z=y$ 的态射 $a:L\to D$。提升到相应宇宙及包装成子类型均保持这条等式的等价性。每个 $y$ 的原像按假设唯一，故逐点双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=95#L92)

### L99 exists_idempotent_dvd_of_notMem

在极大理想 $m$ 的剩余域中取 $g$ 的逆，提升得 $bg+d=1$、$d\in m$（IsMaximal.exists_inv）。对 $g,d$ 应用 IsComparableRing，得到幂等元 $e$、$f(e)d=ga$ 和 $d\mid(1-f(e))g$。若 $f(e)\in m$，则 $g=(1-f(e))g+f(e)g$ 两项均在 $m$，矛盾。再用 $f(e)=f(e)(bg+d)=g(bf(e)+a)$，故 $g\mid f(e)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=103#L99)

### L107 elemKillingMaps

在每个 $B$ 取满足 $\iota(f)(e)=0$ 的 $f:A\to B$。若再复合 $B\to D$，函子性和环同态保持零使合成映射也杀掉 $e$，故确实是子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=108#L107)

### L114 HasPartitions.eq_zero_of_zero_ring

对 $Y(B)$ 非空的 $B$，$\iota(B)$ 是零环，故其到自身平方的对角映射双射。通过 HasPartitions 的乘积条件，$F(B)$ 的对角映射也双射，这迫使其中任意两元素相等。所以系数零自态射在这些 $B$ 上双射。由 H.push_bijective_of_points，它在各阶上同调上诱导单射。这个诱导映射为零，比较 $x$ 与零便得 $x=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=117#L114)

### L121 HasPartitions.isCohomDense_partition

沿任意点 $k:A\to B$ 拉回这两个子函子，就是在 $h_B$ 中取杀掉幂等元 $\iota(k)e$ 或其补元的态射。故只需证明这种并集的包含为上同调等价。若 $e=0$ 或 $1$，该并集为整个可表函子，直接由 of_top_le 得结论。否则 HasPartitions 给出杀掉 $e$ 与 $1-e$ 的两个通用截取 $\pi:A\to B,\rho:A\to D$。环映射均满射，核分别包含于 $(e),(1-e)$，两理想交为零，故乘积映射单射。若两个目标值分别沿各映射由 $x,y$ 提升，则 $x+e(y-x)$ 同时命中两值，故该乘积映射双射。HasPartitions 因而给出 $F(A)\to F(B)\times F(D)$ 双射。

逐点唯一分解说明两个子函子分别由通用截取代表。因此对应的自由阿贝尔群函子投射，且 Hom 由在 $\pi,\rho$ 上求值计算。Mayer–Vietoris 短正合列使从并集的 Hom 到两片 Hom 的限制单射，因为两片直和满射到并集。限制与从 $F(A)$ 的比较复合之后，恰是已证双射的 $F(A)\to F(B)\times F(D)$。因此并集的零次比较双射。交中的任一态射同时杀掉 $e$ 和 $1-e$，故目标环为零。由零环的消失结论，交的各阶上同调为零。短正合列的长正合性使并集的正次上同调与两个投射项直和的正次上同调相同，故亦为零。可表函子的上同调在正次也为零。这与零次双射合起来给出并集包含的上同调等价。 [子函子交与并的 Mayer–Vietoris 短正合列](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l19-mayer_vietoris_shortexact) · [仅有零环点时的上同调消失](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l114-haspartitionseq_zero_of_zero_ring) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=137#L121)

### L142 HasPartitions.hasZariskiDescent

设 $F$ 对 $\iota$ 满足幂等分割条件，且 $\eta:\iota\to\kappa$ 逐对象单射。假设 $\kappa$ 中的整除可比性可由 $\iota$ 中的幂等元实现。要验证 Zariski 下降，固定点 $y\in Y(A)$，令 $U_y$ 为沿该点的反像。把 $\kappa(A)$ 中使「杀掉 $a$ 的态射」与 $U_y$ 的并集稠密的 $a$ 组成集合 $I$。零在其中，因为所有态射都杀掉零。作线性组合时，取两稠密子函子的交。交中的态射若不属于 $U_y$，就杀掉两个元素，因而杀掉线性组合。由稠密性的单调性，$I$ 是理想。

若 $I$ 被极大理想 $m$ 包含，Zariski 局部性给出 $g\notin m$，使每个令 $g$ 可逆的态射都属于 $U_y$。由 exists_idempotent_dvd_of_notMem，取 $\iota(A)$ 的幂等元 $e$，使 $\eta_A(e)\notin m$ 且 $g\mid\eta_A(e)$。按 HasPartitions.isCohomDense_partition，对每个来自相应稠密并集的态射分两种情形。杀掉 $e$ 的由自然性杀掉 $\eta_A(e)$。杀掉 $1-e$ 的送 $\eta_A(e)$ 到 $1$，从而送其因子 $g$ 到单位，自己落在 $U_y$。故 $\eta_A(e)\in I$，矛盾。于是 $I$ 为全环，杀掉 $1$ 的态射与 $U_y$ 的并集稠密。

要在此并集中验证 $U_y$ 稠密，取任意对应的点 $f:A\to B$。若它已在 $U_y$，反像为整个 $h_B$。若它杀掉 $\kappa(A)$ 中的 $1$，沿每个 $B\to D$ 后仍杀掉 $1$，再由 $\eta_D$ 的零核知 $\iota(D)$ 是零环。HasPartitions.eq_zero_of_zero_ring 使 $h_B$ 和其中 $U_y$ 的反像的上同调都为零，故所需限制是双射。由 IsCohomDense.trans 和 IsCohomDense.isCohomEquiv 得到沿点的上同调等价，进而得到 Zariski 下降。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean&view=source&end=153#L142)
