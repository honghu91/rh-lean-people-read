# 相对自由阿贝尔群、局部零性、转移和切除

### L19 relFreeAb.shortExact

对每个对象 $A$，$\mathbb Z[U(A)]\to\mathbb Z[V(A)]$ 把一组基送到后一组基的子集，故是单射。$\pi_U$ 逐点是按其像取商的投影，因而满射，且 $t$ 在其核中当且仅当 $t$ 在该像中（eq_zero_iff）。由 exact_of_app 得到函子范畴的短正合列。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=20#L19)

### L22 relFreeAb.isCohomEquiv_iff_subsingleton

对 relFreeAb.shortExact 给出的短正合列应用 isCohomEquiv_iff_subsingleton。于是 $\mathbb Z[U]\to\mathbb Z[V]$ 在每阶反变 Ext 上诱导双射，恰当且仅当每阶 $\operatorname{Ext}^n(\mathbb Z[V]/\mathbb Z[U],F)$ 都只有零元。 [上同调等价与余项的 Ext 消失](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l135-iscohomequiv_iff_subsingleton) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=23#L22)

### L27 relFreeAb.mk_eq_zero

若 $x\in U(A)$，则 $[x]$ 是 $\mathbb Z[U(A)]$ 中相应基元在 $\mathbb Z[V(A)]$ 中的像。由余核的 eq_zero_iff，$[x]$ 的商类为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L27)

### L29 类型类实例 L29

每个 $\mathbb Z[V(A)]$ 都通过标准基与在 $V(A)$ 上有限支撑的整数函数模线性同构。自由整数模平坦，由 Flat.of_linearEquiv 把平坦性转移到每个函子值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L29)

### L31 relFreeAb.mem_of_mk_mem

先取任意商类的代表 $t\in\mathbb Z[V(A)]$。对 $t$ 作自由阿贝尔群归纳。零的像属于 $S$，基元的像按假设属于 $S$，而 $S$ 对取负和相加封闭。故每个商类都属于 $S$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=32#L31)

### L34 类型类实例 L34

逐点将映射 $[x]\mapsto[x]$（$x\in U(A)$）与 $[x]\mapsto0$（$x\notin U(A)$）从基扩张成线性映射 $\mathbb Z[V(A)]\to\mathbb Z[U(A)]$。在基上核对，它是子群包含的左逆。对该包含及其像商投影使用 split_tfae'，得到商投影的一个线性截面。商因而为自由平坦模的收缩，由 Flat.of_retract 得平坦。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=36#L34)

### L39 freeAb.prod

在对象 $A$ 上先指定生成元 $[(x,y)]\mapsto[x]\otimes[y]$，再由自由阿贝尔群的泛性质线性延拓。沿任意态射，两种复合在生成元上都给出两个分量的像的基元之张量积，故这些映射自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=40#L39)

### L42 类型类实例 L42

逐点取以 $(x,y)$ 为指标的标准基和以 $[x]\otimes[y]$ 为指标的张量积基。将两边通过各自的基坐标同有限支撑整数函数识别，得到一个线性同构。在生成元上它恰为 freeAb.prod，由 lift_ext 两者相等。于是每个分量双射，由 isoOfAppBijective 得自然同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=44#L42)

### L48 relFreeAb.mem_of_map_eq_zero

令 $q:N(A)\to N(A)/S$。同一 $u_A$ 纤维上的 $q\varphi_A[x]$ 相等，因为其差落在 $S$。将此值延拓到 $V(A)$，在没有原像处取零，再线性扩张为 $\lambda:\mathbb Z[V(A)]\to N(A)/S$。在基上核对有 $\lambda\mathbb Z[u_A]=q\varphi_A$。对 $y\in U(A)$，若 $y=u_Ax$，第二个假设使 $\lambda[y]=0$，若无原像则按定义也是零。由 $\pi_U\mathbb Z[u_A]t=0$ 知 $\mathbb Z[u_A]t$ 属于 $\mathbb Z[U(A)]$ 的像，故 $q\varphi_A t=0$，即 $\varphi_A t\in S$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=53#L48)

### L56 zeroSection

在每个对象只取零元，沿态射得到零元，因为各分量是加法同态。这给出底层集合函子的子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=57#L56)

### L61 locallyZero

把使 $s\in N(A)$ 变成零的态射看作可表函子的子函子。零元的此子函子为整个可表函子，由 IsCohomDense.of_top_le 稠密。若 $s,t$ 的此子函子都对 $F$ 稠密，则交仍稠密（IsCohomDense.inf），交中的每个态射都杀掉 $s-t$。由密度的单调性，杀掉差的子函子也稠密。零与差的封闭性给出加法子群。 [两个上同调稠密子函子的交](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l64-iscohomdenseinf) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=63#L61)

### L66 cohomology_eq_zero_of_locallyZero

对所有这样的 $N$ 同时按 $n$ 作强归纳。令 $M=\mathbb Z[N]/\mathbb Z[\{0\}]$，把生成元 $[s]$ 送到 $s$，得到逐点满射 $M\to N$，记核为 $K$。零截面在 $N$ 中稠密，因为沿每个点的拉回正是杀掉该点的态射。由 IsCohomDense.isCohomEquiv 与 relFreeAb.isCohomEquiv_iff_subsingleton，$M$ 在各阶的 Ext 都为零。
 
每个商生成元 $[s]$ 在杀掉 $s$ 的稠密子函子上变零，故局部为零。由 relFreeAb.mem_of_mk_mem，$M$ 的全部截面局部为零。$K$ 的截面沿同一批态射变零，因为核嵌入逐点单射。对 $m<n$，归纳给出 $\operatorname{Ext}^m(K,F)=0$，因而长正合列中 $\operatorname{Ext}^m(M,F)\to\operatorname{Ext}^m(K,F)$ 满射，零元可取零作原像。由 LongExactSeq.f_injective_of_g_surjective，$\operatorname{Ext}^n(N,F)\to\operatorname{Ext}^n(M,F)$ 单射，其中 $n=0$ 时低阶条件为空。目标为零，所给类也为零。 [由低阶满射推出长正合列中的单射](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l123-longexactseqf_injective_of_g_surjective) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=73#L66)

### L77 LocalIso.isCohomEquiv

将 $\alpha$ 分解成逐点满射 $M\to I$ 和包含 $I\hookrightarrow N$，其中 $I=\ker(N\to\operatorname{coker}\alpha)$。第一箭头确实逐点满，由商的 eq_zero_iff。其核正是 $\ker\alpha$，由第一假设和核嵌入的逐点单射性，核中所有截面都局部为零。余核每个截面都有 $N$ 中代表，故第二假设给出余核也局部为零。用 cohomology_eq_zero_of_locallyZero 消去两者的各阶 Ext。再对 $0\to\ker\alpha\to M\to I\to0$ 用 isCohomEquiv_quotient_of_acyclic，对 $0\to I\to N\to\operatorname{coker}\alpha\to0$ 用 isCohomEquiv_iff_subsingleton，复合即得结论。 [局部为零推出 Ext 消失](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean#l66-cohomology_eq_zero_of_locallyzero) · [由核的上同调消失得到商上的等价](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l142-iscohomequiv_quotient_of_acyclic) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=84#L77)

### L89 exists_transfer_map

令 $P$ 为同一 $p$ 纤维中使两个 $f_i$ 值族只相差一个置换的点对。自然性保证沿任意态射仍可用同一置换。令 $d_0,d_1$ 为两投影诱导的自由阿贝尔群映射，取 $Q=\operatorname{coker}(d_0-d_1)$，$m$ 为商投影。同一纤维上的 $p$ 值相同，且有限求和按置换重编号后不变，因此 $\mathbb Z[p]$ 和 $\sum_i\mathbb Z[f_i]$ 都消去关系，分别下降为 $l$ 和 $\nu$。这给出前两个等式。第三个等式先与满射 $m$ 复合，逐项用 $p'\circ f_i=p$ 化为 $|\iota|$ 个 $\mathbb Z[p]$，再消去 $m$。
 
设 $\operatorname{im}p$ 和 $P$ 都对 $F$ 稠密。若 $p_A(x)=p_A(y)$，沿点 $(x,y)$ 拉回 $P$ 得到稠密子函子，在其上 $m([x]-[y])$ 为零。对 $\ker l$ 的元素取 $\mathbb Z[V'(A)]$ 中的代表，对 $U=\bot$ 使用 relFreeAb.mem_of_map_eq_zero，取子群为 $Q(A)$ 的局部零截面，故整个核局部为零。余核的生成元 $[z]$ 沿 $z$ 拉回 $\operatorname{im}p$ 所得的稠密子函子上来自 $l$ 的像，故其商类局部为零。自由阿贝尔群归纳将此性质推广到全部余核类。由 LocalIso.isCohomEquiv 得 $l$ 是所求等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=105#L89)

### L110 relFreeAb.map

先在自由阿贝尔群上送 $[x]\mapsto[u_A(x)]$，再投影到目标商。若 $x\in U'(A)$，假设给出 $u_A(x)\in U(A)$，于是此像为零（relFreeAb.mk_eq_zero）。这是源商关系的全部生成元，由余核泛性质得到自然的商上态射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=111#L110)

### L113 relFreeAb.π_map

先投影到源商再应用商上态射，在 $[x]$ 上得到 $[u_A(x)]$ 的目标商类。它与 $\pi_U\circ\mathbb Z[u]$ 一致，这正是 abCoker.desc 的定义式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L113)

### L115 relFreeAb.map_comp

包含条件在复合下成立。两个相对映射和复合所诱导的相对映射在任意商生成元 $[x]$ 上，均取 $(u_A\circ v_A)(x)$ 的商类。由 relFreeAb.hom_ext，两者相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source#L115)

### L120 relFreeAb.shortExact_triple

逐点写 $R=\operatorname{im}u\cup U$。对第一箭头，用 relFreeAb.mem_of_map_eq_zero 检验核，取 $\varphi=\pi_{u^{-1}U}$ 和零子群。$u_A$ 单射，故同一纤维上的基元差为零，且在 $u^{-1}U$ 中的生成元已被取商杀掉。故第一箭头单射。第二箭头消去像中每个 $[u_A(x)]$，因而消去第一箭头的像。反过来，对第二箭头核中的元素取 $\mathbb Z[V(A)]$ 代表，以恒等映射、$\varphi=\pi_U$、子群为第一箭头像，再用同一引理。属于 $R(A)$ 的基元要么来自 $u_A$，其商类即来自第一箭头，要么属于 $U(A)$，其商类为零。故第二箭头的核等于第一箭头的像。最后，目标的每个商生成元 $[y]$ 都从中项同名类得到，因此第二箭头满射。应用 shortExact_of_app。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=125#L120)

### L127 relFreeAb.isCohomEquiv_of_le

对包含 $U\hookrightarrow V$ 和子函子 $U'$ 用 shortExact_triple。反像是 $U'.\mathrm{preimage}(U.\iota)$，而 $\operatorname{im}(U\hookrightarrow V)\cup U'=U$，所以第二箭头是所求的 $\mathbb Z[V]/\mathbb Z[U']\to\mathbb Z[V]/\mathbb Z[U]$。左项因反像稠密，由 IsCohomDense.isCohomEquiv 与 relFreeAb.isCohomEquiv_iff_subsingleton 在各阶 Ext 中消失。应用 isCohomEquiv_quotient_of_acyclic。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=130#L127)

### L134 relFreeAb.excision

用给定等式把 $U'$ 识别为 $u^{-1}U$。shortExact_triple 的第三项为 $\mathbb Z[V]/\mathbb Z[\operatorname{im}u\cup U]$。由后一个并集的稠密性、IsCohomDense.isCohomEquiv 和 relFreeAb.isCohomEquiv_iff_subsingleton，其各阶 Ext 均为零。由短正合列的 isCohomEquiv_iff_subsingleton，第一箭头给出所求等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean&view=source&end=136#L134)
