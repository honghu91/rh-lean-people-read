# 上同调比较、可表纤维与 Čech 下降

### L16 kerComplex

在每个对象 $A$ 取 $\ker\beta_A$。自然性把 $M$ 的结构映射限制为核之间的映射，限制映射继承函子律。核的包含组成到 $M$ 的自然变换，与 $\beta$ 的复合逐点为零，因而构成短复形。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=18#L16)

### L20 kerComplex_shortExact

逐对象看，核的包含单射，其像等于 $\alpha_A$ 的核，而 $\alpha_A$ 由题设满射。对这些短正合列应用 shortExact_of_app。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=21#L20)

### L26 exists_acyclic_cover

对所有 $(A,x)$、$x\in M(A)$ 取可表函子的不交并，再取自由阿贝尔群。由 Yoneda，将对应生成元送到 $x$，得到自然变换 $g$，其每个分量都满射。kerComplex_shortExact 给出核 $K$ 的短正合列。可表函子的自由阿贝尔群是投射的，H.sigma_bijective 把不交并的高次 Ext 化为这些零群的乘积，故它也消去各目标系数下的高次 Ext。反变长正合列中，连接映射之后的一项为零，所以每个连接映射 $\operatorname{Ext}^n(K,F)\to\operatorname{Ext}^{n+1}(M,F)$ 都满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=30#L26)

### L34 piAbFunctor.lift

在对象 $A$ 上取分量为 $f_{i,A}$ 的乘积群同态。沿任意箭头，投影到第 $i$ 项后的自然性就是 $f_i$ 的自然性，所以这些同态组成自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=35#L34)

### L39 H.pi_bijective

对次数 $n$ 归纳，并让首变元 $N$ 任意。零次的 Ext 由 mk₀_bijective 识别为自然变换群，至乘积的自然变换由各投影分量唯一决定，逆映射是 piAbFunctor.lift。后继步用 exists_acyclic_cover 取 $0\to K\to P\to N\to0$，对乘积系数和每个分量系数取反变长正合列。系数投影诱导与各箭头相容的列间映射。归纳假设给出在 $K,P$ 的低次项的双射，且各连接到 $N$ 的后继次数的映射均满射。由 Hom.bijective_succ_family，在该后继次数的乘积比较也双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=44#L39)

### L48 IsCohomEquiv.of_bijective

逐点双射的自然变换由 isoOfAppBijective 成为同构。自由阿贝尔群函子保持同构，再由 IsCohomEquiv.of_isIso 得所需等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=49#L48)

### L51 isPullback_iff

在集合函子范畴，拉回逐对象计算。对每个 $B$，拉回方块须交换，且对 $w\in W(B)$、$x\in E(B)$ 有相同像时，须有唯一的 $z\in V(B)$ 映到该对。这恰是集合拉回的泛性质。反向由该泛性质，逐点所得的提升沿对象箭头相容，因两种传送都是同一对的提升，由唯一性相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=53#L51)

### L55 isPullback_fibreProd

按定义，纤维积在各 $B$ 是同像的元素对，两投影的像相等。给定同像对，以该对和相等见证构造纤维积元素。投影指定两分量，故该元素唯一。用 isPullback_iff 得结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=56#L55)

### L58 isPullback_cech

把 Čech 的下一层元组拆为第零项与后面的 $m+1$ 项。其两部分在 $Y$ 中的像一致。反之，给定这样的单项和后半元组，将它接在该元组前面便得到新一层；所有项在 $Y$ 中同像，且两个投影唯一决定拼接。应用 isPullback_iff。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=60#L58)

### L70 Comparison.IsBijective

给定比较 $c$ 和首变元的自然变换 $\alpha$，定义它沿 $\alpha$ 双射为每个自然数次数的 pull 映射均双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source#L70)

### L74 isCohomEquiv_iff_isBijective

将比较取为恒等函子及恒等系数变换，pull 就是固定系数时沿 $\alpha$ 的上同调拉回。两个条件逐次数是同一条双射要求。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=75#L74)

### L77 alias L77

由 isCohomEquiv_iff_isBijective，正向给出 bij，反向给出 eqv。这两个名字沿用同一等价的两个方向。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source#L77)

### L79 H.push_bijective_of_isIso

固定 $N$ 与次数，push 是 Ext 系数函子对 $\gamma$ 的作用。该函子保持同构，故底层映射双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=80#L79)

### L82 pointMap_comp

在 $B$ 上给定 $A\to B$ 的箭头 $f$。先把 $y$ 沿 $f$ 传送再施加 $p_B$，由自然性等于先取 $p_A(y)$ 再沿 $f$ 传送。这是 pointMap 复合的逐点等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=83#L82)

### L85 projective_and_eval_bijective

由 $z$ 给出的逐点双射将 $Y$ 与可表函子 $h_B$ 识别，施加自由阿贝尔群后仍是同构。可表函子的自由阿贝尔群是投射的，投射性经同构传递。沿此同构搬运自然变换，再用 Yoneda 的 homReprEquiv，所得双射正是在 $z$ 的自由生成元上求值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=88#L85)

### L90 pointMap_id_bijective_of_fullyFaithful

在任意对象 $B$ 上，由恒等点给出的映射把 $c\to B$ 送为 $\psi(c)\to\psi(B)$ 的像。满忠性保证对 Hom 集的映射双射，Yoneda 的求值以及改变宇宙的 ULift 也都双射，故 pointMap 的每个分量双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=92#L90)

### L98 Comparison.homOfValue

给定 $x\in F(A)$，先由 Yoneda 得到 $x$ 对应的 $h_A$ 上的自由阿贝尔群自然变换，沿 $\varphi$ 与 $u$ 预复合，再施加系数比较。Yoneda 对应、预复合及系数映射均保持加法，故 $x$ 的这个构造是加群同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=99#L98)

### L106 Comparison.IsBijective.trans_iff

由 pull_trans 和给定的 $\gamma=\alpha'\mathbin{\gg}\varphi'^*\alpha$，每次复合比较是先沿 $c,\alpha$，再沿 $c',\alpha'$。后一步双射，因此复合双射当且仅当第一步双射。逐次数应用即得等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=108#L106)

### L110 Comparison.IsBijective.trans

在 trans_iff 中以 $h'$ 为后一步的双射假设，再以 $h$ 取反向蕴含，得到复合的双射性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=111#L110)

### L113 Comparison.isBijective_iff_of_coeff_iso

在各次数用 pull_push 将比较与系数同构排成交换方块。由 H.push_bijective_of_isIso，两条系数箭头在上同调上双射。交换方块中，另两条箭头的双射性于是等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=115#L113)

### L117 Comparison.homOfValue_app

在自由生成元 $[y]$ 上，freeAbMap 给出 $u_B(y)$ 对应的箭头。Yoneda 自然变换将它送到 $F(u_B(y))(x)$，再施加比较的系数分量，正是右边。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=118#L117)

### L126 Comparison.isBijective_reprBy_iff

在零次，由 homEquiv₀ 和 Yoneda，源识别为 $F(A)$，目标识别为 $\operatorname{Hom}(\mathbb Z[Y'],F')$。在这些识别下比较是 homOfValue，直接由 pull 和零次类的定义计算。正次数的源为零，因为 $\mathbb Z[h_A]$ 是投射的。因此这些次数的比较双射当且仅当各目标都只有零元素。一并即得等价式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=130#L126)

### L134 Comparison.isBijective_of_repr

用 projective_and_eval_bijective，$\mathbb Z[Y']$ 投射，故其正次数的 Ext 为零。在零次，将 homOfValue 后合在 $z$ 的求值双射，由 homOfValue_app 得题设的系数双射。于是 homOfValue 本身双射，再用 isBijective_reprBy_iff。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=136#L134)

### L141 Comparison.IsBijective.precomp_of_bijective

逐点双射的 $p'$ 由 IsCohomEquiv.of_bijective 诱导上同调等价。它与沿 $u$ 已有的双射比较复合，由 IsBijective.trans 得沿 $p'\gg u=v$ 的比较也双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=143#L141)

### L148 Comparison.bijectiveUpTo_of_cech_pred

把交换的覆盖方块视为箭头范畴中的态射。任一箭头上的函子在该方块上求值，给出相应的比较；Comparison.devissage 使这些比较满足逐步的四引理条件。由 cech_descent_step，覆盖源的全次数双射和各 Čech 纤维幂的 $r-1$ 级条件，推出覆盖像的 $r$ 级条件。两侧的覆盖使其像到原目标的自由阿贝尔群映射为上同调等价，且比较方块交换。用 BijectiveUpTo.congr 把条件传到 $u$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=153#L148)

### L157 Comparison.isBijective_of_fibres

用 forall_bijective_iff_bijectiveUpTo，把结论化为对每个 $r$ 建立第 $r$ 级条件。对 $r$ 归纳，允许所有拉回数据变化。零级没有要求。后继步中，任意 $x\in E(A)$ 给出点映射 $h_A\to E$；由 pointMap_comp 和拉回拼接，$v$ 在 $x$ 上的纤维同构于 $u$ 在 $t(x)$ 上的纤维。用 precomp_of_bijective 沿该同构传递假设的全次数双射。

以所有点 $x$ 的可表函子的不交并覆盖 $E$，以所有相应的 $v$ 的纤维的不交并覆盖 $E'$。前者用恒等箭头提升每个点，后者将 $y\in E'(B)$ 放在 $v(y)$ 对应的纤维上并取恒等箭头，故两者逐点满射。覆盖源上的比较按 H.sigma_bijective 是逐纤维比较的乘积，所以在每个次数双射。覆盖方块交换，因为每个纤维的两个投影在 $E$ 中同像。

任一 Čech 层的比较又是 $v$ 的拉回，基底映射是该层到 $E$ 的公共像。逐对象验证时，若 $E'$ 中的点 $y$ 与源侧一列可表点同像，就将同一个 $y$ 配到元组的每项得到唯一提升；唯一性来自两个投影及 Čech 元组中所有 $E'$ 分量相同。这个拉回的纤维比较由已得的 $v$ 的纤维双射满足，故可用归纳假设。最后用 bijectiveUpTo_of_cech_pred 将各层条件提升为沿 $v$ 的后继级条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=172#L157)

### L177 Comparison.HasUnivPoints

对每个 $A$ 和 $y\in Y(A)$，要求一个三元组 $(B,x,s)$，其中 $x\in Y'(B)$、$s:A\to\varphi B$，且 $u_B(x)=Y(s)y$。对任意另一同类对 $(z,f)$，要求唯一的 $g:B\to D$ 把 $x$ 送到 $z$ 且 $\varphi(g)\circ s=f$。最后要求由 $s$ 及系数比较给出的 $F(A)\to F'(B)$ 双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=178#L177)

### L182 Comparison.HasUnivPoints.isBijective_of_isPullback

由 isBijective_of_fibres，只需验证 $u$ 在每个 $t(x)$ 上的纤维。普遍点条件恰给出该纤维的代表点 $(x_0,s)$：它到任一纤维点的传送与满足两个条件的唯一箭头等价。因其系数映射双射，由 isBijective_of_repr 得纤维比较在所有次数双射，从而得到所需拉回比较。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=186#L182)

### L191 Comparison.HasUnivPoints.isBijective

将 HasUnivPoints.isBijective_of_isPullback 用于恒等基底变换。恒等拉回给回 $u$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=192#L191)

### L196 Comparison.HasUnivPoints.isBijective_subfunctor

沿 $U\hookrightarrow Y$ 拉回时，$Y'$ 中的元素恰需满足其 $u$ 像落入 $U$。落入后在子函子中的提升由包含单射唯一决定，故限制后的定义给出拉回方块。应用 HasUnivPoints.isBijective_of_isPullback。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=198#L196)

### L200 Comparison.HasUnivPoints.isCohomEquiv_incl_iff

将 $S$ 按等式识别为 $U$ 的预像。每个次数中，沿两成员包含的上同调拉回与横向比较交换。横向两箭头由 HasUnivPoints.isBijective 和 isBijective_subfunctor 双射，所以两个包含诱导的拉回同时双射。这就是两边的上同调等价条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=203#L200)

### L205 Comparison.isBijective_of_adj

对 $y\in Y'(UA)$，取比较恒等映射的普遍点为 $B=\varphi A$、$s$ 为伴随单位 $\eta_A$，并取 $x=Y'(U\eta_A)y$。任一 $f:A\to UD$ 的伴随箭头 $g:\varphi A\to D$ 唯一满足 $Ug\circ\eta_A=f$。按函子律，该 $g$ 也将 $x$ 送到原配对中的 $z$。系数箭头由余单位和 $F(\varphi\eta_A)$ 复合，三角恒等式使它为恒等。于是有普遍点，应用 HasUnivPoints.isBijective。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=208#L205)

### L212 Comparison.bijectiveUpTo_congr

覆盖方块在自由阿贝尔群函子和比较拉回下给出交换方块（map_pull_eq_pull_map）。两条固定系数的箭头由 $e,e'$ 各次双射，故用 BijectiveUpTo.congr 传递第 $r$ 级条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=213#L212)

### L215 Comparison.isBijective_congr

用 forall_bijective_iff_bijectiveUpTo 将两个全次数结论分别写成各级条件。对每个 $r$ 用 bijectiveUpTo_congr，然后合并。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean&view=source&end=216#L215)
