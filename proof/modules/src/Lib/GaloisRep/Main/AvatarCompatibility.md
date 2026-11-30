# 奇秩 Galois 表示与 Hecke 特征的局部相容

### L32 sphericalCompat_of_split

固定非零特征形式 $f$ 及 Hecke 系统 $P$。取 $\ell$ 上方一位 $z$，若 $u$ 在 $\ell$ 上方即取 $z=u$。在 $z$ 的二次子域下方位上用 exists_place_above_ne 两次，选另外两对分裂位，分别以 $v,x$ 为代表，避开 $u$ 的位对且彼此不同。用诱导赋值的 $\ell$ 进嵌入识别这两对位。$v$ 承担尖点型条件，$x$ 用来取得自由的权重跳数。exists_isCuspidalType 在 $v$ 的一级同余群上给出尖点型特征 $\vartheta$，它在二级同余群上平凡。
 
从 $f$ 的开稳定子先去掉 $x,\bar x$ 的限制，得开群 $V$。用 exists_inf_trivialOn_le 为 $V$ 选有限坏位集 $S$。取 $K$ 为整群、$v$ 位一级同余逆像，以及将 $v,\bar v$ 分量去掉后落在 $V$ 的逆像的交。$K$ 上的字符取 $\vartheta$ 经 $v$ 分量的拉回。允许改变权重的嵌入取为不诱导 $u,\bar u$ 的分量。若级元素在这些分量上为恒等，它在 $v,x$ 的分量也为恒等，因而固定 $f$ 且字符取 $1$。字符在单位邻域平凡。故 padicModel_mem_uniformClosure 可应用，近似项在 $x$ 位的嵌入具有 FreeInts 所需的自由跳数，在规定不变的嵌入保留原权重，其交织矩阵在不变权重的分量上满足相应等变性。
 
具体地，对每个近似权重，其 $K$ 特征空间有限维（finite_formTranslation_levelSpace）。$S\cup\{v\}$ 之外的球面算子保持该空间。用 le_span_isSphericalOff，把近似项展开成有这组局部特征值的形式。每个生成形式满足 exists_rep_of_cuspidal_type 的条件：在 $v$ 有 $\vartheta$，同一二次子域位上方的 $x$ 有自由跳数，且 $x,\bar x$ 不在坏集中。该引理为各生成形式给出连续表示 $r_{\eta,i}$，在大多数 Frobenius 处的特征多项式精确等于它自身的 Hecke 多项式。同时，若指定的 $u$ 在坏集之外，则得到这些表示在 $u$ 的球面相容结论。需要 $u\mid\ell$ 时，$z=u$ 的选择保证它与 $v$ 落在同一个二次子域位上方。
 
对这些近似函数用 isApproximatingMonoid_of_mem_closure，得闭乘法幺半群及系数 $c_{\eta,i}$。每个保上确界界的共同特征算子，都把原函数特征值和各近似函数特征值组成的元组送入该幺半群。exists_padicModel_hecke_contraction 给出这样的算子，其特征值是 Hecke 多项式相应系数乘同一个非零标量 $b_{w,j}$。在 $\ell$ 之外该标量为 $-1$。权重交织条件保证算子作用在近似项上也有这个形式。在 $u$ 上方可能涉及 $\ell$ 时，因 $u$ 的位对与 $x$ 分开，改变权重的分量不会破坏该条件。
 
把这些元组在次数 $a-1$ 的分量沿 mostFrobeniiAt 取极限。对每个固定近似项，其迹是特征多项式的次高次系数取负，连续性和精确 Frobenius 等式给出该坐标的极限 $\operatorname{tr}(r_{\eta,i}(g))$。第一坐标落入某个有限 $\ell$ 进系数域：exists_padic_field_of_form_values 控制 $f$ 的值，而球面算子的特征值可在 $f$ 的一个非零坐标上用有限和再除以该坐标算出。该域完备。由 exists_trace_limit，得连续的迹非退化表示 $R$，且对每个 $g$，$(\operatorname{tr}R(g),(\operatorname{tr}r_{\eta,i}(g))_{\eta,i})$ 属于同一幺半群。
 
为证 $R$ 附着于 $P$，对每个 $0\le j\le a$，用 Newton 多项式以各幂的迹表示特征多项式第 $j$ 个系数。系数因子为 $(-1)^{a-j}/(a-j)!$。IsApproximatingMonoid.tendstoUniformly_eval 同时比较这个由迹算出的系数和由 Hecke 特征值给出的系数。每个固定近似项的两值在大多数 Frobenius 处相同。对给定误差，先对有限个次数选同一个足够细的近似，再取它有限多个近似项的共同 Frobenius 条件，得到全部系数的误差界。高于 $a$ 的系数由两边的次数界都为零。因此 $R$ 满足 Attached。
 
最后设原形式在 $u$ 球面，取任一个附着表示 $r$ 和 $u$ 上方的地方 $A$。选 $S$ 时的避位条件使 $u,\bar u$ 避开相应坏集，所以各 $r_{\eta,i}$ 在 $u$ 有上述局部条件。权重在与 $u$ 有关的嵌入上未变，故跳数都是 $\mathrm{jumps}(\kappa,a)$。由 Attached.trace_eq，$r$ 的迹等于 $R$ 的迹，所以它也是这些迹的同一一致极限。令 $g=1$ 并除以非零的秩 $a$，得 $\sum_i c_{\eta,i}\to1$，这把公共跳数的重数保留到极限。若 $Q$ 是 $u$ 的 Hecke 多项式，近似式中的对应多项式也都是次数 $a$，并按照尖点型引理消去相应 Frobenius。对幺半群内的 $u$ 位系数元组与迹元组评价二元单项式 $b_{u,j}^{-1}X_0X_1$，得到每个消去多项式系数乘迹的一致收敛。于是 local_clauses_of_trace_limit 同时给出 IsGoodAt、精确跳数及 $Q$ 的消去性质。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAvatarCompatibility.lean&view=source&end=102#L32)

### L109 sphericalCompat_of_odd

从 $f$ 的开稳定子选有限集 $S$，并使在某位球面时该位及其共轭避开 $S$。对 $T\in\mathbb N$ 令 $n_T=\ell(T+q_w+\max_{v\in S}q_v)!$。范数不超过括号中界的素位包含 $n_T$。由 exists_quadratic_step，选二次步、局部为分裂型的二次子域及开放子群 $N_T$，其中 $N_T$ 是二次步对应的子群与特征核的交。含 $n_T$ 的位上方满足 L32 的分裂条件。该引理还给出小范数惯性对 $G_E$ 与 $N_T$ 的生成条件，并控制这些位处的分解群、惯性群和局部特征。
 
用 exists_isWeakBaseChange_of_matching 给每个二次步取 $f$ 的弱换基形式。把 L32 应于换基形式，取得附着表示和局部结论。IsWeakBaseChange.exists_attached_descent 将该表示限制成 $N_T$ 上的连续迹非退化表示 $\rho_T$，仍按包含 $N_T\hookrightarrow G_E$ 附着于原系统 $P$。同时，对于任何全局附着表示，该下降引理传递局部有限型与跳数，并在 $N_T$ 上传递消去多项式。弱换基的局部匹配和局部范数、Artin 相容性用于把原形式的球面条件及其多项式传到所选的上方位。
 
取 $T=0$ 时的生成界 $m$。置 $K$ 为指数至少 $m$ 的各 $\ker\rho_{T+m}$ 在 $G_E$ 中交集的正规核。对每个 $T$，在 $N_0\cap N_{T+m}$ 上由 Attached.trace_eq 有相同迹。用 exists_conj_of_trace_eq 及开放子群限制的半单性，得到这些限制共轭。由此，对于 $g\in N_{T+m}$、$h\in K$ 且 $gh\in N_0$，$\rho_0(gh)$ 与 $\rho_{T+m}(g)$ 通过同一个固定矩阵共轭，因为 $\rho_{T+m}(h)=1$。
 
为检验第零步的生成条件，取 $x\nmid n_0$ 且 $q_x\le m$ 的地方。$x,\bar x$ 避开 $S$，而它们被所有 $n_{T+m}$ 包含。任一共轭惯性子群都位于各 $N_{T+m}$ 内。$x$ 处 $\ell$ 是单位，原形式在这些位球面，由 L32 的不分歧结论及 $\rho_T$ 的限制公式，该惯性被各 $\rho_{T+m}$ 杀掉。因此它包含在 $K$ 中。第零步的生成结论给出对每个 $g\in G_E$ 可取 $h\in K$ 使 $gh\in N_0$。在交集上的共轭关系说明 $\rho_0$ 杀掉 $K\cap N_0$，故令 $r(g)=\rho_0(gh)$ 有良定义。因 $K$ 正规，这定义乘法映射。它在开放子群 $N_0$ 上连续，故全局连续，且像与 $\rho_0$ 的像相同，保留迹非退化性。
 
验证全局附着条件时，在任意非空开集内用 Chebotarev 选一个原形式具有 Hecke 多项式的素数范数 Frobenius 位 $y$。在指数 $q_y+m$ 的步骤，$y\mid n_{q_y+m}$ 且 $y$ 是分裂位，于是所选 Frobenius 属于 $N_{q_y+m}$。这个开放子群与原开集的交因此非空。在其中应用 $\rho_{q_y+m}$ 的附着估计，得到更小的非空开集以及除有限多位外的同一系数界。在该子群上，刚证的共轭关系给出 $r$ 与这一步相同的特征多项式。对每个开集与误差都如此选取，正是 mostFrobenii 所需条件，故 $r$ 附着。
 
最后对任意附着表示和 $A\mid w$，用第零步。$w\mid n_0$，故其惯性在 $N_0$，二次步在该处全分解。L32 和局部匹配给出上方表示的 IsGoodAt、跳数及球面多项式。下降传递有限型和跳数。由 isGoodAt_iff，上方各惯性元素被 $X-1$ 消去，在 $N_0$ 上把此性质下降，即恢复原表示的 IsGoodAt。若 $w$ 分裂并给定球面多项式，则整个分解群在 $N_0$ 中，对几何 Frobenius 也能传递该消去性质。全分解保证上方的剩余域基数和 Frobenius 次数正确。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAvatarCompatibility.lean&view=source&end=155#L109)

### L162 avatarCompatAt_of_stablyUnram

先把非分裂的 $w$ 化为分裂情形。用 $q_w$ 作参数应用 exists_quadratic_step，取上方位 $u$。$w$ 在该步全分解，故 $q_u=q_w$，而二次子域条件使 $u$ 分裂。将 $\theta$ 沿阿代尔范数换基。换基 avatar 等于原 avatar 的限制：在避开有限坏位及 $\ell$ 的 Frobenius 上用 avatar_localArtin 和范数与 Artin 的相容性比较，两者相等，再用 dense_of_mostFrobenii 和连续性延到整个子群。Galois 限制映射是开嵌入，所以对换基情形得到的有限型、跳数和消去公式可用 local_clauses_of_retract 下降。对指定次数 $m\le1$ 的 Frobenius，分解群识别给出上方的元素，上方局部幺元取范数后有相同赋值阶 $m$，Artin 像正确且线性多项式的系数相同。这给出原地方所需的见证。
 
现设 $w$ 分裂。选辅助位 $v$ 避开 $w,\bar w$ 及范数不超过 $2^{[E:\mathbb Q]}$ 的有限集。令 $k(\sigma)$ 在诱导 $w$ 的嵌入上为 $\theta$ 的指数，在其他嵌入上为其共轭嵌入指数的负值。用 classAut_eq_bot 和 freeLevelEquiv，在秩一标准空间中构造权重 $(0,k\circ\Phi)$ 的非零有限维级空间。用 le_span_isSphericalOff 选出在 $v,\bar v$ 外球面的非零特征形式 $f$，特别在 $w$ 球面。它的 Hecke 系统由此满足 IsEigenform。用 L109 得秩一附着表示及其在 $A$ 的良性、跳数和球面消去多项式。再用 Attached.exists_det_eq_avatar，将此秩一表示认成某个代数 Hecke 特征 $\theta_1$ 的 avatar。该引理的类型公式和 $k$ 的选择说明 $\theta_1$ 与 $\theta$ 在所有诱导 $w$ 的嵌入上指数一致。故 $\delta=\theta/\theta_1$ 在此处类型为零。
 
avatarCompatAt_of_type_eq_zero 适用于 $\delta$，给出有限型、零跳数，以及对每个次数 $m\le1$ 的几何 Frobenius $s$ 一个相应的局部幺元 $x$，满足指定的赋值和 Artin 关系，并使 $X-\iota_\ell\delta_w(x)$ 消去其 avatar。给 $\theta_1$ 使用同一个 $x$。当 $m=0$，$s$ 在惯性且 $x$ 是单位。由 IsGoodAt 的惯性判据，$X-1$ 消去 $\theta_1$ 的表示，同时 $f$ 为整球面向量，由行列式特征的单位公式有 $\theta_{1,w}(x)=1$。当 $m=1$，$w$ 的首一一次 Hecke 多项式已有消去性质，其常数项由行列式公式等于 $-\theta_{1,w}(x)$。因此两种次数都由 $X-\iota_\ell\theta_{1,w}(x)$ 消去 $\theta_1$ 的表示。
 
将 $\theta_1$ 的表示以 $\delta$ 扭转即为 $\theta$ 的表示。local_clauses_twist 给出有限型，并把跳数加上零，恰得 $\theta$ 的目标跳数。对 $Q=X-\iota_\ell\theta_w(x)$，将 $X$ 替换为 $\iota_\ell\delta_w(x)X$ 后，所得多项式被 $X-\iota_\ell\theta_{1,w}(x)$ 整除。扭转引理于是也给出 $Q$ 的消去性质，连同 $x$ 的赋值和 Artin 关系得到 AvatarCompatAt。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAvatarCompatibility.lean&view=source&end=211#L162)
