# 辅助位点、扭转系绳和 Selmer 模的有限表示

### L38 AuxPrimeData

一个辅助位点的数据包括绝对域上的位点 $A$、惯性元素 $\gamma$、Frobenius 元素 $\phi$ 和取值于 $\mathbb Z/q$ 的特征 $h$。源码用乘法记号表示 $\mathbb Z/q$ 的加法群。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=40#L36)

### L46 IsAnticyclotomicAt

要求 $P$ 的范数模 $q$ 为 $1$，$A$ 位于 $P$ 上，$\phi$ 是该位点的 Frobenius。$P$ 在排除集 $T$ 外。特征 $h$ 来自 $U(1)$，模数为 $P$，且将选定温和惯性生成元 $\gamma$ 送到 $\mathbb Z/q$ 的加法生成元 $1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=51#L44)

### L55 IsAuxiliary

辅助集内每个位点的范数是素数，本位点和共轭均避开排除集 $S$，而共轭位点也不在辅助集中。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=55#L53)

### L60 IsFamily

值族由连续特征 $\nu_i$ 和函数 $\operatorname{val}(I,\chi)$ 组成。固定辅助集 $I$ 后，它是有限个 $\chi(g_j)$ 的整线性组合，且 $\operatorname{val}(\varnothing,1)\ne0$。添加新的辅助素数 $P$ 时，若各 $1-\nu_i(\phi_P)\chi(\phi_P)^{\pm1}$ 的赋值至多 $c$，则值族的赋值增加至多 $8c$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=68#L57)

### L77 exists_isAnticyclotomicAt

设目标 $z$ 在允许旧位点的惯性正规闭包内，要求找到新素数上的 Frobenius 落在 $z$ 的邻域 $W$，并构造只在新位点及其共轭分歧的反圆分特征。记模数 $q=\ell'^N$。先取有限集 $T$，包含原排除集、共轭和 $\ell'$ 上位点，避开旧分歧集合中其余位点，并使每个有限 idèle 都可写成主 idèle 乘一个在 $T$ 外为单位的 idèle。取有限多个生成 $T$-单位群的单位，选其 $q$ 次根。 [Lean 源码 · 选择 $T$ 和单位生成元](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=84#L74) · [主 idèle 与单位的分解](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l61-exists_sup_idelesunitoff_eq_top)

这些单位在允许的旧分歧位点都是局部单位，且这些位点避开 $\ell'$，所以惯性固定它们的所选根，也固定 $\mu_q$。其正规闭包仍落在相应的开正规固定群内。用 Chebotarev 取新素范数位点 $P$ 和 Frobenius $\sigma$，避开 $T$ 及旧位点和共轭，落在这个固定群及所需邻域内。于是 $q\mid \mathrm NP-1$。 [Lean 源码 · Frobenius 的选取](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=95#L85)

在 $P$ 处，先去掉局部元素的均匀化元幂，再取剩余域单位的离散对数，模 $q$ 后得到局部特征 $f$。所用剩余域生成元由温和惯性生成元的局部 Artin 原像给出。若全局 $T$-单位 $u$ 的 $q$ 次根被 $\sigma$ 固定，则其剩余类满足 $\bar u^{(\mathrm NP-1)/q}=1$，因此 $f(u)=1$。所以 $f$ 在 $T$-单位上平凡，能通过主 idèle 的商延拓为 idèle 特征 $\theta$。 [Lean 源码 · 从剩余域特征下降](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=121#L96)

再用 $\theta(x/\bar x)$ 使其反圆分，经全局 Artin 映射得到 $h$。在 $P$ 的温和生成元上，$h$ 取加法值 $1$，因为 $P$ 与共轭位点不同。将 $\sigma$ 乘适当的温和惯性幂，可使 $h(\phi)=1$（乘法记号中的单位），并保持 $\phi$ 是同一个位点的 Frobenius。Chebotarev 选取时保留了该惯性陪集上的邻域条件，故仍有 $\phi\in W$。得到所需辅助位点及其特征。 [Lean 源码 · 反圆分化与调整 Frobenius](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=132#L122)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=132#L77)

### L136 evenClasses

取 $(O/\ell^\nu)(-e)$ 中局部常值的 Selmer 余循环，允许在 $\ell$ 上及 $S,\bar S$ 分歧。再要求 $c(g^c)=c(g)$，并在 $\ell$ 上各分解群的圆分核内为零。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=138#L134)

### L142 IsNewPlaces

对每个新位点 $w_j$，要求它不在 $\ell$ 上，$\phi_j$ 固定 $\mu_{\ell^\nu}$，且 $\tau_j$ 是某个置于 $w_j$ 上方的位点的温和惯性生成元。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=143#L140)

### L147 withConjInv

索引取原指标的两份。第一份用 $\tau_j$，第二份用其复共轭的逆 $(\tau_j^c)^{-1}$。同一操作也用于 Frobenius 元素。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=147#L145)

### L152 IsPrimeTriangle

给定有序的新位点和单调的非零 Tate 型指标。除了新位点条件，还要有有限检测集，其上同时为零的无辅助分歧 Tate 余循环全为零，检测集与位点数的总成本受限。分离元素保证不同 Tate 字符的差的乘积整除 $\ell^h$。对未去掉辅助分歧的偶类，若较早惯性值和较早同型 Frobenius 值为零，则当前惯性值被 $\ell^h$ 消去。对已无辅助分歧的偶类，若所有同型 Frobenius 值为零，则其两倍满足与分离元素的余边界恒等式，所需 $4$ 倍平方因子也整除 $\ell^h$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=162#L149) · [三角素数的构造](/proof/notes?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean#l24-exists_isprimetriangle)

### L166 IsAuxTwist

要求 $Q$ 是辅助集，$\psi$ 来自以 $Q$ 为模数、在 $\ell$ 上平凡的 $U(1)$ 特征。还须能为每个 $Q$ 位点选温和惯性生成元 $\sigma_q$，使 $\sum_q v_\ell(\psi(\sigma_q)-1)\le c$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=167#L164)

### L169 four_dvd_cycChar_sub_one

若 $\ell$ 为奇素数，$4$ 是 $\mathbb Z_\ell$ 的单位，因此整除每个值。若 $\ell=2$，稳定无分歧域的数据给所需的本原四次单位根，$G_{E_1}$ 固定它，所以圆分特征模 $4$ 为 $1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=173#L169)

### L178 IsNewPlaces.cycInv_withConjInv

新位点避开 $\ell$，故温和惯性作用固定所有 $\ell$ 幂单位根，逆圆分特征在两份惯性元素上都是 $1$。Frobenius 的逆圆分特征模 $\ell^\nu$ 也等于 $1$，因为它固定相应阶的单位根。复共轭保持这个特征，取逆和取整数次幂也保留同余。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=185#L178)

### L190 IsNewPlaces.mem_selmerModule_of_tame_eq_zero

对每个须从允许分歧集合中移去的位点，它是某个 $w_j$ 或其共轭。因为位点不在 $\ell$ 上，其惯性作用的圆分特征为 $1$，故题设保证原表示在惯性上平凡。模 $\ell^e$ 的连续余循环在温和生成元上为零，就在整个惯性群上为零。使用两份生成元覆盖原位点和共轭，逐个移去即可。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=199#L187)

### L206 unionWithConj

$\operatorname{unionWithConj}(S,J)=S\cup J\cup\bar J$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=206#L205)

### L210 pointChar

给定 $q$ 次单位根 $y_j$ 和模 $q$ 的特征 $h_j$，令 $\chi(g)=\prod_j y_j^{h_j(g)}$。由于 $y_j^q=1$，指数可按模 $q$ 相加，故 $\chi(gh)=\chi(g)\chi(h)$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=211#L208)

### L215 twistAtPoint

把矩阵 $\rho(g)$ 逐条目换系数至目标环，再乘 $\prod_j y_j^{h_j(g)}$，其中指数取 $0$ 到 $q-1$ 的代表。这个公式也用于尚未要求 $y_j^q=1$ 的多项式参数。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=216#L213)

### L219 reduceModPow

将表示的每个矩阵条目约化到 $O/\ell^M O$，得到模 $\ell^M$ 的表示。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=220#L218)

### L227 IsBalanced

平衡条件要求模 $\ell^M$ 的表示局部常值、在 $S$ 外非分歧，矩阵张成整个矩阵代数，剩余域足够大，且余边界满足指定关系。另有 $\ell$ 外的标量惯性元 $\gamma$，它及其共轭逆元同为标量 $s$，$s\pm1$ 都是单位。对可比较的另一对标量 $\alpha,\alpha'$，在所有 $a\mid\ell^M$ 上，局部余循环的最小长度之和，加上秩乘 $v(\alpha-\chi(g^c)\alpha')$，至多 $(|S|+f)\operatorname{length}((O/a)^n)+\beta$。$f$ 是无穷位点数。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=238#L222)

### L243 IsPencil

辅助集 $J$ 的每个位点有反圆分特征和一个斜率向量，另指定辅助位点 $P_0\in J$。$P_0$ 的 Frobenius 在目标邻域。对其他位点 $v$，只有 $P_0$ 的特征在 $\phi_v$ 上取加法值 $1$，其余特征平凡。一个斜率分量若非零，就要求 $\phi_v$ 及其共轭逆元都落在相应的表示条件内。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=250#L240)

### L254 tieRelations

第 $i$ 行在位点 $v$ 的关系是 $c(\gamma_v)=t_{v,i}c(\phi_v)$，另对共轭逆元取同式。两式由相应的有限支撑线性关系表示。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=256#L252)

### L258 idOrConjInv_mem_inertiaAbove

若 $\tau$ 是 $P$ 上的惯性元素，那么其复共轭属于 $\bar P$ 上的惯性群，取逆仍在同一惯性群。若 $S$ 同时包含 $P,\bar P$，两份元素都属于 $S$ 上的惯性集合。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=260#L258)

### L267 exists_corepresenting_coords

设 $m\ne0$，在单位元邻域 $W$ 内，矩阵作用在所考虑的模 $B^n$ 上平凡，且 $mB=0$。选开子群 $U\subseteq W$。每个 Selmer 余循环限制到 $U$ 都是加性映射。把每个坐标通过任一加性投影送到 $\mathbb Z/m$，便得到 $U$ 上的连续余循环，只允许在有限个指定素位点上分歧。这样的有限系数余循环只有有限个，因此可选共同的开子群 $V\subseteq U$，使它们在 $V$ 上都为零。利用到 $\mathbb Z/m$ 的投影分离受 $m$ 消去的群，原余循环也在 $V$ 上为零。 [Lean 源码 · 统一的开子群](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=274#L264)

由余循环公式，取值只依赖 $G/V$ 的陪集，所以可以用有限坐标 $\iota=(G/V)\times n$。把所有余循环、惯性和附加关系投到这些坐标，再加上 $m\Lambda^\iota$，生成关系模 $R$。任一 Selmer 余循环给满足 $R$ 的坐标。反之，从满足 $R$ 的坐标定义陪集上的函数，它局部常值并满足原来的三类关系，因此为 Selmer 余循环。两个构造互逆，且在每个允许的 $B$ 上用同一组坐标和同一个 $R$。 [Lean 源码 · 有限坐标和互逆性](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=286#L275)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=286#L267)
