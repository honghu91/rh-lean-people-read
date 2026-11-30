# 分裂位 Hecke 算子与野特征

### L30 entryConj

在酉群上取逆转置。由 $g^{-1}$ 的酉关系取转置，得逆转置与其共轭转置的一顺序乘积为 $1$，交换次序仍为 $1$，所以像仍在酉群。这一映射与乘法相容。在酉群中逆转置也等于逐项共轭。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=32#L30)

### L34 conjAtSplit_unitary

conjAtSplit 是先作 atSplit 的酉群嵌入，再取逆转置。L30 说明结果仍满足 $h^\dagger h=1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=35#L34)

### L37 conjAtSplit_mem_GU

取相似标量 $1$ 和整有限幺元 $1$。L34 的酉关系正是此例所需等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source#L37)

### L41 evalAt_conjAtSplit

atPlace_atSplit 给出在 $w$ 处取值为 $g$。在此等式两边取逆转置，取分量与逆转置交换，得到公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=42#L41)

### L44 evalAt_conjAtSplit_of_ne

$u$ 既非 $w$ 也非其共轭位，所以 atPlace_atSplit_of_ne 给出原分量为 $1$。逆转置保持 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=45#L44)

### L47 dualComponent_conjAtSplit

dualComponent 先在 $w$ 取分量再用逆转置的逆。由 L41，二者相消得 $g$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=48#L47)

### L50 conj_conjAtSplit

酉相似变换的 Gram 矩阵是非零标量矩阵，故其共轭保持酉群。两边都在 $w,\bar w$ 之外平凡。在 $w$ 比较时，L41 和逆转置的乘法性使右侧变为左侧的局部共轭等式。Gf.eq_of_supportedOn 给出全局等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=54#L50)

### L58 commute_conjAtSplit

将 L50 用于 $g$，其 dualComponent 为 $1$，故 $g\,\operatorname{conjAtSplit}(m)g^{-1}=\operatorname{conjAtSplit}(m)$。右乘 $g$ 得交换性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=59#L58)

### L61 conjAtSplit_mem_intGL_iff

逆转置保持整可逆矩阵条件（invTransposeGL_mem_intGL），而 atSplit_mem_Kf 把嵌入后的整性等价为 $w$ 处的整可逆性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=62#L61)

### L66 mem_levelGU_of_local

已知相似性、整可逆性。余下要求 $g-1$ 的每个矩阵元属于 $\mathfrak N\widehat O_E$。由 mem_span_iff_valuation_le，只需在各含 $\mathfrak N$ 的素位验证局部赋值界。该处 $g$ 与某个级元素 $\kappa$ 相同，直接取 $\kappa-1$ 的赋值界。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=69#L66)

### L71 isOpen_comap_conjAtSplit

conjAtSplit 的像总在相似群内。$\mathfrak N\ne0$ 时，整主同余条件由 isOpen_congruenceGL_span 为开。atSplit、求逆、转置和取矩阵底值均连续。因此逆像为开。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=73#L71)

### L77 conjAtSplit_dualComponent

令 $c=\operatorname{conjAtSplit}(\operatorname{dualComponent}(\kappa))$。由局部整性和 L61，$c$ 整可逆。其 $w$ 分量为 $\kappa_w$。共轭位按假设不在需验证的素位中。其余分量为 $1$。以 $\kappa$、$1$ 为 L66 的局部见证，得 $c$ 在主级。$c^{-1}\kappa$ 仍为相似元素，且 dualComponent 等于 $1$，故由 L58 与全部相应局部像交换。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=82#L77)

### L84 mem_heckeAlgebra

由支集假设，$b$ 属于 $GU^+$ 的群环张成。设 $x$ 是主级不变向量，取任意级元素 $\kappa$，用 L77 写 $\kappa=cd$，其中 $c$ 属于该局部像和主级的交，$d$ 也在主级且与整个局部像交换。由题设，$d$ 与 $b$ 的每个生成元交换，故与 $b$ 交换。于是 $d$ 固定 $b x$。fixedToEigen 的平凡特征条件使 $c$ 固定 $b x$。所以 $\kappa$ 固定 $b x$，得到 Hecke 代数所需的全表示不变性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=89#L84)

### L92 commute_scalar_GL

标量矩阵的每个对角元来自同一个交换环中的标量，故与任何矩阵交换。将 scalar_commute 写成题设方向。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source#L92)

### L97 centralScalar_mem_GU

$x$ 给出的全局矩阵是 $\bar x I$，其 Gram 矩阵为 $x\bar x$ 乘恒等矩阵。范数恒等式把 $x\bar x$ 认成 $x$ 的有理数域有限幺元范数的像。先在稠密的对角元素上用共轭乘积公式，再由连续性延到全体有限阿代尔。若 $c$ 等于该有限幺元的 modulus，$c>0$，且将该有理有限幺元乘 $c$ 后各有限素位绝对值为 $1$，因此是 $\widehat{\mathbb Z}$ 的单位。这给出 IsScalarFrame，进而给出 $GU$ 成员关系。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=103#L97)

### L105 tau_mem_spanOn

heckeSum 是相应维数的子空间所给 heckeIsogeny 的有限群环和。每一项属于这些元素的张成，故和亦属于。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=106#L105)

### L108 evalAt_centralScalar_of_ne

locIdele 只在 $w$ 处可能非平凡。取相对范数后只在 $w$ 下方的素位可能非平凡，再共轭则只在其共轭位可能非平凡。由题设，$u$ 不在该共轭位之上，所以其标量矩阵分量是 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=110#L108)

### L114 heckeIsogeny_mem_GUPlus

记 $A$ 为 basicCosetRep，$j=\dim U$。heckeIsogeny 的两个因子都是相似变换，故只需检验逆的矩阵元整。由 basicCosetRep_spec，$A$ 整且行列式是单位乘以 $\varpi_w^j$。在 $w$ 侧，逆转置和转置配合使逆的局部因子为 $A$。其余可能出现分母的共轭侧可用伴随矩阵除以 $\det A$ 表示。逆中的中心范数标量整体是整的，在共轭侧至少补足 $\varpi^j$ 的赋值。局部范数公式使一致化元的范数落在下方极大理想，拉回局部环仍有赋值阶至少一。伴随矩阵的元素整，故该标量消去分母。其他位置的局部矩阵为恒等且标量整。逐位合并得逆矩阵整。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=128#L114)

### L132 SafePlace.mem_levelSpace_conjAtSplit

对任一 $w$ 处极大紧子群元素，其 conjAtSplit 像整可逆且属于 $GU$。安全性排除 $w$ 和 $\bar w$ 为需验证的素位，所以在各含 $\mathfrak N$ 的素位，该像等于 $1$。由 L66，它属于主级，因而固定 $x$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=134#L132)

### L136 asAlgebraHom_tau

用 L132 在局部表示 $\pi\circ\operatorname{conjAtSplit}$ 中应用 heckeGL_eq_sum。由 heckeIsogeny 的定义，固定 $j$ 的群环和各项都有同一个中心因子 $\operatorname{centralScalar}((\operatorname{unifNorm}w)^j)^{-1}$。将其作用从有限和提出，余下正是局部 heckeGL 的和。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=139#L136)

### L143 tauHecke

由 L105 得张成条件。每个支集元素在 $GU^+$（L114），且与任何和整个局部像交换的元素也交换，因为中心因子是标量。对主级不变向量，L136 将其作用写成局部球面算子再乘中心算子。球面双陪集的双边不变性保持局部整群不变向量，中心算子也保持。由 L61，主级在局部像的逆像包含于该整群。这样满足 L84，故可把该群环和看成 Hecke 代数元素。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=147#L143)

### L149 asAlgebraHom_tauHecke_comm

因 tauHecke 属于 Hecke 代数，施行一次后仍在主级不变空间，所以两种复合都可逐层用 L136。将两个中心标量移过求和与其他算子，并交换它们的次序。两侧剩余的局部球面算子由 heckeSplit_comm 交换，适用的不变性由 L132 和 mem_sphericalAt_iff 给出。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=156#L149)

### L169 Model.exists_commuting_tau_ops

固定 $w,j$，在 $I(w)$ 层，沿所有 $j$ 维子空间对应的腿拉回并求和。deck_comp_leg 将任一甲板变换对此和的作用写成某个级元素对群环陪集和的左作用。tauHecke 在陪集置换表示中保持单位陪集向量的不变性，因此此和是甲板不变的。按 $h_d$ 它落入单位腿拉回的像，按 $h_i$ 唯一，故定义出底层线性算子 $t_{w,j}$，并得到指定的腿等式。
 
对算子词的陪集和等式按词长归纳，空词是恒等。加法及系数线性使归纳步只需处理 $b$ 是一个 $GU^+$ 元素 $g$ 的情形。先用归纳假设消去后续词，乘入首个 tauHecke 后仍由 $GU^+$ 支撑。在充分深的 $i$ 层，eventually_translate 给出从该层到 $I(w)$ 的态射，把各腿的指标 $q$ 改为 $gq$。$1$ 和该和中的各 heckeIsogeny 指标都允许使用这一等式。沿该态射拉回 $t_{w,j}$ 的腿等式，再用 $\Psi$ 保持有限加法，即可把首个 Hecke 因子也移成底层算子。
 
最后取 $b=1$、恒等 $\Psi$，在同一充分深层比较两个长度二的反序词。由 L149 在陪集置换表示上得到两侧群环陪集作用相等，单位腿的拉回单射，于是 $t_s t_{s'}=t_{s'}t_s$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=193#L169)

### L207 exists_isCuspidalType

记局部整数环为 $O$、极大理想为 $\mathfrak p$。用剩余域的 $N$ 次有限扩张中原始元的乘法矩阵，逐项提升得到 $B\in M_N(O)$，其模 $\mathfrak p$ 特征多项式不可约。选 $a$ 的赋值阶恰为一，再选加法特征 $u$ 在 $\mathfrak p^2$ 上为零而在 $a$ 上非零。这里用 $\mathbb Q/\mathbb Z$ 的特征分离非零商类。定义
$$\theta(k)=\exp\!\big(2\pi i\,u(\operatorname{tr}(B(k-I)))\big).$$
对 $k,k'$ 在一级主同余群中，$(kk'-I)-(k-I)-(k'-I)=(k-I)(k'-I)$ 的元素在 $\mathfrak p^2$，所以 $\theta$ 相乘。二级主同余群上它恒为 $1$。
 
对任一非平凡幂等矩阵 $\epsilon$，由 Smith 形式写成 $K D Q$，$K,Q$ 整可逆，$D$ 对角且非零位置是非空真子集。若 $K^{-1}BK$ 在从这些位置到零位置的交叉块模 $\mathfrak p$ 全为零，其约化矩阵为块三角，特征多项式分解，与不可约矛盾。故有 $d_i\ne0,d_j=0$ 且 $(K^{-1}BK)_{ji}$ 为单位。选 $t$ 使 $(K^{-1}BK)_{ji}d_i t=a$，令 $S=tE_{ij}$。此时 $SD=0$。取 $Y=Q^{-1}SK^{-1}$ 得 $\epsilon Y(1-\epsilon)=KDSK^{-1}$。因 $d_i t\in\mathfrak p$，$I+KDSK^{-1}$ 是一级主同余群中的共轭初等幺幂矩阵。其在 $\theta$ 中的迹为 $a$，故特征值不为 $1$。这对每个非平凡 $\epsilon$ 成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=238#L207)

### L243 exists_levelGU_conj_le

将紧集 $K_f\setminus H$ 映到 $B$ 中各局部分量的有限积，得闭像。要检验乘积单位是否落在该像中，设一个元素在 $B$ 各处分量为 $1$，则由 atPlace_star_eq_one_iff 和 $S$ 的覆盖条件，它在 $S$ 各处亦为 $1$，故按假设在 $H$ 中。因此乘积单位在补集中。在这个开集中取乘积邻域，再在每个 $w\in B$ 选包含于相应邻域的主同余子群，指数记 $k_w+1$。
 
令 $I=\prod_{w\in B}\mathfrak p_w^{k_w+1}$。由 exists_ideal_pow_eq_span_singleton，某个正次幂 $I^c$ 是主理想 $(y)$。置 $\mathfrak N=Ny$。素位整除乘积的判据表明其含 $\mathfrak N$ 当且仅当含 $N$ 或属于 $B$。若 $u$ 的逆转置在此主级，$u$ 整可逆，且其在每个 $B$ 位的差矩阵逐项被 $\mathfrak N$ 整除，因为整矩阵求逆和转置保持模理想为恒等的条件。由于 $(y)=I^c$，这保证这些分量都在已选的主同余邻域内。于是 $u$ 的分量不在坏集合的像中，故 $u\in H$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=257#L243)
