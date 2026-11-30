# CM 域判准与有限处基变换

### L20 isCMField_of_forall_exists_conj

$L$ 含全虚域 $E$，由 isTotallyComplex_of_algebra 知 $L$ 也全虚。设 $K$ 为 $L$ 的最大实子域。对 $x\in L$ 取题给的 $y$，则对每个复嵌入 $\phi$ 都有 $\phi(xy)=|\phi(x)|^2$，所以 $xy\in K$。对任一无穷处 $v$ 便有 $v(xy)=v(x)^2$。因此若两个无穷处限制到 $K$ 后相等，它们在每个 $x$ 上的值平方相等，值非负使两处相等。无穷处限制又满射（comap_surjective），所以两域的无穷处数相等。由 sum_mult_eq，$L$ 的每处计重数二，$K$ 的每处计重数一，故 $[L:\mathbb Q]=2[K:\mathbb Q]$。由塔公式得 $[L:K]=2$，即 $L$ 是 CM 域。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=27#L20)

### L31 类型类实例 L31

不可约给出 $P\ne0$。powerBasis 给出 $E[X]/(P)$ 的有限幂基，而不可约性已使其为域。由 NumberField.of_module_finite，从 $E$ 是数域推出该商也是数域。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=32#L31)

### L37 adjoinRoot_cm_presentation

令 $L=E[X]/(P)$，$\theta$ 为 $X$ 的类，$j$ 为 $E$ 到其有限阿代尔的映射。对每个 $\phi:L\to\mathbb C$，$\phi(\theta)$ 是按 $\phi|_E$ 变系数后 $P$ 的根，故 $r\bar r=\nu$。若 $r\ne0$ 则 $\nu/r=\bar r$，若 $r=0$ 则两边也都是零。于是对任意 $q\in E[X]$，把其系数取共轭后在 $\nu/\theta$ 处求值，所得在每个 $\phi$ 下都为 $\phi(q(\theta))$ 的共轭（系数用 map_star_complex）。应用 isCMField_of_forall_exists_conj。此后用复嵌入与共轭的相容性及 canonicalEmbedding_injective 得 $\theta\bar\theta=\nu$。
 
首一多项式的幂基经 adeleBasis 给出有限阿代尔上的幂基，故在 $\theta$ 求值满射。设 $M$ 为此幂基生成元的首一关系多项式。IsAdjoinRootMonic.mem_ker_map 给出求值为零恰当且仅当被 $M$ 整除。对 $E[X]$ 的多项式，展开求值的各项，与先取 $L$ 中的类再嵌入有限阿代尔相同。因此 $P.map\,j$ 在 $\theta$ 处为零，$M$ 整除它。两者都是首一的，次数同为幂基长度，故 $M=P.map\,j$。若 $c$ 表示 $\bar\theta$，则 $c.map\,j$ 在 $\theta$ 的值是 $\bar\theta$。对有限阿代尔系数的 $q$ 按加法与单项式归纳，利用系数映射与共轭相容（adeleMap_star），得到先共轭系数、再以 $c.map\,j$ 代入的求值为 $\overline{\varepsilon(q)}$。用题给的 $\varepsilon,j$ 等式识别这些映射。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=52#L37)

### L60 IsStep

IsStep 记录一个素数次基变换步。要求 $E$ 稳定非分歧，$E'$ 是 CM 数域且 $E'/E$ 是素数次 Galois 扩张。另要求 $\mu$ 的核开、$\mu$ 在主伊代尔子群上取一，并且对每个有限伊代尔元素 $z$，$\mu(z\bar z)=1$ 当且仅当 $z$ 是主伊代尔元素与来自 $E'$ 的有限伊代尔范数之积。还要求存在迹为一的 $E'$ 整数。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=66#L60)

### L70 CMOver

CMOver 在 $L$ 的 CM 型数据上加入相容性。任一复嵌入 $\sigma$ 是其无穷处所选代表，恰当且仅当它限制到 $K$ 后是下方无穷处所选的代表。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=72#L70)

### L75 normKer

把有限伊代尔范数提升为单位群之间的同态，再与 $\mu$ 复合。normKer 就是这个复合同态的核，即范数被 $\mu$ 送到 $1$ 的 $E'$ 有限伊代尔元素。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L75)

### L79 IsMatched

IsMatched 要求 $\mu$ 在从 $w$ 处嵌入的全部局部乘法群元素上取一。并且每个在 $w$ 上方的有限处 $u$ 都有 $q_u=q_w$，且每个非恒等的 $\operatorname{Gal}(E'/E)$ 元素都移动 $u$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=80#L79)

### L86 below_comap

将 $u$ 先沿 $\sigma$ 拉回再限制到 $E$，等于沿 $\sigma\circ\operatorname{algebraMap}$ 一次拉回。$\sigma$ 固定 $E$，所以此复合正是原嵌入。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=87#L86)

### L90 bijective_pow_gal

由 IsGalois.card_aut_eq_finrank，Galois 群的阶为素数 $d=[E':E]$。非恒等的 $\sigma$ 的阶整除 $d$，故其阶恰为 $d$（orderOf_eq_prime）。由 pow_inj_mod，两个幂相等会使其指数模 $d$ 相同。在 $0,\ldots,d-1$ 中这迫使指数相等。映射为等势有限集合之间的单射，故双射。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=93#L90)

### L97 baseChangeGf

对矩阵逐项应用 $E$ 到 $E'$ 的有限阿代尔映射。它与复共轭相容（adeleMap_star），故 U.map 将酉关系及群结构一起传到目标，得到 baseChangeGf。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=98#L97)

### L101 galoisGf

将 $\sigma$ 诱导的有限阿代尔环映射逐项用于矩阵。由 adeleMap_star，它与共轭相容，故 U.mapEnd 给出有限阿代尔酉群自同态。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L101)

### L111 placesAbove

placesAbove 先将 $S$ 加上复共轭的有限处，再沿 $E'$ 的有限处到下方有限处的映射取反像。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L111)

### L114 atPlace_galoisGf

用 $h$ 将 $v$ 换成沿 $\sigma$ 从 $u$ 拉回的有限处。有限阿代尔上的 $\sigma$ 在 $u$ 分量，按定义就是从该拉回处应用 locMap。矩阵逐项求值给出所述等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=115#L114)

### L119 IsMatchingPairAbove

将 IsMatchingPair 用于 $\sigma$ 诱导且与共轭相容的阿代尔映射、次数 $[E':E]$、所取上方有限处集合的指示幂等元、$\mu\circ\operatorname{Nm}$ 的核和 baseChangeGf。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=120#L119)

### L122 continuous_baseChangeGf

有限阿代尔的包含映射连续。U.continuous_map 把矩阵逐项映射的连续性限制到酉群，得到 baseChangeGf 连续。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L122)

### L124 atPlace_baseChangeGf

对 $g$ 先基变换再取 $u$ 分量，按定义是对下方有限处 $u|_E$ 的分量逐项应用相应局部域映射。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=125#L124)

### L127 atPlace_sub_one_apply

取 $w$ 处分量逐项保持减法以及单位矩阵，因为局部求值保持零和一。取 $(i,j)$ 项即得等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L127)

### L131 star_mem_placesAbove

限制有限处与复共轭交换（below_star）。集合 $S\cup\bar S$ 对复共轭封闭，且共轭是对合，因此其反像也满足此双向等价。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=132#L131)

### L135 locMap_mem_Kw

mem_intGL 将条件展开为矩阵及其逆逐项属于相应整数环。局部域映射保持取逆（map_inv），且 v.mem_integer_iff 给出元素的整性在该映射前后等价。逐项应用此等价即可。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=136#L135)

### L138 baseChangeGf_mem_Kf

由 mem_Kf，酉群矩阵属于 $K_f$ 等价于每个矩阵元是积分有限阿代尔。展开 U.map，基变换逐项应用域包含在有限阿代尔上诱导的映射。该映射前后整性等价，逐项即得结论。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=139#L138)

### L141 baseChangeGf_mem_supportedOn

若 $u$ 不在 $\mathrm{placesAbove}(E',S)$，则 $u|_E$ 及其共轭都不在 $S$。因此 $g$ 在 $u|_E$ 的分量为单位矩阵。atPlace_baseChangeGf 将它映到 $u$ 处的单位矩阵，给出支撑条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=142#L141)

### L144 idem_smul_eq_iff_mem_trivialOn

将所述等式展开到每个矩阵项和有限处。在 $S$ 内，$\mathrm{idem}(S)$ 的分量为 $1$，要求矩阵分量为单位矩阵。在 $S$ 外，分量为 $0$，两边自动相等。逐项条件合起来恰是 $g\in\mathrm{trivialOn}(n,S)$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=146#L144)

### L148 trivialOn_le_localLevel

$\mathrm{trivialOn}(n,S)$ 的元素在每个 $w\in S$ 都有分量 $1$。因 $1$ 属于每个局部水平子群 $K_w$，故该元素属于 $\mathrm{localLevel}(n,S,K)$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L148)

### L150 adeleMap_idem_placesAbove

$\sigma\in\operatorname{Gal}(E'/E)$ 的有限处拉回保持下方有限处（below_comap），因而保持 placesAbove 的成员条件。逐处分量展开 adeleMap_apply 与 idem_apply，只有 $0$ 或 $1$，且局部映射保持这两个值，故幂等元不变。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=151#L150)

### L154 IsStep.isClopen_normKer

$\mathrm{normKer}$ 是 $\ker\mu$ 沿连续的有限伊代尔范数的反像。IsStep 假设使 $\ker\mu$ 开，故该反像也是开子群。由 OpenSubgroup.isClopen 得其既开又闭。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=155#L154)

### L158 IsStep.exists_gal_ne_one

扩张次数为素数，特别大于 $1$。由 IsGalois.card_aut_eq_finrank，Galois 群也有超过一个元素。应用 Fintype.exists_ne_of_one_lt_card，选出异于恒等元的元素。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=159#L158)

### L161 adeleMap_pow_finrank_eq_one

设 $d=[E':E]$，它等于 Galois 群的阶。有限阿代尔诱导映射与取幂相容（adeleMap_gal_pow）。由 pow_card_eq_one'，$\sigma^d=1$，而 adeleMap_id 表明恒等自同构诱导恒等阿代尔映射。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=162#L161)
