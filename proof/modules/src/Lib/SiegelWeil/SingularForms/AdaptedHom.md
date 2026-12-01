# 抛物中心、Iwasawa 分解与适配 Hom 标架

固定 Hermitian 空间 $W$ 的分裂 $H$，以 $k,l,\iota$ 记两组各向同性标架与余空间嵌入，以 $k^\flat,l^\flat,\iota^\flat$ 记相应的阿代尔坐标。特别地 $l^\flat=k^*\varepsilon_W$。 [数学证明 · 三个标架及其坐标](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l123-spacesplittinglcoord)

### L30 Space.Splitting.radicalCentre

在幺幂根基的一般公式中，把余空间参数设为零，把中心参数设为 $-2jM$。此时群乘法的交叉项消失，矩阵参数相加对应群元相乘，零矩阵对应恒等元，故所得 $z_H(M)$ 为加法群到中心的同态。 [Lean 源码 · 定义幺幂中心并验证加法关系](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=31#L28)

### L33 Space.Splitting.mat_radicalCentre

把 $-2jM$ 代入中心项。因为 $\bar j=-j$，它与共轭转置的和为 $-2j(M-M^*)$。结合幺幂矩阵公式的 $-1/(2j)$，得到 $z_H(M)=1+k(M-M^*)l^\flat$。 [Lean 源码 · 展开中心元的矩阵](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=34#L33)

### L36 Space.Splitting.mul_radicalCentre

若 $gk=kc$，由于 $g^*\varepsilon_Wg=\varepsilon_W$，有 $l^\flat g^{-1}=(gk)^*\varepsilon_W=c^*l^\flat$。所以共轭 $g z_H(M)g^{-1}$ 把 $k(M-M^*)l^\flat$ 换成 $kc(M-M^*)c^*l^\flat$。这是 $z_H(cMc^*)$ 的对应项，给出 $g z_H(M)=z_H(cMc^*)g$。 [Lean 源码 · 由保型条件变换两个各向同性因子](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=38#L36)

### L40 Space.Splitting.radicalCentre_mem

若 $M$ 来自有理矩阵，则 $-2jM$ 同样来自有理矩阵，余空间参数为零也有理。幺幂元的有理嵌入公式据此给 $z_H(M)\in U(W)(E)$。 [数学证明 · 有理幺幂坐标给出有理群元](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l301-spacesplittingradicalelt_mem_gamma) · [Lean 源码 · 对有理中心参数应用该公式](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=41#L40)

### L43 Space.Splitting.continuous_radicalCentre

中心元的坐标由连续的幺幂映射和 $M\mapsto-2jM$ 合成，后者是固定标量乘法。故 $M\mapsto z_H(M)$ 连续。 [Lean 源码 · 展开中心元为连续映射的合成](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=44#L43)

### L48 Space.Splitting.centreCoeff

对有理矩阵指标 $T$，在固定点 $g$ 处将 $D(z_H(M)g)$ 乘 $\psi(\operatorname{tr}(TM))$，再对矩阵的阿代尔加法群模有理矩阵取平均。这定义中心 Fourier 系数 $C_T(D)(g)$，采用字符的正号约定。 [Lean 源码 · 中心系数的商平均定义](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=49#L46)

### L52 Space.Splitting.iwasawa_of_witt

在给定环读数下，仍记各向同性框架为 $k$。设每个有左逆的框架经右乘块上三角可逆矩阵后都能满足性质 $P$，且满足 $P$ 的全各向同性框架可由指定集合 $C$ 的保型元互相送达。将前一性质分别用于 $k$ 与 $u^{-1}k$，得到 $kb_1$ 与 $u^{-1}kb_u$。两个原框架的左逆由 $k^\flat$、$k^\flat u$ 给出。因为 $u$ 保型而 $k$ 全各向同性，换基后的 Gram 矩阵均为零。由后一性质，选 $\kappa\in C$ 将第一个换基后的标架送到第二个。移项得 $u\kappa k=kb_u b_1^{-1}$。块上三角群对乘逆封闭，因而该右因子仍属同一抛物群。 [各向同性标架的坐标左逆](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l115-spacesplittingkcoord) · [Lean 源码 · 先标准化两个标架，再用 Witt 型传递性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=60#L51)

### L65 Space.Splitting.iwasawa

给定 $g\in U(W)(\mathbb A)$，要用极大紧子群的右因子使 $g$ 保持 $k$ 张成的各向同性子空间，并使其在 $k$ 上的作用符合指定块顺序。应用 L52，分别构造所需的无穷和有限分量。 [数学证明 · 从标准化与标架传递性构造紧因子](#l52-spacesplittingiwasawa_of_witt) · [Lean 源码 · Iwasawa 分解的精确结论](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=66#L62)

在无穷位，块上三角的换基可先使框架的列在通常正定内积下正交归一。设 $A,B$ 是两份这样的全各向同性框架，$J$ 为该位的带符号标准型。$[A,JA]$ 和 $[B,JB]$ 都是双曲框架，其 $J$ 型 Gram 矩阵均为 $\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)$。Witt 延拓给保型元 $u$，同时把 $A$ 送到 $B$、$JA$ 送到 $JB$。保型条件与这两条等式推出 $u^*u A=A$。在极分解 $u=\kappa z$ 中于是有 $(z+I)(z-I)A=0$。$z$ 正定，$z+I$ 可逆，故 $zA=A$、$\kappa A=B$。极分解的紧因子 $\kappa$ 就是 L52 所需的标架传递元。 [Lean 源码 · 用双曲框架和极分解取得无穷紧因子](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=74#L67)

有限分量的标准化由估值环上的块上三角换基给出原始整框架，有限整 Witt 延拓在这样的框架间给出整酉元。于是 L52 亦适用。合并无穷和有限分量，得到 $\kappa$ 属于全局极大紧群，且 $g\kappa k=kb$，其中 $b$ 块上三角。已保持框架的群元可分为幺幂元与 Levi 元的乘积，故 $g\kappa=n(c,z)m(b,u_0)$。 [数学证明 · 有限整 Witt 延拓](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l42-witt_%C3%B4) · [Lean 源码 · 组装各位分量并分出幺幂和 Levi 部分](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=79#L75)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=79#L65)

### L86 IsAutFunction

函数 $D$ 满足这里的自守条件，意思是它在阿代尔群上连续，且在有理酉群的左作用下不变。 [Lean 源码 · 定义连续性与有理左不变性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=86#L84)

### L93 Space.Splitting.isContPeriodic_radicalCentre

固定 $g$，中心参数映射与 $D$ 均连续。给 $M$ 加有理矩阵 $N$ 相当于在 $z_H(M)g$ 左乘 $z_H(N)$。L40 说明该左因子有理，所以 $D$ 的值保持。 [数学证明 · 有理参数给有理中心元](#l40-spacesplittingradicalcentre_mem) · [Lean 源码 · 验证中心参数的连续周期性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=94#L93)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=96#L93)

### L98 Space.Splitting.continuous_centreCoeff

中心字符在有理格上平凡，结合 L93，整个被积函数沿矩阵商定义，且与群点 $g$ 联合连续。矩阵阿代尔商紧，故对它积分得到 $g$ 的连续函数。 [Lean 源码 · 将联合连续函数下降到紧矩阵商后取参数积分](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=101#L98)

### L103 Space.Splitting.centreCoeff_radicalCentre_mul

把 $g$ 换成 $z_H(M)g$，原积分参数 $N$ 的群作用变成 $z_H(N+M)$。作 $N'=N+M$ 的商平移换元，字符为 $\psi(\operatorname{tr}(TN'))\psi(-\operatorname{tr}(TM))$。因此

$$
\psi(\operatorname{tr}(TM))\,C_T(D)(z_H(M)g)=C_T(D)(g).
$$

[Lean 源码 · 在商平均中平移中心参数并提出角色](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=105#L103)

### L107 Space.Splitting.centreCoeff_rat_mul

设有理群元 $\gamma$ 对标架 $k$ 的作用矩阵为有理 $c$。因为 $\gamma$ 可逆并保持框架，$c$ 可逆。由 L36，

$$
z_H(M)\gamma=\gamma z_H(c^{-1}M c^{-*}).
$$

左有理不变性消去 $\gamma$。作矩阵商的线性换元 $M=cNc^*$，其逆也保持有理矩阵格，故概率 Haar 平均保持。字符中的迹变成 $\operatorname{tr}(TcNc^*)=\operatorname{tr}(c^*TcN)$。结果为 $C_{c^*Tc}(D)(g)$。 [数学证明 · 中心元的共轭变换](#l36-spacesplittingmul_radicalcentre) · [Lean 源码 · 用有理线性换元变换 Fourier 指标](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=112#L107)

### L117 Space.Splitting.centreCoeff_sub

若 $D,D'$ 连续且左有理不变，则右平移 $g\mapsto D(gY)$ 与线性组合保持这两项性质。对任一分裂和指标，两个中心被积函数均为紧商上的连续函数，故可用积分线性。$D(z_H(M)gY)$ 中的右移与中心左移合成到点 $gY$，得到 $C_T(D(\cdot Y)-cD')(g)=C_T(D)(gY)-cC_T(D')(g)$。 [Lean 源码 · 验证自守性并使用两个可积项的积分线性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=122#L114)

### L130 极大紧子群的紧性

作为阿代尔酉群的子空间，极大紧子群对应闭紧集合。将子集的紧性传给子类型，即得到该群的紧空间实例。 [Lean 源码 · 从极大紧子群的集合紧性得到实例](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=130#L130)

### L132 map_conjugate_selfAdjoint

令 $a$ 为秩一阿代尔可逆矩阵。将两个自伴标量 $(b,c)$ 经 $(b+j^{-1}c)/2$ 合成为普通阿代尔标量，逆映射为 $z\mapsto(z+\bar z,\,jz+\overline{jz})$。对两份自伴坐标同时作 $b\mapsto a b a^*$，在普通阿代尔坐标中就是乘 $a\bar a$。这把加法 Haar 测度推成 $|a|_{\mathbb A}^{-2}$ 倍。由于积测度推前是两个同样的自伴坐标推前的积，比较正的 Haar 比例常数的平方，单个自伴坐标的推前因子为 $|a|_{\mathbb A}^{-1}$。 [数学证明 · 阿代尔列乘积的 Haar 变换](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l90-volume_map_mul_mul_adele) · [Lean 源码 · 通过两个自伴坐标识别普通阿代尔测度并开平方](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=140#L132)

### L145 exists_isCompact_rat_mul_radicalElt_mem

列参数和秩一矩阵参数的阿代尔模有理格商各有紧代表集。给幺幂元 $n(c,b)$，先在余空间的有理标架坐标下选有理列，使左乘后列参数落入第一个紧集。按幺幂群乘法，新的中心参数等于旧值加上由列修正产生的交叉项。对这个已修正值再加有理中心参数，将其送入第二个紧集。两次修正合在一个有理幺幂元中。两紧集的乘积经连续幺幂坐标映射仍紧，给出所有幺幂元统一的紧代表集。 [Lean 源码 · 依次取有理列和中心参数的紧代表](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=151#L142)

### L159 adaptedHomBasis

对目标空间 $T$，令 $B=(x_T^{-1})^*\otimes I_p$。两因子均可逆，Kronecker 乘积的逆是各自逆矩阵的 Kronecker 积。$B$ 是适配 Hom 混合参数的基变换。 [Lean 源码 · 构造 Hom 参数块的可逆基变换](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=159#L157)

### L168 frameAt_homSource

将 $B$ 代入 $A.\operatorname{homSource}(T)$ 的三块标架公式。第一块的 $x_T^{-1}$ 与 $B^{-*}$ 携带的 $x_T$ 相消。第二块的目标因子是 $x_T^{-1}J_T^{-1}(x_T^{-1})^*$，由 $x_T^*J_Tx_T=\varepsilon_T$ 及 $\varepsilon_T^{-1}=\varepsilon_T$ 化成 $\varepsilon_T$。余空间块保持原值。借助 Kronecker 乘法，得到完整标架

$$
\bigl[I\otimes(k_A^\flat)^{\mathsf T},\
 \varepsilon_T\otimes(l_A^\flat)^{\mathsf T},\
 I\otimes(\iota_A^\flat)^{\mathsf T}\bigr].
$$

[Lean 源码 · 代入基变换并化简三个 Kronecker 块](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=170#L168)

### L172 sourceTerm_eq_adapted_mixedTerm

取混合参数 $B^{-*}\operatorname{vec}(x)$，先乘诱导分裂的 $l$ 标架，再作 Heisenberg 平移。由 L168 的第一块和向量化公式，平移矩阵正是 $xk_A^\flat$。零项算子与源混合项使用同一诱导分裂，因此两种取值相同。 [数学证明 · 源混合项的定义](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l266-spacesplittingsourceterm) · [Lean 源码 · 将参数的 Kronecker 动作还原为右乘矩阵](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=174#L172)

### L177 IsOrthoIntegral.kronecker

设 $M,B$ 都在无穷位列正交归一、在有限位整。矩阵 $B^{*\mathsf T}$ 即逐项共轭 $\bar B$，也满足两条件。Kronecker 乘积的列 Gram 矩阵是两个列 Gram 矩阵的积式 $I\otimes I$，有限项又只是两个整系数的乘积。故 $M\otimes B^{*\mathsf T}$ 同样适配于此整性与正交条件。 [Lean 源码 · 按位置检查 Kronecker 积的 Gram 与整性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=179#L176)

### L181 isAdapted_homSource

假设 $A$ 的原标架适配。在 L168 的三个块中，用标准型写出坐标矩阵，各块可从 $I\otimes\overline{[l_A,k_A,\iota_A]}$ 经列重排、左乘源标准型与右乘相应块标准型得到。L177 项保证 Kronecker 标架的无穷列正交及有限整性。列重排保持列的 Gram，标准型在无穷是符号矩阵、在有限是单位型，因此两次相乘也保持这两个条件。所得就是 Hom 诱导分裂在 $1$ 对基 $B$ 的适配性。 [Lean 源码 · 将显式 Hom 标架写成已适配标架的重排与标准型乘积](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=184#L181)
