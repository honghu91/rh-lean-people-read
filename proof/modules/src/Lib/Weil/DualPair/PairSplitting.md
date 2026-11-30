# 双对偶群的有理不变性与混合模型

以下 $X_V$ 表示空间 $V$ 的阿代尔标架，$J_V$ 是它的有理 Hermitian 矩阵，$\varepsilon_V=X_V^*J_VX_V$ 是标准型。矩阵 $Y$ 的向量化记为 $\operatorname{vec}(Y)$。 [Hom 空间的 Gram 矩阵与标架](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l272-spacehom)

抛物元的零项系数由混合内积确定模长，再由真空矩阵系数确定相位。对向零项的积分还用到混合系数的可积性。 [数学证明 · Levi 零项的模长和相位](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l70-spacesplittingzeroterm_omega_levi) · [数学证明 · 混合系数的可积性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean#l20-spacesplittingintegrable_mixedterm)

有理混合系数的 theta 展开来自沿双曲标架的 Fourier 反演。 [数学证明 · 识别混合系数并反演](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm)

展开前所用的 theta 泛函来自有理位移求和与真空平均归一化。标准空间中的相位可选成各条直线 theta 值的乘积。 [数学证明 · 构造归一化的 theta 泛函](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l253-spaceexists_isthetafunctional) · [数学证明 · 校准标准空间的 theta 相位](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l66-exists_isthetafunctional_signedspace)

### L34 Space.theta_omega_ratEmbed_of_mul_k

设 $V$ 完全分裂，有对偶全各向同性标架 $(l,k)$，有理等距变换 $\gamma$ 满足 $\gamma k=ka$，$a\in\operatorname{GL}_p(E)$。把 $\omega(\gamma)f$ 的 theta 值按变换后的分解 $(\gamma l,\gamma k)$ 展开为有理混合系数之和。其零项方向和原来的 $k$ 列空间相同，因此可在每个混合系数中使用原零项算子。Heisenberg 等变性将 $\rho(\gamma l x)\omega(\gamma)$ 改写为 $\omega(\gamma)\rho(lx)$。

沿 $k$ 取 $\omega(\gamma)$ 后的零项时，抛物公式只留下 $\chi_{\mathbb A}(\det a)^{-1}$。因为 $\det a$ 有理非零，分裂角色在它上面的值和它的阿代尔绝对值都为 $1$。于是逐个有理参数的零项与 $f$ 的原展开相等，两级数的和也相等。 [引用引理 · 抛物元的零项公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l100-spacesplittingzeroterm_omega) · [引用引理 · 混合系数的 theta 展开](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm) · [Lean 源码 · 比较两组分解的级数项](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=42#L34)

### L46 Space.theta_omega_ratEmbed

任给 $V$ 的有理等距变换 $\gamma$。用倍增空间 $W=V\oplus V^-$，其型为 $\operatorname{diag}(J_V,-J_V)$。写 $\gamma_0=1,\gamma_1=\gamma$。取有理范数一标量 $z$，避开 $\gamma_i^*$ 的有限谱。令 $M_i=(zI-\gamma_i^*)J_V$，定义两套标架

$$
l_i=\begin{pmatrix}\gamma_i\\I\end{pmatrix},
\qquad
k_i=-\begin{pmatrix}I\\zI\end{pmatrix}M_i^{-1}.
$$

两标架各自全各向同性，且 $l_i^*J_W k_i=(zI-\gamma_i^*)J_VM_i^{-1}=I$，所以各给出完整分解。两组 $k_i$ 张成同一空间。由 Witt 延拓，存在有理等距变换 $u$ 将第 $1$ 套标架送到第 $0$ 套。于是 $u$ 保持 $k_1$ 所张空间，$u(\gamma,1)$ 则保持 $l_0$ 所张空间。分别应用上一条，得到 $\theta_W$ 在 $\omega_W(\gamma,1)$ 下不变。 [Lean 源码 · 构造双曲标架并用两个抛物不变性相消](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=62#L46)

固定 $V^-$ 的任意数据 $y$，考虑 $f\mapsto\theta_W(f\boxtimes y)$。数据直积与有理 Heisenberg 平移相容，所以这是一个在有理平移下不变的连续泛函。由 theta 泛函的唯一性，它为 $c_y\theta_V$。倍增空间的不变性给出 $c_y\theta_V(\omega_V(\gamma)f)=c_y\theta_V(f)$。至少有一个 $c_y$ 非零。若全部为零，取 $y$ 为负空间真空的任意 Heisenberg 平移，再把第一因子也取为真空的任意 Heisenberg 平移，便知两真空直积的所有坐标求值均为零。数据空间由这些求值分离，但两真空直积等于非零真空。故取一个 $c_y\ne0$ 消去，得到 $\theta_V(\omega_V(\gamma)f)=\theta_V(f)$。 [引用引理 · Heisenberg 平移与数据直积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean#l85-spacerho_boxprod "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用 theta 唯一性从倍增空间返回原空间](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=67#L58)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=67#L46)

### L69 Space.hom_point_inv_mul_kronecker

$\operatorname{Hom}(V',T)$ 的逆阿代尔标架为 $X_T^{-1}\otimes X_{V'}^{\mathsf T}$。逐项把 $A\otimes B^{\mathsf T}$ 送入阿代尔后，Kronecker 积的乘法给出 $(X_T^{-1}A)\otimes(BX_{V'})^{\mathsf T}$。 [Lean 源码 · 展开 Hom 的逆标架](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=71#L69)

### L73 Space.instInvertibleMatrixJ

空间的非退化性使 $J_V$ 为矩阵环中的单位。取其单位结构中的逆，即给出 $J_V$ 的可逆实例。 [Lean 源码 · 从单位取得可逆矩阵](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L73)

### L75 vecToMat_matToVec

向量化把矩阵的 $(i,j)$ 项放到坐标对 $(i,j)$，反向矩阵化按同一坐标取回它。故先向量化再矩阵化得到原矩阵。 [Lean 源码 · 展开两种坐标读法](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L75)

### L77 matToVec_vecToMat

矩阵化后再向量化时，每个坐标对也取回原向量中的对应值，所得等于原向量。 [Lean 源码 · 反向复合为恒等](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L77)

### L79 matToVec_add

矩阵加法和向量加法都逐坐标进行，所以 $\operatorname{vec}(A+B)=\operatorname{vec}(A)+\operatorname{vec}(B)$。 [Lean 源码 · 逐坐标展开加法](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L79)

### L81 matToVec_zero

零矩阵的每项皆为零，向量化后即零向量。 [Lean 源码 · 展开零矩阵的坐标](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L81)

### L85 matToVec_smul

数乘与重排索引交换，故 $\operatorname{vec}(cA)=c\operatorname{vec}(A)$。 [Lean 源码 · 逐坐标展开数乘](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=86#L85)

### L88 star_dot_matToVec

对 $A,B$，向量化后的 Hermitian 点积为 $\sum_{i,j}\overline{A_{ij}}B_{ij}$。按列合并求和，每个列贡献 $(A^*B)_{jj}$，故总和等于 $\operatorname{tr}(A^*B)$。 [Lean 源码 · 将积索引求和改为两层和](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=89#L88)

### L91 kronecker_mulVec_eq_matToVec

若 $x=\operatorname{vec}(Y)$，则 $(A\otimes B^{\mathsf T})x$ 的坐标 $(i,j)$ 是 $\sum_{k,\ell}A_{ik}Y_{k\ell}B_{\ell j}$，即 $AYB$ 的对应项。故结果为 $\operatorname{vec}(AYB)$。 [Lean 源码 · 使用向量化的 Kronecker 乘法公式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=93#L91)

### L100 G.mat_onHom

对 $(g,h)$，Hom 上的底层矩阵为 $h\otimes(g^{-1})^{\mathsf T}$。 [Lean 源码 · 展开 Hom 群同态](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L100)

### L104 G.onHom_mulVec

将上一条的矩阵用于向量化公式，得到对矩阵 $Y$ 的作用为 $Y\mapsto hYg^{-1}$。 [Lean 源码 · 识别左右矩阵乘法](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=104#L102)

### L106 G.continuous_onHom

矩阵坐标中，取逆、转置和 Kronecker 积均连续，故 $(g,h)\mapsto h\otimes(g^{-1})^{\mathsf T}$ 连续，也给出到 Hom 酉群的连续性。 [Lean 源码 · 由矩阵坐标的连续性得出群映射连续](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=107#L106)

### L109 G.onHom_eq

全阿代尔群的 Hom 作用逐位组装。无穷分量在每一位取两实群的配对作用，有限分量取两有限酉矩阵的 Kronecker 作用。 [Lean 源码 · 展开无穷与有限两分量](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=110#L109)

### L112 G.onHom_snd

在有限部分展开同一个映射，底层矩阵就是 $h_f\otimes(g_f^{-1})^{\mathsf T}$。 [Lean 源码 · 取 Hom 群作用的有限分量](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L112)

### L114 G.coe_det

群的行列式是包装为范数一阿代尔的矩阵行列式。取其底层阿代尔便是通常的 $\det(g)$。 [Lean 源码 · 展开群行列式的底层值](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L114)

### L116 G.onHom_fin

若 $g,h$ 的无穷分量皆为单位元，它们在 Hom 上的各无穷分量也是单位矩阵。因此 Hom 作用只留有限分量。 [Lean 源码 · 在每个无穷位代入单位元](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=117#L116)

### L119 G.det_snd

有限部分投影是环同态，故与行列式交换。全阿代尔行列式的有限部分等于有限矩阵的行列式。 [Lean 源码 · 用有限投影交换行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L119)

### L121 G.continuous_det

取底层矩阵连续，行列式是矩阵项的多项式，故连续。酉群行列式落在范数一的子空间，按子空间拓扑仍连续。 [Lean 源码 · 由矩阵行列式提升到目标子空间](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=122#L121)

### L124 G.det_onHom

若 $g$ 的秩为 $r$、$h$ 的秩为 $s$，Kronecker 行列式公式给出

$$
\det(h\otimes(g^{-1})^{\mathsf T})=(\det h)^r(\det g)^{-s}.
$$

这里转置不改变行列式，取逆把它变成倒数。 [Lean 源码 · 应用 Kronecker 行列式公式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=125#L124)

### L127 det_fst

无穷位的坐标求值和行列式交换，故全行列式在无穷处逐位为各矩阵的行列式。 [Lean 源码 · 在各无穷位使用环同态保持行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L127)

### L129 det_atPlace

先取全行列式的有限部分，再在 $w$ 求值。两次都是与行列式交换的环同态，所以所得是 $g_w$ 的行列式。 [Lean 源码 · 对有限投影再应用位点求值](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=130#L129)

### L146 Space.vecAtPoint_hom

将有理矩阵 $Y$ 逐项送入阿代尔。Hom 的逆标架作用为 $(X_T^{-1}\otimes X_S^{\mathsf T})\operatorname{vec}(Y)$。按向量化公式，它等于 $\operatorname{vec}(X_T^{-1}YX_S)$，即有理映射在两侧阿代尔标架中的坐标。 [Lean 源码 · 用 Kronecker 乘法转成两侧坐标变换](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=147#L144)

### L149 G.onHom_mem_Gamma

设 $g,h$ 分别来自两侧的有理等距变换 $\gamma,\delta$。在有理坐标中，$Y\mapsto\delta Y\gamma^{-1}$ 是有理线性映射，保持 Hom 的 Hermitian 型。经 Hom 标架搬回阿代尔坐标，作用成为 $Y\mapsto hYg^{-1}$，故属于 Hom 的有理子群。 [Lean 源码 · 将配对作用写成有理矩阵的阿代尔像](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=151#L149)

### L153 pairChar_apply

在 $h$ 的行列式上取 $a$，在 $g$ 的行列式上取 $b$ 的倒数，乘积即为 $\operatorname{pairChar}_{a,b}(g,h)$。 [Lean 源码 · 展开两个行列式角色的乘积](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L153)

### L155 AutChar.apply_det_ratEmbed

将有理等距变换嵌入阿代尔时只改变坐标标架，行列式在共轭下不变，仍为有理范数一标量的对角像。自守角色在该有理子群上平凡，故取值为 $1$。 [Lean 源码 · 识别嵌入后的有理行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=156#L155)

### L162 pairWeil_apply

双对偶 Weil 作用由 Hom 群的 Weil 作用乘上行列式角色得到，即 $\omega_{a,b}(g,h)f=a(\det h)b(\det g)^{-1}\omega_{\operatorname{Hom}}(\operatorname{onHom}(g,h))f$。 [Lean 源码 · 展开双对偶 Weil 作用](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=163#L162)

### L165 continuous_pairWeil

Hom 群映射、行列式角色和原 Weil 作用都连续，连续数乘保留连续性。由作用的乘积表达式可知，它关于群元与向量联合连续。 [Lean 源码 · 对作用的各因子使用连续性](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=166#L165)

### L168 dataInner_pairWeil

原 Weil 作用保持数据内积。配对角色的模长为 $1$，因此在内积两个位置乘相同角色，所产生的共轭乘积为 $1$，仍保持内积。 [Lean 源码 · 消去角色与其共轭的乘积](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=169#L168)

### L173 pairWeil_of_mem_Gamma

取有理 $g,h$。分裂角色在有理行列式上取值为 $1$。数据的坐标求值可写成先做 Heisenberg 平移再取 theta。把坐标平移穿过 Weil 作用，导入 Hom 作用的逆，即将 $Y$ 换成 $h^{-1}Yg$。余下的 Weil 元属于有理子群，由 theta 的有理不变性消去。 [数学证明 · theta 的有理不变性](#l46-spacetheta_omega_ratembed) · [Lean 源码 · 换过坐标平移并消去有理作用](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=177#L171)

### L179 pairTheta_mul

表示满足 $\omega(pq)=\omega(p)\omega(q)$。施加 theta 后，$f$ 的核在 $pq$ 的值等于 $\omega(q)f$ 的核在 $p$ 的值。 [Lean 源码 · 对表示乘法律取 theta](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=180#L179)

### L184 continuous_pairTheta

群元和数据向量的联合 Weil 作用连续，而 theta 是连续线性泛函。复合后得到核的联合连续性。 [Lean 源码 · 复合 Weil 作用和 theta](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=184#L182)

### L193 Space.dualFrame

对空间 $T$，对偶标架定义为 $X_T^{-*}\varepsilon_T$。因 $\varepsilon_T^2=1$，其逆为 $\varepsilon_T X_T^*$。分别将两种次序的乘积展开，都得到单位矩阵。 [Lean 源码 · 给出对偶标架和显式逆矩阵](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=194#L191)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=196#L193)

### L202 Space.varrho_pairWeil

Heisenberg 协变性把 $\varrho(x)$ 从 Weil 作用左边移到右边时，参数经群元的逆作用。对 $(g,h)$，逆在矩阵上取 $Y\mapsto h^{-1}Yg$。行列式角色只是标量，与 Heisenberg 操作交换，故

$$
\varrho(\operatorname{vec}Y)\omega(g,h)
=\omega(g,h)\varrho(\operatorname{vec}(h^{-1}Yg)).
$$

[Lean 源码 · 用 Hom 的逆矩阵作用改写 Heisenberg 参数](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=204#L202)

### L210 Space.Splitting.homSource

设 $V$ 的分解有标架 $(k,l,\iota)$ 和余空间 $V_0$。在 $\operatorname{Hom}(V,T)$ 上取

$$
k_H=J_T^{-1}\otimes(k^*J_V)^{\mathsf T},\quad
l_H=1\otimes(l^*J_V)^{\mathsf T},\quad
\iota_H=1\otimes(J_{V_0}^{-1}\iota^*J_V)^{\mathsf T}.
$$

其中 $k_H$ 生成杀掉 $k^\perp$ 的映射。将这些矩阵代入 $J_T\otimes J_V^{-\mathsf T}$ 的 Gram 等式。Kronecker 乘法将每个等式拆成两因子，原分解的 $k^*J_V k=l^*J_V l=0$、$l^*J_Vk=1$ 和余空间的正交条件给出所需的三个分量。秩等式由 $\dim V=\dim V_0+2p$ 乘以 $\dim T$ 得到。 [Lean 源码 · 核对源分裂诱导的三个 Kronecker 标架](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=212#L208)

### L216 Space.Splitting.homTarget

在 $\operatorname{Hom}(T,V)$ 上取 $k_H=k\otimes J_T^{\mathsf T}$、$l_H=l\otimes1$、$\iota_H=\iota\otimes1$。对型 $J_V\otimes J_T^{-\mathsf T}$ 计算 Gram，$V$ 因子给出全各向同性和余部分正交，$J_T^{\mathsf T}$ 与 $J_T^{-\mathsf T}$ 相消后给出双曲配对的单位矩阵。余空间的 Gram 为 $J_{V_0}\otimes J_T^{-\mathsf T}$，正是 $\operatorname{Hom}(T,V_0)$ 的型。 [Lean 源码 · 核对目标分裂诱导的标架](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=217#L214)

### L221 Space.Splitting.symm_homSource_zeroTerm_eq_integral

设 $\widetilde D$ 是 $D$ 在 Hom 上诱导的分解，$f[x]$ 是其混合系数。对向分解 $D^{\rm symm}$ 在 Hom 上给出的零项，等于沿 $\widetilde D$ 的 $l$ 取商平均，因为两组标架生成同一方向，余空间嵌入相同。固定余空间坐标 $y$。对 $\varrho(\iota y+lx)f$ 使用混合系数的 theta 求和展开，得到

$$
f(\iota y+lx)=\sum_{\xi\in E^{p\dim T}} f[x+\xi](y).
$$

左侧是沿 $l$ 的连续周期函数。右侧来自可积的向量值混合系数，且处处收敛。阿代尔加法商的体积为 $1$，所以对周期化函数取商平均，展开成对整个阿代尔空间的积分 $\int f[x](y)\,dx$。求值与向量值积分交换，故对向零项算子给出 $\int f[x]\,dx$。 [引用引理 · 混合系数的可积性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean#l20-spacesplittingintegrable_mixedterm) · [数学证明 · 周期化和的商平均](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l111-quotmean_tsum_eq_integral) · [Lean 源码 · 用 theta 展开得到可展开的周期化](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=226#L219)

### L233 Space.Splitting.zeroTerm_homSource_congr

若两个源分解的 $k$ 标架相互正交且余空间嵌入相同，则其 Hom 标架也满足对应条件。把诱导标架代入 Hom 的 Gram 计算，交叉项含源侧的 $k'^*J_V k=0$，余空间项由同一嵌入给出。因而由零项的换标架定理，两算子相等。 [Lean 源码 · 在 Hom 标架上应用零项换标架](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=235#L233)

### L237 Space.Splitting.zeroTerm_homSource_comp

复合源分解的零项方向由第一步的 $k$ 和余空间中第二步的 $k'$ 的像共同张成。诱导到 Hom 后，这也等于逐步诱导分解再复合的零项方向，余空间嵌入也一致。用换标架比较两个分解，再用逐步取商平均的复合公式，得到先取第一步零项、再取第二步零项的等式。 [Lean 源码 · 比较复合标架并应用零项的复合公式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=239#L237)

### L245 Space.Splitting.homSource_kAdelic

用 Hom 的逆阿代尔标架乘 $k_H$。$T$ 因子为 $X_T^{-1}J_T^{-1}=\varepsilon_T X_T^*$，即对偶标架的逆。源因子为 $(k^*J_VX_V)^{\mathsf T}$，就是取 $l$ 坐标的投影的转置。 [Lean 源码 · 换到标准标架并识别对偶因子](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L245)

### L247 Space.Splitting.homSource_lAdelic

用相同的逆标架乘 $l_H$。$T$ 因子是 $X_T^{-1}$，源因子为 $(l^*J_VX_V)^{\mathsf T}$，即取 $k$ 坐标的投影的转置。 [Lean 源码 · 展开对偶方向的阿代尔标架](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L247)

### L249 Space.Splitting.homSource_iAdelic

余空间嵌入要同时使用 Hom 的逆标架和余空间的标架。两端的 $T$ 标架彼此消去，保留源空间到余空间坐标投影的转置，故结果为 $1\otimes(i^{\flat})^{\mathsf T}$。 [Lean 源码 · 消去相同的 $T$ 标架](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L249)

### L251 Space.Splitting.homTarget_kAdelic

在 Hom 的目标分裂中，乘逆阿代尔标架后，第一因子是 $k$ 在 $V$ 的阿代尔标架中的坐标。第二因子是 $(J_TX_T)^{\mathsf T}$，且 $J_TX_T=X_T^{-*}\varepsilon_T$，所以它是对偶标架的转置。 [Lean 源码 · 展开目标分裂的两因子](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L251)

### L253 Space.Splitting.homTarget_iAdelic

比较 Hom 的目标和余空间标架时，$T$ 一侧相同，因而相消。所得为 $V_0$ 在 $V$ 中的标准坐标嵌入张量单位矩阵。 [Lean 源码 · 计算余空间嵌入的 Kronecker 形式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source#L253)

### L266 Space.Splitting.sourceTerm

在源分裂的标准坐标中，对参数 $x$ 用映射 $x k^\flat$ 作 Heisenberg 平移，再沿 $k_H$ 取零项。这里 $k^\flat$ 是取 $k$ 分量的投影，所以 $x k^\flat$ 把 $k$ 送到 $x$，并在 $l$ 和余空间上取零。该复合连续线性算子记作 $f\mapsto f[x]$。 [Lean 源码 · 用 $xk^\flat$ 指定混合系数](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=266#L264)

### L274 Space.Splitting.sourceTerm_eq_mixedTerm

Hom 分解的 $l_H$ 阿代尔标架为 $X_T^{-1}\otimes (k^\flat)^{\mathsf T}$。将矩阵 $x$ 向量化后乘该标架，依 Kronecker 公式得到 $\operatorname{vec}(X_T^{-1}xk^\flat)$。因此在混合模型中用 $\operatorname{vec}(x)$ 取系数，等于在源分裂中用 $X_T^{-1}x$ 取系数。 [Lean 源码 · 对齐两种混合参数的坐标](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=275#L271)

### L280 Space.Splitting.hasSum_theta_sourceTerm

混合模型的 theta 展开以有理向量为索引。利用有理矩阵和按坐标对索引的有理向量之间的双射，换成对有理矩阵 $x$ 求和。上一条把每项写成 $\theta(f[X_T^{-1}x])$。换索引保持级数和，所以这一族的和是 $\theta(f)$。 [引用引理 · 混合系数的 theta 展开](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm) · [Lean 源码 · 将有理向量的级数改为有理矩阵的级数](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=282#L277)

### L284 Space.Splitting.sourceTerm_varrho

记 $y$ 是 Heisenberg 平移所用的矩阵。把它在 Hom 混合模型的三个分量写成源坐标，即 $yk$、$yl$、$y\iota$，各标架均取阿代尔标准坐标。混合模型作用律使 $yk$ 加到参数上，$y\iota$ 在余空间上作平移，$yl$ 则通过 Hermitian 配对给出字符。因此

$$
(\varrho(\operatorname{vec}y)f)[x]
=
\psi\!\left(\frac{j}{2}\operatorname{tr}\big((yl)^*\varepsilon_T(2x+yk)\big)\right)
\varrho(\operatorname{vec}(y\iota))\, f[x+yk].
$$

[引用引理 · 混合模型的 Heisenberg 作用律](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l577-spacesplittingismixedlaw_mixedterm) · [Lean 源码 · 代入三个源标架坐标和标准型](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=288#L284)

### L290 Space.Splitting.chiAdelic_unitary

对范数一的阿代尔单位 $u$，有 $u\bar u=1$，所以其阿代尔绝对值为 $1$。在 $\chi_{\mathbb A}(u)=\upsilon(u)|u|_{\mathbb A}^{-1/2}$ 中范数因子消去，结果就是 $\upsilon$ 在酉群上的限制 $\upsilon_{U(1)}(u)$。 [Lean 源码 · 消去范数因子](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=291#L290)

### L296 Space.Splitting.det_eq_divStar_mul

设 $gk=km$，且 $g$ 在余空间坐标中的块为 $g_0$。因为 $g$ 保型，它保持 $k^\perp$，并在与 $k$ 对偶的商上按 $m^{-*}$ 作用。在适合过滤 $k\subset k^\perp\subset V$ 的坐标下，$g$ 为块三角，三个对角块分别为 $m,g_0,m^{-*}$。乘其行列式即得

$$
\det g=\frac{\det m}{\overline{\det m}}\det g_0 .
$$

[Lean 源码 · 用标架与坐标互逆把行列式化为块三角计算](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=299#L295)

### L304 Space.Splitting.homSource_zeroTerm_pairWeil

设 $gk=km$，余空间上的作用是 $g_0$，$r=\dim T$。在 $\operatorname{Hom}(V,T)$，$(g,h)$ 沿 $k_H$ 的作用由 $h$ 左乘、$m^*$ 右乘给出，因为 $k^*J_Vg^{-1}=m^*k^*J_V$。其行列式为 $(\det h)^p\overline{\det m}^{\,r}$。余空间上的配对作用是 $(g_0,h)$，故原 Weil 零项公式给出该行列式的 $\chi_{\mathbb A}^{-1}$ 因子。定义 $\chi_T(t)=b(t/\bar t)\upsilon(t)^{-r}$。再乘上下两层配对角色的比值，$\upsilon(\det h)^p$ 恰好消去原因子中 $h$ 的部分。由于 $\det g/\det g_0=\det m/\overline{\det m}$，剩下的角色正是 $\chi_T(\det m)^{-1}$。于是若 $Z$ 表示沿 $k_H$ 的零项，

$$
Z\,\omega_{a\upsilon_{U(1)}^p,b}(g,h)f
=\chi_T(\det m)^{-1}|\det m|_{\mathbb A}^{r/2}
\omega_{a,b}(g_0,h)\,Zf.
$$

[引用引理 · 原 Weil 作用的抛物零项公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l100-spacesplittingzeroterm_omega) · [Lean 源码 · 代入源标架的行列式并化简角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=310#L301)

### L314 Space.Splitting.homTarget_zeroTerm_pairWeil

换用 $\operatorname{Hom}(T,V)$ 后，$(h,g)$ 在诱导的 $k_H$ 上由 $m$ 左乘、$h^{-1}$ 的对偶标架坐标右乘给出。因此行列式成为 $(\det m)^r(\det h^{-1})^p$。原 Weil 零项公式留下它的 $\chi_{\mathbb A}^{-1}$ 因子，余空间作用为 $(h,g_0)$。配对角色的比为 $a(\det g/\det g_0)\upsilon(\det h)^{-p}$，其中 $h$ 的因子同样相消。令 $\chi_T(t)=a(t/\bar t)\upsilon(t)^{-r}$，得到

$$
Z\,\omega_{a,b\upsilon_{U(1)}^p}(h,g)f
=\chi_T(\det m)|\det m|_{\mathbb A}^{r/2}
\omega_{a,b}(h,g_0)\,Zf.
$$

[Lean 源码 · 计算目标标架的行列式并消去余下角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=319#L312)

### L325 Space.Splitting.sourceTerm_levi

设 $g$ 是分裂中由 $(m,g_0)$ 给出的 Levi 元。按混合系数的定义，先由 $xk^\flat$ 作 Heisenberg 平移，再取零项。把平移移到 Weil 作用右边，参数成为 $h^{-1}(xk^\flat)g$。因 Levi 元保持各坐标分量，该矩阵仍只作用于 $k$，值为 $h^{-1}xm$。此后对零项用源侧抛物公式，得

$$
(\omega_{a\upsilon_{U(1)}^p,b}(g,h)f)[x]
=\chi_T(\det m)^{-1}|\det m|_{\mathbb A}^{r/2}\,
\omega_{a,b}(g_0,h) f[h^{-1}xm].
$$

[数学证明 · 源侧抛物零项公式](#l304-spacesplittinghomsource_zeroterm_pairweil) · [Lean 源码 · 将混合参数的变换代入零项公式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=328#L323)

### L332 Space.Splitting.sourceTerm_radicalElt

设 $u=u(c,z)$ 为幺幂元。在 $f[x]$ 的定义中把 $xk^\flat$ 的平移移到 $\omega(u,1)$ 右边，参数变成 $y=xk^\flat u$。幺幂元在 $k$ 上按恒等作用，余空间块也恒等，所以再取源零项没有行列式因子。根据幺幂元的坐标公式，

$$
yk=x,\qquad y\iota=xc^*\varepsilon_{V_0},\qquad
yl=-x\left(j^{-1}\frac{z+z^*}{2}+\frac12 c^*\varepsilon_{V_0}c\right).
$$

用参数零处的 Heisenberg 混合公式。$yk$ 使被取系数成为 $f[x]$，$y\iota$ 保留为余空间平移。字符中含 $j\,\operatorname{tr}(c^*\varepsilon_{V_0}c\,x^*\varepsilon_Tx)$ 的项为反自共轭，因为两个 Hermitian 矩阵相乘的迹自共轭、$j$ 反自共轭。该项的字符为 $1$。同样可以把 $(z+z^*)/2$ 换成 $z$，因为替换的差带来反自共轭的迹。因此

$$
(\omega_{a,b}(u,1)f)[x]
=\psi\!\left(\tfrac12\operatorname{tr}(z x^*\varepsilon_Tx)\right)
\varrho\!\left(\operatorname{vec}(xc^*\varepsilon_{V_0})\right)f[x] .
$$

[数学证明 · 混合坐标下的 Heisenberg 作用](#l284-spacesplittingsourceterm_varrho) · [数学证明 · 加性字符的半迹公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [Lean 源码 · 用半迹公式消去反自共轭项](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean&view=source&end=339#L330)
