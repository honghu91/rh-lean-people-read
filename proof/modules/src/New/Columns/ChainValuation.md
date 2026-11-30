# 整短列的张成与提升链的局部界

## 行列式 theta 类和

### L24 detKernel

对秩 $n$ 的标准正定 Hermitian 空间配对，固定两个自守特征标都为 $\alpha$。给定模 $\mathfrak m$ 的矩阵函数 $\Psi$，有限点 $h$ 的行列式核是
$\theta_{\alpha,\alpha}[\Psi,\prod_\tau\det(Z_\tau)^{c_\tau}](1,h)$。 [Lean 源码 · 核的有限 datum、无穷多项式及两端有限点](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=25#L22)

### L29 detPeriod

给定各有限位点的 tame 分量 $\psi_w$，由它们在模 $\mathfrak m$ 上诱导特征标 $\chi$。以 $\Psi(X)=\chi(\det X)$ 为矩阵函数，对行列式核取标准最大紧层的类和，得到行列式周期。 [Lean 源码 · 从局部特征标组装矩阵函数并取类和](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=29#L27)

### L35 detKernel_embFin_mul

设自守特征标 $\alpha$ 的无穷权为 $-c_\tau$。行列式核中的无穷多项式是 $P(Z)=\prod_\tau\det(Z_\tau)^{c_\tau}$。将有限端的 $g$ 左乘有理点 $\gamma$，一般核变换公式一方面乘以 $\prod_\tau \Phi_\tau(\det\gamma)^{c_\tau}$，另一方面把 $Z_\tau$ 换成 $\Phi_\tau(\gamma)^{-1}Z_\tau$。后一替换使 $P$ 乘以前一因子的倒数。两个因子相消，故行列式核不变。 [引用引理 · 有理点下的核变换](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l118-modkernel_embfin_mul) · [Lean 源码 · 行列式因子的相消](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=39#L33)

### L44 detPeriod_eq_stdClassSum_sum

设 $\alpha$ 的无穷权为 $-c_\tau$，其驯部分 $\psi$ 在 $\mathfrak m$ 的支集外平凡。令 $\chi$ 为模 $\mathfrak m$ 诱导的驯特征标，并以零延拓到非单位。函数 $X\mapsto\chi(\det X)$ 在非可逆剩余矩阵上为零，因此等于可逆矩阵上的有限和

$$
\chi(\det X)=\sum_{y\in\mathrm{GL}_n(\mathcal O_E/\mathfrak m)}
\chi(\det y)\mathbf1_{X=y}.
$$

设 $\widetilde y$ 是 $y$ 在标准最大紧层中的提升。核的右平移公式把单位矩阵的指标变成 $\mathbf1_{y^{-1}X=1}=\mathbf1_{X=y}$，并乘行列式特征标在 $\widetilde y$ 的值，即 $\chi(\det y)$。因此对展开后的每一项，等价于对单位矩阵核将 $g$ 换成 $g\widetilde y$。按 $y$ 相加，再取类和即得。 [引用引理 · 核的右平移](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l78-modkernel_mul_kf_right) · [Lean 源码 · 将特征标写成指标和](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=49#L41)

### L55 detPeriod_insert

设 $\alpha$ 的无穷权为 $-c_\tau$，驯部分在 $\mathfrak m$ 的支集外平凡。设模数 $\mathfrak m'$ 在 $\mathfrak m$ 的位点上只多出 $v$，原 tame 特征标在 $v$ 平凡。令 $X=\alpha.\mathrm{frobValue}(n,v)^{-1}$。要证新周期是旧周期乘 $\prod_{\ell=0}^{n-1}(1-q_v^\ell X)$。

由于模数的支集与其共轭不交，$v$ 是允许应用分裂位点 Hecke 公式的新位点。原 datum 在 $v$ 是真空，且 $\alpha$ 在那里不分歧。对它作参数为 $X$ 的 Hecke 和。局部核变换公式在剩余矩阵 $A$ 上乘 $\operatorname{trivialHecke}(q_v,n-\operatorname{rk}A,1)$，因为 $X\cdot\mathrm{frobValue}=1$。满秩时这是空积 $1$，非满秩时积中含因子 $1-1$，所以恰为可逆矩阵的指标。这正是加入 $v$ 后的局部 datum。 [引用引理 · 局部 Hecke 和](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l61-sum_heckepolycoeff_smul_pairweil) · [Lean 源码 · 将局部系数化为可逆指标](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=74#L55)

两边的核均左有理、右层不变，所以类和可写为类积分。对 Hecke 和逐项积分，右平移不改变积分值。于是只剩各 Hecke 系数之和乘旧周期。有限域子空间的 $q$ 二项式恒等式将系数和化为 $\prod_{\ell=0}^{n-1}(1-q_v^\ell X)$，即得所求。 [Lean 源码 · 改写类积分、右平移及求系数和](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=83#L75)

[Lean 源码](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=83#L55)

## 整短列的生成

### L91 IsShort

形式 $\phi$ 为 $B$ 短，指对每个有理素数 $p$ 及每个 $p$ 进嵌入，它在每个有限点 $g$ 的取值在相应 Weyl 格中，即 gauge 至多为 $1$；而对每个复自同构 $\sigma$，$\sigma(\phi(g))$ 的 Weyl 平方范数在所有 $g$ 上都至多为 $B$。 [Lean 源码 · 同时记录有限整性和复端范数](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=92#L89)

### L94 IsShort.sub_translate

若 $\phi$ 在各有限位点为整，且在每个复自同构下各点平方范数至多为 $B$，设 $k$ 属于最大紧层。右平移以 $gk$ 取代 $g$。因 $k$ 在各有限位点处属于整层，Weyl 格的条件在这一变换下保持。两项的差仍为整。复端用 $\|x-y\|^2\le2\|x\|^2+2\|y\|^2$，故差的平方范数至多为 $4B$。 [Lean 源码 · 格的平移与平方范数界](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=99#L89)

### L105 span_isShort_eq_top

设紧开层 $K$ 的双陪集稳定子平凡，指标集 $n$ 非空，正整数 $N$ 在不同理想中。令 $R=6N(f\dim n)^2$，假定 $M\ge f\dim n+\mathrm{boxes}(\kappa,\dim n)$ 且 $B\ge R^{6M}$。要证全层空间由处处整、复端平方范数至多为 $B$ 的形式张成。

**选择支撑在一个双陪集上的生成元。** 自由层的坐标同构将形式按双陪集分解。在代表元 $g$ 对应的格中选择短基矩阵 $Y_g$，列向量属于该格，各复嵌入下的矩阵元绝对值至多为 $R$。写 $\Phi_\tau^\vee(z)=\Phi_\tau(\bar z)$，并令 $e_\tau$ 为行列式权。对代表元构造线性变换

$$
A_g=\left(\prod_\tau\det\Phi_\tau^\vee(Y_{g^{e_\tau}})\right)
\mathrm{WeylRep}_\kappa\bigl((\Phi_\tau^\vee(Y_g))_\tau\bigr).
$$

所有基矩阵可逆，因此 $A_g$ 可逆。取单位根坐标的求值向量，经 $A_g$ 变换后用单双陪集形式延拓。求值向量张成权空间，因为相应系数多项式若在单位根的笛卡儿积上恒为零，就只能是零多项式，所以这样产生的形式张成这个双陪集的全部分量。对所有双陪集取并即可张成全层空间。 [Lean 源码 · 短基、权表示及单双陪集的张成](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=120#L101) · [引用引理 · 格中的短基](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l101-spaceexists_short_basis_stdspace)

**有限位点。** 单位根在每个有限位点的绝对值为 $1$，所以整数系数的 Weyl 求值向量为整。$Y_g$ 的列在 $g$ 的格内，故 $g^{-1}Y_g$ 的矩阵元在有限端为整。行列式部分则用 $g^{-e_\tau}Y_{g^{e_\tau}}$ 的行列式，它同样为整。Weyl 表示作用于整矩阵保持求值的整性，各乘积因子的局部范数至多为 $1$。因此生成元在各嵌入处处整。 [Lean 源码 · 使用格条件和整数求值](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=130#L121)

**复端。** 在任一复自同构下，短基矩阵的矩阵元仍由 $R$ 控制。记 $n_0=\dim n\le R$，则算子范数至多为 $n_0R\le R^2$，行列式的平方绝对值至多为 $R^{4n_0}$。对全部无穷位相乘可放宽为 $R^{6fn_0}$。将单位根的求值向量写成相应数组的 Schur 作用于排列数组的求值向量，后者的 Weyl 平方范数为 $1$。短基作用在数组后，每个矩阵元至多为 $n_0R\le R^2$，矩阵元平方和至多为 $n_0^2 R^4\le R^6$。Schur 的 Weyl 范数界按次数相乘，故权表示部分的平方范数至多为 $R^{6\,\mathrm{boxes}(\kappa,n_0)}$。两部分相乘至多为 $R^{6M}\le B$，且延拓到双陪集上保持该界。 [引用引理 · 排列数组的求值范数](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l62-polyrepweylnormsq_weyleval_permarray) · [引用引理 · 权表示的 Schur 范数界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l46-weylnormsq_schur_le) · [Lean 源码 · 按次数吸收全部范数因子](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=147#L131)

[Lean 源码](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=147#L105)

## 分歧列空间

### L151 algFormCentralRep

有限 adelic 范数一群的元素 $z$ 通过标量矩阵 $zI$ 右平移代数形式。标量矩阵与层 $J$ 的所有元素交换，故平移保持按层特征标 $\chi$ 变换的子空间。在该子空间上限制平移表示，即得中心作用。 [Lean 源码 · 用交换性把标量平移限制到层空间](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=153#L149)

### L157 Data.not_isChosen_of_N_mem

若 $w$ 在层素数 $N$ 上，因 $N$ 满足给定同余条件，$w$ 及 $\bar w$ 的剩余域基数均为 $N$。而选择位点的剩余域基数只能是 $g_0$ 或 $g_1$。数据尺度给出 $g_i\ne N$，故 $w$ 和 $\bar w$ 均非选择位点。 [Lean 源码 · 同余、共轭与选择位点的基数](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=159#L157)

### L161 Data.mem_columnLevel

列层定义为选择层与最后一行模 $\pi$ 满足单位矩阵条件的子群之交。对在选择层的 $k$，该行条件等价于 $k-I$ 的最后一行各系数都属于 $\pi$ 生成的整理想。把它逐素位分解，正是在每个 $w\mid\pi$ 处各系数的归一化局部绝对值不超过 $e^{-1}$。这就是陈述中的充要条件。 [列层定义](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l42-datacolumnlevel) · [Lean 源码 · 将理想成员关系改写为局部条件](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=164#L161)

### L166 Data.mem_chosenLevel_of_supportedOn

若支集 $S$ 只含 $N$ 上的位点，$S$ 连同共轭支集与选择位点不交。故最大紧层里支撑在 $S$ 的元素，在所需选定位点上是恒等元，于是落在对应主层。主层包含于选择层，结论成立。 [Lean 源码 · 从支集推出主层及选择层](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=168#L166)

### L173 Data.exists_centralGen

取 $w\mid\pi$，其剩余域有 $N$ 个元素，且 $w$ 与 $\bar w$ 不同。取剩余域乘法群的生成元，将它提升为 $w$ 处的局部单位 $u_w$。令有限 idèle $u$ 的其他分量为 $1$，再置 $\nu=u/\bar u$。则 $\nu\bar\nu=1$，每个分量都是局部单位，且仅在 $w,\bar w$ 可能非平凡。在 $w$ 处，$\bar u$ 的分量是 $1$，故 $\nu$ 的剩余类具有阶 $N-1$。如果 $|\nu_w^i-1|_w<1$，其剩余类的 $i$ 次幂等于 $1$，于是 $N-1\mid i$。 [Lean 源码 · 提升剩余域生成元并取共轭商](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=181#L170)

### L185 Data.centralGen

为每个 $w\mid\pi$ 固定一个上条构造的整范数一元素 $\nu_w$。其支集在 $w,\bar w$，且在 $w$ 的剩余类生成剩余乘法群。 [Lean 源码 · 从存在性引理中选定一个中心元](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=185#L183)

### L187 Data.scalarFin_centralGen_mem

上述 $\nu$ 的所有分量都是局部单位，所以相应的标量矩阵在最大紧层。其支撑只在 $w$ 与酉条件配对的 $\bar w$，故属于 $w$ 处的局部最大紧子群。 [Lean 源码 · 从单位与支集得到局部最大紧条件](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=189#L183)

### L193 Data.centralRep

在第零级列空间上使用中心作用，有限 adelic 范数一元素 $z$ 将 $\phi(g)$ 送到 $\phi(gzI)$。 [Lean 源码 · 在列空间实例化中心表示](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=193#L191)

### L197 Data.ramifyingOp

记 $z_w$ 为 $\nu_w I$ 给出的中心平移。对位点集 $S\subset\mathcal P_N$，分歧算子是 $T_S=\prod_{w\in S}(1-z_w)$。各因子交换，故乘积与排列无关。 [Lean 源码 · 将群代数内的乘积作用于列空间](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=198#L195)

### L202 Data.ramifiedColumns

分歧列空间取全体位点对应的算子之像，即 $\mathcal C_{\rm ram}=\operatorname{im}T_{\mathcal P_N}$。因为任一 $1-z_w$ 都可移到乘积最外层，这个像中的形式可逐个写成对应平移的差。 [Lean 源码 · 分歧列的像空间定义](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=202#L200) · [对单个位点写成差](#l207-dataexists_eq_sub_centralgen)

### L207 Data.exists_eq_sub_centralGen

所有标量平移 $z_v$ 彼此交换。将分歧算子的乘积 $\prod_{v\mid\pi}(1-z_v)$ 中的 $1-z_w$ 移到最外层。若 $\phi$ 在该乘积的像内，写 $\phi=(\prod_v(1-z_v))f$。取 $\psi=(\prod_{v\ne w}(1-z_v))f$，便有 $\phi=\psi-z_w\psi$。 [Lean 源码 · 分出乘积中的一个因子](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=209#L195)

### L211 Data.sum_height_mul_kappa_le

初始列秩是 $k$，所以求和指标是 $0\le h<k$。权 $\kappa_\tau(h)$ 在这段只有 $h=1$ 可能非零，其值在顶位为 $A$，其余为零。定义中 $h=k$ 的另一个分支不在求和范围内。这样加权和至多为 $1\cdot A$。 [权函数的定义](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l77-data%CE%BA) · [Lean 源码 · 缩减为一个可能的非零项](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=212#L211)

### L214 Data.finrank_ker_one_sub_centralGen_le

记 $K_0$ 为列层，$K$ 为 $K_0$ 与标量平移的循环子群生成的层。它包含于选择层，因为该平移支撑在 $N$ 上。因为平移为中心元，$K_0$ 在 $K$ 内正规，商由该平移生成。又因 $K$ 包含开子群 $K_0$，它是选择层中的闭子群，故为紧群，商有限。若商阶为 $j$，则平移的 $j$ 次幂在 $K_0$ 中。由最后一行的模 $\pi$ 条件，其标量在 $w$ 的剩余类的 $j$ 次幂等于 $1$，故 $N-1\mid j$。 [Lean 源码 · 构造大层并比较相对指数](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=229#L214)

$\ker(1-z_w)$ 中的形式同时被 $K_0$ 与平移固定，因此被 $K$ 固定。从 $K_0$ 层的双陪集到 $K$ 层的双陪集，每个纤维由 $K/K_0$ 参数化，因为大层的双陪集稳定子平凡。故每个纤维有 $j$ 个元素。两层的稳定子都平凡，每个双陪集都贡献同一个权表示的维数，因此大层的形式维数乘 $j$ 等于小层的形式维数。于是 $\dim\ker(1-z_w)\le\dim\mathcal C/j\le\dim\mathcal C/(N-1)$。 [Lean 源码 · 固定空间包含与维数的类和公式](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=232#L223)

[Lean 源码](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=232#L214)

### L236 Data.ramifyingOp_finrank_comap_and_short

设 $T_S=\prod_{w\in S}(1-z_w)$。对任意线性映射 $f$ 和子空间 $P$，$f^{-1}(P)$ 到 $P\cap\mathrm{im}f$ 的限制映射满射，核为 $\ker f$，故 $\dim f^{-1}(P)\le\dim P+\dim\ker f$。以 $f=1-z_w$ 逐个应用，利用上一条的核界，给出

$$
\dim T_S^{-1}(P)\le\dim P+|S|\dim\mathcal C/(N-1).
$$

另一方面，每个 $1-z_w$ 由短形式相减引理将平方范数界至多乘以 $4$，且保持整性。对所有因子递推，$B$ 短的形式经 $T_S$ 变为 $4^{|S|}B$ 短。两条结论在空集时都由恒等映射给出。 [Lean 源码 · 对有限位点集归纳](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=246#L234)

### L251 Data.span_short_ramifiedColumns

取整个列空间的截断 $B=e^{\mathcal B}/4^f$。列层的稳定子平凡，圆分导子 $N_1d$ 在不同理想中。取 $M=f(k+a)$，权图的方格数由 `sum_height_mul_kappa_le` 控制在 $fa$ 以内，故 $fk+\mathrm{boxes}(\kappa,k)\le M$。尺度界给出 $R=6(N_1d)(fk)^2\le x^{50}$、$M\le2fa$，于是 $\log(4^fR^{6M})\le f\log4+600fa\log x\le\mathcal B$。因此该 $B$ 满足整短列张成引理的阈值。故 $B$ 短的整列张成 $\mathcal C$。对其全体施加满射 $T_{\{w\mid\pi\}}:\mathcal C\to\mathcal C_{\rm ram}$。因此所得形式张成整个分歧列空间，且因位点数等于 $f$，它们均为 $4^f B=e^{\mathcal B}$ 短。 [数学证明 · 圆分导子属于不同理想](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l330-parameterscycloconductor_mem_different) · [Lean 源码 · 验证短列阈值并取分歧像](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=257#L248)

## 扭转 datum 与提升链

### L264 Data.pairTranslates

给定有限局部分量的族 $(v_j)_j$，第 $i$ 个配对从 $v_{2i}\otimes v_{2i+1}$ 出发。对 $w\mid\pi$ 上模 $N$ 的平移参数求和，每项在第一因子的末列平移 $-y/N$，在第二因子的末行平移 $-\overline{y/N}$。 [Lean 源码 · 把相邻两级送入配对平移和](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=265#L262)

### L269 Data.admissibleTranslations

模数 $q$ 之外允许使用的平移元组 $x$，要求每个阶段 $j$ 的 $\pi_Gx_j$ 在所有不在 $q$ 上的位点 $w$ 处矩阵元为整。由此在 $\pi_G$ 为单位的位点，$x_j$ 本身为整。 [Lean 源码 · 对所有分量施加整性筛选](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=269#L267)

### L275 Data.IsGoodDatum

设扭转 $\vartheta$ 的附加位点集为 $Q$、层范数为 $q_\vartheta$。合适的系数族 $\Psi$ 有有限支集，平移在 $Nq_\vartheta$ 之外可用，系数在 $q_\vartheta$ 之外为整。若 $Q$ 为空，在任意复自同构下，系数绝对值之和至多为 $e^{x^{60}}$。带系数的 datum 张量相对于各阶段的层联合不变，因此可用类和展开全链。整条组合提升还等于在 $w\mid\pi$ 投影后，先按相邻两级配对平移、再按 $\Psi$ 求和所得的提升，这个等式用于 $N$ 处的估计。 [Lean 源码 · 可用系数、联合不变性与配对公式](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=279#L271)

### L281 Data.notMem_piPlaces_of_ne

设 $w$ 在素数 $p$ 上，且 $p\ne N$。素理想 $w$ 在 $\mathbb Z$ 中的收缩为 $(p)$，所以 $N\notin w$。有理数受共轭固定，故 $\bar w$ 也不在 $N$ 上，因而不属于 $\pi$ 的素位点集。 [Lean 源码 · 收缩到有理素数并取共轭](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=283#L281)

### L288 Data.mem_integralAfter

给定在 $q$ 之外可用的平移 $x$。按定义，对每个 $w\nmid q$，$\pi_G x_j$ 的各坐标在 $w$ 处为整。若 $\delta=\pi_G$，便直接得到 $\delta x_j$ 整。若 $\bar w$ 非选择位点，$\pi_G$ 在 $w$ 处是单位，因而 $x_j$ 本身为整。再乘以代数整数 $\delta$ 仍为整。对所给集合 $S$ 中各 $w$ 应用上述两种情形，即得 `integralAfter` 的条件。 [可用平移的定义](#l269-dataadmissibletranslations) · [Lean 源码 · 用局部单位消去缩放](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=292#L285)

### L294 Data.projOn_translateDatum

`translateDatum` 是以有限平移作用于整真空。若平移在 $S$ 连同其共轭位点上为整，它在这些位点保持真空局部分量。于是把 datum 投影到 $S$ 的真空分量并不改变原向量。 [Lean 源码 · 整平移与真空投影](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=297#L294)

### L302 Data.exists_chain_eq_sum

设系数族与局部 datum 连同张量积在各层下联合不变。类和展开引理将 $m$ 步提升展开为各阶段双陪集代表的元组之和。每个元组对应一个对 datum 张量线性的映射 $\beta_i$。稳定子平凡，类和的权为 $1$，因此指标数是各阶段双陪集数的乘积。

固定一个元组以及支撑内一个 datum $x$。初始量由 $B$ 控制，第 $j$ 个局部核依假设最多再乘 $r_j\ge0$。对 $j$ 归纳得，元组的末端大小至多 $B\prod_{j<m}r_j$。把每个 $\beta_i$ 作用于各纯张量，再乘 $\Psi(x)$ 求和，恰重组为原来的组合提升链。 [Lean 源码 · 普通类和展开及逐步传递大小](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=312#L299)

### L314 Data.IsGoodDatum.translateDatum_mem_standardData

合适 datum 的支撑内每个 $x$ 都在 $N\,\mathrm{levelNorm}(\vartheta)$ 之外可用。若 $p\ne N$ 且与扭转层范数互素，那么在 $p$ 上的每个 $w$ 都避开这个模数。若 $\delta=\pi_G$，可直接应用整性引理；若 $p\nmid g_{\rm Prod}$，$p$ 上任意 $w$ 的共轭也不会是选择位点，同一个引理仍给出 $\delta x_j$ 逐点整。`standardData` 是由满足这条整性条件的真空平移张成的模，因此 $x_j$ 的真空平移属于它。 [Lean 源码 · 排除 $p$ 上的分母并应用生成元定义](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=319#L314) · [标准 datum 的张成定义](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l59-parametersstandarddata)

### L324 Data.IsGoodDatum.gaugeLe_chain

对每一步 datum 施加 $t_j$。因 $t_j$ 与相邻两级的层作用交换，修改后的 datum 仍满足联合不变性。用普通类和展开引理，令第 $j$ 步的大小为 $d_j$ 对应的 Weyl gauge。若输入在平移 $d_0$ 下的 gauge 至多为 $1$，且第 $j$ 步从 $d_j$ 到 $d_{j+1}$ 的 gauge 因子至多为 $p^{r_j}$，则每个元组、每个 datum 在末端 $d_m$ 的 gauge 至多为 $p^{\sum_{j<m}r_j}$。因 $p$ 与扭转层范数互素，合适 datum 的系数 $\Psi(x)$ 在该处为整，乘上它不会加大 gauge。最后用非阿基米德三角不等式控制两层有限和，仍保留同一个界。 [Lean 源码 · 修改后保持联合不变、逐步应用 gauge 界并取有限和](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=335#L321)

### L337 Data.norm_star_piG_le_one

$\pi_G$ 是代数整数，所以其复共轭仍是代数整数。任意 $p$ 进嵌入保持整性，整元素的 $p$ 进绝对值不超过 $1$，即 $|\iota_p(\bar\pi_G)|_p\le1$。 [Lean 源码 · 对共轭嵌入应用整元素的范数界](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=338#L337)
