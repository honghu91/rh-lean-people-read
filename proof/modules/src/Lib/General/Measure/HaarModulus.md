# Haar 测度的推前、相对指数与行列式

在紧开格上可将 Haar 体积比换成两个相对指数。对赋值环对上的矩阵，Smith 分解再把体积比化为标量的行列式模。

### L19 measure_le_of_div_mem

若 $E$ 非空，任选一点用题设取得 $g$，使所有 $z\in E$ 满足 $zg^{-1}\in K$。于是 $E\subseteq Kg$。右不变性给出 $\zeta(Kg)=\zeta(K)$，再由单调性得到 $\zeta(E)\le\zeta(K)$。若 $E$ 为空，左边为零。 [Lean 源码 · 将集合包含在一个右平移中](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=22#L19)

### L27 map_restrict_haar_eq

设 $\pi:Z\to G$ 为可测同态，$\mu$ 在 $Z$ 上双侧不变，$\eta$ 在 $G$ 上左不变。两测度都为可数个有限测度之和。设 $O\subseteq Z$ 可测，且每个 $b\in G$ 有一个提升 $g_b$，左右乘 $g_b$ 都保持 $O$。因此可在限制测度中作这些换元，得到推前 $\lambda=\pi_*(\mu|_O)$ 双侧不变。对于可测集 $K$，令 $C=\pi^{-1}(K)\cap O$，则 $\lambda(K)=\mu(C)$。 [Lean 源码 · 用提升的平移证明限制测度的推前不变](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=35#L24)

对非负可测 $f$，考虑

$$
\int_x\int_b 1_K(xb)f(b^{-1})\,d\eta(b)\,d\lambda(x).
$$

先对 $x$ 积分，用 $\lambda$ 右不变性，得到 $\lambda(K)\int f\,d\eta^{\rm inv}$。若先对 $b$ 积分，令 $t=xb$，由 $\eta$ 左不变，得到 $\int_K f(t^{-1}x)d\eta(t)$。再对 $x$ 积分并用 $\lambda$ 左不变性，整式等于 $\eta(K)\int f\,d\lambda$。所以 $\eta(K)\lambda=\mu(C)\eta^{\rm inv}$，右边与一个左不变测度相等，因而也左不变。 [Lean 源码 · 交换非负积分并比较两个测度](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=38#L36)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=38#L27)

### L43 inv_distribHaarChar_eq_relIndex_div

设 $L$ 为紧开加法子群，$K=gL$，$C=L\cap K$。$C$ 紧开，在 $L,K$ 中的指数有限，且 Haar 体积有限并为正。对陪集用平移不变性得 $\mu(L)=[L:C]\mu(C)$ 与 $\mu(K)=[K:C]\mu(C)$。若 $g$ 把体积缩放 $d$ 倍，则 $\mu(K)=d\mu(L)$。取比值并约去交子群的体积，得 $d^{-1}=[L:C]/[K:C]$。 [Lean 源码 · 以交子群的体积表示两个相对指数](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=49#L40)

### L57 map_haar_eq_smul_of_semiconj

设 $e:B\to A$ 是拓扑加法群同构且 $e\phi=\psi e$。$e_*\mu$ 是 $A$ 的 Haar 测度，因此与 $\nu$ 成正比。若 $\psi_*\nu=c\nu$，同样有 $\psi_*(e_*\mu)=c(e_*\mu)$。再以 $e^{-1}$ 推回，利用半共轭关系，得到 $\phi_*\mu=c\mu$。 [Lean 源码 · 比较同一个群上的 Haar 测度并通过同构搬回](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=60#L54)

### L62 map_smul_eq_inv_distribHaarChar_smul

若 $x\mapsto ax$ 将集合体积乘 $d$，其推前测度在集合 $B$ 上为 $\nu(a^{-1}B)=d^{-1}\nu(B)$。这就是 $\nu.map(a\cdot)=d^{-1}\nu$，其中 $d=\mathrm{distribHaarChar}(a)$。 [Lean 源码 · 用逆作用计算推前测度](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=64#L62)

### L66 矩阵群在向量上的连续作用

$A x$ 的每个坐标是矩阵项与向量项乘积的有限和。矩阵坐标投影连续，环的加法和乘法连续，所以 $(A,x)\mapsto Ax$ 连续。 [Lean 源码 · 展开矩阵作用并组合连续映射](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source#L66)

### L68 固定矩阵的连续作用

固定 $A$ 后，$x\mapsto(A,x)$ 连续，与联合连续的矩阵作用复合，得到 $x\mapsto Ax$ 连续。 [Lean 源码 · 由联合连续性继承常矩阵作用](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source#L68)

### L72 genIndex

标量 $a$ 为单位时，定义 $[a]$ 为其对 Haar 体积的缩放因子的倒数。非单位的广义指数定义为零。单位上的缩放因子乘法，而交换环中若两个元素的乘积为单位，则二者都是单位，因此该定义给出整个环上的乘法字符。 [Lean 源码 · 将单位群上的模倒数延拓成乘法字符](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=73#L70)

### L75 genIndex_eq_inv_distribHaarChar

对单位 $a$，按广义指数的定义，$[a]=\mathrm{distribHaarChar}(a)^{-1}$。 [Lean 源码 · 读取单位群上的定义](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=76#L75)

### L78 genIndex_pos

单位所给的连续自同构将非零 Haar 测度送到另一个 Haar 测度，因而模严格正，其倒数 $[a]$ 也严格正。 [Lean 源码 · 用 Haar 模的正性证明广义指数为正](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source#L78)

### L85 genIndex_eq_card

设 $O$ 紧开，$a\in O$ 且 $a$ 在环境环中可逆。则 $aO\subseteq O$，也是紧开子群。在相对指数公式中取 $L=O$、$K=aO$，交就是 $aO$，所以 $[a]=[O:aO]$。由于 $aO$ 是 $O$ 中主理想，右边就是 $O/(a)$ 的基数。 [Lean 源码 · 用整标量的格包含算出相对指数](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=90#L83)

### L92 genIndex_det_eq_one

若 $V$ 与 $V^{-1}$ 都整，则 $\det V$ 与 $\det(V^{-1})$ 都在 $O$ 且互逆。因此 $\det V$ 生成单位理想，前一条的商只有一个元素，故 $[\det V]=1$。 [Lean 源码 · 整可逆换基的行列式为整单位](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=93#L92)

### L98 distribHaarChar_GL_eq_det

先看整可逆矩阵 $V$。它保持紧开格 $O^n$，所以在向量空间上的 Haar 模为一。按 L92，$[\det V]$ 也为一。对任意可逆矩阵 $A$，赋值环对上的 Smith 分解给出下式。 [赋值环对上的 Smith 分解](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l23-isvaluationpairsmith_normal_form)

$$
A=U\operatorname{diag}(d_1,\ldots,d_n)V,\qquad U,V\in\mathrm{GL}_n(O).
$$

由于 $\det A$、$\det U$、$\det V$ 都可逆，所有 $d_i$ 都是环境环的单位。对角矩阵在各坐标分别乘 $d_i$，所以对乘积 Haar 测度的推前因子是 $\prod_i[d_i]$。两边的整可逆因子推前因子为一，且不改变行列式的广义指数。于是整个矩阵的推前因子等于 $[\det A]$，即向量空间 Haar 模的倒数。 [Lean 源码 · 用整可逆变换与 Smith 对角元分开计算](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=111#L95)
