# 分块矩阵、Bessel 子群与补全独立列

### L18 Shape

一个形状由双曲平面的数目 $\varrho$、中间空间 $X_0$ 的有限基指标集 $\kappa$ 和其中固定的指标 $k_0$ 组成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L18)

### L27 kroneckerPi

对有限族矩阵 $A_s$，取行指标 $\beta=(\beta_s)_s$ 和列指标 $\alpha=(\alpha_s)_s$，定义 Kronecker 积在该位置的元素为 $\prod_s(A_s)_{\beta_s,\alpha_s}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L27)

### L29 kroneckerPi_mul

固定行列 $\beta,\gamma$。左边的项是 $\prod_s\sum_{j_s}(A_s)_{\beta_s,j_s}(B_s)_{j_s,\gamma_s}$，展开有限积即对所有中间指标族 $j=(j_s)_s$ 求和。交换环内每项可重排为 $\prod_s(A_s)_{\beta_s,j_s}$ 乘 $\prod_s(B_s)_{j_s,\gamma_s}$，正是右边的矩阵乘法。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=30#L29)

### L32 kroneckerPi_one

每个因子是 Kronecker 符号 $\delta_{\beta_s,\alpha_s}$，有限积在全部分量相同时为 $1$，其余情形为 $0$。故它是乘积指标集上的单位矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=33#L32)

### L35 kroneckerPi_map

按矩阵项比较。环同态 $\phi$ 保持有限积，因此先对各因子映系数再取乘积等于先取乘积再映系数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=36#L35)

### L39 wave

令 $\mathrm{wave}(c)=\exp(c-\bar c)$。共轭保持加法且指数将加法送为乘法，所以该函数按加法角色的方式变换。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L39)

### L41 norm_wave

$c-\bar c$ 的实部为零。由复指数范数公式 $\|\exp z\|=\exp(\operatorname{Re}z)$，得到 $\|\mathrm{wave}(c)\|=1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L41)

### L44 SplitIndex

`SplitIndex` 是三个依次标记的块 $\mathrm{Fin}(\varrho)\sqcup\mu\sqcup\mathrm{Fin}(\varrho)$ 的不交并，首尾是两个分别标记的拷贝。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L44)

### L47 Shape.MiddleIndex

中间块的指标为 $\kappa\sqcup\{\ast\}$，其中 $\kappa$ 标记 $X_0$ 的基，额外指标标记向量 $z$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L47)

### L51 Shape.BesselIndex

将 `SplitIndex` 的中间块取为 `MiddleIndex`，得到整个空间的 Bessel 基指标集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L51)

### L54 Shape.n

`Shape.n` 等于 $\varrho+1$，是首块的 $\varrho$ 个基向量再加 $z$ 所成框架的大小。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L54)

### L57 Shape.indexX₀

把 $j\in\kappa$ 先嵌入中间块的第一部分，再嵌入整个基指标的不交并，得到 $X_0$ 的第 $j$ 个指标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L57)

### L60 Shape.z

取中间块的额外单点指标，再嵌入中间块所在的整个不交并，得到 $z$ 的基指标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L60)

### L63 Shape.top

`Shape.top` 是 $\mathrm{Fin}(\varrho+1)$ 的最后一个位置，即框架中 $z$ 所在的位置。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L63)

### L66 Shape.Form

`Shape.Form R` 是以中间块指标同时作行列指标的 $R$ 值方阵类型。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L66)

### L69 Shape.k

`Shape.k` 取有限指标集 $\kappa$ 的元素个数，等于 $X_0$ 的基长度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L69)

### L73 Shape.r

`Shape.r` 取 `BesselIndex` 的基指标数，亦即整个空间的秩。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L73)

### L77 FI.level

首块第 $i$ 个位置赋层级 $i$，中间块所有位置赋 $\varrho$，末块第 $i$ 个位置赋 $2\varrho-i$。这在不交并的三个分支分别定义了该函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L77)

### L80 eStar

`eStar a` 是末块 $\mathrm{Fin}(\varrho)$ 的第 $a$ 个指标在整个不交并中的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L80)

### L84 hyperbolicGram

将首尾两份 $\sigma$ 以单位块互相配对，在中间的 $\mu$ 块放 $T$，其余块取零。这给出双曲平面与中间形式的 Gram 矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=85#L84)

### L88 Shape.besselFrame

在前 $\varrho$ 个位置取首块的标准嵌入，再用 `snoc` 在最后一位附上 $z$ 的全空间基指标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L88)

### L93 Shape.middleGram

对中间不交并 $\kappa\sqcup\{\ast\}$ 取分块对角矩阵，在 $\kappa$ 上是单位矩阵，额外的单点块是 $-N$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L93)

### L97 Shape.Form.splitGram

`splitGram` 对首尾两个 $\mathrm{Fin}(\varrho)$ 块和中间 Gram 矩阵 $T$ 应用 `hyperbolicGram`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=98#L97)

### L102 parabolic

取底层矩阵按 $\mathrm{lev}$ 分块上三角的可逆矩阵。单位矩阵满足条件，`BlockTriangular.mul` 保证乘积封闭，`blockTriangular_inv_of_blockTriangular` 保证求逆封闭。由此得到子群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=103#L102)

### L107 blockHom

先把分块上三角元素限制到层级 $a$ 的对角块。对该层的行列 $i,j$，乘积项 $g_{ik}h_{kj}$ 若 $\mathrm{lev}(k)<a$，第一因子为零，若 $\mathrm{lev}(k)>a$，第二因子为零。故对角块的提取保乘法，也显然保单位。将所得幺半群同态用于群元素及其逆，得到对角块可逆，并得到到相应一般线性群的同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=109#L107)

### L116 agreeWithOneOn

由定义单位矩阵满足要求。设 $x,y$ 都在规定位置与单位矩阵相同，固定 $r(i,j)$。比较 $(xy^{-1})_{ij}$ 与 $(yy^{-1})_{ij}$。对中间指标 $k$，若 $r(i,k)$，则 $x_{ik}=y_{ik}$。其余的 $k$ 上，$y^{-1}_{kj}=0$。为证明这点，把满足 $r(i,-)$ 的指标赋层级 $0$，其余赋 $1$。当行 $k$ 在层级 $1$ 而列 $l$ 在层级 $0$ 时，此时 $r(i,l)Rightarrow r(i,k)lor r(k,l)$ 的前提成立，析取的第一项不成立，故 $r(k,l)$。因两指标不同，$y_{kl}=\delta_{kl}=0$。所以 $y$ 按这两层分块上三角，逆矩阵亦然。这样对每个 $k$，两乘积的相应求和项相同。故 $(xy^{-1})_{ij}=\delta_{ij}$，由对商封闭性成群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=119#L116)

### L122 unitriangular

在 `agreeWithOneOn` 中令 $r(i,j)$ 表示 $\mathrm{lev}(i)\ge\mathrm{lev}(j)$。若该关系成立，比较 $\mathrm{lev}(k)$ 与 $\mathrm{lev}(i)$ 可得到 $r(i,k)$ 或 $r(k,j)$。这样所得群在下三角块为零，在所有对角块为单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L122)

### L124 mem_agreeWithOneOn

展开 `agreeWithOneOn` 的载集定义，$x$ 属于该群当且仅当每个满足 $r(a,b)$ 的位置都有 $x_{ab}=\delta_{ab}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=125#L124)

### L132 conj_mem_unitriangular

对 $\mathrm{lev}(i)\ge\mathrm{lev}(j)$，展开
$$
(d^{-1}ud)_{ij}=\sum_{k,l}(d^{-1})_{ik}u_{kl}d_{lj}.
$$
由 `parabolic` 的求逆封闭性，$d^{-1}$ 也分块上三角。因此两端因子都可能非零时有 $\mathrm{lev}(l)\le\mathrm{lev}(j)\le\mathrm{lev}(i)\le\mathrm{lev}(k)$。此时 $u_{kl}=\delta_{kl}$。逐项替换后整个和是 $(d^{-1}Id)_{ij}=\delta_{ij}$。这给出单位上三角条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=135#L132)

### L137 det_eq_one_of_unitriangular

若行层级严格大于列层级，指标不同，假设给出零项。故 $Z$ 分块上三角。同层级的方块由假设逐项等于单位矩阵。由 `Matrix.BlockTriangular.det`，行列式是所有对角块行列式之积，等于 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=139#L137)

### L142 leadingMinor

对 $0\le l\le i$，用自然的前 $l$ 项嵌入作为行、列指标，从 $i$ 阶方阵 $Z$ 截取左上 $l$ 阶主块，取其行列式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L142)

### L145 Filling.scaleAt

定义对角矩阵，在指标 $k_0$ 的对角项放 $p$，其余对角项放 $1$，非对角项由对角矩阵构造取零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L145)

### L148 frameImage

行指标全部保留，列指标通过 `besselFrame` 选择。所得各列即 $\gamma$ 作用于框架基向量的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L148)

### L152 Shape.Form.frameGram

先形成 $J\gamma$，其中 $J=T.\mathrm{splitGram}$，再按 `besselFrame` 同时截取行列。这样第 $(j,l)$ 项为相应框架向量与 $\gamma f_l$ 在 Gram 形式下的配对。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=153#L152)

### L156 Shape.Form.G

对全空间的 Gram 矩阵 `splitGram` 取 `U`，即保持该形式的可逆矩阵的酉群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L156)

### L159 frameMatrix

将酉群元素 $\gamma$ 读为底层矩阵，行和列都沿 `besselFrame` 截取，得到框架上的方块。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L159)

### L163 Shape.Form.besselU

在全空间酉群中取 `unitriangular` 关于 `FI.level` 的原像。元素既保 Gram 形式，又分块上三角且有单位对角块。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L163)

### L166 Shape.Form.besselU0

取 `besselU` 与由框架各列与单位矩阵对应列相同所定义的子群之交。后一条件等价于固定每个框架基向量。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=167#L166)

### L175 levi

对关系 $\tau(i)\ne\tau(j)$，任意中间指标 $k$ 必满足 $\tau(i)\ne\tau(k)$ 或 $\tau(k)\ne\tau(j)$，故可应用 `agreeWithOneOn`。在受约束位置，$i\ne j$，所以单位矩阵项为零。于是把其载集等价地写成不等标签之间的矩阵项都为零，得到 Levi 子群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=176#L175)

### L180 parahoric

先对局部环 $W$ 的元素逐项取剩余域像，得到一般线性群同态。再取相反顺序的层级 $\tau$ 所定义的抛物子群的原像。于是当 $\tau(i)<\tau(j)$ 时，$g_{ij}$ 的剩余类为零，即 $g_{ij}$ 位于极大理想。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=181#L180)

### L183 inclMatrix_mulVecLin_injective

标准包含矩阵的第 $j$ 列是单位矩阵的第 $\iota(j)$ 列。单位矩阵的全部列线性无关，沿单射 $\iota$ 选出一族仍线性无关。由 `mulVec_injective_iff`，相应乘向量映射单射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=184#L183)

### L188 exists_GL_mul_inclMatrix

记 $A$ 为标准包含矩阵。由上一条和假设，$A$ 和 $b$ 的乘向量映射都单射，故它们分别把同一个列向量空间线性同构到各自的像。取像之间的同构 $Ax\mapsto bx$。由 `Submodule.exists_linearEquiv_restrict_eq`，它延拓为环境有限维空间的线性自同构。取该自同构的矩阵 $u$，其行列式为单位，故 $u\in\mathrm{GL}_n(k)$。在每个列向量 $x$ 上都有 $uAx=bx$，因而 $uA=b$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=192#L188)
