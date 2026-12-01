# Smith 形、球面算子与列格

### L23 IsValuationPair.smith_normal_form

按矩阵指标数归纳。空指标时矩阵等式逐项成立。否则选主元指标 $p$。对 $c=(c_0,c_1)\in\mathrm{GL}_n(R)^2$，记 $B(c)=c_0yc_1$。各循环子模 $R B(c)_{pp}$ 构成向上有向族。事实上，对 $a=B(c)_{pp}$、$b=B(d)_{pp}$，IsValuationPair 给出幂等元 $e\in R$，使 $Ra+Rb\subseteq R((1-e)a+eb)$。分别将两边的变换矩阵用 cutGL 在 $1-e$ 上取 $c_i$、在 $e$ 上取 $d_i$，即 $c_i\operatorname{cut}_e(c_i^{-1}d_i)$。由于 $e(1-e)=0$，结果矩阵的主元正是 $(1-e)a+eb$，故所得循环子模包含两者。 [用幂等元拼接可逆矩阵](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l393-cutgl)

对有限多个行列置换取这样的共同上界，一个主元 $a=B(c)_{pp}$ 因而整除 $y$ 的每个项，进而在 $R$ 线性组合下整除 $B(c)$ 的每个项。写 $B=B(c)$，取 $w_{ij}\in R$ 使 $B_{ij}=w_{ij}a$。将指标分为 $p$ 与其补集 $I$。对右下块 $B_{II}-(w_{ip})_{i\in I}B_{pI}$ 使用归纳假设，得其为 $KDL$，其中 $K,L$ 在 $\mathrm{GL}_I(R)$、$D$ 对角。于是逐块相乘得到
\[
 B=\begin{pmatrix}1&0\\(w_{ip})&K\end{pmatrix}
 \begin{pmatrix}a&0\\0&D\end{pmatrix}
 \begin{pmatrix}1&(w_{pj})\\0&L\end{pmatrix}.
\]
两个外矩阵都在 $\mathrm{GL}_n(R)$。左乘 $c_0^{-1}$ 并右乘 $c_1^{-1}$，即得 $y$ 的分解。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=44#L23)

### L52 Membership.mem.isIntMatrix

由 mem_intGL，成员条件要求矩阵及其逆的各项都在 $R$。取矩阵的整性条件。 [整可逆矩阵的成员判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l147-mem_intgl) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L52)

### L54 Membership.mem.isIntMatrix_inv

intGL 是子群，故 $k^{-1}$ 也属于它。应用 Membership.mem.isIntMatrix。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=55#L54)

### L57 mulVec_mem_intVectors_iff

若 $w$ 各项在 $R$，则由 $k$ 的整性和矩阵乘向量的有限和公式，$kw$ 各项也在 $R$。若 $kw$ 各项在 $R$，同样将整矩阵 $k^{-1}$ 作用于它，得到 $w$ 各项在 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=58#L57)

### L62 IsIntMatrix.isInt_conjTranspose

共轭转置的 $(i,j)$ 项是原 $(j,i)$ 项取 star。$R$ 对 star 封闭，故每项仍在 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=63#L62)

### L66 unitaryLevel_one_le_normalizer

因 $y$ 和 $x$ 都在酉群中，共轭仍在酉群。由于 $y,y^{-1}$ 及 $x$ 在 intGL，$yxy^{-1}$ 在 intGL。又
$u^{-1}(yxy^{-1}-1)=y\bigl(u^{-1}(x-1)\bigr)y^{-1}$，
右边是整矩阵的乘积，故满足同一级的同余条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=68#L66)

### L70 mem_besselU

按 T.besselU 的底集定义，恰对每对 $i,j$ 满足 $\mathrm{level}(j)\le\mathrm{level}(i)$ 时要求矩阵项等于单位阵对应项。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=71#L70)

### L76 IsIntMatrix.neg

整矩阵的每项在 $R$，而子环对取负封闭，故负矩阵仍整。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L76)

### L79 splitGram_mul

splitGram 把给定的 Gram 块与固定的双曲块放在分块对角中。双曲块自身平方为单位矩阵，交叉块为零，原 Gram 块的乘积由假设为一，因此总乘积为一。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L79)

### L81 unitaryLevel_one

在 $u=1$ 时，unitaryLevel 的条件是 $x$ 在 intGL 且 $x-1$ 整。对于 intGL 的成员，后者由整性和单位阵整性自动成立，故两个子群逐元素相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L81)

### L83 IsUnimodular.isIntMatrix

由 IsUnimodular，$J$ 是 intGL 某个成员的底矩阵。用 mem_intGL 取得其整性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L83)

### L85 IsUnimodular.isUnit_det_and_isIntMatrix_inv

由 IsUnimodular 取 $J$ 对应的 intGL 元素。它在环境环上可逆，行列式因而为单位。其群逆是矩阵逆，而且由 mem_intGL 也是整矩阵，给出两项结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=86#L85)

### L91 IsUnimodular.mem_unitaryLevel

因 $u$ 的值在 $R$，将题给整矩阵乘 $u$ 再加单位矩阵，得 $x$ 的底矩阵整。由酉关系 U.form_mul_inv_eq，$Jx^{-1}=x^\ast J$，故 $x^{-1}=J^{-1}x^\ast J$。$J,J^{-1}$ 由 IsUnimodular 为整，$x^\ast$ 也因 $R$ 对 star 封闭为整。因此逆整，$x$ 属于 intGL，连同给定的同余条件即属 unitaryLevel。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=95#L91)

### L99 IsUnimodular.splitGram

由 $T$ 幺模，取 $U\in\mathrm{GL}(R)$ 表示它，其逆也整。splitGram 保持 Hermitian 性，因为附加的双曲块是 Hermitian。用 splitGram_mul 分别对 $UU^{-1}=1$ 及 $U^{-1}U=1$，得 splitGram 的两个分块矩阵互逆。它们均整，所以 splitGram $T$ 来自 intGL，满足 IsUnimodular。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=100#L99)

### L109 invTransposeGL

取 $\alpha(g)=(g^{-1})^{\mathsf T}$。求逆和转置各反转乘法次序，所以 $\alpha$ 保持乘法。二者交换且各自平方为恒等，故 $\alpha$ 的逆为自身，给出群自同构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=110#L109)

### L112 invTransposeGL_mem_intGL

由 mem_intGL，把条件写为 $g$ 和 $g^{-1}$ 都整。转置保持且反映整性，而 $\alpha$ 交换这两张矩阵并转置，故成员条件等价。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=113#L112)

### L117 exists_invTransposeGL_inv_eq

由 Smith 形写 $g=k_0D\ell$，$k_0,\ell\in\mathrm{GL}_n(O)$。取 $k=\ell^{-1}k_0^{\mathsf T}$，仍属于该子群。$gk=k_0Dk_0^{\mathsf T}$ 为对称矩阵，故 $k^{\mathsf T}g^{\mathsf T}=gk$。移项得到 $g^{\mathsf T}=\alpha(k)gk$，其中 $g^{\mathsf T}=\alpha(g^{-1})$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=120#L117)

### L131 IsBiInvariant.heckeFun_adjoint

令 $K=\mathrm{GL}_n(O)$、$\alpha(g)=(g^{-1})^{\mathsf T}$。由 exists_invTransposeGL_inv_eq，$g^{\mathsf T}$ 与 $g$ 在同一 $K$ 双陪集。因此 $f(g^{-1})=f(\alpha(g))$。$\alpha$ 保持 $K$ 并在 $G/K$ 上给出双射，所以 $f^\ast(g)=\sigma(f(g^{-1}))$ 仍双不变，且仅在有限多个陪集可能非零。

展开 $B(T_fv,v')$ 的有限和，用第一变量的 $\sigma$ 半线性及 $B$ 的对角不变性，第 $gK$ 项变为 $\sigma(f(g))B(v,\pi'(g^{-1})v')$。在 $B(v,T_{f^\ast}v')$ 的和中用 $\alpha$ 重编号陪集。$\alpha(g)$ 的逆为 $g^{\mathsf T}$，故对应系数为 $\sigma(f(g))$。又 $\alpha(g)\in Kg^{-1}K$，左右的 $K$ 因子分别由 $v$ 与 $v'$ 的不动性消去，故对应配对值为 $B(v,\pi'(g^{-1})v')$。逐项相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=138#L131)

### L147 IsBiInvariant.heckeFun_comm

令 $\alpha(g)=(g^{-1})^{\mathsf T}$。由 exists_invTransposeGL_inv_eq，对每个 $x$ 取 $b(x)\in K$ 使 $x^{\mathsf T}=\alpha(b(x))x b(x)$。特别地，任意 $K$ 双不变函数在 $g$ 和 $g^{\mathsf T}$ 取同值。由 heckeFun_heckeFun，复合的卷积系数为对 $uK$ 的和 $\sum f(u)f'(u^{-1}x)$，可用有限和或等价的 finsum。 [Hecke 算子复合的卷积公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l87-heckefun_heckefun)

固定 $x$。因 $\alpha(K)=K$，$uK\mapsto xb(x)\alpha(u)K$ 是陪集双射。令 $u'=xb(x)\alpha(u)$，则 $\alpha(b(x))u'=(u^{-1}x)^{\mathsf T}$，而 $(u')^{-1}x=u^{\mathsf T}b(x)^{-1}$。由双不变性和转置不变性，有 $f(u')=f(u^{-1}x)$，且 $f'((u')^{-1}x)=f'(u)$。所选陪集代表与 $u'$ 的差是右侧 $K$ 因子，也由双不变性消去。重编号后每项为 $f'(u)f(u^{-1}x)$，故两卷积的系数相同，在 $K$ 不动向量上的算子复合也相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=156#L147)

### L164 liftIntegralFn

若 $S$ 所有项都在 $R$，逐项视为 $R$ 元素后应用 $\pi$，令输出为 $f(\pi(S))$。其余 $S$ 处输出为零。在前一支上这是固定矩阵处的逐点求值，在后一支上是零映射。两支都对 $f$ 保持加法和复数标量乘，因此是线性映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=166#L164)

### L168 isOpen_intVectors

整向量集是有限坐标的乘积，每个坐标限制于开集 $R$。由 isOpen_pi_iff' 得它为开集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=169#L168)

### L171 colLattice_le

列格中的元素为 $My$，其中每个 $y_j\in R$。将其展开为 $\sum_j y_j M_{\cdot j}$。假设各列属于 $L$，而 $L$ 对 $R$ 线性组合封闭，故该向量属于 $L$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=172#L171)

### L176 liftIntegralFn_mul

若 $M$ 整，则 $bMa$ 整，由环同态与矩阵乘法相容，逐项应用 $\pi$ 得 $\pi(bMa)=\pi(b)\pi(M)\pi(a)$，两边均为 $f$ 在同一矩阵的值。若 $M$ 不整，$bMa$ 也不整，因为乘整矩阵 $b^{-1}$ 和 $a^{-1}$ 可恢复 $M$。于是两边均为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=183#L176)

### L186 single_mem_intVectors

第 $j$ 个标准向量的每项为 $0$ 或 $1$，均在子环 $R$ 中，故属 intVectors。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L186)

### L188 col_mem_colLattice

取第 $j$ 个标准向量为整输入。矩阵乘此向量得到第 $j$ 列，故此列属于定义中的列格。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L188)
