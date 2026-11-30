# 整框架的行列伴随关系

设 $e:b\sqcup a\simeq n$ 将索引分成两组，$k$ 是秩 $n$ 的可逆矩阵。用 $Y_k$ 表示 $k$ 的首列块，$X_k$ 表示 $k^{-1}$ 的末行块，$P_k$ 表示 $k^{-1}$ 的首行块。

### L20 invLastRows

按 $e$ 的第二组索引，取 $k^{-1}$ 中相应的全部行，保留原列索引。这给出 $a\times n$ 的矩阵 $X_k$。 [Lean 源码 · 定义逆矩阵的末行块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=20#L19)

### L23 firstCols

按 $e$ 的第一组索引，取 $k$ 中相应的全部列，保留原行索引。这给出 $n\times b$ 的矩阵 $Y_k$。 [Lean 源码 · 定义可逆矩阵的首列块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=23#L22)

### L27 IsPartner

设 $\mathcal O$ 是系数环的子环。函数 $\Phi$、$\Psi$ 为 $\chi$ 的伴随数据，条件是 $\Phi$ 的非零点都能写成某个整可逆 $k$ 的 $X_k$，$\Psi$ 的非零点都能写成某个整可逆 $k$ 的 $Y_k$，并且对每个整可逆 $k$，

$$
\Phi(X_k)=\chi(\det k)\Psi(Y_k).
$$

[Lean 源码 · 两个支撑条件与行列式配对律](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=30#L25)

### L38 invFirstRows

按 $e$ 的第一组索引取逆矩阵 $k^{-1}$ 的行，得到 $P_k$。它读取对应首列块的坐标。 [Lean 源码 · 定义逆矩阵的首行块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=38#L36)

### L41 invFirstRows_mul_firstCols

$P_kY_k$ 是 $k^{-1}k=I$ 的首组行与首组列组成的对角块，故等于 $I_b$。 [Lean 源码 · 从逆矩阵乘积读取首对角块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=41#L40)

### L44 hasLeftInv_invLastRows_transpose

$k$ 的末列块记为 $Z_k$。从 $k^{-1}k=I$ 的末对角块得 $X_kZ_k=I_a$。取转置，$Z_k^{\mathsf T}X_k^{\mathsf T}=I_a$，给出 $X_k^{\mathsf T}$ 的左逆。Lean 将此写成交换两组索引后对逆转置矩阵应用 L41。 [Lean 源码 · 转置并交换首末块得到左逆](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=45#L43)

### L47 IsPrimitiveMatrix.mul_iff

设整矩阵 $Y$ 有整左逆 $P$。若 $YX$ 整且有整左逆 $Q$，则 $X=P(YX)$ 整，且 $QY$ 是 $X$ 的整左逆。反之，若 $X$ 整且有整左逆 $R$，则 $YX$ 整，$RP$ 是其整左逆。于是 $YX$ 原始当且仅当 $X$ 原始。 [Lean 源码 · 用整左逆在两个方向合成所需左逆](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=50#L47)

### L52 isPrimitiveMatrix_iff_mem_intGL

可逆方阵 $k$ 原始，当且仅当矩阵与一个整左逆都整。左逆因 $k$ 可逆只能是 $k^{-1}$，这正是 $k\in\operatorname{GL}_n(\mathcal O)$ 的条件。 [Lean 源码 · 用方阵的整左逆条件识别整可逆群](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=53#L52)

### L56 isPrimitiveMatrix_firstCols

若 $k$ 为整可逆矩阵，则 $Y_k,P_k$ 都整，且 L41 给 $P_kY_k=I$，所以 $Y_k$ 原始。 [Lean 源码 · 用逆的首行块提供整左逆](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=57#L55)

### L60 exists_invLastRows_iff_transpose

对整可逆 $k$，$X_k^{\mathsf T}$ 是 $(k^{-1})^{\mathsf T}$ 在交换两组顺序后选出的首列。取逆转置保持整可逆群，且再取一次恢复 $k$，因此两种表示存在性等价。 [Lean 源码 · 沿逆转置对合换首列与末行](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=62#L59)

### L64 det_fromRows_invLastRows

把行矩阵 $s,X_k$ 堆叠并按 $e$ 排成方阵，记作 $B=[s;X_k]_e$。观察 $Bk$ 在索引分块下的矩阵。上左块为 $sY_k$，上右块是 $s$ 乘 $k$ 的末列块。下侧来自 $k^{-1}k$ 的末行，故为 $(0,I)$。块上三角矩阵的行列式是对角块行列式之积，因此 $\det B\det k=\det(sY_k)$。 [Lean 源码 · 计算堆叠方阵乘 $k$ 后的块上三角行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=69#L64)

### L72 invLastRows_mul_firstCols

$X_kY_k$ 是 $k^{-1}k$ 的末行与首列组成的非对角块，因两个索引组不交，故为零矩阵。 [Lean 源码 · 读取逆矩阵乘积中的非对角块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=72#L71)

### L76 firstCols_mul_invFirstRows

若 $X_kY=0$，用索引分块写 $k^{-1}Y$，它的首块为 $P_kY$，末块为零。再乘 $k$ 得 $Y=Y_k(P_kY)$。 [Lean 源码 · 将位于 $X_k$ 核中的列展开到首列块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=78#L76)

### L80 exists_firstCols_eq_mul

给定首组与末组的整可逆矩阵 $g,f$。令 $j=k\operatorname{diag}(g,f^{-1})$，其中块索引按 $e$ 排列。$j$ 整可逆，首列块为 $Y_kg$。从 $j^{-1}=\operatorname{diag}(g^{-1},f)k^{-1}$ 得逆的末行块为 $fX_k$。行列式的乘法性给 $\det j\det f=\det k\det g$。 [Lean 源码 · 用一个整块对角矩阵同时调整首列和末行](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=83#L80)

### L95 IsValuationPair.exists_firstCols_iff

若 $Y$ 是整可逆矩阵的首列块，L56 给其原始性。反过来，设 $Y$ 原始。赋值对的 Hermite 型给 $Y=Y_kD$，其中 $k$ 整可逆，$D$ 为首组大小的方阵。$Y_k$ 原始，故由 L47，$D$ 原始，于是 $D$ 本身整可逆。用 L80 把 $D$ 吸收进首列块，得到以 $Y$ 为首列块的整可逆矩阵。 [数学证明 · 赋值对上的块 Hermite 型](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l58-isvaluationpairhermite) · [Lean 源码 · 将原始的方阵因子吸收到整基中](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=97#L93)

### L101 IsPartner.lift_of_reduction

设 $\pi:\mathcal O\to R$ 满射且反映单位，$\chi'$ 在整单位上通过 $\pi$ 给出。给定 $R$ 上的伴随数据，并把函数提升为在整矩阵上取约化值、其余处取零的函数。

若提升后的列函数在整矩阵 $Y$ 非零，则 $\pi(Y)$ 是 $R$ 上某可逆矩阵的首列块。保留 $Y$ 作为首列，对余下矩阵项任选整提升，得到方阵 $J$。它的约化可逆，且 $\pi$ 反映单位，所以 $\det J$ 为整单位，$J$ 整可逆。这样保留了指定的首列。对行函数，先用 L60 转置并改成首列问题，完成提升后再取逆转置。最后对任一整可逆 $k$，约化与取块、求逆、行列式都交换。把 $R$ 上的伴随关系用于 $\pi(k)$，并用 $\chi'$ 的约化关系，就得到提升后的等式。 [数学证明 · 环映射反映方阵可逆性](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l155-isunit_of_mapmatrix) · [Lean 源码 · 保留指定整列完成基，再将配对等式沿约化拉回](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=112#L101)

### L118 IsPartner.left_mul

设 $g$ 是末组上的整可逆元。如果 $x=X_k$，用 L80 保持首列并以 $g$ 调整末行，得到 $X_j=gx$、$Y_j=Y_k$ 及 $\det j=\det k/\det g$。伴随关系给 $\chi(\det g)\Phi(gx)=\Phi(x)$。若 $x$ 不能写成任何整可逆矩阵的末行块，那么 $gx$ 也不能，因为可用 $g^{-1}$ 反向调整。此时两边由支撑条件都为零。 [Lean 源码 · 调整末行块并用行列式角色得到协变关系](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=119#L116)

### L121 IsPartner.right_mul

设 $g$ 是首组上的整可逆元。若 $y=Y_k$，L80 保持逆的末行块，并把首列改为 $yg$。新整基的行列式是原行列式乘 $\det g$，而两整基对应的 $\Phi$ 值相同。由 $\chi(\det k)$ 为非零，消去该因子得 $\Psi(yg)\chi(\det g)=\Psi(y)$。在可补全首列块的外部，两边支撑同时为空，因为可用 $g^{-1}$ 反向调整。 [Lean 源码 · 固定末行块、调整首列并消去原角色](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=123#L121)
