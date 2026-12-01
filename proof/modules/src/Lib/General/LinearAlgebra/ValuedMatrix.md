# 矩阵多项式、惯性定律和赋值界

### L14 star_aeval

逐项对 $q(x)=\sum_j a_jx^j$ 取对合，得到 $\sum_j(\operatorname{star}x)^j\operatorname{star}(a_j)$，系数指其在 $A$ 中的像。对合和代数标量相容，标量的像居中，可把它们移到左侧，得到右侧的多项式求值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=16#L14)

### L18 map_aeval_matrix

按 Horner 形式归纳。常数项求值是标量矩阵，逐项映射后是对应像系数的标量矩阵。乘 $X$ 及加常数的步骤由矩阵映射保持乘法和加法得到。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=19#L18)

### L21 twistedNorm_map_eq_prod

对 $p$ 归纳。$p=0$ 时两边都是空积 $1$。展开 `twistedNorm` 的递推，幂次迭代把原来各映射因子的指数平移一位，并补上指数 $0$ 的 $z$。用 `prod_range_succ'` 得所写的乘积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=22#L21)

### L24 aeval_semiconj

对 $q$ 用 Horner 归纳。标量矩阵在 $c$ 的两侧分别给同一个标量作用。含 $X$ 的步骤用 $cx=yc$、乘法结合律和归纳假设把每次乘 $x$ 移过 $c$，成为左乘 $y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=25#L24)

### L27 commute_conjTranspose_aeval

$X$ 正规给 $X^\dagger X=XX^\dagger$。先用多项式求值保持半共轭，得 $X^\dagger$ 与 $w(X)$ 交换。再取共轭转置，得 $w(X)^\dagger$ 与 $X$ 交换。再次应用该引理，得它与 $z(X)$ 交换。 [多项式求值保持半共轭](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l24-aeval_semiconj) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=29#L27)

### L31 charpoly_dvd_charpoly_aeval_comp

在 $R[X]$ 上扩张矩阵。多项式差的整除 `sub_dvd_eval_sub`，经对矩阵求值，给 $XI-Y$ 整除 $q(X)I-q(Y)$。这里标量矩阵由 $R[X]$ 的代数结构给出，系数变换和求值的相容性用 L18。取行列式保留整除。两边行列式按 `eval_charpoly` 分别是 $\chi_Y(X)$ 与 $\chi_{q(Y)}(q(X))$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=33#L31)

### L37 isUnit_aeval_iff_isCoprime

若 $q(Y)$ 可逆，则 $F=\chi_{q(Y)}$ 的常数项是带符号的行列式，因而是单位。由 $F=F(0)+X\,\operatorname{divX}(F)$，代入 $q$ 得 $F(q)$ 与 $q$ 互素。再由 L31，$\chi_Y$ 与 $q$ 也互素。反过来，对 $\chi_Y,q$ 的 Bézout 等式在 $Y$ 处求值。由 Cayley–Hamilton 消掉 $\chi_Y(Y)$，余下的式子给 $q(Y)$ 的一个逆。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=40#L37)

### L45 exists_gl_map_eq_of_fixed

设 $\psi$ 为单射环同态，且 $\sigma$ 的每个固定点都在 $\psi$ 的像中。对逐项固定的可逆矩阵 $g$，为其矩阵元选取原像，组成 $N$。映射保持逆，所以 $g^{-1}$ 也逐项固定，由同样办法得原像矩阵 $M$。对 $NM$ 应用 $\psi$ 得 $gg^{-1}=1$，由单射性得 $NM=1$。用 `mkOfMulEqOne` 得到系数环 $R$ 上的可逆矩阵，其像逐项等于原矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=49#L45)

### L51 twistedNorm_diagGL

对 $p$ 归纳。映射、乘法、乘法单位在对角矩阵上都按对角项计算。指数从 $p$ 到 $p+1$ 时，`twistedNorm_succ'` 与 `prod_range_succ'` 对应同一组迭代因子，因此得到第 $i$ 个对角元的所写乘积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=53#L51)

### L58 isConj_diagonal_of_isRoot_charpoly

由 `hasEigenvalue_iff_isRoot_charpoly` 对每个特征根 $x_i$ 取非零特征向量 $v_i$。根彼此不同，`eigenvectors_linearIndependent'` 使这些向量线性无关。以它们作列的方阵 $P$ 因而可逆。逐列用 $gv_i=x_i v_i$，得 $P\operatorname{diag}(x)=gP$，即所需共轭。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=63#L58)

### L67 sylvester_law_of_inertia

写 $S,T$ 为两符号矩阵，$T^2=1$。由 $h^\dagger S h=T$，
$$
h^\dagger h+1=h^\dagger(h+S h T).
$$
左侧正定，故其行列式非零。右侧第二因子的 $(i,j)$ 项是 $(1+s_i t_j)h_{ij}$，当符号不等时为零。若不存在所求置换，则任一置换在某个 $j$ 处有 $s_{\tau(j)}\ne t_j$，相应行列式展开的每一项都有一个零因子。于是 $\det(h+S h T)=0$，按乘积公式与左侧的行列式非零矛盾。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=73#L67)

### L77 v_matrix_mul_le

展开为有限和 $\sum_j A_{aj}B_{jb}$。乘法性和两项界给每个乘积的赋值至多 $cd$，再由赋值对有限和的非阿基米德不等式取同一界。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=78#L77)

### L82 mem_intGL_iff_det

若矩阵来自赋值环上的一般线性群，矩阵元在赋值环内，且行列式是该环的单位，其赋值为 $1$。反过来，用第一个条件把矩阵元看成赋值环元素。行列式与嵌入相容。赋值为 $1$ 正是该行列式为单位的判据。于是用 `GeneralLinearGroup.mk''` 取赋值环上的可逆矩阵，它映回 $g$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean&view=source&end=86#L82)
