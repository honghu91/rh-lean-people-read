# 填表的权界、评价向量与 Fischer 范数

每个标准填表给出子式乘积。其权记录各行出现的次数。对一组行计数，能识别取得权界等号的填表。相应的评价公式用于计算 Weyl 核的 Gram 矩阵。 [标准填表基及 Schur 的展开公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l148-sum_schur_smul_nablabasis)

### L18 tableau_col_injective

若某列的两个位置选择同一行，该列的子式有两行相等，成为零多项式。于是整个填表的子式乘积也为零。但在整数系数环上，标准基元线性无关，故每个基元非零。因此每个填表列中的行指标互异。 [标准子式积的线性无关性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l42-linearindependent_nablabasis) · [Lean 源码 · 用基元非零排除子式的重复行](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=20#L18)

### L25 sum_tableauWeight

对位点 $\tau$ 的全部行出现次数求和，相当于给填表的每个位置计数一次。高度 $h$ 的每列有 $h$ 个位置，共有 $\kappa_\tau(h)$ 列，因此总数为 $\sum_{h<n_\tau}h\kappa_\tau(h)$。 [Lean 源码 · 对行计数和填表位置交换求和](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=26#L22)

### L31 sum_tableauWeight_le

取行子集 $A$。一列高度为 $h$ 时，由 L18，其中属 $A$ 的条目至多为 $\min(h,|A|)$。在各列求和，右侧等于 $\sum_{j<|A|}\lambda_\tau(j)$，因为每列正对其中 $j<h$ 的位置贡献一次。

若总和取得等号，各列的非负差额之和为零，所以每列都达到自己的上界。特别地，高度不超过 $|A|$ 的列达到上界 $h$，其所有条目都在 $A$ 内。 [Lean 源码 · 给每列计数取最小值上界并检查等号](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=38#L28)

### L41 PolyRep.eval_rowSubst

先把多项式 $f$ 的行变量代为 $ZY$，再在给定阵列 $y$ 求值，结果是 $f(Zy)$。同一个有限线性组合可放在求值前或求值后，因为代数同态保持和与乘积。 [Lean 源码 · 将行变量代换与多项式求值复合](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=42#L40)

### L47 schur_mulVec_weylEval

设源秩与目标秩满足适配条件。将 Schur 矩阵每一行的基展开在 $y$ 处求值。等式的一侧是新评价向量 $\operatorname{ev}_{Zy}$ 的该坐标，另一侧是 $S_\kappa(Z)\operatorname{ev}_y$ 的该坐标乘以公共因子 $D(y)=\prod_\tau\det(y_\tau)^{d_\tau}$，其中 $y_\tau$ 取该位点的源秩方块，$d_\tau$ 是相应的附加行列式指数。逐坐标合并，得 $D(y)S_\kappa(Z)\operatorname{ev}_y=\operatorname{ev}_{Zy}$。 [Schur 基展开](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l148-sum_schur_smul_nablabasis) · [秩的适配条件](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l130-fitsranks) · [Lean 源码 · 对矩形 Schur 基展开逐项求值](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=50#L44)

### L52 schur_mulVec_weylEval_of_detExp_zero

若全部附加指数 $d_\tau$ 为零，L47 的公共行列式因子为 $1$。因此 Schur 矩阵直接把评价向量 $\operatorname{ev}_y$ 送到 $\operatorname{ev}_{Zy}$。 [Lean 源码 · 消去所有零指数的行列式因子](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=54#L52)

### L56 weylKernel_mem_nablaFam

Weyl 核 $K(X,y)$ 来自对最高权子式乘积的一次有色行代换。该乘积有图形权的半不变性，而有色行代换保持此权。因此 $X\mapsto K(X,y)$ 属于同一半不变模。 [填表子式积的半不变性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l25-prod_tableaupoly_mem_nabla) · [保持半不变权的行代换](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l38-rowsubst_mem_nabla) · [Lean 源码 · 将 Weyl 核的半不变性归约到最高权子式及行代换](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=57#L56)

### L59 PolyRep.eval_weylKernel_permArray

若两个阵列都取同一编号的置换阵 $P$，Weyl 核所用的矩阵乘积为 $P^{\mathsf T}P=I$。最高权多项式中的每个主子式在 $I$ 上为 $1$，故核的评价是 $1$。 [Lean 源码 · 以同一置换阵代入核的两侧并识别单位矩阵](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=60#L59)

### L65 map_nablaBasis_eq_mul_weylEval

固定行编号 $e$ 与相应置换阵 $P$。对于标准基元 $b_i$，先看每个高度 $h$ 的列是否都使用了编号小于 $h$ 的行。若满足，则由 L18，该列的行恰是前 $h$ 个行指标的一个排列。于是该列子式等于 $P^{\mathsf T}X$ 的相应主子式乘以排列符号。这个符号就是该列子式在 $P$ 上的值。乘过全部列，得到多项式恒等式 $b_i(X)=b_i(P)K(X,P)$，应用线性泛函 $\phi$ 即得结论。

若有一列使用了编号在其高度范围之外的行，它的子式在 $P$ 上有零行，故 $b_i(P)=0$。假如 $\phi(b_i)\ne0$，按假设每个行次数都至少达到按 $e$ 重排的图形权。对前 $h$ 行求和，L31 给出的上界又恰是这个图形权和。因此这些行数达到等号，L31 迫使所有高度至多为 $h$ 的列都使用前 $h$ 行，与该列所选的行矛盾。故 $\phi(b_i)=0$，同样得到

$$
\phi(b_i)=\phi(K(\cdot,P))\,\operatorname{ev}_P(i).
$$

[Lean 源码 · 按列是否处在要求的行范围内分情况，并用权界等号排除坏列](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=75#L62)

### L80 schur_one_row_eq_symPowMatrix

设只有一个位点、秩大于一，正高度的列全为高度 $1$，共有 $a$ 列。每个子式只是变量第一列的一个条目，所以每个标准基元是次数 $a$ 的一个单项式。线性无关性给出不同基元对应不同单项式。反过来，任一次数 $a$ 的第一列单项式都有指定的 Borel 权，因为上三角变换将第一列乘以首个对角元。用标准基展开这个单项式，然后取它自身的单项式系数。该系数为一，所以展开中的某个基元必是这个单项式。沿给定坐标双射，得到标准填表指标与次数 $a$ 的单项式指标的双射。

Schur 矩阵第 $i$ 行展开第 $i$ 个输入单项式在行代换后的系数。通常的对称幂矩阵则把同一展开的系数放在输入指标对应的列，并用线性代换矩阵的转置来描述行变量代换。故在该指标双射下，Schur 作用是 $\operatorname{Sym}^a(Z^{\mathsf T})$ 的转置。若先将 $Z$ 乘以 $c$，每个单项式的总次数 $a$ 给出因子 $c^a$，即得带标量的等式。 [Lean 源码 · 建立单项式指标双射并比较代换矩阵的系数](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=98#L77)

### L105 hookNumber_pos

最高权多项式 $F$ 在标准置换阵列上的所有主子式均为 $1$，故 $F$ 非零。其系数为整数，系数共轭固定它。由 Fischer 配对的正性，$\langle F,F\rangle>0$，即 hook number 为正。 [Fischer 配对的正性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l67-fockpairing_star_self_pos) · [Lean 源码 · 以一个非零评价证明多项式非零，再用 Fischer 正性](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=107#L103)

### L109 hookNumber_ne_zero

L105 给出 hook number 严格为正，因此它的整数值非零。 [Lean 源码 · 从严格正性取非零结论](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source#L109)

### L112 hookNumber_le

设总盒数为 $L_0=\sum_{\tau,h}h\kappa_\tau(h)\le L$。把最高权多项式的每个行列式用置换展开。这样 $F$ 是 $M=\prod_{\tau,h}(h!)^{\kappa_\tau(h)}$ 个带符号的次数 $L_0$ 单项式的和，其中可含重复项。

在 $\langle F,F\rangle$ 的展开中，只有相同指数的两项才可能配对。每个单项式的 Fischer 平方值 $\alpha!$ 至多为 $L_0!$，因为对应的多项系数 $\binom{L_0}{\alpha}=L_0!/\alpha!$ 是正整数。另一方面，所有子式大小之和为 $L_0$，阶乘乘积 $M$ 也至多为 $L_0!$。于是

$$
\langle F,F\rangle
\le M^2 L_0!
\le (L_0!)^3
\le (L^L)^3 .
$$

最后一步可先用 $L_0!\le L!$，再以 $L^L$ 逐因子估计 $L!$。 [Lean 源码 · 展开两个子式乘积，并对配对阶乘与置换个数取界](/?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean&view=source&end=119#L111)
