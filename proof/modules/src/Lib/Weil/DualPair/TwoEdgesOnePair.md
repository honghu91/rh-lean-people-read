# 将两条 Weil 表示合成一个双对

先用有理坐标描述 $\operatorname{Hom}(U,U_0)$ 上的 Weil 和 Heisenberg 作用，再计算抛物元在正次数零项上的行列式因子。之后把 $V\to V'\to V''$ 的第一条箭头用伴随翻转为 $V'\to V^-$，同第二条箭头合成 $V'\to V^-\oplus V''$ 上的数据。 [翻转坐标的 Weil 作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l45-flipcoords_map_omega)

## 有理坐标与抛物零项

### L15 x_inv_mulVec_matToVec

Hom 空间的标架沿两端的标架作 Kronecker 乘积。将矩阵 $W$ 向量化后应用逆标架，相当于在矩阵上左乘目标标架的逆、右乘源标架。结果正是 $\operatorname{homAtPoint}(W)$。 [Lean 源码 · 使用向量化与 Kronecker 乘积的公式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=17#L15) · [Hom 标架坐标的定义](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l20-spacehomatpoint)

### L29 ratCoordMatrix_onHom

在有理坐标中，若源与目标群元的矩阵分别为 $A_g$、$B_h$，则它们作用于 $W$ 的结果为 $B_hWA_g^{-1}$。向量化后，右乘 $A_g^{-1}$ 在列指标上成为其转置，左乘 $B_h$ 作用在行指标上，因此矩阵为 $B_h\otimes(A_g^{-1})^{\mathsf T}$。 [Lean 源码 · 展开 Hom 的分块标架与群作用](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=30#L29)

### L32 pairWeil_homHeisOp

Weil 作用将 Heisenberg 算子共轭为同一群元作用后的平移。把平移向量转回有理矩阵坐标，用 L29 得 $W\mapsto B_hWA_g^{-1}$。扭转是标量字符，与 Heisenberg 算子交换，所以带扭转的 Weil 作用仍满足此公式。 [Lean 源码 · 应用 Weil 对 Heisenberg 的共轭关系](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=34#L32)

### L36 det_ratCoordMatrix

有理坐标由标架共轭得到，而共轭前后的行列式相同，所以 $\det A_g=\det g$。 [Lean 源码 · 用可逆矩阵共轭的行列式公式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source#L36)

### L38 det_eq_one_of_hasDegreeGe_one

若 $A_g-I$ 只含严格提高权重的条目，按权重分块以后，$A_g$ 是块单位上三角，行列式为 $1$。由 L36，群元原坐标的行列式也为 $1$。 [Lean 源码 · 把升次数条件写成分块单位上三角](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=40#L38)

### L42 det_inclX

正定块嵌入在有理坐标中是 $\operatorname{diag}(A_g,I)$ 的重排，所以行列式仍为 $\det g$。 [Lean 源码 · 代入正定块嵌入的矩阵公式并取行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=43#L42)

### L47 kAdelic_mul_submatrix

设各向同性框架 $k$ 就是正权重坐标的包含矩阵，并设 $B$ 的每列只支撑在正权重坐标上。取正权重的行再乘 $k$ 会恢复 $B$。把这两步改写到标架坐标，得到 $k_{\mathbb A}B_{\mathrm{pos}}=x^{-1}B$。 [Lean 源码 · 先恢复只含正权重行的矩阵再乘逆标架](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=49#L47)

### L51 kAdelic_mulVec

把只支撑在正权重坐标的向量 $y$ 视作一列矩阵，对它用 L47。得到 $k_{\mathbb A}y_{\mathrm{pos}}=x^{-1}y$。 [Lean 源码 · 从矩阵公式提取唯一一列](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=52#L51)

### L54 actsOnFrame_submatrix_ratCoordMatrix

若 $A_g$ 的正权重列在非正权重行上为零，它保持正权重子空间。将这些列限制到正权重行，得到作用矩阵 $A_+$。用 L47 换到标架坐标即得 $gk_{\mathbb A}=k_{\mathbb A}A_+$。 [Lean 源码 · 用正权重子矩阵给出框架上的作用](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=56#L54)

### L58 zeroTerm_omega_of_inclMatrix

设 $A_g-C$ 在正权重列上为零，$C-I$ 按源权重 $\min(0,\mathrm{wt})$ 到目标权重 $\mathrm{wt}$ 严格升次数，且 $\det C=u$ 是范数一的 idèle。正权重列的非正权重条目在 $C$ 中为零，所以 $A_g$ 保持框架 $k$，且作用矩阵 $A_+$ 同 $C$ 的正权重对角块相等。$C$ 的非正权重对角块按权重分块后为单位上三角，行列式为 $1$。对这个两块三角矩阵取行列式，得到 $\det A_+=\det C=u$。

再设 $A_g i-iA_{g_0}$ 的各列只支撑在正权重坐标上，其中 $i$ 是剩余空间的框架。由 L47，在标架坐标中这份差只沿 $k$，所以 $g$ 在剩余空间上的诱导作用就是 $g_0$。抛物零项公式给出因子 $\upsilon(u)^{-1}|u|_{\mathbb A}^{1/2}$。范数一的 $u$ 满足 $|u|_{\mathbb A}=1$，于是

$$
D.\operatorname{zeroTerm}(\omega(g)f)
=\upsilon(u)^{-1}\,\omega_0(g_0)D.\operatorname{zeroTerm}(f).
$$

[Lean 源码 · 计算正权重对角块的行列式并比较剩余作用](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=68#L58) · [抛物元在零项上的作用](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l100-spacesplittingzeroterm_omega)

## 合并两条箭头

### L83 flipSum

先取 $V$ 的反号空间 $V^-$，再和 $V''$ 作正交直和。反号空间使用负 Gram 矩阵与相应缩放的标架。 [Lean 源码 · 定义反号空间与目标空间的正交直和](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=83#L81) · [反号空间及其标架](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l60-flipspace)

### L87 arrowProduct

先将 $f$ 沿翻转坐标拉回为 $V'\to V^-$ 上的数据。再与 $V'\to V''$ 上的 $f'$ 做直和外积，得到 $V'\to V^-\oplus V''$ 上的数据。翻转是有界线性映射，外积是有界双线性映射，因此合成仍为有界双线性映射。 [Lean 源码 · 用翻转再外积构造数据的双线性乘法](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=88#L85)

### L93 tripleWeil

设 $\dim V=n_1,\dim V'=n_2,\dim V''=n_3$，$a_n=a\upsilon^{\lfloor n/2\rfloor}$，$b_n=b\upsilon^{\lfloor n/2\rfloor}$。对三元组 $(g_1,g_2,g_3)$，在合并的 Hom 空间施加源群元 $g_2$ 与目标群元 $g_1^-\oplus g_3$ 的 Weil 作用，然后乘以字符值

$$
\frac{a_{n_1}(\det g_2)}{a_{n_2}(\det g_1)}
\frac{b_{n_2}(\det g_3)}{b_{n_3}(\det g_2)}
\frac{\upsilon(\det g_1)^{n_2}}{\upsilon(\det g_2)^{n_1}}.
$$

前两个比值来自两条原箭头的扭转，最后一个来自第一条箭头的翻转。 [Lean 源码 · 记录两种秩扭转与伴随翻转的行列式字符](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=95#L90)

### L99 arrowTensor

将 L87 限制到两边的有限数据空间。由张量积的泛性质，把双线性映射化为从有限数据的代数张量积到合并数据空间的线性映射。 [Lean 源码 · 用张量积的泛性质延拓外积](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=100#L97)

### L104 liftWeilFin

在一对有限阿代尔酉群上，使用有限数据的 Weil 作用，并在两端用对应秩的字符 $a_n$ 扭转。 [Lean 源码 · 定义带秩扭转的有限 Weil 作用](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=104#L102)

### L108 ratCoordMatrix_flipSpace

群同构 $g\mapsto g^-$ 的底层阿代尔矩阵是原矩阵。$V^-$ 的标架由 $x$ 乘一个标量得到，共轭矩阵时左右标量抵消。因此它在反号空间中的有理坐标矩阵仍为 $xgx^{-1}$。 [Lean 源码 · 在有理坐标共轭中消去标架标量](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=109#L108)

### L112 theta_arrowProduct

合并空间的标架是两个目标标架的直和。因此对 L87 的外积取 $\theta$，按直和公式拆成两个 $\theta$ 值的积。对第一项，在所有群元取单位时使用反号空间的 Theta 翻转恒等式，得到一个与输入无关的非零系数 $z$。故

$$
\theta(\operatorname{arrowProduct}(f,f'))
=z\,\theta_{V,V'}(f)\,\theta_{V',V''}(f').
$$

[Lean 源码 · 对目标直和拆分 Theta 泛函并应用翻转](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=115#L111) · [Theta 翻转的非零比例常数](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l68-exists_pairtheta_flip)

### L117 homHeisOp_arrowProduct

若两条原箭头的平移矩阵为 $W,W'$，则合并空间的平移矩阵由 $W^\sharp,W'$ 按行上下拼接。第二块直接使用标架变换。第一块由翻转的公式验证。写 $u$ 为翻转 idèle，则 $x_-=\bar u x$，新第一块的标架矩阵为 $x_-^{-1}W^\sharp x'$。对它作带标准形式的缩放伴随，出现的 $u$ 与 $x_-^*$ 中的标量抵消。再用两侧标架等式，结果正是原来的 $(x')^{-1}Wx$。因此合并空间的 Heisenberg 作用按这两个参数分到两个因子。 [Lean 源码 · 逐块识别翻转后的平移坐标](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=121#L117)

### L123 finHeisOp_arrowProduct

把合并后的有限平移参数拆成两个块，把第一块转置成原来第一箭头的指标顺序，记为 $z$，第二块记为 $z'$。翻转在有限坐标将第一块送成 $c\bar z$，其中 $\bar c c=-1$，第二块保持 $z'$。不带标量的 Heisenberg 平移因此分到这两个参数。

记有限平移归一化使用的半特征标为 $\operatorname{sc}$。它在合并参数上的取值分解成 $\operatorname{sc}(z)\operatorname{sc}(z')$。由于 $(c\bar z)^*(c\bar z)=-z^*z$，有 $\operatorname{sc}(c\bar z)=\operatorname{sc}(z)^{-1}$。与两边的归一化平移相比，合并作用须乘上 $\operatorname{sc}(z)^2$。 [Lean 源码 · 翻转有限坐标并比较三个半特征标因子](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=128#L123) · [有限半特征标的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l70-semichar)

### L130 arrowProduct_vacElem

翻转坐标保持真空，直和外积把两份真空变成直和空间的真空。因此 L87 作用于两份真空时得到合并空间的真空。 [Lean 源码 · 对翻转和外积分别使用真空公式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=131#L130)

### L133 arrowProduct_twistedPairWeil

先对两份数据分别作用带秩扭转的 Weil 算子。翻转第一份时，Weil 作用交换两个群元，并引入 L93 的最后一个字符比。外积使两边的作用合成为 $g_2$ 在源端、$g_1^-\oplus g_3$ 在目标端的 Weil 算子。原两份扭转保留并相乘，得到 L93 的全部因子。 [Lean 源码 · 合并翻转乘子、两个原扭转及直和 Weil 作用](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=135#L133)

### L137 leftInverse_arrowTensor

令 $t=\sum_i f_i\otimes f_i'$，并假设其合并数据为零。沿两个块任意取 Heisenberg 平移，再在原点取 $\theta$。第一块的坐标翻转是双射，所以可让原第一份数据在任意 $x$ 处求值，第二份可在任意 $y$ 处求值。由 L112，这些合并评价等于

$$
z\sum_i f_i(x)f_i'(y).
$$

因合并数据为零且 $z\ne0$，这个和对所有 $x,y$ 都为零。固定 $x$，由第二因子的逐点求值分离向量，得 $\sum_i f_i(x)f_i'=0$。将张量按第二因子有限维张成空间的一组基重新展开。每个基向量的第一因子系数在所有 $x$ 处都为零，故系数全为零，从而 $t=0$。因此张量映射单射，所选左逆与它复合为恒等。 [分离族检测张量为零](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l11-tensor_eq_zero_of_separating) · [Lean 源码 · 用分离向量的 Heisenberg 评价检验张量核为零](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=143#L137)

### L145 range_arrowTensor

两边的有限数据空间均由真空的有限 Heisenberg 平移张成。L123、L130 说明，合并两个生成元得到合并真空的一个有限平移乘以非零标量。反过来，任意合并平移参数都可拆成两个块。第一块的转置、共轭与乘单位 $c$ 都可逆，所以任意合并生成元都能以这一方式得到。两边取线性张成，得到张量映射的像恰为合并空间的有限数据。 [Lean 源码 · 两向比较有限生成元的张成](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=149#L145) · [有限数据空间的生成定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l18-spacefinitepart)

### L151 arrowTensor_map_liftWeilFin

对纯张量，先在两份有限数据上作用群元，再合并，等于 L133 对三份群元的阿基米德分量都取单位的情形。两种运算对张量线性，所以该等式延伸到任意有限数据张量。 [Lean 源码 · 对纯张量使用 Weil 等变性，再线性延拓](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=153#L151)

### L155 theta_tripleWeil_rat_mul

对有理点 $\gamma$、$\delta$ 分别左乘第一、第二个群坐标。根据 L108，$\gamma^-$ 在反号空间中仍有逐项有理的坐标矩阵，所以 $\gamma^-\oplus1$ 是直和目标的有理点，$\delta$ 是合并 Hom 的源有理点。L93 的扭转字符在这些有理行列式上为 $1$。应用双对 Theta 核的两侧有理不变性，得到 $\theta(\operatorname{tripleWeil}(\gamma g_1,\delta g_2,g_3)f)$ 与原值相同。 [Lean 源码 · 将有理平移送入合并双对的 Theta 不变性](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=158#L155)
