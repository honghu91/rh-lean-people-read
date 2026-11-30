# 标准双曲空间的无穷与有限标架

### L14 hypSigns

在指标集的两份副本上，第一份标记 $+1$，第二份标记 $-1$。指标集的基数为 $|p|$，所以这给出 $|p|$ 个双曲平面的标准符号。 [Lean 源码 · 定义两个符号块](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=14#L13)

### L23 hypSpace

取有理型 $J=\begin{pmatrix}0&I\\ I&0\end{pmatrix}$。每个无穷位选同一标架

$$
X_v=2^{-1/2}\begin{pmatrix}I&-I\\ I&I\end{pmatrix}.
$$

它的逆为其伴随，同时 $X_v^*JX_v=\operatorname{diag}(I,-I)$。有限处取整阿代尔 $c,\eta$，满足 $c\bar c=-1$、$\eta+\bar\eta=1$。把每个标量块理解为该标量乘 $I$，定义

$$
X_f=\begin{pmatrix}1&-c\\ \eta&c\bar\eta\end{pmatrix},
\qquad
X_f^{-1}=\begin{pmatrix}\bar\eta&1\\ \bar c\eta&-\bar c\end{pmatrix}.
$$

上面两个矩阵相乘为单位矩阵。计算 $X_f^*JX_f$ 时，两个交叉项都抵消，对角块分别为 $\eta+\bar\eta=1$ 和 $-c\bar c(\eta+\bar\eta)=1$。因此有限型为单位矩阵。无穷和有限标架合在一起给出所需空间。 [范数为负一的整有限伊代尔](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l180-weilnormnegone) · [范数等式](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l186-star_normnegone_mul_self) · [迹一元的有限整性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l49-traceoneadele_mem) · [迹一等式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l52-traceoneadele_add_star) · [Lean 源码 · 写出两处的标架及其逆并检查 Gram 等式](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=28#L20)

### L30 signs_comp_refl

沿指标集的恒等双射拉回符号函数，逐指标仍得到同一个符号。 [Lean 源码 · 恒等重排的符号不变](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source#L30)

### L34 IsOrthoIntegral

对阿代尔矩阵 $A$，条件要求各无穷位的列正交归一，即 $A_v^*A_v=I$，且有限分量逐项属于整阿代尔环。 [Lean 源码 · 定义无穷正交与有限整性](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=36#L32)

### L38 isOrthoIntegral_hypSpace

标准双曲标架的无穷矩阵是酉矩阵，其逆也酉。有限矩阵及其逆的明式仅由 $0,1,c,\eta$ 及其共轭经环运算构成。由有限整环的共轭稳定性，两者逐项整。 [整有限阿代尔环在共轭下稳定](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l161-star_mem_%C3%B4) · [Lean 源码 · 对显式标架和逆矩阵检验正交整性](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=39#L38)

### L42 IsOrthoIntegral.of_stdForm

标准型在无穷位是对角项为 $\pm1$ 的矩阵，列正交归一。有限标准型是单位矩阵，逐项整。 [Lean 源码 · 展开标准型的两部分](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=43#L41)

### L46 IsOrthoIntegral.one

单位矩阵的列是标准正交基，所有有限分量是 $0$ 或 $1$，故满足正交整性。 [Lean 源码 · 验证单位矩阵的两个条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=46#L45)

### L56 IsOrthoIntegral.mul

若 $A_v^*A_v=1$、$B_v^*B_v=1$，则 $(A_vB_v)^*(A_vB_v)=B_v^*B_v=1$。有限处每个乘积项是整元乘积之和，也整。因此矩阵相乘保持该条件。 [Lean 源码 · 合并 Gram 等式并检查有限和整性](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=57#L54)

### L60 IsOrthoIntegral.block_diag

两个满足条件的矩阵作块对角直和，Gram 也作对应直和，所以为单位矩阵。有限部分由两个整块和零块组成，仍整。 [Lean 源码 · 对块对角矩阵逐块验证](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=61#L59)

### L64 IsOrthoIntegral.of_eq_submatrix_mul

从 $A$ 按单射选择若干列，仍是正交归一组，且有限整性保留。再右乘满足条件的 $C$，按乘积引理保持正交整性。用给定等式替换成 $B$ 即得。 [乘积保持正交整性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l56-isorthointegralmul) · [Lean 源码 · 选取不同的列后使用乘积引理](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=66#L63)
