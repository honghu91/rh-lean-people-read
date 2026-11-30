# 阿代尔标架与有理 Gram 矩阵

设 $E$ 为数域，涉及共轭时设 $E$ 为 CM 域。设符号函数 $s$ 取值于 $\{1,-1\}$。标准阿代尔型 $D=\operatorname{stdForm}(E,s)$ 为对角矩阵，在每个无穷位取对角线 $s$，在每个有限位取单位矩阵。记 $J_{\mathbb A}$ 为把 $J$ 的各矩阵元嵌入阿代尔所得的矩阵。 [标准型的定义](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l126-stdform)

### L15 stdForm_mul_self

对角矩阵相乘时对角元逐项相乘。无穷位的对角元平方为 $s_i^2=1$，有限位为 $1^2=1$，故 $D^2=1$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=16#L15)

### L19 stdForm_one

若每个符号都是 $1$，则 $D$ 在每个位点都是单位矩阵，即 $D=1$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L19)

### L21 isUnit_stdForm

由 $D^2=1$，$D$ 可逆，且其逆为 $D$。 [标准型平方](#l15-stdform_mul_self)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L21)

### L28 stdForm_conjTranspose

共轭转置对角矩阵只需共轭各对角元。无穷位的 $\pm1$ 是实数，有限位的 $1$ 也由共轭固定，即 $D^*=D$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L28)

### L30 conjTranspose_map_toAdele

对角嵌入 $E\hookrightarrow\mathbb A_E$ 与共轭可交换。逐项嵌入也与交换行列下标可交换，因此 $(A_{\mathbb A})^*=(A^*)_{\mathbb A}$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=31#L30)

### L33 Space.map_J

设带标架空间 $(J,X)$ 满足 $X^*J_{\mathbb A}X=D$。在两侧分别乘 $(X^{-1})^*$ 与 $X^{-1}$，得到 $J_{\mathbb A}=(X^{-1})^*DX^{-1}$。 [带标架空间的 Gram 等式](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l268-space)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=34#L33)

### L37 Space.isUnit_J

上式表明 $J_{\mathbb A}$ 是三个可逆矩阵的乘积，故其行列式是阿代尔环的单位。这个行列式是 $\det J$ 的像，因此 $\det J\ne0$。由于 $E$ 是域，$J$ 可逆。 [标架中的 $\mathbb A$ 上分解](#l33-spacemap_j)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L37)

### L39 Space.map_J_inv_mul_map_J

$J$ 已在 $E$ 上可逆。将 $J^{-1}J=1$ 逐矩阵元映入阿代尔，得到 $(J^{-1})_{\mathbb A}J_{\mathbb A}=1$。 [有理 Gram 矩阵可逆](#l37-spaceisunit_j)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=40#L39)

### L42 Space.map_J_inv

由于 $D^{-1}=D$，将 $J_{\mathbb A}=(X^{-1})^*DX^{-1}$ 的三因子倒序取逆，得到 $(J^{-1})_{\mathbb A}=XDX^*$。 [标准型平方](#l15-stdform_mul_self) · [标架中的分解](#l33-spacemap_j)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=43#L42)

### L46 Space.isHermitian_J

对 $J_{\mathbb A}=(X^{-1})^*DX^{-1}$ 取共轭转置。由 $D^*=D$ 仍得到 $J_{\mathbb A}$。共轭转置与阿代尔嵌入可交换，且嵌入逐项单射，故 $J^*=J$。 [标准型的共轭转置](#l28-stdform_conjtranspose) · [阿代尔嵌入与共轭转置](#l30-conjtranspose_map_toadele)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=47#L46)

### L49 Space.conjTranspose_J

上一引理给 $J$ 是 Hermitian 矩阵，按定义就是 $J^*=J$。 [有理 Gram 矩阵的 Hermitian 性](#l46-spaceishermitian_j)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L49)
