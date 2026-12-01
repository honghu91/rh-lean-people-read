# 开胞腔截面的定义、可微性与范数

令 $n=o+1$，$F=(e_0,\ldots,e_{o-1},z)$，$F'=(e_0^*,\ldots,e_{o-1}^*,x_{k_0})$。$F,F'$ 的列在 Euclidean 度量下合起来正交归一。本节先构造截面矩阵，再控制它对框架配对矩阵的局部变化。 [截面使用的框架与补框架](#l44-sectionframe "从这组定义或引理的第一条中文小节开始")

### L18 invCorner

对 $n$ 阶矩阵 $Z$，记 $\xi(Z)=(Z^{-1})_{oo}$ 为逆矩阵的右下角。后续在 $Z$ 可逆的区域使用这个坐标。 [Lean 源码 · 读取逆矩阵末坐标](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=18#L16)

### L22 Shape.openCell

开胞腔 $\Omega$ 由满足 $\det Z\ne0$ 且 $|\xi(Z)|<1$ 的矩阵组成。 [Lean 源码 · 给出开胞腔的两个条件](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=22#L20)

### L26 cornerDefect

定义 $\delta(Z)=1-|\xi(Z)|^2$。在 $\Omega$ 上严格为正，用来确定截面的末列尺度。 [Lean 源码 · 定义末坐标的正性余量](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=26#L24)

### L30 IsBoundedInCell

条件 $\mathrm{IsBoundedInCell}(Z,P)$ 表示 $Z\in\Omega$，且 $\|Z^{-1}\|,\|Z\|,\delta(Z)^{-1/2}$ 都至多为 $P$。 [Lean 源码 · 给出胞腔内的三个统一界](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=30#L28)

### L33 diagLast

记 $D(t)=\operatorname{diag}(1,\ldots,1,t)$，它只缩放第 $o$ 个框架坐标。 [Lean 源码 · 构造末坐标的对角缩放](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=33#L32)

### L39 sectionCoeff

写 $P_o=\mathbf e_o\mathbf e_o^*$ 为末坐标投影。截面系数是矩阵

$$
Y(Z,W)=-P_o-\tfrac12(I-P_o)W^{-1}P_o Z^{-1}(I+P_o).
$$

这就是代入 $D(0)=I-P_o$、$I-D(1/2)=P_o/2$ 后的公式。实际截面取 $W=Z^*$，同时保留独立 $W$ 可用于复微分估计。 [Lean 源码 · 定义截面在原框架上的系数](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=40#L35)

### L44 sectionFrame

令 $s=\sqrt{1-\xi(Z)\xi(W)}$，取主平方根，定义 $S(Z,W)=(FY(Z,W)+F'D(s))Z$。这个矩阵的列将成为截面作用在 $F$ 上的像。若 $Z\in\Omega$ 且 $W=Z^*$，则 $s=\sqrt{\delta(Z)}$。 [Lean 源码 · 用原框架和补框架组成截面列](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=44#L42)

### L48 sectionMatrix

截面矩阵在 $F$ 上取值 $S=S(Z,W)$，在 $F'$ 上取值 $(FW^{-1}-SY(W,Z))D(s^{-1})$，并在它们的 Euclidean 正交补上取恒等。用投影写成

$$
I-FF^*-F'(F')^*+SF^*
+ (FW^{-1}-SY(W,Z))D(s^{-1})(F')^*.
$$

[Lean 源码 · 将截面三个分块拼成全矩阵](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=49#L46)

### L57 gramDiscReal_eq

当 $\det Z\ne0$，用伴随矩阵公式得到 $\xi(Z)=D_o(Z)/\det Z$，其中 $D_o$ 是删去末行末列的主子式。因此

$$
\mathfrak g(Z)=|\det Z|^2-|D_o(Z)|^2=|\det Z|^2\delta(Z).
$$

[Lean 源码 · 以伴随矩阵读出逆矩阵的右下角](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=58#L57)

### L60 mem_openCell_iff

若 $\det Z=0$，则 $\mathfrak g(Z)=-|D_o(Z)|^2\le0$。若 $\det Z\ne0$，上式说明 $\mathfrak g(Z)>0$ 当且仅当 $\delta(Z)>0$，也就是 $|\xi(Z)|<1$。所以 $Z\in\Omega$ 当且仅当 $\mathfrak g(Z)>0$。 [Lean 源码 · 分可逆与不可逆两种情形](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=61#L60)

### L63 continuous_gramDiscReal

$\mathfrak g(Z)$ 是两个连续的行列式模平方之差，故在所有矩阵上连续。 [Lean 源码 · 用行列式和模平方的连续性](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=64#L63)

### L67 isOpen_openCell

由上面的等价，$\Omega=\mathfrak g^{-1}((0,\infty))$。连续函数的开集原像开，所以 $\Omega$ 开。 [Lean 源码 · 将开胞腔表示成正实轴的原像](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=68#L66)

### L72 differentiableAt_sectionMatrix_uncurry

若 $Z,W\in\Omega$，则两者可逆且 $|\xi(Z)\xi(W)|<1$。所以 $1-\xi(Z)\xi(W)$ 在右半平面，主平方根在此全纯且非零。矩阵取逆在可逆矩阵开集全纯。于是将 $Z,W$ 作为两个独立复变量时，截面矩阵中的取逆、开平方、乘法及加法都是全纯操作，得到联合复可微性。 [Lean 源码 · 用独立复变量和主平方根的全纯区域](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=79#L72)

### L81 cornerDefect_pos

若 $|\xi(Z)|<1$，则 $|\xi(Z)|^2<1$，故 $\delta(Z)>0$。 [Lean 源码 · 由开胞腔条件得到正性](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source#L81)

### L83 sqrt_eq_sqrt_cornerDefect

若 $Z\in\Omega$，则 $Z$ 可逆，且 $\xi(Z^*)=\overline{\xi(Z)}$。因此 $1-\xi(Z)\xi(Z^*)=\delta(Z)$ 是正实数，它的主复平方根等于正实平方根。 [Lean 源码 · 在共轭对上把复平方根换成实平方根](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=84#L83)

### L89 differentiableAt_sectionMatrix

将联合复可微性视作实可微性，再与实线性映射 $Z\mapsto(Z,Z^*)$ 复合。由链式法则，实际截面的矩阵作为 $Z$ 的函数实可微。 [Lean 源码 · 将复化矩阵限制到共轭对](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=91#L86)

### L96 norm_sectionMatrix_le

设 $\epsilon>0$、$P\ge8$，且 $Z_0$ 的半径 $\epsilon$ 邻域中的所有矩阵都满足 $\mathrm{IsBoundedInCell}(\,\cdot\,,P)$。对乘积球内的 $(Z,W)$，其中 $Z$ 距 $Z_0$ 小于 $\epsilon$，$W$ 距 $Z_0^*$ 小于 $\epsilon$，有 $W^*$ 位于同一个原邻域。因此 $W$ 的范数、逆范数和末坐标余量也受 $P$ 控制。对于复化平方根，

$$
|1-\xi(Z)\xi(W)|\ge 1-|\xi(Z)|
=\frac{\delta(Z)}{1+|\xi(Z)|}\ge \frac{1}{2P^2}.
$$

于是 $|s|\le2$ 且 $|s^{-1}|\le2P$。由截面系数公式，分数前后的投影与对角因子给出 $\|Y(Z,W)\|,\|Y(W,Z)\|\le1+P^2$。因 $F,F'$ 均为等距嵌入，$\|S(Z,W)\|\le(P^2+3)P\le2P^3$，而 $\|(F W^{-1}-S Y(W,Z))D(s^{-1})\|\le(P+2P^3(1+P^2))2P\le10P^6$。正交补上的投影范数至多为一，故复化截面矩阵的算子范数至多为 $1+2P^3+10P^6\le P^{12}$。特别地，$\|\mathrm{sectionMatrix}(Z_0)\|\le P^{12}$。 [Lean 源码 · 在乘积球内控制复平方根、逆矩阵与截面各块](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=111#L94)

复化截面在乘积球全纯且范数有界。乘积范数取两个分量的最大值，$Z\mapsto(Z,Z^*)$ 对差的范数保持。应用全纯有界函数的 Lipschitz 估计，再限制到这一共轭对，得到

$$
\|\mathrm{sectionMatrix}(Z)-\mathrm{sectionMatrix}(Z_0)\|
\le (2P^{12}/\epsilon)\|Z-Z_0\| .
$$

在中心点取导数即得 $\|d\,\mathrm{sectionMatrix}(Z_0)\|\le2P^{12}/\epsilon$。 [引用引理 · 全纯有界函数的局部 Lipschitz 界](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l87-norm_sub_le_of_holomorphic_bdd) · [Lean 源码 · 将邻域上的估计传给实导数](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=114#L112)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=114#L96)
