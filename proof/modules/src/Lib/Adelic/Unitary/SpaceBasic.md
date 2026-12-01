# 有标架厄米空间的有理点与直和

设 $V=(J,x)$，其中 $J$ 是 $E$ 上的厄米矩阵，阿代尔矩阵 $x$ 满足 $x^*Jx=J_{\mathrm{std}}$。有理点在标准坐标中以 $x^{-1}\gamma x$ 作用，有理列向量 $y$ 的标准坐标是 $x^{-1}y$。以下给出改换坐标、直和与移动标架时的判据。 [有标架厄米空间的定义](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l268-space)

### L21 U.mem_range_sum

设 $J''=\operatorname{diag}(J,J')$。若 $J'$ 可逆，且 $g\in U(J'')$ 的第二块列与恒等矩阵相同，写 $g=\begin{pmatrix}a&0\\c&I\end{pmatrix}$。比较 $g^*J''g=J''$ 的右上块得到 $c^*J'=0$，故 $c=0$。此时 $g$ 可逆意味着 $a$ 可逆，左上块又给出 $a^*Ja=J$，所以 $g=\operatorname{diag}(a,I)$ 且 $a\in U(J)$。反向由块对角矩阵的第二块列直接得到。若 $J$ 可逆，则对第一块列同样比较交叉块，得到 $g=\operatorname{diag}(I,b)$ 的判据。 [Lean 源码 · 分块展开酉条件并用相应块可逆](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=28#L18)

### L32 G.isClosedEmbedding_sum

阿代尔酉群可闭嵌入到它的矩阵空间。对矩阵做块对角嵌入，两个对角块的投影给出连续左逆，而像由两个非对角块等于零的闭条件刻画。这一步与两个酉群各自的矩阵闭嵌入复合，给出直和群映射的闭嵌入。 [Lean 源码 · 使用取对角块的连续逆与矩阵闭嵌入](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=35#L30) · [直和群映射的矩阵公式](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l155-gmat_sum)

### L37 G.continuous_reindex

在矩阵坐标里，换指标把 $(i,j)$ 处的条目换成原来 $(e^{-1}i,e^{-1}j)$ 处的条目。每个分量都是连续的坐标投影，故矩阵映射连续。通过群上的矩阵诱导拓扑，所需群映射也连续。 [Lean 源码 · 将连续性归约到条目投影](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=38#L37)

### L40 G.continuous_neg

反转符号时，阿基米德酉条件同时将形式两边乘以 $-1$，有限处条件相同。因此对应群映射的矩阵坐标是原矩阵。由矩阵坐标的连续性得结论。 [Lean 源码 · 用群的矩阵连续性判据](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source#L40)

### L48 Space.ext

设两个同符号空间的标架都等于 $x$。它们的标架等式推出 $x^*Jx=x^*J'x$，这里把有理矩阵视为阿代尔矩阵。乘去两边的可逆因子，得到两矩阵在阿代尔中相等。$E$ 嵌入阿代尔的映射逐项单射，因此 $J=J'$，两空间相等。 [Lean 源码 · 由同一标架消去左右因子并用单射](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=49#L48)

### L51 Space.mem_Γ_iff_range

$\Gamma_V$ 的元素具有形式 $x^{-1}\gamma x$，其中 $\gamma\in U(J)(E)$，所以 $xgx^{-1}$ 的条目自然都来自 $E$。反之，若这个共轭矩阵的条目都来自 $E$，逐项取原像得到 $\gamma$。共轭坐标下的酉等式是 $\gamma^*J\gamma=J$，它可沿单射从阿代尔下降到 $E$。阿代尔矩阵可逆，故 $\gamma$ 的行列式在 $E$ 中非零，因而 $\gamma\in U(J)(E)$，并且 $g$ 是它的有理嵌入。 [Lean 源码 · 取有理原像并用酉群映射的像判据](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=54#L51)

### L58 Space.witt

设 $X,Y$ 是有左逆的列标架，且 $X^*JX=Y^*JY$。这给出从 $X$ 的列空间到 $Y$ 的列空间的等距同构。$J$ 厄米且非退化由标架等式得到。CM 共轭非平凡，故可取 $z\in E$ 使 $z-\bar z$ 非零，从而可逆。一般的 Witt 延拓引理在这些条件下给出 $g\in U(J)(E)$，满足 $gX=Y$。 [Lean 源码 · 验证厄米矩阵、非退化性和共轭差条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=59#L56) · [由逐列准反射证明的 Witt 延拓](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l118-witt_of_quasireflection_mem)

### L61 Space.ratEmbed_mulVec_vecAtPoint

在标准坐标中，先改换向量坐标再作用的结果为 $(x^{-1}\gamma x)(x^{-1}y)=x^{-1}(\gamma y)$。这等于先在有理坐标作用，再改换坐标。 [Lean 源码 · 展开嵌入与标架处向量](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=62#L61)

### L64 Space.stdForm_vecAtPoint

在 $(x^{-1}y)^*J_{\mathrm{std}}(x^{-1}z)$ 中代入 $J_{\mathrm{std}}=x^*Jx$。两侧标架矩阵消去，余下的正是 $y^*Jz$ 在阿代尔中的像。 [Lean 源码 · 移动共轭转置并代入标架等式](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=65#L64)

### L67 Space.vecAtPoint_injective

$y\mapsto x^{-1}y$ 是先逐项嵌入阿代尔，再乘以可逆矩阵。两步都单射，故复合单射。 [Lean 源码 · 合成坐标单射与可逆群作用](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=68#L67)

### L70 Space.sum_ratEmbed

在直和中，标架和有理群元都按块对角拼接。共轭分别在两个块内进行，因为非对角块都为零。因此先直和再作有理嵌入，与先分别嵌入再直和相等。 [Lean 源码 · 比较直和前后的矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=71#L70)

### L73 Space.sum_vecAtPoint

直和标架的逆是 $x_V^{-1}$ 与 $x_W^{-1}$ 的块对角和。乘向量 $(y,z)$ 后，得到 $(x_V^{-1}y,x_W^{-1}z)$。 [Lean 源码 · 用块对角矩阵乘分块列向量](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=74#L73)

### L76 Space.sum_mem_Γ

在有理坐标中，$G.\mathrm{sum}(g_V,g_W)$ 的共轭矩阵有两个对角块 $x_Vg_Vx_V^{-1}$ 与 $x_Wg_Wx_W^{-1}$。非对角块为零，故整体逐项有理等价于两个对角块分别逐项有理。分别应用 L51 即得 $\Gamma_V$ 和 $\Gamma_W$ 的两个条件。 [Lean 源码 · 用逐项有理判据拆开块矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source#L76)

### L78 Space.signedSpace_eq_reindex

在稳定无分歧的假设下，设 $V$ 的标架与符号 $s$ 的标准空间标架相同，且指标双射 $e$ 把 $s$ 送到 $t$。标准标架的每个对角元只由该坐标的符号决定。因此按 $e$ 重排即得符号 $t$ 的标准标架。再由 L48，标架相同的两个空间相等。 [Lean 源码 · 比较重排后的标准对角标架并用外延性](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=79#L78) · [符号标准空间的定义](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l203-signedspace)

### L81 Space.mem_move_Γ

将标架从 $x$ 移动到 $xa$。$g$ 在新标架下的有理坐标矩阵是 $(xa)g(xa)^{-1}=x(aga^{-1})x^{-1}$。按 L51，前者逐项有理恰好等价于 $aga^{-1}$ 属于旧标架的 $\Gamma_V$。 [Lean 源码 · 把移动标架的有理性改写为旧标架的共轭条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source#L81)
