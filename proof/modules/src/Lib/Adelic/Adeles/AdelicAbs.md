# 伊代尔的模和乘积公式

对数域 $E$ 的伊代尔 $x$，记 $x_v$ 和 $x_w$ 分别为无穷位与有限位分量。有限位的绝对值按剩余域大小归一，几乎所有有限位分量都是单位。

### L15 ideleAbs

源码的模取

$$
|x|_{\mathbb A}=\prod_{v\mid\infty}|x_v|^2
\prod_{w\nmid\infty}|x_w|_w .
$$

Lean 中的阿代尔环在每个无穷位使用复坐标，这一模在无穷位一律取模平方。有限位的乘积只需计算有限多个非单位分量。每个坐标的绝对值都乘法，两个伊代尔的有限非单位位置之并仍有限，所以乘积也乘法，且单位元的模为一。 [Lean 源码 · 定义模并利用有限支撑验证乘法性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=18#L13)

### L20 ideleAbs_nonneg_and_ne_zero

模的每个因子非负，所以乘积非负。伊代尔有逆，乘法性给出 $|x|_{\mathbb A}|x^{-1}|_{\mathbb A}=1$，所以 $|x|_{\mathbb A}\ne0$。 [Lean 源码 · 由正因子和保单位的乘法映射得到结论](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=21#L20)

### L23 ideleAbs_pos

由非负且非零，得到 $|x|_{\mathbb A}>0$。 [Lean 源码 · 合并非负性和非零性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source#L23)

### L25 ideleAbs_eq_prod_of_v_eq_one

若每个有限位的赋值都为一，所有有限局部绝对值也为一。因此模只剩无穷位的模平方乘积。 [Lean 源码 · 消去有限部分的全部单位因子](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=26#L25)

### L28 continuous_ideleAbs

有限分量处处为局部单位的伊代尔构成开子群。在该子群上，模只取无穷位的有限乘积，而坐标投影和取模平方连续，故模在单位元连续。由乘法性，平移将单位元处的连续性传到任意点。 [Lean 源码 · 在全有限单位开集内化为无穷位连续函数](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=31#L28)

### L35 ideleAbs_toAdele

设 $E$ 为全虚数域，每个无穷位已选定一个复嵌入。对 $x\in E^\times$，主伊代尔在各位取 $x$ 的局部像。每个无穷位对应一对共轭嵌入，归一化局部绝对值为复数模平方。将有限位按非零素理想重编后，乘积正是数域乘积公式的左边，故等于一。 [Lean 源码 · 将主伊代尔的坐标识别为乘积公式的各项](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=37#L33)

### L39 ideleAbs_star

在 CM 域上，复共轭在无穷位保持模，在有限位交换共轭的位并保持相应归一绝对值。有限乘积可按这个位点置换重编，故 $|\bar x|_{\mathbb A}=|x|_{\mathbb A}$。 [Lean 源码 · 共轭保持无穷位模，并重排有限位乘积](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=40#L39)

### L42 ideleAbs_eq_one_of_mem_unitary

设 $E$ 为 CM 域。若 $\bar x x=1$，则乘法性和共轭不变性给出 $|x|_{\mathbb A}^2=1$。因为模严格正，所以 $|x|_{\mathbb A}=1$。 [伊代尔的模在共轭下不变](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean#l39-ideleabs_star) · [Lean 源码 · 对酉等式取模及非负平方根](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=43#L42)
