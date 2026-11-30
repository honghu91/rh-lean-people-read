# 阿代尔上的加性特征与 Haar 测度

设 $E$ 是数域，写 $\mathcal O_E$ 为其整数环，$\mathbb A_{E,f}$ 为有限阿代尔环，$\widehat{\mathcal O}_E$ 为整阿代尔环。以下先把 $a\mapsto \exp(2\pi i\operatorname{Tr}_{E/\mathbb Q}a)$ 延到有限阿代尔，再选定各位和整个阿代尔环的测度。 [数学证明 · 有限阿代尔中的有理逼近](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l138-exists_sub_mem_ô) · [数学证明 · 有理点的体积一基本域](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l92-exists_hasfunddomain)

### L17 fourierChar_eq_one

记 $\mathrm e(t)=\exp(2\pi i t)$。圆周群的指数在 $2\pi\mathbb Z$ 上恰好取一，因此 $\mathrm e(t)=1$ 等价于 $t\in\mathbb Z$。 [Lean 源码 · 圆周指数的核](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=17#L17)

### L21 volÔ

设 $r_2$ 为复位数，$D_E$ 为判别式。有限整部的目标体积是 $c_E=2^{r_2}/\sqrt{|D_E|}$。它是整数环在 Minkowski 空间共体积的倒数，因此两个因子合起来给出体积一。 [Lean 源码 · 有限整部的归一化常数](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=21#L19)

### L25 ψf

给定 $x\in\mathbb A_{E,f}$，有理逼近给出 $a\in E$，使 $x-a\in\widehat{\mathcal O}_E$。若 $b$ 表示同一个剩余类，则 $a-b\in E\cap\widehat{\mathcal O}_E=\mathcal O_E$，从而 $\operatorname{Tr}_{E/\mathbb Q}(a-b)$ 是整数。因此

$$
\psi_f(x)=\mathrm e\bigl(\operatorname{Tr}_{E/\mathbb Q}a\bigr)
$$

与代表元无关。对两个剩余类相加时可取对应代表元的和。迹的可加性和 $\mathrm e(t+u)=\mathrm e(t)\mathrm e(u)$ 证明了 $\psi_f$ 是加性特征。它通过离散商 $\mathbb A_{E,f}/\widehat{\mathcal O}_E$ 分解，因而也连续。 [数学证明 · 对角像的整性判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l78-algebramap_mem_ô) · [Lean 源码 · 在商上下降并与商映射复合](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=28#L23)

### L32 stdAddChar

对 $x=(x_\infty,x_f)$ 令

$$
\psi(x)=\mathrm e\!\left(-\sum_{w\mid\infty}2\Re x_w\right)\psi_f(x_f).
$$

实部和求和可加，故第一因子是无穷部分的加性特征。两个因子的乘积仍将加法映到圆周群的乘法，并在零处取一。 [Lean 源码 · 标准加性特征的乘积公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=33#L30)

### L37 复矩阵酉群的 Polish 结构

矩阵单位群通过 $g\mapsto(g,g^{-1})$ 实现为矩阵对空间中由乘积等于单位阵定义的闭子空间。保持 $J$ 的条件 $g^*Jg=J$ 是连续映射的等式，所以 $U(J)$ 是其中的闭子空间，继承可分且可完全度量的拓扑。 [单位与逆的闭嵌入给出 Polish 结构](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l100-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l100 "从这组定义或引理的第一条中文小节开始") · [保持形式的条件定义闭子群](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l252-isclosed_u "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 复矩阵酉群实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=37#L37)

### L39 复矩阵酉群局部紧

复矩阵空间是有限维欧氏空间。用上一节的闭嵌入将矩阵单位群和保持 $J$ 的子群视作局部紧空间中的闭子空间，得到 $U(J)$ 局部紧。 [闭子群继承局部紧性](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l252-isclosed_u "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 复矩阵酉群实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=39#L39)

### L41 局部域的归一化测度

局部整数环 $\mathcal O_w$ 紧且开，包含零，故其体积有限且严格为正。选取局部域加法群上使 $\mathcal O_w$ 体积为一的 Haar 测度。 [Lean 源码 · 用有非空内部的紧整数环归一化](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=42#L41)

### L44 局部域的测度是加法 Haar 测度

上一节的构造只改变加法 Haar 测度的正比例因子，所以保留平移不变性与 Haar 测度的局部有限性。 [Lean 源码 · 归一化 Haar 测度的实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=44#L44)

### L46 volume_LocInt

归一化以 $\mathcal O_w$ 为参考集，因此 $\operatorname{vol}_w(\mathcal O_w)=1$。 [Lean 源码 · 参考集的体积等于一](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=46#L46)

### L48 volÔ_ne_zero

数域判别式非零，故 $\sqrt{|D_E|}>0$，而 $2^{r_2}>0$。取商知 $c_E>0$。 [Lean 源码 · 判别式非零保证归一化常数非零](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=48#L48)

### L50 有限阿代尔的归一化测度

$\widehat{\mathcal O}_E$ 是含零的紧开子群。先取使它体积为一的加法 Haar 测度，再将该测度乘以 $c_E$。 [Lean 源码 · 先按紧开子群归一化，再乘判别式因子](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=51#L50)

### L53 有限阿代尔的测度是加法 Haar 测度

$c_E$ 是有限的正实数。有限正比例缩放保留加法 Haar 测度的性质，所以 L50 给出的仍是加法 Haar 测度。 [Lean 源码 · 正比例缩放保持 Haar 性质](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=53#L53)

### L57 volume_Ô

将选定的有限阿代尔测度作用在 $\widehat{\mathcal O}_E$ 上。底层归一化测度取值一，再乘 $c_E$ 得到 $\operatorname{vol}_f(\widehat{\mathcal O}_E)=c_E$。 [Lean 源码 · 对参考集求值](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=58#L55)

### L60 ψf_eq

当 $x$ 是 $a\in E$ 的对角像时，可直接取 $a$ 为计算 $\psi_f(x)$ 的代表元。因此 $\psi_f(a)=\mathrm e(\operatorname{Tr}_{E/\mathbb Q}a)$。 [Lean 源码 · 在数域的对角像上还原迹公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=61#L60)

### L63 ψf_of_mem

若 $x\in\widehat{\mathcal O}_E$，则它在商中是零类。可取代表元 $a=0$，于是 $\psi_f(x)=\mathrm e(0)=1$。 [Lean 源码 · 整阿代尔映到零类](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=63#L63)

### L65 有限阿代尔的测度 σ 有限

有限阿代尔环局部紧且第二可数。取零点的紧邻域，其内部的平移覆盖全环，由 Lindelöf 性可取可数子覆盖。Haar 测度在紧集上的值有限，故它是 $\sigma$ 有限测度。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source#L65)

### L67 派生实例 L67

有限阿代尔是按各位整数环取的限制积。有限例外集以外的坐标取整数环，每个这样的子空间是可数个第二可数空间的积。各位整数环开，故这些子空间开，而且有限例外集只有可数多种，合并各自的可数基便得全空间的可数基。不同有限阿代尔能在某一局部域坐标分开，因此有限部分 Hausdorff。全阿代尔再与有限个复平面的乘积组合，保留第二可数性和 Hausdorff 性。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source#L67)

### L69 派生实例 L69

无穷部分是有限个复平面的积。它和有限部分都是局部紧、第二可数的 Hausdorff 空间，故积也有这三种性质，并可赋予与其拓扑相容的完备可分度量。两部分的可测结构为 Borel 结构，由第二可数性，积的 Borel 结构等于乘积可测结构。加法、取负与乘法按坐标连续，给出拓扑环结构。单点集闭，因此可测。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=70#L69)

### L72 全阿代尔的测度 σ 有限

无穷位部分是有限维复坐标空间，其 Lebesgue 测度由可数个有界盒子给出 $\sigma$ 有限覆盖。将这些盒子与有限部分的有限测度覆盖取乘积，便得到全阿代尔的 $\sigma$ 有限性。 [Lean 源码 · 乘积测度的 σ 有限性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=72#L67)

### L74 isAddHaarMeasure_𝔸

阿代尔加法群是无穷位与有限位加法群的直积。两边的加法 Haar 测度取乘积，得到全阿代尔加法群的 Haar 测度。 [Lean 源码 · 两个加法 Haar 测度的乘积](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=74#L74)
