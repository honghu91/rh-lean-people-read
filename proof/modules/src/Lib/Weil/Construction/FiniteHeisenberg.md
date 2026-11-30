# 有限阿代尔的自对偶格与 Heisenberg 特征

在 CM 数域的有限阿代尔环上，用 Weil 数据中的斜因子调整标准特征，使整有限阿代尔环等于自己的湮灭子。再以此特征构造有限部分的半特征、真空函数和 Heisenberg 双特征。 [数学证明 · 标准有限特征的湮灭子由不同理想给出](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_ψf_mul_eq_one)

### L17 stdLattice

标准格为 $\widehat{\mathcal O}_E^\iota$，即有限阿代尔向量的所有坐标都整。这些向量构成加法子群。 [Lean 源码 · 将整向量子模视作加法格](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=18#L16)

### L22 psi₀

令 $\lambda=\jmath\alpha\bar\alpha$，其中 $\jmath$、$\alpha$ 来自 Weil 数据。定义 $\psi_0(z)=\psi_f(\lambda z)$，并将圆周值视为复数。乘固定的 $\lambda$ 保持加法，所以得到复值加性特征。 [Lean 源码 · 用 Weil 斜因子调整有限特征](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=22#L20)

### L27 traceOneAdele

将 Weil 数据中的整元 $c_0$ 对角嵌入有限阿代尔。其后仍记为 $c_0$。 [Lean 源码 · 嵌入指定的迹一元](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=27#L26)

### L30 half

将数域元素 $1/2$ 对角嵌入有限阿代尔，得到用于特征参数的常数。 [Lean 源码 · 将有理数 $1/2$ 视作有限阿代尔](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=30#L29)

### L32 psi₀_apply

调整特征的定义直接给出 $\psi_0(z)=\psi_f(\jmath\alpha\bar\alpha z)$。 [Lean 源码 · 展开乘法平移后的特征](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L32)

### L34 norm_psi₀

$\psi_f$ 的值属于单位圆。视为复数后仍具有模一，故 $|\psi_0(z)|=1$。 [Lean 源码 · 从圆周值读出模长一](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L34)

### L36 continuous_psi₀

乘固定的 $\lambda$ 连续，$\psi_f$ 连续，圆周到复数的包含也连续，三者复合给出 $\psi_0$ 连续。 [Lean 源码 · 复合乘法、有限特征与圆周包含](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=37#L36)

### L39 psi₀_star

因 $\bar\jmath=-\jmath$，$\bar\lambda=-\lambda$。标准有限特征在共轭下不变，故

$$
\psi_0(\bar z)=\psi_f(\lambda\bar z)=\psi_f(\bar\lambda z)=\psi_0(-z).
$$

[Lean 源码 · 用斜因子与标准特征的共轭性质](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L39)

### L43 forall_psi₀_mul_eq_one_iff

令 $\mathfrak d$ 为不同理想。标准有限特征的湮灭条件表明，$\psi_0(zu)=1$ 对所有整 $u$ 成立，当且仅当 $d\lambda z$ 对所有 $d\in\mathfrak d$ 整。对每个位 $w$，$\mathfrak d$ 的局部生成元的乘法赋值是 $\exp(-e_w)$，其中 $e_w$ 是该位在不同理想中的指数。Weil 数据要求 $v_w(\lambda_w)=\exp(e_w)$。两者相乘后为局部单位，故上述逐位整性恰好是 $z_w\in\mathcal O_w$ 对所有 $w$ 成立。于是 $\widehat{\mathcal O}_E$ 对 $\psi_0$ 自对偶。 [Weil 数据中规定的各位赋值](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l30-weildata) · [Lean 源码 · 用不同理想的局部生成元验证自对偶](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=47#L41)

### L49 traceOneAdele_mem

$c_0$ 是全局代数整数，因此其对角像在所有有限位都整。 [Lean 源码 · 将迹一元的全局整性搬到整有限阿代尔](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L49)

### L52 traceOneAdele_add_star

数域中 $c_0=(1-\jmath^{-1})/2$，而 $\bar\jmath=-\jmath$，故 $c_0+\bar c_0=1$。对角嵌入保持加法和共轭，这个等式也在有限阿代尔中成立。 [Lean 源码 · 展开迹一元并在对角嵌入下相加](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=53#L51)

### L56 two_mul_half

$2\cdot(1/2)=1$ 在数域中成立，经环同态送到有限阿代尔后仍成立。 [Lean 源码 · 搬运有理数的乘法等式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=56#L55)

### L59 star_half

共轭固定有理数，所以固定有限阿代尔中的 $1/2$。 [Lean 源码 · 共轭保持有理标量](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=59#L58)

### L63 psi₀_eq_one_of_mem

若 $z$ 整，自对偶刻画给出 $\psi_0(zu)=1$ 对所有整 $u$ 成立。取 $u=1$ 即得 $\psi_0(z)=1$。 [Lean 源码 · 在自对偶条件中取整单位元一](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=64#L63)

### L66 psi₀_congr

若 $a=b+(t+\bar t)+o$ 且 $o$ 整，则 $\psi_0(o)=1$。又 $\psi_0(\bar t)=\psi_0(-t)=\psi_0(t)^{-1}$，所以 $\psi_0(t+\bar t)=1$。按加法分解 $\psi_0(a)$ 即得 $\psi_0(a)=\psi_0(b)$。 [Lean 源码 · 用整元及一对共轭项的特征值消去差值](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=67#L66)

### L70 semichar

对阿代尔向量 $x$，定义 $\operatorname{sc}(x)=\psi_0(c_0(x^*x)/2)$。其中 $x^*x=\sum_i\bar x_i x_i$，而 $c_0$ 是迹一元。 [Lean 源码 · 有限半特征的二次式公式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=70#L69)

### L74 finVac

有限真空函数在标准整格上取 $\operatorname{sc}(x)$，在格外取零。这把半特征限制到整向量。 [Lean 源码 · 以标准整格为支撑构造有限真空](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=74#L72)

### L80 finHeis

定义 $\beta(x,y)=\psi_0(\tfrac12 y^*x)$。配对在每个变量上对加法相容，故 $\beta$ 分别乘法相容，连续且模一。还需验证 $\beta(x,x)=1$。令 $t=c_0(x^*x)/2$。因 $x^*x$ 自伴且 $c_0+\bar c_0=1$，有 $t+\bar t=(x^*x)/2$。L66 使后者的 $\psi_0$ 值为一。这给出 Heisenberg 双特征的全部条件。 [Lean 源码 · 用迹一元和自伴二次式验证对角值为一](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=82#L78)
