# 紧商上的周期函数与 Haar 平均

设 $B$ 为拓扑交换群，$B_0$ 为加法子群，且商 $B/B_0$ 紧。用 Haar 概率测度在商上对周期函数求平均。

### L17 IsContPeriodic

条件要求 $F:B\to\mathbb C$ 连续，并且 $F(\gamma+x)=F(x)$ 对 $\gamma\in B_0$ 恒成立。这样的函数在每个 $B_0$ 陪集上取同一值。 [Lean 源码 · 定义连续性和子群周期性](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=17#L15)

### L19 商空间的可测结构

在商空间 $B/B_0$ 上取由商拓扑生成的 Borel 可测结构。 [Lean 源码 · 给商空间装上 Borel 可测结构](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source#L19)

### L23 商空间的 Borel 结构

上一结构就是商拓扑的 Borel 可测结构，因此可直接登记其 Borel 空间性质。 [Lean 源码 · 由定义取得 Borel 空间实例](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source#L23)

### L25 商上的 Haar 测度为概率测度

紧群的归一化 Haar 测度取整个群的质量为一。因此 $B/B_0$ 上该测度是概率测度。 [Lean 源码 · 将整个商群的 Haar 质量归一为一](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source#L25)

### L29 quotMean

在每个商类 $q$ 选代表 $q_{\rm out}$，对 $q\mapsto F(q_{\rm out})$ 用商的 Haar 概率测度积分，所得为 $\mathrm{quotMean}_{B_0}(F)$。若 $F$ 周期，选哪一个代表都给出同一个函数值。 [Lean 源码 · 在所选代表处取值并积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=29#L27)

### L31 norm_quotMean_le

若 $|F(x)|\le C$ 对所有 $x$ 成立，则每个代表处也满足该界。积分的范数不超过范数积分，而概率测度的总质量是一，所以平均的模至多 $C$。 [Lean 源码 · 用全局范数界控制概率积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=32#L31)

### L36 quotMean_const_mul

常复标量可提出积分，所以 $\mathrm{quotMean}_{B_0}(cF)=c\,\mathrm{quotMean}_{B_0}(F)$。 [Lean 源码 · 对平均应用积分的标量线性性](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=37#L36)

### L39 quotMean_const

常函数的积分是该常数乘测度总质量。概率测度总质量为一，所以常函数的平均就是原常数。 [Lean 源码 · 计算常函数的概率积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source#L39)

### L44 IsContPeriodic.apply_out_mk

点 $x$ 与其商类的选定代表相差一个 $B_0$ 元素。对周期函数应用不变性，二处取值相同。 [Lean 源码 · 将代表与原点的差放入周期子群](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=45#L43)

### L48 IsContPeriodic.continuous_out

商上函数 $q\mapsto F(q_{\rm out})$ 与商投影复合后等于 $F$。商拓扑的定义说明，如果这个复合连续，则商上函数连续。所以连续周期函数下降为连续函数。 [Lean 源码 · 用商拓扑通过复合检查连续性](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=49#L47)

### L51 IsContPeriodic.integrable_out

下降后的函数连续，定义域是紧商，因此有界且可测。商上的 Haar 测度为概率测度，所以该函数可积。 [Lean 源码 · 连续函数在紧商上有紧支撑并可积](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=52#L51)

### L54 quotMean_translate

先将周期函数写成商上函数。$F(\cdot+a)$ 对应商群上平移 $\bar a$ 后的同一个函数。Haar 测度平移不变，因此两者的平均相等。 [Lean 源码 · 在商空间作一次右平移换元](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=55#L54)

### L60 quotMean_quotMean

设源群 $A$ 第二可数，两个源商均紧。令 $\phi:A\times A'\to B$ 为连续满加法同态，且 $\phi(A_0\times A_1)\subseteq B_0$。它下降为连续满同态

$$
(A/A_0)\times(A'/A_1)\longrightarrow B/B_0.
$$

连续性可在与两边商投影复合后检查。把源端两个紧商的 Haar 概率测度取积，所得是乘积群的 Haar 概率测度。连续满同态将它推成目标群的 Haar 概率测度，因为任意目标平移可由某个源平移实现，且推前仍有总质量一。于是对 $B/B_0$ 上的连续函数，积分等于拉回后的乘积积分。用 Fubini 把它拆成先对 $A'/A_1$ 平均再对 $A/A_0$ 平均，即得所述等式。 [Lean 源码 · 建立商上的保测满射，再按两个商依次积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=68#L57)

### L70 quotMean_comp

给定连续满加法同态 $\phi:A\to B$ 将 $A_0$ 送入 $B_0$，在迭代平均中取先积分的源因子为原来的群，另一个因子取为单点群。对单点取平均保持函数值，故 $\mathrm{quotMean}_{A_0}(F\circ\phi)=\mathrm{quotMean}_{B_0}(F)$。 [两个紧商上的迭代平均](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l60-quotmean_quotmean) · [Lean 源码 · 将迭代平均应用到单点因子](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean&view=source&end=72#L70)
