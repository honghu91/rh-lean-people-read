# 有限位投影与补零截面

设 $P$ 是数域 $E$ 的一组有限位。写 $E_P=\prod_{w\in P}E_w$，$\mathbb A_{E,f}$ 为有限阿代尔环。投影到 $P$ 后可以把坐标在其余位补零，这为比较局部乘积与有限阿代尔上的测度提供了截面。 [数学说明 · 有限阿代尔的限制积拓扑](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean)

### L17 evalPlaces

定义 $\operatorname{ev}_P(x)=(x_w)_{w\in P}$。因为环运算逐位给出，所有坐标投影合成一个环同态 $\mathbb A_{E,f}\to E_P$。 [Lean 源码 · 取有限个坐标环同态的乘积](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=17#L15)

### L21 adeleOfLocal

对 $y=(y_w)_{w\in P}$，令 $j_P(y)$ 在 $P$ 内取 $y_w$，在外面取零。所有外部坐标都整，所以这属于限制积。逐位验证可知 $j_P$ 保持零、加法和乘法。它将 $E_P$ 的单位送到 $P$ 的支撑幂等元。 [Lean 源码 · 只在有限位集合内保留原坐标并补零](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=23#L19)

### L25 continuous_adeleOfLocal

补零映射的值落在只允许 $P$ 内坐标非整的限制积片中。在这个片的乘积拓扑下，$P$ 内是连续坐标映射，$P$ 外是常值零。所以补零映射连续。 [Lean 源码 · 在固定限制积片上验证各坐标连续](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=27#L25)

### L29 continuous_evalPlaces

对每个 $w$，取 $w$ 坐标连续。有限乘积映射连续，得到 $\operatorname{ev}_P$ 连续。 [Lean 源码 · 对各投影应用限制积的连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=30#L29)

### L32 evalPlaces_adeleOfLocal

先补零再取 $P$ 的坐标，逐位都回到原来的 $y_w$，故 $\operatorname{ev}_P\circ j_P=\operatorname{id}_{E_P}$。 [Lean 源码 · 在集合内的各坐标取回原值](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=33#L32)

### L35 adeleOfLocal_evalPlaces

令 $e_P$ 在 $P$ 内各坐标为一，外面为零。先取 $P$ 的坐标再补零，其结果在内外分别是 $x_w$ 和零，也就是 $j_P(\operatorname{ev}_P(x))=e_Px$。 [Lean 源码 · 逐位把投影后补零写成乘支撑幂等元](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=36#L35)
