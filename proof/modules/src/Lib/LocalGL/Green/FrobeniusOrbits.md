# Green 标签、行列式字符与 Frobenius 轨道

### L20 monicsOfDegree

次数 $r$ 的首一多项式由次数 $0,\ldots,r-1$ 的系数唯一决定。有限域上的这些系数组成有限集合，沿这个双射取得首一多项式的有限集。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=21#L19)

### L25 faithfulChar

用带默认值的选择算子选取代数闭包到复数的乘法字符，选择条件为单射。后续需要忠实性的结论显式使用该条件。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=25#L23)

### L29 IsFaithfulMulChar

这个条件记录系数域 $K$ 代数闭，且乘法字符 $T:K\to\mathbb C$ 单射。限制到单位群便得到 $K^\times$ 到 $\mathbb C^\times$ 的嵌入。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=30#L27)

### L34 thetaChar

给定 $Q$ 和 $x$，从满足 $T(x)=\exp(2\pi i/(Q-1))^a$ 的自然数 $a$ 中选择指数，定义 $\theta_x=T^a$。指数的选择使用有默认值的选择算子。当 $Q\ge2$ 且 $x^{Q-1}=1$ 时，$T(x)$ 是相应单位根，所需指数存在。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=34#L32)

### L38 greenTau

对多项式 $P$ 记 $d=\deg P$，在定义中取自然数次数，零多项式的自然数次数为零。用带默认值的选择从 $K$ 选根 $x$，以 $Q=|k|^d$ 构造 $\theta_x$。将 Green 尖型函数 $C_{\theta_x}$ 的秩 $d$ 分量乘 $(-1)^d$，得到 $\tau_P$。 [Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=39#L36)

### L43 labelChar

对非零 $c$，按带重数的首一不可约因子分解，对每个因子取 L38 的函数，再以 Hall 乘法相乘。Hall 乘法在可逆共轭类上对应抛物诱导。零多项式取零函数。不可约因子随非零多项式的乘法合并，因此所得是乘法映射 $c\mapsto\Xi_c$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=44#L41)

### L48 IsLabel

次数 $r$ 的标签是首一、无平方因子、常数项非零的次数 $r$ 多项式。最后一条保证各不可约因子的根是非零的。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=48#L46)

### L52 detChar

秩为 $n$ 的矩阵的行列式等于特征多项式常数项乘 $(-1)^n$。将 $\chi$ 作用于这一值，便在各秩同时定义共轭类函数 $\chi\circ\det$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=52#L50)

### L56 reflectionSum

在群代数中，对所有可逆的 $h=I+ul^{\mathsf T}$ 求和，其中 $u$ 为列向量，权为 $\chi(\det h)^{-1}$。其余群元的系数为零。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=57#L54)

### L61 labelIdem

对合法的秩 $n$ 标签，令 $G=\mathrm{GL}_n(k)$。用 faithfulChar 构造标签字符 $\Xi_c$，并在 $G$ 上评价。定义群代数元素

$$
e_c=\frac{\Xi_c(1)}{|G|}\sum_{g\in G}\overline{\Xi_c(g)}\,g .
$$

对不满足秩 $n$ 标签条件的多项式，定义值为零。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=63#L59)

### L68 pow_pred_eq_one_iff

当 $Q\ge2$，$x^{Q-1}=1$ 迫使 $x\ne0$，两边乘 $x$ 得 $x^Q=x$。反过来，若 $x\ne0$ 且 $x^Q=x$，用 $x^Q=xx^{Q-1}$ 并约去 $x$，得到 $x^{Q-1}=1$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=69#L68)

### L71 algebraMap_pow_card_pred_eq_one

有限域 $k$ 的单位群有 $|k|-1$ 个元素。由有限群的阶数定理，任一单位的该次幂为 $1$。沿系数嵌入映到 $K$，等式保持。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=72#L71)

### L76 root_pow_card_pow_eq_self_iff

设 $P$ 在 $k$ 上不可约，$x$ 是其在扩域中的根，$q=|k|$、$d=\deg P$。$x^{q^a}=x$ 等价于 $P$ 整除 $X^{q^a}-X$，因为 $P$ 的非零标量倍是 $x$ 的首一最小多项式。有限域上不可约多项式整除此多项式恰当且仅当其次数 $d$ 整除 $a$，从而得等价。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=77#L76)

### L79 root_pow_card_pow_eq_iff_modEq

Frobenius $F(y)=y^q$ 单射。若 $a\le b$，在 $F^a x=F^b x$ 中消去 $F^a$，得到 $F^{b-a}x=x$，由 L76 等价于 $d\mid b-a$。$b\le a$ 时交换两者，所得条件即 $a\equiv b\pmod d$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=83#L79)

### L85 aroots_eq_frobenius_orbit

Frobenius 固定 $k$ 中的系数，所以 $x,x^q,\ldots,x^{q^{d-1}}$ 都是 $P$ 的根。由 L79，这 $d$ 个根互异。多项式次数是 $d$，因而其在扩域中的根多重集恰好由这些根组成。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=88#L85)

### L90 aroots_pow_eq_frobenius_orbit

对 $P^j$，根多重集是 $P$ 的根多重集重复 $j$ 次。Frobenius 轨道周期是 $d$，所以从 $0$ 到 $jd-1$ 的迭代恰好重复原轨道 $j$ 次。第 $jd$ 次迭代返回 $x$。当 $j=0$，根多重集为空且零次迭代为恒等，结论仍成立。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=93#L90)

### L95 exists_pow_card_pow_eq_of_root

对任一根 $y$，L85 把它列在 $x$ 的前 $d$ 个 Frobenius 迭代中。因此存在 $i<d$ 使 $x^{q^i}=y$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=96#L95)
