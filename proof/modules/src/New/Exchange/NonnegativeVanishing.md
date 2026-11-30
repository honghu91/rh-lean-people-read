# 负定型之外的中心系数消失

### L21 centreCoeff_eq_zero_of_not_negative

设 $X$ 沿 $b$ 条线分裂到 $Z$，目标空间 $Y$ 的负号数为 $b+\operatorname{negCount}(Z)$，且有一个正号。设各无穷位的角色权 $\mu_\tau$ 严格小于 $Z$ 的正号数。取带有定理所定角色扭转的可积 theta 项。若可逆指标 $T$ 在某个无穷位不能由负定型表示，要证其中心系数为零。

若没有有理矩阵 $x$ 使 $x^*J_Yx=T$，轨道求和为空。否则选这样的 $x$。在不满足负定型条件的无穷位 $\tau$，其像的 Gram 型有正方向。归一化一个正向量，用 Witt 等距把它送到 $Y$ 的一个正坐标。经此换基，记框架为 $w$。[Lean 源码 · 判断空轨道并选定正方向](/?file=src%2FNew%2FExchange%2FNonnegativeVanishing.lean&view=source&end=38#L16)

**固定框架的紧群没有不变线性泛函。** 要检验一个在紧稳定子下不变的连续线性泛函，可在真空向量的 Heisenberg 平移上检验。给定平移参数 $y$，将线性条件列在一起，要求向量 $r$ 只用 $Y$ 的负坐标，同时消去 $w$ 的列和 $y$ 中对应于 $Z$ 负坐标的列。由负号数关系，这一条件对应的线性映射为方阵。如果其核为零，就能找到一个向量消去框架列且正坐标全为 $1$。这与框架的像含有选定的正坐标矛盾。故可在核中取范数 $1$ 的 $r$。

在 $r$ 张成的负线上作用 $\bar\eta$，其余方向不动，得到一个固定 $w$ 的酉圆群。作用在平移真空上时，其角色和真空的权合并为 $\eta^p$，其中 $p=\operatorname{posCount}(Z)-\mu_\tau>0$。它对平移参数的改变量是 $(\bar\eta-1)z$，其中 $z$ 由投影到 $r$ 的方向得到。由 $r$ 消去相应列的条件，真空取值公式在这一改变量下的 Gaussian 因子保持，余下的模型取值成为盘上的全纯函数，且有正次幂 $\eta^p$。圆周平均等于原点值，因而为零。线性泛函若不变，则作用后的值在圆周上恒等于原值，所以它在原平移真空上的取值也是零。平移真空张成稠密，故该泛函为零。[Lean 源码 · 选择负向量、计算圆群权并取平均](/?file=src%2FNew%2FExchange%2FNonnegativeVanishing.lean&view=source&end=75#L38)

**将轨道项沿紧稳定子平均。** 把中心系数写成有理框架的稳定子商积分。将上述紧稳定子通过 Witt 变换共轭回原框架。稳定子商测度保持其右平移，可先用归一化 Haar 测度对被积核平均。平均后，作用于实 Fock 数据的连续线性泛函在该紧稳定子下不变，故由上一段为零。于是商积分及所求中心系数都为零。[Lean 源码 · 稳定子商、紧群平均和零泛函](/?file=src%2FNew%2FExchange%2FNonnegativeVanishing.lean&view=source&end=103#L76)

[Lean 源码](/?file=src%2FNew%2FExchange%2FNonnegativeVanishing.lean&view=source&end=103#L21)
