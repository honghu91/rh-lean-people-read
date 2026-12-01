# Heisenberg 正交和、张量积与 Wiener 求和界

控制每个紧盒中的系数时，用到真空模型的秩一积分。 [数学证明 · 真空与 Heisenberg 积分的再生公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul)

### L23 Heisenberg.OrthogonalSum

正交和由加法拓扑群同构 $\phi:W_1\times W_2\to W$ 给出。要求把向量用 $\phi$ 表示后，Heisenberg 字符等于两因子字符的乘积，真空函数也等于两个真空函数的乘积。 [Lean 源码 · 正交和的坐标、字符和真空条件](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=26#L21)

### L37 Heisenberg.IsVacuum.wiener_bound

设 $T$ 是模型到赋范空间的有界算子，$\kappa:W_1\to W$ 连续加性。设 $u(0)\ne0$，并有一可积函数 $g$ 以及函数 $t$，使

$$
\|T\varrho(z+\kappa x)u\|=\|g(t(z)+x)\|.
$$

取 $W_1$ 中零点的紧邻域 $K$。由于 $u(0)\ne0$，连续性及 Haar 测度对非空开集的正性给出 $\int_K|u(-\kappa h)|\,dh>0$。取正整数 $r$，使这项积分乘 $r$ 至少为 $1$，并设 $B=K-K$，它是紧集。对任意加法同态 $\phi:I\to W_1$，一点最多落在 $N=\#\phi^{-1}(B)$ 个平移集 $\phi(i)+K$ 内。固定一个包含该点的平移集后，其余这类平移集的指标减去固定指标，都经 $\phi$ 映到 $B$，且不同指标的差仍互异。 [Lean 源码 · 选有正积分的紧邻域并用差集控制覆盖重数](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=54#L34)

对模型向量 $v$，令 $F(x)=\int_W |v(z)|\,\|T\varrho(z+\kappa x)u\|\,dz$。由假设和 $x$ 的平移换元，Tonelli 给出 $\int_{W_1} F=\|g\|_1\|v\|_1$。另一方面，模型的秩一积分公式说明，以 $v(z)$ 加权积 $\varrho(z)\varrho(\kappa(\phi(i)-x))u$，得到 $u(\kappa(\phi(i)-x))v$。先对此式施加 $T\varrho(\kappa x)$，再取范数。当把 Heisenberg 算子合并时，相位均为单位模，故

$$
|u(\kappa(\phi(i)-x))|\,
\|T\varrho(\kappa\phi(i))v\|\le F(x).
$$

在 $\phi(i)+K$ 上积分，得到左侧的系数至少为 $1/r$。对 $i$ 求和，再用盒覆盖的至多 $N$ 重性，得到

$$
\sum_i\|T\varrho(\kappa\phi(i))v\|
\le rN\|g\|_1\|v\|_1.
$$

模型范数就是系数的 $L^1$ 范数。取 $M=r\|g\|_1+1$。在扩展非负实数中，当 $N$ 无穷且 $v$ 非零时，右侧为无穷。当 $v$ 为零时，和与右侧都是零。因此同一界涵盖所有情形。 [引用引理 · 真空模型的秩一积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul) · [Lean 源码 · 用积分公式控制每盒的系数并相加](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=59#L45)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=59#L37)

### L65 Heisenberg.Rep.left

将 $x\in W_1$ 送到 $\phi(x,0)$，再施加原表示。坐标同构保加法，并且另一因子的字符在零处为 $1$，故限制后的乘法字符就是 $\beta_1$。连续性和保范性也从原表示继承。 [Lean 源码 · 沿第一因子嵌入限制表示](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=65#L63)

### L69 Heisenberg.Rep.right

同样沿 $x\mapsto\phi(0,x)$ 限制原表示。乘法字符为 $\beta_2$，且连续性与保范性保持。 [Lean 源码 · 沿第二因子嵌入限制表示](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=69#L67)

### L73 Heisenberg.OrthogonalSum.tmul

从全空间真空出发，先对第二因子的 Heisenberg 位移以 $w$ 为系数积分，再对第一因子的位移以 $v$ 为系数积分。组合两个有界积分运算得 $v\boxtimes w$，是关于两模型数据的有界双线性映射。 [Lean 源码 · 复合两个因子的有界积分映射](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=74#L71)

### L76 Heisenberg.OrthogonalSum.isVacuum

在乘积坐标中，全真空连续、零点取 $1$、为实偶函数，并且可积，这些性质逐因子成立。将真空的扭卷积等式用 $\phi$ 换元回乘积群，按字符和真空的乘积式分离成两因子的积分。每个积分都满足各自的真空再生恒等式，结果相乘给出全真空等式。故 $e$ 对推进的乘积 Haar 测度是真空。 [Lean 源码 · 把真空公理和卷积积分逐因子分开](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=80#L76)

### L82 Heisenberg.OrthogonalSum.measurePreserving_equiv

全空间原 Haar 测度与乘积 Haar 测度的推进都由真空 $e$ 归一化。真空再生式在零处给出 $\int|e|^2=1$。两测度只差正比例常数，这个积分迫使常数为 $1$，所以 $\phi$ 保持测度。 [真空的平方范数归一化](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean#l36-heisenbergisvacuumintegral_norm_sq_eq_one) · [Lean 源码 · 用同一非零真空的平方积分固定 Haar 归一化](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=85#L82)

### L88 Heisenberg.OrthogonalSum.integral_eq_integral_prod

将 $W$ 上的积分沿保测同构 $\phi$ 拉回，成为在 $W_1\times W_2$ 上对 $f(\phi(x,y))$ 的乘积积分。 [Lean 源码 · 对保测同构用积分换元](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=90#L87)

### L94 Heisenberg.OrthogonalSum.tmul_apply

固定 $x=\phi(x_1,x_2)$，把点求值移入定义 $v\boxtimes w$ 的两个积分。此时真空和位移字符在两组变量间分离。两个积分分别成为 $v$ 的再生积分在 $x_1$ 的值与 $w$ 的再生积分在 $x_2$ 的值。故 $(v\boxtimes w)(x)=v(x_1)w(x_2)$。 [Lean 源码 · 逐因子应用再生恒等式](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=99#L92)

### L101 Heisenberg.OrthogonalSum.weilRep_tmul

设群元作用在 $\phi$ 下逐因子对应于 $(g_1,g_2)$，且归一化乘子满足 $\Delta(g)=\Delta_1(g_1)\Delta_2(g_2)$。逐点展开 Weil 作用的积分，将全空间积分换成乘积积分。群动作、真空、字符和输入向量的系数均按两个因子分解，故积分也为两个因子积分的乘积。乘子条件使两个积分各得自身的规范化因子。由点值公式，这正是 $\omega_1(g_1)v\boxtimes\omega_2(g_2)w$。 [Lean 源码 · 在乘积坐标逐点比较 Weil 积分](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=107#L101)

### L109 Heisenberg.Rep.integrated_tmul

积分的系数 $v\boxtimes w$ 在乘积坐标为 $v(x)w(y)$。两个 Heisenberg 嵌入的交叉字符为 $1$，所以作用分解为 $\varrho(\phi(x,0))\varrho(\phi(0,y))$。向量值被积函数的范数由 $|v(x)w(y)|\|f\|$ 控制，故可用 Fubini。先积 $y$、再积 $x$，给出两个因子积分的复合。 [Lean 源码 · 分解作用并对可积乘积使用 Fubini](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=113#L109)

### L117 Heisenberg.OrthogonalSum.tmul_vacElem

两个真空的张量积点值是两个真空函数的乘积，按正交和的真空条件，这正是全空间真空的点值。 [Lean 源码 · 对真空应用张量积点值公式](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=117#L115)

### L120 Heisenberg.OrthogonalSum.heisOp_tmul

将位移 $x$ 写成 $\phi(x_1,x_2)$。作用在张量积上的系数逐因子平移，Heisenberg 字符也拆成两因子的字符。因此对张量积作位移，等于对两个因子分别作位移后再取张量积。 [Lean 源码 · 展开系数中的平移与乘积字符](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=121#L119)
