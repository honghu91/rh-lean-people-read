# Heisenberg 双字符、真空范数与作用的拉回

设 $W$ 是拓扑交换加法群，$\beta$ 是 Heisenberg 双字符。它在两变量上都将加法变成乘法，满足 $\beta(x,x)=1$，且取单位圆值。

### L20 Heisenberg.β_ne_zero

$|\beta(x,y)|=1$，所以 $\beta(x,y)$ 非零。 [Lean 源码 · 由单位模得到非零性](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=20#L20)

### L22 Heisenberg.β_zero_left

由第一变量的乘法性，$\beta(0,y)=\beta(0+0,y)=\beta(0,y)^2$。约去非零因子，得 $\beta(0,y)=1$。 [Lean 源码 · 展开第一变量中的 $0+0$](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=22#L22)

### L24 Heisenberg.β_mul_β

展开 $1=\beta(x+y,x+y)$ 得四个因子。用 $\beta(x,x)=\beta(y,y)=1$ 消去对角项，余下 $\beta(x,y)\beta(y,x)=1$。 [Lean 源码 · 展开和向量的对角值](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=24#L24)

### L26 Heisenberg.β_zero_right

在第二变量展开 $\beta(y,0+0)=\beta(y,0)^2$，由左侧等于 $\beta(y,0)\ne0$ 得 $\beta(y,0)=1$。 [Lean 源码 · 展开第二变量中的 $0+0$](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=26#L26)

### L28 Heisenberg.β_neg_left

由 $\beta(x-x,y)=1$ 得 $\beta(-x,y)=\beta(x,y)^{-1}$。L24 将逆值识别为 $\beta(y,x)$。 [Lean 源码 · 用逆元唯一性移去负号](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=28#L28)

### L30 Heisenberg.β_neg_right

对第一变量恒等式代入 $-x,y$，用 $-(-x)=x$，得到 $\beta(y,-x)=\beta(x,y)$。 [Lean 源码 · 从第一变量的负号恒等式推出第二个](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=30#L30)

### L32 Heisenberg.conj_β

单位模复数的共轭等于其逆。由 L24，逆值就是 $\beta(y,x)$，故 $\overline{\beta(x,y)}=\beta(y,x)$。 [Lean 源码 · 将单位模共轭改写为互换变量](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=32#L32)

### L34 Heisenberg.Rep.rho_zero_apply

由 Heisenberg 乘法与 $\beta(0,0)=1$，$\rho(0)^2=\rho(0)$。对 $w-\rho(0)w$ 施加 $\rho(0)$ 得零。$\rho(0)$ 保持范数，故 $w-\rho(0)w=0$，即 $\rho(0)w=w$。 [Lean 源码 · 以幂等性和等距性证明零位移为恒等](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=34#L34)

### L36 Heisenberg.IsVacuum.integral_norm_sq_eq_one

将真空的扭转卷积恒等式两端参数取为零。双字符因子都为 $1$，被积函数为 $e(z)e(-z)$。因真空为实偶函数，该乘积等于 $|e(z)|^2$。右侧为 $e(0)^2=1$。 [Lean 源码 · 由零参数的卷积等式得到平方范数](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=38#L36)

### L40 Heisenberg.IsVacuum.norm_le_one

两参数都取 $x$。卷积等式的右侧为 $e(x)^2$。两个双字符因子都取单位模，故左侧被积函数的模为 $|e(z)e(-z)|=|e(z)|^2$。用积分的三角不等式和真空的平方积分等式，得 $|e(x)|^2\le1$，从而 $|e(x)|\le1$。 [真空的平方积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean#l36-heisenbergisvacuumintegral_norm_sq_eq_one) · [Lean 源码 · 用扭转卷积的积分三角不等式控制真空点值](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=41#L40)

### L51 Heisenberg.Rep.moveBy

设 $g$ 在 $W$ 上的作用连续、可加且保持 $\beta$。定义 $\rho_g(x)=\rho(gx)$。应用原乘法式，得到

$$
\rho_g(x)\rho_g(y)=\beta(gx,gy)\rho(gx+gy)
=\beta(x,y)\rho_g(x+y).
$$

等距性由原算子继承，联合连续性由连续复合得到。 [Lean 源码 · 沿保持双字符的群作用拉回表示](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=52#L49)

### L54 Heisenberg.Rep.moveBy_one

单位群元满足 $1x=x$，于是拉回表示在每个位置的算子都等于 $\rho(x)$。 [Lean 源码 · 沿恒等作用拉回原表示](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=54#L54)

### L56 复线性子空间的赋范结构

复赋范空间的复线性子空间以限制范数和原空间诱导的标量乘法成为复赋范空间。直接使用子模自带的这一结构。 [Lean 源码 · 为子模选用诱导范数和复线性结构](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=57#L56)
