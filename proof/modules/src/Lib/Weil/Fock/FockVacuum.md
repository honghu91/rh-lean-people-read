# Fock 模型的 Gaussian 真空与实乘子

设 $x\in\mathbb C^\iota$，$\varepsilon_i\in\{1,-1\}$，记 $D=\operatorname{diag}(\varepsilon_i)$。本文以 $|x|^2=\sum_i|x_i|^2$ 表示欧氏平方范数，以 $\|x\|_\infty=\max_i|x_i|$ 表示最大范数。归一化 Lebesgue 测度为 $\pi^{-|\iota|}$ 倍通常测度，真空为 $e(x)=\exp(-|x|^2/2)$，Heisenberg 双字符为 $\beta(x,y)=\exp((y^*Dx-x^*Dy)/2)$。 [实双字符和真空的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l24-realheis "从这组定义或引理的第一条中文小节开始")

### L17 posProj_mul_self

$P=\operatorname{diag}(1_{\varepsilon_i=1})$ 的每个对角元实且平方等于自身，故 $P^2=P$、$P^*=P$。$D$ 的对角元也实，所以 $D^*=D$。 [Lean 源码 · 逐坐标验证符号投影的幂等与自伴性](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=18#L17)

### L21 signMatrix_eq_posProj_sub

令 $Q=I-P$。在正坐标，$P-Q$ 的对角元为 $1$。在负坐标，它为 $-1$。所以 $D=P-Q$。 [Lean 源码 · 将符号矩阵写成两个投影之差](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=21#L20)

### L23 principalMinor_sign_eq_det

令 $T(u)=P+Qu$。按正、负坐标分块，若 $u=\begin{pmatrix}a&b\\ c&d\end{pmatrix}$，则 $T(u)=\begin{pmatrix}I&0\\ c&d\end{pmatrix}$。块三角行列式为 $\det d$，即负坐标的主子式。 [Lean 源码 · 将负主子式读为整矩阵的行列式](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=24#L23)

### L30 realMultiplier

对 $u$ 属于符号型 $D$ 的酉群，定义实乘子 $\Delta_0(u)=\overline{\det d}$，其中 $d$ 是 $u$ 的负到负块。 [Lean 源码 · 取负主子式的复共轭](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=30#L28)

### L32 norm_realMultiplier_le

有 $k$ 个负坐标时，负主子式的模至多为 $\|u\|_{\rm op}^{k}$，用的是主子块对欧氏算子范数的压缩界和行列式界。非空维数下，酉性给出 $|\det u|=1$，故 $\|u\|_{\rm op}\ge1$。由 $k\le|\iota|$ 得 $|\Delta_0(u)|\le\|u\|_{\rm op}^{|\iota|}$。空指标时主子式和零次幂都为 $1$。 [引用引理 · 主子式的算子范数界](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l114-norm_principalminor_le_pow) · [Lean 源码 · 由负块维数换成总维数](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=34#L32)

### L44 beta_mul_realVac

令 $\zeta(x)$ 在正坐标取 $\bar x_i$，在负坐标取 $x_i$。将 $e(x-y)$ 的指数展开，与 $\beta(y,x)$ 的指数相加。交叉项为 $x^*P y+y^*Qx=\zeta(y)^*\zeta(x)$，其余项为 $-(|x|^2+|y|^2)/2$。因此

$$
\beta(y,x)e(x-y)=e(x)e(y)\exp\!\big(\zeta(y)^*\zeta(x)\big).
$$

[Lean 源码 · 展开 Gaussian 和双字符的交叉项](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=45#L44)

### L49 integrable_exp_mul_realVac

给定 $C\in\mathbb R$，令 $r=\|x\|_\infty$。因 $r^2\le |x|^2$，配方得到

$$
Cr-\tfrac12|x|^2
\le -\tfrac14|x|^2+C^2-\tfrac14(r-2C)^2
\le C^2-\tfrac14|x|^2.
$$

故 $\exp(Cr)|e(x)|$ 由常数 $\exp(C^2)$ 乘正定 Gaussian 支配，因而可积。 [数学证明 · 正定复 Gaussian 积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean 源码 · 用四分之一尺度 Gaussian 支配线性指数项](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=52#L47)

### L54 isVacuum_realVac

实 Gaussian 连续、可积、实偶且 $e(0)=1$。为证扭转卷积等式，考虑被积函数

$$
e(z)\beta(z,y)\beta(z+y,x)e(x-y-z).
$$

写 $a=x+y$、$b=Qx-Py$、$c=Px-Qy$。展开指数，关于 $z$ 的部分是 $-|z|^2+z^*b+c^*z$，常数部分是 $-|x-y|^2/2+(x^*Dy-y^*Dx)/2$。作 Haar 平移 $z=w+c$，线性项只剩 $w^*(b-c)=-w^*Da$。新增常数 $c^*b=-x^*Py-y^*Qx$ 消去原常数的交叉项，留下 $-(|x|^2+|y|^2)/2$。

归一化复 Gaussian 积分在矩阵 $I$、线性参数 $-Da$ 时等于 $1$。因此积分恰为 $e(y)e(x)$，给出真空的再生恒等式。 [数学证明 · 带线性项的复 Gaussian 积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean 源码 · 平移扭转卷积并以单位矩阵求积分](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=59#L54)

### L61 norm_holCoord

每个坐标只可能取原值或其共轭，两者模相等。先得到 $|\zeta(y)_i|=|y_i|$，再取坐标最大值得 $\|\zeta(y)\|_\infty=\|y\|_\infty$。 [Lean 源码 · 逐坐标核对共轭与模长](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=62#L61)

### L64 exists_norm_eval_le_exp

设 $P=\sum_\nu a_\nu X^\nu$，取 $k$ 为各坐标次数上界的和，$C=\sum_\nu|a_\nu|$。因 $|x_i|\le r=\|x\|_\infty\le e^r$，各单项式的模不超过 $e^{|\nu|r}\le e^{kr}$。逐项取模求和，得 $|P(x)|\le C e^{kr}$。 [Lean 源码 · 对系数和应用逐坐标指数界](/?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean&view=source&end=68#L64)
