# 酉群上的右乘方向导数

记 $J=\operatorname{diag}(\varepsilon)$，$\mathfrak u(J)$ 为矩阵满足 $X^*J+JX=0$ 的实 Lie 代数。群曲线取 $g\exp(tY)$，因此速度向量写成 $gY$。 [Lie 代数与指数的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l22-unitarylie)

### L21 SmoothMat

在复矩阵空间上取所有作为实变量函数的无穷次连续可微映射。它们的和、零函数和复常数倍仍光滑，所以构成复子空间。 [Lean 源码 · 光滑函数对线性运算封闭](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=22#L20)

### L24 SmoothMat.differentiable

无穷次连续可微蕴含一次 Fréchet 可微，因此每个这样的函数在实标量下可微。 [Lean 源码 · 取一阶可微性](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=25#L24)

### L29 expU_zero

零矩阵的指数级数只剩常数项 $I$。酉群元素由其底层矩阵确定，所以 $\exp_U(0)=1$。 [Lean 源码 · 在矩阵中计算零的指数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source#L29)

### L31 U.continuous_mat

从酉群取其底层矩阵是连续的子空间投影。 [Lean 源码 · 连续投影的复合](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source#L31)

### L33 continuous_expU

矩阵指数连续，且 Lie 代数到矩阵空间的包含连续。其复合等于酉指数的底层矩阵。通过矩阵坐标检验酉群值函数的连续性，即得结论。 [Lean 源码 · 将酉指数的连续性归到矩阵指数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=34#L33)

### L36 hasDerivAt_expU

对实数 $t$，固定 $Y$ 后有 $\frac{d}{dt}\exp(tY)=\exp(tY)Y$，由指数级数逐项求导得到。左乘固定的 $g$ 为线性映射，因此 $\gamma(t)=g\exp(tY)$ 满足 $\gamma'(t)=\gamma(t)Y$。 [Lean 源码 · 指数的导数与左乘](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=37#L36)

### L43 SmoothU

将矩阵空间上的光滑函数限制到符号酉群，取这个线性限制映射的像，作为该群上的光滑函数空间。 [Lean 源码 · 用矩阵函数的限制定义群上光滑函数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=43#L42)

### L50 GlModule.onRange

若线性映射 $\iota$ 的核对所有 $\rho(X)$ 不变，作用可下降到商空间 $M/\ker\iota$。将商空间经 $[v]\mapsto\iota(v)$ 同构到 $\operatorname{im}\iota$，输运所得作用。这个输运保持线性及交换子关系，并且在像上满足 $\rho_{\rm im}(X)\iota(v)=\iota(\rho(X)v)$。 [Lean 源码 · 先取商再经同构输运作用](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=54#L48)

### L58 unitaryLiePart

记 $X^\sharp=J^{-1}X^*J$。因为 $J$ 为 Hermitian，$\sharp$ 是反线性对合。取 $P(X)=(X-X^\sharp)/2$，得到 $P(X)^\sharp=-P(X)$，恰为 $\mathfrak u(J)$ 的条件。 [Lean 源码 · 投影到共轭对合的负部分](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=59#L56)

### L61 eq_unitaryLiePart_add_I_smul

由 $\sharp$ 的反线性，

$$
\mathrm iP(-\mathrm iX)=\tfrac12(X+X^\sharp).
$$

加上 $P(X)$ 得 $X$。于是每个复矩阵都是两个实酉 Lie 代数元素的复线性组合。 [Lean 源码 · 展开两份投影并相加](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=62#L61)

### L66 rightDerivMat

对 $Y\in\mathfrak u(J)$，定义 $R_Y f(x)=Df(x)[xY]$。$Df$ 与向量场 $x\mapsto xY$ 光滑，所以输出仍光滑。对任意复矩阵，以 $R_X=R_{P(X)}+\mathrm i R_{P(-\mathrm iX)}$ 作复线性延拓。投影分解显示对 $X$ 的复线性，对 $f$ 的复线性则来自导数。 [Lean 源码 · 构造两个实方向的复线性组合](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=70#L64)

对两个实 Lie 方向 $X,Y$，微分算子的交换子等于向量场括号作用在 $f$ 上。确切地说，两个二阶导数项由对称性抵消，余下 $Df(x)[(xX)Y-(xY)X]=R_{[X,Y]}f(x)$。两边对方向参数复双线性，故该公式延到全部复矩阵，验证了 $\mathfrak{gl}_N(\mathbb C)$ 模的交换子条件。 [Lean 源码 · 通过向量场括号验证交换子关系](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=73#L70)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=73#L66)

### L77 rightDeriv

设矩阵空间上的光滑函数在酉群上恒为零。沿每条 $g\exp(tY)$，其限制曲线也恒为零，在 $t=0$ 的导数为零。链式法则将该导数识别为 $R_Yf(g)$，复线性延拓给所有 $X$ 的 $R_Xf$ 也在群上为零。因此限制映射的核在作用下保持。取上一条的像模作用，得到群上光滑函数的右乘方向导数。 [Lean 源码 · 证明限制映射的核对方向导数不变](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=79#L75)

### L83 SmoothU.continuous

群上光滑函数来自一个矩阵光滑函数。后者可微，因而连续。与群的矩阵包含复合，得到原函数连续。 [Lean 源码 · 由光滑延拓的连续性取限制](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=84#L83)

### L88 hasDerivAt_curve

若群中曲线满足 $\gamma'(t)=\gamma(t)X$，对 $\gamma(t)^*J\gamma(t)=J$ 求导，得 $X^*J+JX=0$，所以 $X$ 本身为酉 Lie 方向。取 $f$ 的矩阵光滑延拓 $F$，链式法则给导数 $DF(\gamma(t))[\gamma(t)X]$。限制到群上，这正是 $R_Xf(\gamma(t))$。由于右导数已经下降到限制像，该表达不依赖延拓。 [Lean 源码 · 先验证切向条件，再应用链式法则](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=93#L86)

### L95 hasDerivAt_rightDeriv_expU

取曲线 $\gamma(t)=g\exp(tY)$，指数导数给 $\gamma'(t)=\gamma(t)Y$。将它用于上一条，得到 $t\mapsto f(\gamma(t))$ 的导数为 $R_Yf(\gamma(t))$。 [Lean 源码 · 把指数曲线代入群上的链式法则](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=97#L95)

### L99 rightDeriv_eq_fderiv

设 $F$ 在 $g$ 处有复 Fréchet 导数 $D$，且在群上与 $f$ 相同。对实酉 Lie 方向 $Y$，沿 $g\exp(tY)$ 在零处求导，链式法则给 $D(gY)$，群上的公式给 $R_Yf(g)$。导数唯一，所以两者相等。再以 $X=P(X)+\mathrm iP(-\mathrm iX)$ 分解，并用 $D$ 的复线性，得到 $R_Xf(g)=D(gX)$。 [Lean 源码 · 比较曲线导数并复线性延拓](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=102#L99)

### L104 rightDeriv_comp_clm

若在 $g$ 的某邻域内 $f'=L\circ f$，其中 $L$ 连续复线性，则对该邻域内每个 $y$，指数曲线在 $t=0$ 附近仍留在邻域内。沿曲线的导数等于原导数再作用 $L$。先在实际酉 Lie 方向上应用导数唯一性，再利用复线性，得邻域内 $R_Xf'=L\circ R_Xf$。 [Lean 源码 · 用曲线的局部相等性比较导数](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=108#L104)

### L110 one_le_cast_card

非空有限集至少含一个元素，所以其自然数基数至少为一。转入实数保持顺序。 [Lean 源码 · 对非空基数的下界转标量](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean&view=source&end=111#L110)
