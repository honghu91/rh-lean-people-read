# 阿代尔真空函数与 Heisenberg 字符

设 $E$ 是带 Weil 数据的 CM 数域，$j\in E$ 满足 $\bar j=-j$，$c_0\in E$ 满足 $c_0+\bar c_0=1$，$\alpha$ 是归一化有限 idèle。记 $\psi$ 和 $\psi_f$ 为全局和有限加性字符，$x_v$ 和 $x_f$ 为向量 $x$ 的无穷和有限分量。

### L14 vacuumFn

真空函数由 Gaussian、有限整格指标和有限二次相位相乘而成。

$$
e(x)=\exp\!\left(-\pi\sum_{i,v\mid\infty}\Im\Phi_v(j)\,|x_{i,v}|^2\right)
\mathbf 1_{\alpha\widehat{\mathcal O}_E^n}(x_f)\,
\psi_f\!\left(\frac{c_0j}{2}\sum_i\overline{x_{i,f}}x_{i,f}\right).
$$

指标要求每个 $\alpha^{-1}x_{i,f}$ 都整。按无穷和有限坐标分别换元，可将这一定义化成实真空与归一化有限真空的积。 [数学证明 · 阿代尔分解后的真空](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l254-adelicsum) · [Lean 源码 · 真空的无穷因子、有限支撑和相位](/?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean&view=source&end=16#L12)

### L20 adelicHeis

令 $\varepsilon_s$ 为阿代尔标准型。它在无穷位是 $\operatorname{diag}(s_i)$，在有限位是单位矩阵。双字符是

$$
\beta(x,y)=\psi\!\left(\frac j2\,y^*\varepsilon_s x\right).
$$

加性字符和 Hermitian 型的可加性使 $\beta$ 在两变量上都将和变成积。对 $x=y$，参数 $a=(j/2)x^*\varepsilon_s x$ 满足 $\bar a=-a$。由 $\psi(a)=\psi((a+\bar a)/2)$ 得 $\beta(x,x)=1$。字符取单位圆值且连续，矩阵配对也连续，故这给出了 Heisenberg 数据。 [阿代尔标准型的无穷与有限分量](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l126-stdform) · [引用引理 · 全局加性字符的共轭平均恒等式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [Lean 源码 · 验证双字符与对角恒等式](/?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean&view=source&end=24#L18)
