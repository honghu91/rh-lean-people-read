# 无穷 theta 截面的唯一性与全纯性

记 $\widetilde f(x)=\theta(\varrho(x)f)$，$\operatorname{realVec}y$ 是在有限部分放零的 Fock 坐标嵌入。这里的全纯性结论使用所有坐标签名为正，且 $f$ 被无穷真空投影固定。 [数学证明 · theta 求值与有理准周期性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add)

### L14 Space.continuous_realVec

每个无穷坐标是固定尺度乘一个连续坐标投影，有限坐标是零。由积拓扑得到 $\operatorname{realVec}$ 连续。 [Lean 源码 · 逐坐标验证实向量嵌入连续](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=14#L13)

### L18 Space.entireTheta

定义 $\Theta_f(y)=\widetilde f(\operatorname{realVec}y)/e_\infty(y)$。除以非零真空等价于乘上 $\exp(|y|^2/2)$。 [Lean 源码 · 消去 theta 截面的 Gaussian 因子](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=18#L16)

### L22 Space.eq_zero_of_realVec

设 $\widetilde f$ 在所有有限分量为零的点上消失。记 $X$ 为 $V$ 的标架。考虑 $x=X^{-1}(u,q_f)$，其中 $u$ 为任意无穷向量，$q\in E^n$，$q_f$ 是其有限对角嵌入。取有理位移 $\gamma'=X^{-1}(-q)_{\mathbb A}$，则 $x+\gamma'$ 的有限分量为零，因此也可写成 $\operatorname{realVec}y$。有理准周期性给出 $\widetilde f(x)=\beta(\gamma',x)\widetilde f(x+\gamma')=0$。

由数域在有限阿代尔中的稠密性，这些 $x$ 在全阿代尔空间稠密，因为 $X^{-1}$ 是同胚。$\widetilde f$ 连续，故处处为零。由 theta 求值的单射性得 $f=0$。 [数域嵌入有限阿代尔的稠密性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean 源码 · 用有理位移消去有限坐标，再以稠密性延拓](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=26#L20)

### L28 Space.entireTheta_eq_integral

设签名全正，且 $P^\infty f=f$。写 $f=I(e_\infty,f)$。由积分作用的等变性，$\varrho(\operatorname{realVec}y)f=I(U(y)e_\infty,f)$。对它取 $\theta$，再除以 $e_\infty(y)$。theta 的积分公式及 Gaussian 平移式给出

$$
\Theta_f(y)
=\int \exp\!\left(\sum_p y_p\bar w_p\right)e_\infty(w)\widetilde f(\operatorname{realVec}w)\,d\mu_\infty(w).
$$

这里 $\zeta(x)=\bar x$，所以核的指数 $\zeta(y)^*\zeta(w)$ 等于 $\sum_p y_p\bar w_p$。 [数学证明 · theta 泛函与无穷积分交换](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FRealData.lean#l20-spacetheta_integrated) · [数学证明 · 真空的位移公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l44-beta_mul_realvac) · [Lean 源码 · 识别全正签名下的积分核](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=32#L28)

### L36 Space.differentiable_entireTheta

L28 的被积函数对 $y$ 全纯。固定 $y_0$，邻域内可取 $\|y\|_\infty\le R$。设无穷坐标总数为 $m$，指数的实部至多 $mR\|w\|_\infty$。又 $|\widetilde f(\operatorname{realVec}w)|\le\|\theta\|\|f\|_1$，故整个被积函数由某常数乘 $\exp(mR\|w\|_\infty)e_\infty(w)$ 支配。该函数可积。用积分号下复微分定理，得 $\Theta_f$ 在 $y_0$ 复可微。任取 $y_0$，故 $\Theta_f$ 全纯。 [数学证明 · 指数乘 Gaussian 可积](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l49-integrable_exp_mul_realvac) · [数学证明 · 局部可积支配下的复微分](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l95-eventually_differentiableat_integral) · [Lean 源码 · 对每个中心建立同邻域的积分支配](/?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean&view=source&end=41#L34)
