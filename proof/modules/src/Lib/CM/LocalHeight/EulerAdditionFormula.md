# CM 形式参数的 Euler 加法公式

### L19 CMLattice.multiPhiRing

令 $Y$ 为 $\phi$ 的 Taylor 级数。对每个 $i$，将线性形式 $\sum_x\mu_{i,x}z_x$ 代入 $Y$，得到零常数项级数 $Y_i$。先把系数从 $\mathbb C_p$ 的赋值环嵌到 $\mathbb C_p$，再以 $Y_i$ 代换第 $i$ 个变量。零常数项保证该代换成立，取该环同态之像即为所述多变量子环。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean&view=source&end=20#L19)

### L23 CMLattice.subst_mem_multiPhiRing

取赋值环上的一元级数 $g$，使 $v=g(Y)$。将 $g$ 只放在第 $i$ 个形式变量上，得到系数仍在赋值环中的多变量级数。沿 L19 的代换，其值是 $g(Y_i)$。由系数映射与代换交换及代换结合律，这也是把该线性形式代入 $v$ 的所得值。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean&view=source&end=25#L23)

### L29 CMLattice.translatedWpDeriv_add_mem_multiPhiRing

令 $X_i,Y_i$ 为在 $z_i$ 处的两个平移 Weierstrass 坐标的级数，$a=\iota_p(a_1)$，$m=X_0X_1$。由 L23、`taylorVia_translatedWp_mem_phiSeriesRing` 和参数的生成性质，$X_i,Y_i$ 属于目标环。$|a|\le1$，故 $a$ 的常数级数也属于它。目标环是赋值环上幂级数环的同态像，因而是局部环。$m$ 的常数项为零，故经常数项同态它不可能是单位。`IsLocalRing.isUnit_one_sub_self_of_mem_nonunits` 于是给出同环中的 $u=(1-m)^{-1}$。 [单变量级数沿线性形式代入](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean#l23-cmlatticesubst_mem_multiphiring) · [平移横坐标的整性](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l293-cmlatticetaylorvia_translatedwp_mem_phiseriesring) · [参数的生成性质](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l290-cmlatticeisseriesgenerator_translatedwpderiv)

令
$$
\begin{aligned}
F={}&(1+mu)^2\bigl((1+m)(Y_0+Y_1)-aY_0Y_1\bigr)\\
 &+u^3\bigl((3+m)(X_0+X_1)+a^2m\bigr)
       \bigl(X_0Y_1+X_1Y_0+am\bigr).
\end{aligned}
$$
由环运算封闭，$F$ 属于目标环。下面以形式级数等式识别它。设 $D=\partial_{z_0}-\partial_{z_1}$。微分公式给出 $DX_i=(-1)^i(2Y_i+aX_i)$、$DY_i=(-1)^i(1+3X_i^2-aY_i)$。对 $u(1-m)=1$ 求导给 $Du=u^2Dm$。将这些代入 $DF$ 的乘积法则，用两条曲线等式 $Y_i^2+aX_iY_i=X_i^3+X_i$ 和 $u(1-m)=1$ 化简，得 $DF=0$。另一方面 $D$ 也消去只经 $z_0+z_1$ 代入的 $Y$。在 $z_0=0$ 时，$X_0,Y_0$ 都为零，$F$ 与该代入同为 $Y_1$。 [曲线方程的 Taylor 级数恒等式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l81-cmlatticetaylorvia_curve_eq) · [横坐标的微分公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l86-cmlatticederivative_taylorvia_translatedwp) · [纵坐标的微分公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l91-cmlatticederivative_taylorvia_translatedwpderiv)

最后，若两个级数有同一 $D$ 值且在 $z_0=0$ 相同，就按 $z_0$ 指数归纳比较系数。已知指数不超过 $r$ 的系数相同，则在 $D$ 的系数等式中，$\partial_{z_1}$ 部分已相同，$\partial_{z_0}$ 部分给第 $r+1$ 层系数之差乘 $r+1$ 为零。系数域特征零，故差为零。因而 $F=Y(z_0+z_1)$，所需级数在该环中。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean&view=source&end=50#L29)
