# CM 曲线的局部高度与整数形式参数

### L32 expSubst

在 $\mathbb C_p$ 上取普通形式指数级数，并把多变量级数 $a$ 代入其变量。后续使用零常数项保证此代入按次数定义。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L32)

### L34 constantCoeff_subst_mv

按代入的系数公式，常数项来自各 $a^j$ 的常数项乘原级数第 $j$ 项系数。因 $a(0)=0$，只有 $j=0$ 项保留，所得就是原常数项。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=35#L34)

### L37 expSubst_add

取 $E=\exp(-a-b)$。对 $E\exp(a+b)$ 和 $E\exp(a)\exp(b)$ 分别计算常数项及每个偏导。零常数项使两个积的常数项都为 $1$。由指数级数求导和代入链式法则，偏导中 $-\partial a-\partial b$ 与 $\partial a+\partial b$ 抵消，故所有偏导为零。用特征零上的 MvPowerSeries.pderiv.ext，两积都等于 $1$。依逆元唯一性，$\exp(a+b)=\exp(a)\exp(b)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=40#L37)

### L42 expSubst_sum

按有限集归纳。空和为零，代入指数得 $1$，与空积一致。添入一项时，已有和及新项常数项都为零，用 expSubst_add，再代入归纳假设。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=44#L42)

### L46 norm_natCast_eq_inv_pow_padicValNat

由 PadicComplex.norm_extends'，自然数在 $\mathbb C_p$ 的范数等于其在 $\mathbb Q_p$ 的范数。对 $n\ne0$ 应用 Padic.norm_eq_zpow_neg_valuation，并将负整数幂写成 $p^{-1}$ 的自然数幂。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=47#L46)

### L51 padicValNat_factorial_mem_Icc

由 Legendre 公式，$(p-1)v_p(n!)=n-s_p(n)$，其中 $s_p(n)$ 是 $p$ 进位数和。$n<p^K$ 给出至多 $K$ 个数位，每位介于 $0$ 和 $p-1$ 之间。于是 $0\le s_p(n)\le K(p-1)$。因 $p>1$，除以 $p-1$ 后得到闭区间的两侧。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=55#L51)

### L57 rpow_le_norm_factorial

对 $n<p^n$（可用 Nat.lt_pow_self）应用上一条的右侧，得 $v_p(n!)\le n/(p-1)$。因 $p>1$，取 $p$ 的相反指数幂反转顺序，再用非零阶乘的范数公式。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=59#L57)

### L61 subst_rescale_eq_subst_smul

将 rescale 识别为先代入 $cX$。用 subst_comp_subst_apply 把随后代入 $a$ 合并为一次代入；由 subst_smul 和 subst_X，$(cX)(a)=ca$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=62#L61)

### L69 CMLattice.constantCoeff_taylorVia

taylorAtZero 的常数项为 $f(0)$，逐系数施用 $\iota$ 后得到 $\iota(f(0))$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=70#L69)

### L72 CMLattice.derivative_taylorVia

逐次数 $j$，左边系数为 $(j+1)\iota(f^{(j+1)}(0))/(j+1)!$，右边是 $\iota(f^{(j+1)}(0))/j!$。特征零使阶乘可消去，故系数相等。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=73#L72)

### L77 CMLattice.taylorAtZero_congr

集合 $\{z:z+C.t\notin C.\Lambda\}$ 是包含 $0$ 的开集，因为格闭且 $C.t$ 在格外。两函数在该开集相等，Set.EqOn.iteratedDeriv_of_isOpen 给出每阶导数在零处相等，因此 Taylor 系数逐项相同。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=79#L77)

### L81 CMLattice.taylorVia_curve_eq

Weierstrass 方程在 $z+C.t\notin C.\Lambda$ 上成立。由 taylorAtZero_congr 在零附近取 Taylor 展开，再逐系数用环同态 $\iota$，展开保持加法和乘法，得到级数方程。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=84#L81)

### L86 CMLattice.derivative_taylorVia_translatedWp

用 derivative_taylorVia 交换导数和展开，再代入逐点等式 C.deriv_translatedWp。Taylor 展开保持加法及常数乘法，所以结果为 $2\phi+\iota(a_1)\xi$，其中 $\xi,\phi$ 为两平移函数的展开。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=89#L86)

### L91 CMLattice.derivative_taylorVia_translatedWpDeriv

在 $z+C.t$ 位于格外的开集用 deriv_translatedWpDeriv_eq，以 taylorAtZero_congr 把等式移至零点 Taylor 展开。再用 derivative_taylorVia 和加乘相容性，得到 $1+3\xi^2-\iota(a_1)\phi$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=94#L91)

### L106 CMLattice.norm_disc_eq_one

记 $\gamma=(1+i\sqrt d)/2$ 为二次整数环生成元。令 $v(C)=240G_4(C)/\operatorname{sumInvPow}_4(C.t-\gamma C.t)-16$，并写 $a(C)=|\iota(v(C))|$。设 $I=(1,-\gamma/2)$ 为用来放大格的分式理想。先比较相邻数据 $C,D$，后者的格由前者的格乘该理想再缩放得到。记 $T=\gamma C.t$。由二扭点条件及整数环作用，撤去缩放后，$D$ 的格是 $C.\Lambda$ 与 $T+C.\Lambda$ 的不交并。将倒数四次幂和在这两个陪集上拆开，并提出缩放因子的负四次幂。在 $C.t-T$ 和零点应用这一恒等式，再代入 phiThetaCube_spec、a₁_sq、g₂_eq 及 Weierstrass 导数恒等式，化简得到 [$\operatorname{phiThetaCube}$ 的坐标恒等式及证明](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l342-cmlatticephithetacube_spec)
$$
v(D)=-(a_1(C)^4-64)v(C),\qquad
(48+v(C)+a_1(C)^4-64)(-v(D))=4096.
$$

第二个等式给出 $v(D)$ 非零，第一个等式从而给出 $v(C)$ 非零。特别地，若 $a(C)=a(D)$，第一个等式给出判别式的范数为 $1$。写 $A=a(C),D_0=a(D),q=|\iota(4096)|$。两式还给出 $(q\le D_0\ \land\ A\notin(1,D_0))\iff D_0\le A\le1$。若 $D_0\le A\le1$，则判别式的范数 $D_0/A\le1$，由超度量不等式和第二式得 $q\le D_0$。反向，由关于 $q$ 的不等式得 $|\iota(48+v(C)+a_1^4-64)|\le1$。若 $A,D_0/A$ 不相等且有一项大于 $1$，唯一最大范数会使和的范数大于 $1$。若两项相等且大于 $1$，则 $1<A<D_0=A^2$，与区间条件矛盾。因此 $D_0\le A\le1$。

对 $I$ 的理想类乘积归纳。乘积对应经过中间 CM 格并复合非零缩放。为合成范数关系，注意 $q\le1$。上述等价式将相邻范数 $A,B$ 分成三种情形。若 $A<q$，则 $A<B<q$。若 $q\le A\le1$，则 $q\le B\le A$。若 $A>1$，则 $B<q$ 或 $B>A$。这些规则可复合，首尾范数仍满足同一等价式。只有中间区间允许首尾相等，此时中间各项也都相等，用第一步便知原格的判别式是单位。取 $I$ 的幂，指数为理想类群的阶。这个幂的理想类是主类，故首尾数据都可取为 $C$，得到所求结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=137#L106)

### L139 norm_lt_one_of_eq_mul_add_mul

$\|x\|,\|y\|$ 至多为 $1$，所以 $\|xu\|$ 和 $\|yv\|$ 各自小于 $1$。超度量不等式把和的范数界在两者的最大值之下，仍小于 $1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=141#L139)

### L153 CMLattice.norm_a₁_le_one

$a_1^4-64$ 的像范数为 $1$，$64$ 的范数至多为 $1$。赋值整数环对加法封闭，所以 $a_1^4$ 的像在整数环内，取非负范数的四次根即得结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=154#L153)

### L158 CMLattice.naiveHeight

在固定 $p$ 进嵌入下分别取 $\sigma(w)$ 与 $\theta(w)$ 的范数，以二者最大值作局部高度。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L158)

### L160 CMLattice.naiveHeight_spec

$\sigma$ 和 $\theta$ 无公共零点，故可取其中一个在 $p$ 进嵌入下的非零值 $c$ 达到高度。置 $a=\iota_p(\sigma(w))/c$、$b=\iota_p(\theta(w))/c$、$x=\iota_p(\sigma(2w))/c^4$、$g=\iota_p(\operatorname{phiThetaCube}(w))/c^3$，于是 $|a|,|b|\le1$ 且有一项等于 $1$。倍乘等式给出归一化的 $\theta(2w)$ 为 $b^4-a^4$，以及 $x^2=(ab)^2(4(a^4+b^4)+a_1^2(ab)^2)$，其中 $a_1$ 已读入 $\mathbb C_p$。由 $a_1$ 整性与超度量性，两倍乘坐标的范数均至多为 $1$。若两者都小于 $1$，因 $a=1$ 或 $b=1$，令 $u=(ab)^2$ 则 $|1-u^2|<1$。令 $B=a_1^2-8u$，展开上式得
$$
a_1^4-64=Bx^2+(B(B+12u)-64)(1-u^2).
$$
两系数都在整数环，右侧由 L139 范数小于 $1$，与判别式为单位矛盾。因此倍乘高度恰为原高度的四次幂。最后，phiThetaCube_sq_add 归一化为 $g^2+a_1a^2bg=a^6+a^2b^4$。若 $|g|>1$，$g^2$ 严格支配其余项，矛盾。所以 $|g|\le1$，复原尺度即得第三个估计。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=176#L160)

### L181 CMLattice.norm_monomialSection_le

展开单项式 $\theta^a\sigma^{2b}G^c$。前两项范数由高度定义控制，$G$ 的范数由 naiveHeight_spec 控制在高度的三次幂。用范数乘法性，指数相加为 $a+2b+3c$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=182#L181)

### L190 CMLattice.norm_translate_le_naiveHeight_pow

记 $H,H'$ 为两数据的高度，$U_y$ 为目标上的度一扭平移。定义
$$
r(z)=\frac{|\iota_p(U_y1(az))|H'(az+y)}{H(z)^N}.
$$
分母由 naiveHeight_spec 为正。先证 $r$ 有界。度 $m$ 的截面由相应单项式张成，每项的估计由 norm_monomialSection_le，故任何截面的范数相对 $H^m$ 有常数界。$ny\in\Lambda'$ 使 $y$ 属于度 $2n$ 的对偶格，因而 $\sigma^{2n}$ 和 $\theta^{2n}$ 的扭平移仍为度 $2n$ 的截面；沿同源映射拉回成为度 $2nN$。用 thetaShift_pow 和 $2n>0$ 开方，得度一两扭平移分别相对 $H^N$ 有界，取两项最大值就是 $r$ 的统一界。

写 $r_0$ 为目标对自己的恒等同源映射所得比值，$M=\sup r$。在假设 $r_0\le\max(1,r)$ 下，若 $M>1$，则 $r$ 与 $r_0$ 都不超过 $M$。展开扭平移指数并用 $H(2z)=H(z)^4$ 和目标同样的倍乘式，得 $r(z)^4=r(2z)r_0(2az+y)\le M^2$。取上确界得到 $M^4\le M^2$，矛盾。对恒等同源映射先应用此论证，比较假设自动成立，所以 $r_0\le1$；再对原同源映射应用，得 $r\le1$。度 $m$ 的扭平移因子是度一的 $m$ 次幂，结合 $g$ 在 $az+y$ 的假设，便得 $H(z)^{mN}$ 的界。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=214#L190)

### L222 IsSeriesGenerator

要求 $T$ 的常数项为零、一次系数为 $1$。对任意 $f$，属于 $A$ 当且仅当存在赋值整数环上的形式级数 $g$，使 $f=g(T)$，这里先把 $g$ 的系数包含进 $\mathbb C_p$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=223#L222)

### L228 constantCoeff_rescale

rescale 把次数 $j$ 的系数乘以 $a^j$。常数项对应 $j=0$，因子为 $1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=229#L228)

### L231 rescale_smul

逐次数，两边系数都是 $a^j$ 与 $c$ 乘原系数，系数环交换，所以两者相等。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L231)

### L233 constantCoeff_subst_eq

将 L34 用于单变量情形。由 $T$ 的常数项为零，代入后的常数项就是原级数的常数项。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=234#L233)

### L241 coeff_one_subst

用 coeff_subst' 展开一次系数。零次幂是常数，其一次系数为零；对 $j\ge2$，因 $T$ 无常数项，$T^j$ 至少二次。故只剩 $j=1$，给出 $[X]f$ 乘 $[X]T$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=242#L241)

### L244 rescale_subst

把 rescale 写成代入 $aX$。应用代入结合律，内层 $T$ 先代入 $aX$，即 $f(T(aX))$，而 $T(aX)$ 就是 rescale $a$ 作用于 $T$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=245#L244)

### L247 continuous_subst

对每个目标系数，用 coeff_subst_finite 把系数公式限制到同一个有限索引集。目标系数成为输入系数的有限线性组合，乘数只依赖给定的 $T$，故对逐系数拓扑连续。逐坐标连续性给出整个代入映射的连续性。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=249#L247)

### L253 IsSeriesGenerator.exists_subst_inverse

因为 $T$ 常数项为零且一次系数为 $1$，用 substInvOfIsUnit 取复合逆 $Z$，其常数项为零，两向复合都为 $X$。若 $f=g(T)$，代入 $Z$ 得 $f(Z)=g$ 在系数包含的像中。反之对 $f(Z)=g$ 再代入 $T$，得 $f=g(T)$，于是属于 $B$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=256#L253)

### L258 IsSeriesGenerator.generator_mem

在生成元的定义中取整数系数级数 $g=X$，其代入 $T$ 后为 $T$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source#L258)

### L260 IsSeriesGenerator.smul_mem

用 exists_subst_inverse 在 $Z$ 坐标检验成员关系。代入对标量线性；若 $f(Z)$ 各系数在整数环，且 $|c|\le1$，则 $c f(Z)$ 各系数仍在整数环。代回得结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=261#L260)

### L263 IsSeriesGenerator.norm_coeff_le_one

写 $f=g(T)$，其中 $g$ 整系数。由 constantCoeff_subst_eq，$f$ 的常数项是 $g$ 的常数项；由 coeff_one_subst 及 $[X]T=1$，它们的一次系数也相同。两项均属于整数环。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=264#L263)

### L266 IsSeriesGenerator.of_mem

写 $f=g(T)$，其中 $g$ 为整数系数级数。常数及一次系数公式给出 $g(0)=0$、$[X]g=1$，因此在整数环上 $g$ 有复合逆。每个整系数 $h$ 都可写成 $u(g)$，取 $u=h\circ g^{-1}$ 即可。于是 $h(T)=u(f)$。反向，$u(f)=(u\circ g)(T)$，整数系数及代入存在性由 $g(0)=0$ 保证。这与 $f$ 的给定首两项一起得到 IsSeriesGenerator。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=270#L266)

### L272 IsSeriesGenerator.exists_mul_eq_one

写 $f=g(T)$。因代入保常数项，$g$ 的常数项范数为 $1$，是赋值整数环单位。形式幂级数单位判据给出整数系数逆 $u=g^{-1}$。代入保乘法，所以 $u(T)\in B$ 且 $f u(T)=1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=274#L272)

### L276 IsSeriesGenerator.rescale_mem

写 $f=g(T)$ 及 $T(aX)=u(T)$，其中 $g,u$ 都有整数系数。比较常数项得 $u(0)=0$。由 rescale_subst 和代入结合律，$f(aX)=g(u(T))=(g\circ u)(T)$，复合仍为整数系数级数，故属于 $B$。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=278#L276)

### L284 CMLattice.phiSeriesRing

先将赋值整数环上级数逐系数包含到 $\mathbb C_p[[X]]$，再代入 $\phi$ 的 Taylor 级数。后者常数项为零，故代入是环同态。两映射复合的像构成所定义子环。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=285#L284)

### L290 CMLattice.isSeriesGenerator_translatedWpDeriv

$\phi$ 的 Taylor 级数在零处常数项为零、一次系数为 $1$，由平移导函数在零点的值及一阶导值计算得到。phiSeriesRing 的像定义恰给出所有整数级数代入 $\phi$ 的成员判据。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=291#L290)

### L293 CMLattice.taylorVia_translatedWp_mem_phiSeriesRing

在整数环的形式幂级数环上考虑首一多项式 $U^3+(1-a_1X)U-X^2$，$a_1$ 可用整数环元素表示。模 $(X)$，零是根且关于 $U$ 的导数为 $1$。用 HenselianRing.is_henselian 提升得常数为零的整系数根 $g(X)$。将 $X$ 代入 $\phi$ 的展开，得 $g(\phi)$ 满足同一个三次式。由 taylorVia_curve_eq，$\xi$ 的展开也满足它，且两者常数项都为零。在局部环 $\mathbb C_p[[X]]$ 中，两个根的差因式所余的因子常数项为 $1$，是单位。由 IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub，二根相同，因此 $\xi=g(\phi)$ 属于所需子环。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=298#L293)

### L302 CMLattice.deriv_mem_phiSeriesRing

写 $f=g(\phi)$，其中 $g$ 整系数。$g'$ 仍整系数，故 $g'(\phi)$ 属于子环。由 derivative_taylorVia_translatedWpDeriv，$\phi'=1+3\xi^2-a_1\phi$；$\xi$ 已由上条进入子环，$\phi$ 是生成元，乘整数标量 $a_1$ 保持成员关系，所以 $\phi'$ 也在子环。由形式链式法则 $f'=g'(\phi)\phi'$，乘法封闭即得结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean&view=source&end=306#L302)
