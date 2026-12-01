# Weierstrass 曲线、一致化与 CM 格的 theta 函数

### L34 PeriodPair.exists_weierstrassP_eq_of_cubic

由 thetaSpace_two_eq_span，截面 $Q-x\sigma^2$ 属于 $(2H,\chi^2)$ 的 theta 空间，其中 $Q=\wp\sigma^2$ 在格外，在格点取 $\sigma'^2$。格点上 $\sigma'$ 非零，故零点只能在格外。若处处非零，由 eq_exp_of_ne_zero 得 $2H$ 的 Riemann 形式为零，与正性所给的非退化性矛盾。在一个零点 $z$，$\sigma(z)\ne0$，故 $\wp(z)=x$。由 Weierstrass 方程，$\wp'(z)^2=y^2$；若符号相反则改取 $-z$，因 $\wp$ 偶而 $\wp'$ 奇。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=39#L34)

### L43 analyticAt_

$z$ 在格的补集，在格外邻域使用 analyticOnNhd_weierstrassP。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L43)

### L45 analyticAt_

同样在格外邻域使用 analyticOnNhd_derivWeierstrassP，得 $\wp'$ 在 $z$ 解析。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L45)

### L49 sigma_two_mul

固定 $z$，在格外对 $w$ 的 sigma 加法公式求导，再置 $w=z$。$\sigma(0)=0$、$\sigma'(0)=1$，左侧导数为 $-\sigma(2z)$；右侧只剩 $\wp'(z)\sigma(z)^4$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=51#L49)

### L53 derivWeierstrassP_eq_zero_iff

格外 $\sigma(z)\ne0$，故 L49 给 $\wp'(z)=0$ 当且仅当 $\sigma(2z)=0$，再用 sigma_eq_zero_iff。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=54#L53)

### L56 deriv_derivWeierstrassP

在格外求导 Weierstrass 方程，得 $2\wp'(\wp''-6\wp^2+g_2/2)=0$。在 $\wp'(z)\ne0$ 时可消去。若 $\wp'(z)=0$，L53 给 $2z\in\Lambda$。对 L49 求导，得 $2\sigma'(2z)=-\wp''(z)\sigma(z)^4$，故 $\wp''(z)\ne0$，因为格点是 $\sigma$ 的单零点。对前述乘积恒等式在格外再求导，于 $z$ 只剩 $2\wp''(z)(\wp''(z)-6\wp(z)^2+g_2/2)=0$，这次消去 $\wp''(z)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=62#L56)

### L65 taylorAtZero

给形式幂级数的第 $n$ 个系数指定 $f^{(n)}(0)/n!$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L65)

### L69 taylorVia

逐系数沿环同态 $\iota$ 输送 taylorAtZero，得到目标半环中的形式级数。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L69)

### L72 linearSeries

在多变量形式级数环中，对每个指标取 $c_i X_i$，再对有限指标求和。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=73#L72)

### L76 quadGen

在 $\mathbb C$ 中取 $\omega=(1+i\sqrt d)/2$，平方根由实数嵌入。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L76)

### L79 quadInt

将二次域 $K$ 的整数环包含到 $K$，再沿指定复嵌入取像子环。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L79)

### L83 CMLattice

在周期基的基础上，指定 $t\notin\Lambda$ 且 $2t\in\Lambda$，并给 $g_2=12\wp(t)^2-4$、$a_1^2=12\wp(t)$。当 $d\ne0$，还要求整数环的像作用保持格，且 $\omega t$ 和 $\bar\omega t$ 均在格外。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=91#L83)

### L96 CMLattice.Λ

取 CMLattice 所继承周期基的整数张成格。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L96)

### L100 CMLattice.twistedTranslate

对 Hermitian 形式 $mH$ 使用 thetaShift。它将 $f$ 平移 $y$ 后，乘上相应的非零指数因子。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L100)

### L104 CMLattice.multiplier

把 sigma 的符号乘子与 $H$ 对 $t$ 给出的 Riemann 相位相乘，得到新的乘子。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L104)

### L108 CMLattice.sections

取 $(mH,\chi^m)$ 的 theta 空间，即满足该因子变换律的整函数。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L108)

### L112 CMLattice.θ

取 sigma 按 $H$ 在 $t$ 处的扭曲平移，再除以它在零处的值。分母非零，因为平移指数非零且 $t$ 在格外。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L112)

### L115 CMLattice.translatedWp

将 $\wp$ 的自变量平移 $t$，再减去它在 $t$ 的值，记结果为 $\xi$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L115)

### L118 CMLattice.translatedWpDeriv

定义坐标 $\phi=(\wp'(z+t)-a_1\xi)/2$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L118)

### L121 CMLattice.phiThetaCube

用 $\sigma,\theta$ 及其导数定义整函数 $G=\sigma(\sigma'\theta-\sigma\theta'-(a_1/2)\sigma\theta)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L121)

### L126 CMLattice.translatedWpDeriv_zero

$\xi(0)=0$，且 $t$ 是非零二阶格类，故由 L53 得 $\wp'(t)=0$，代入定义得 $\phi(0)=0$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=127#L126)

### L129 conj_quadGen

复共轭固定实数 $1,\sqrt d$ 并将 $i$ 送到 $-i$。于是 $\bar\omega=(1-i\sqrt d)/2=1-\omega$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L129)

### L131 CMLattice.quadGen_mem_quadInt

整数生成元 $c_0(d)$ 在指定复嵌入下的像按定义是 $\omega$，故 $\omega$ 属于 quadInt。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L131)

### L133 conj_mem_quadInt

若 $x$ 是某整数 $y$ 的复像，则 $\bar x$ 是整数 $\bar y$ 的复像，因为整数环在二次域共轭下稳定，且复嵌入与共轭相容。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=134#L133)

### L136 exists_lattice_eq_mul_tau

取 $a=\omega_2\ne0$。改变 $\omega_1$ 的符号，使 $\tau=\pm\omega_1/\omega_2$ 虚部为正。周期基的整数坐标经相应符号变换给 $a(m\tau+n)$ 的唯一表示；平行四边形面积公式给 $A=|a|^2\operatorname{Im}\tau$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=142#L136)

### L144 g₂_g₃_eq_eisenstein

以 $e$ 把格的 Eisenstein 和重标为 $(m,n)$，每个次数为 $-k$ 的项抽出 $a^{-k}$。由 Eisenstein 的 $q$ 展开和 $\zeta(4),\zeta(6)$ 的值，识别 $g_2=(2\pi/a)^4E_4/12$、$g_3=(2\pi/a)^6E_6/216$。代入并用 discriminant_eq_E₄_cube_sub_E₆_sq 得判别式公式。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=151#L144)

### L153 weierstrass_disc_ne_zero

由 L136 取 $a\ne0$ 和 $\tau\in\mathfrak H$。L144 将判别式写成非零幂因子乘 $\Delta(\tau)$，后者由 discriminant_ne_zero 非零。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=155#L153)

### L159 exists_lattice_of_g₂_g₃

设 $D=a^3-27b^2\ne0$，取权 $12$ 模形式 $g=E_4^3-(12a)^3\Delta/D$。若 $g(\tau)=0$，用 L144 计算对应周期基 $\tau w,w$。在 $a\ne0$ 时，由 $g$ 在该处为零且 $\Delta(\tau)$ 非零可知 Eisenstein 值非零。取 $c=2\pi/w$ 使 $c^4=12a/E_4(\tau)$，所取的非零根给出 $g_2=a$。由等式 $g(\tau)=0$ 及判别式公式，$g_3^2=b^2$。必要时将 $c$ 改为 $ic$，保持四次幂而翻转六次幂。若 $a=0$，则 $E_4(\tau)=0$，此时 $E_6(\tau)\ne0$ 且 $b\ne0$，直接选 $c^6=216b/E_6(\tau)$。两种情形的 $c$ 均非零，从而确定非零的 $w$。由于 $\tau$ 在上半平面，这两个周期实线性无关。所以若无所求周期基，$g$ 在上半平面处处非零。$1/g$ 因而解析且按权 $-12$ 变换。在尖点 $E_4$ 趋于 $1$、$\Delta$ 趋于零，故 $1/g$ 有界。一级模群的尖点只有一个等价类。levelOne_neg_weight_eq_zero 迫使 $1/g$ 为零，与任一点的非零取值矛盾。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=175#L159)

### L178 CMLattice.latticeModule

取 $\Lambda$ 的加法子群。整数环作用经复嵌入，按 CMLattice.mul_mem_of_quadInt 保持此群，故给相应子模。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=179#L178)

### L183 QuadField.scaledIdeal

第一因子取单位 $u$ 张成的整数环子模，第二因子取分式理想的复像子模。二者分别与乘法相容且在交换的子模幺半群中相乘，得到 $(u,\mathfrak a)\mapsto u\mathfrak a$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=185#L183)

### L191 QuadField.mem_scaledIdeal

展开 scaledIdeal。乘由 $u$ 生成的单生成子模，成员恰是某个 $y\in\mathfrak a$ 的 $uy$，由 mem_span_singleton_mul。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=192#L191)

### L198 QuadField.exists_latticeModule_eq_scaledIdeal

取非零分式理想 $\mathfrak c$ 的秩二整数基 $b_0,b_1$。其复像实线性无关：否则 $b_0/b_1$ 实，$\omega b_1$ 的整数基展开会推出 $\omega$ 实，与 $d>0$ 矛盾。故每个单位 $c$ 给周期基 $L_c=(cb_0,cb_1)$，其格恰为 $c\mathfrak c$ 并受整数环作用保持。对 $a=\omega$ 或 $\bar\omega$，$a/2$ 保持 $L_1$ 格的那些元素构成真子群。否则 $a/2$ 和 $1+a/2$ 都把整格送入自身，由 exists_isIsogeny_of_mul_mem_lattice 它们的模平方均为整数，可这两个模平方之差为 $1+\operatorname{Re}(a)=3/2$。两个真子群不能覆盖格，取 $l$ 避开两者。则 $t_0=l/2$ 及其 $\omega,\bar\omega$ 倍都在格外，$2t_0$ 在格内。

取 $c^4=3\wp_{L_1}(t_0)^2-g_2(L_1)/4$。右侧非零，因为 $\wp'(t_0)=0$，若又为零则 $\wp(t_0)$ 是 Weierstrass 三次式的重根，与 L153 矛盾。以 $c$ 缩放周期基和 $t_0$；格和格外条件随之传递，$\wp$ 与 $g_2$ 分别取得缩放因子 $c^{-2},c^{-4}$，所以 $g_2(L_c)=12\wp_{L_c}(ct_0)^2-4$。再取 $a_1$ 为 $12\wp_{L_c}(ct_0)$ 的平方根，得到所求 CM 数据。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=222#L198)

### L225 QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one

类群值为 $1$ 意味 $\mathfrak c$ 为生成元 $\gamma$ 的主分式理想。以 $\gamma$ 的复像的逆为 $u$，得 $u\mathfrak c$ 为单位子模，乘 $N$ 仍为 $N$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=228#L225)

### L230 CMLattice.exists_latticeModule_eq_scaledIdeal

由 $\omega\omega_2\in\Lambda$ 写 $(\omega-n)\omega_2=m\omega_1$，其中 $m,n\in\mathbb Z$。$\omega$ 非实，故 $\omega-n\ne0$。令 $\mathfrak a$ 是 $K$ 中由 $1,m/(\omega-n)$ 生成的非零分式理想。乘以非零 $\omega_1$ 后，两生成元成为 $\omega_1,\omega_2$，其整数环张成正是受整数环作用保持的格。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=234#L230)

### L236 CMLattice.exists_latticeModule_eq_scaledIdeal_mul

先写 $\Lambda_C=v\mathfrak a$。对 $\mathfrak c\mathfrak a$ 用 L198 得 $\Lambda_D=w\mathfrak c\mathfrak a$，再令 $u=w/v$，用 scaledIdeal 的乘法性即得等式。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=239#L236)

### L243 QuadField.latticeEquiv

以 $y\mapsto uy$ 定义从 $\mathfrak a$ 到 $\Lambda$ 的加法映射。$u$ 非零给单射，$\Lambda=u\mathfrak a$ 及 L191 给满射，因而得到加法同构。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=245#L243)

### L249 QuadField.area_eq_of_eq_scaledIdeal

取整数环的幂基 $(1,c_0)$，用 L243 把格的整数基拉回分式理想。相对于幂基的有理坐标行列式之绝对值为 $\operatorname{absNorm}(\mathfrak a)$。由于 $c_0$ 的复像虚部为 $\sqrt d/2$，幂基本身的面积为此数；乘 $u$ 的实行列式为 $|u|^2$。三者相乘得到面积公式。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=258#L249)

### L262 CMLattice.isAppellHumbert_multiplier

对 sigma 的 Appell–Humbert 数据应用 shift，以 $t$ 扭曲平移。所得乘子正是 sigmaSign 乘 $t$ 的 Riemann 相位。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L262)

### L266 CMLattice.θ_mem

扭曲平移保持函数为整函数，并由 thetaShift_mem 将乘子改为 C.multiplier。再除以零处的非零值归一化，变换律保持，所以所得函数是一次截面。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=267#L266)

### L269 CMLattice.differentiable_θ

一次截面的定义要求函数为整函数，从 θ_mem 取这一条件。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L269)

### L274 CMLattice.θ_zero

在 $z=0$ 时分子就是分母；因 $t\notin\Lambda$，分母非零，故值为 $1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L274)

### L278 CMLattice.θ_eq_zero_iff

指数因子和归一化分母均非零，所以零点恰是 $\sigma(z+t)=0$，即 $z+t\in\Lambda$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L278)

### L284 CMLattice.multiplier_eq_neg_sigmaSign

对格内的 $2t,z$ 用 sigmaSign 的 Appell–Humbert 乘法律。因 $t$ 在格外，$\operatorname{sigmaSign}(2t)=-1$。交叉相位正是 $z$ 对 $t$ 的相位。解出相位与格变量的符号之积，得 $\chi(z)=-\operatorname{sigmaSign}(2t+z)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=285#L284)

### L288 CMLattice.θ_neg

利用 sigma 的奇性把 $\sigma(t-z)$ 写成 $-\sigma(z-t)$，再由沿格向量 $2t$ 的变换律将 $\sigma(z-t)$ 换为 $\sigma(z+t)$。该向量的乘子符号为 $-1$，指数恰与扭曲平移在 $z,-z$ 的指数比抵消，故两值相等。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=289#L288)

### L293 CMLattice.θ_sq

用偶性将 $\theta(z)^2$ 写成 $\theta(z)\theta(-z)$，展开后线性平移指数抵消。将 sigma_add_mul_sigma_sub 用在 $u=t,v=z$，并除以非零的 $\sigma(t)^2$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=294#L293)

### L296 CMLattice.g₃_eq

$2t\in\Lambda$ 且 $t\notin\Lambda$，故 $\wp'(t)=0$。在 $t$ 代入 Weierstrass 方程并移项。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=297#L296)

### L304 CMLattice.σ_two_mul_sq

在格外将 L49 平方，再用 Weierstrass 方程及 $g_3$ 的 L296，将三次式在 $e=\wp(t)$ 处展开为 $(\wp-e)(4(\wp-e)^2+a_1^2(\wp-e)+4)$。用 L293 清掉 $\wp-e$ 并整理 sigma 的幂，得目标式。两边整，故由 eq_of_eq_off_lattice 推广到全平面。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=305#L304)

### L308 CMLattice.disc_eq

代入 $g_2=12e^2-4$ 与 $g_3=4e^3-g_2e$，展开得 $g_2^3-27g_3^2=144e^2-64$；以 $a_1^2=12e$ 换元。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source#L308)

### L310 CMLattice.deriv_translatedWp

平移后的 $\wp$ 求导给 $\wp'(z+t)$，常量 $\wp(t)$ 的导数为零。展开 $\phi$ 的定义，右侧也化为同一值。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=311#L310)

### L313 CMLattice.deriv_translatedWpDeriv_eq

在 $z+t$ 格外，L56 给 $\wp''(z+t)=6\wp(z+t)^2-g_2/2$。对 $\phi$ 求导并用 L310 代换 $\xi'$，再置 $\wp(z+t)=\xi+e$，$g_2=12e^2-4$，$a_1^2=12e$。线性项抵消，得 $1+3\xi^2-a_1\phi$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=315#L313)

### L319 CMLattice.weierstrass_equation

用 $\wp(z+t)=\xi+e$、$\wp'(z+t)=2\phi+a_1\xi$ 代入 Weierstrass 方程。以 L296 消去常项，用 $g_2$ 与 $a_1^2$ 的给定关系约去二次项，再除以 $4$，即得 $\phi^2+a_1\xi\phi=\xi^3+\xi$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=321#L319)

### L323 CMLattice.theta_add_mul_theta_sub

先令 $w$ 在格外。展开两个平移 theta，指数乘积等于 $\theta(z)^2$ 对应的指数项；用 sigma 加法公式于 $z+t,w$，再以 L293 将 $\wp(w)$ 换写成 $\theta(w)^2/\sigma(w)^2+\wp(t)$。整理得右式。两边关于 $w$ 都整，由 eq_of_eq_off_lattice 得所有 $w$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=325#L323)

### L327 CMLattice.analyticAt_translatedWp_zero

零点平移到 $t\notin\Lambda$。由 $\wp$ 在 $t$ 解析，平移并减常数后仍在零处解析。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=328#L327)

### L330 CMLattice.analyticAt_translatedWpDeriv_zero

$\wp'$ 在 $t$ 解析，$\xi$ 在零处解析；平移、线性组合与除以常数保持解析。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=331#L330)

### L337 CMLattice.deriv_translatedWpDeriv_zero

将 $z=0$ 代入 L313，适用性由 $t\notin\Lambda$，而 $\xi(0)=\phi(0)=0$，故 $\phi'(0)=1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=338#L337)

### L342 CMLattice.phiThetaCube_spec

在 theta 加法公式取 $w=-t$。用 $\theta(-t)=0$，将左侧用 sigma 沿 $2t$ 的变换律改写，两边给出 $\sigma^2=c\xi\theta^2$，其中 $c$ 是与 $z$ 无关的非零常数。在包含零的格外移位开集求二阶导数：$\sigma(0)=0,\sigma'(0)=1,\theta(0)=1,\xi(0)=\xi'(0)=0$，且由 L310、L337 有 $\xi''(0)=2$，故 $2=2c$。将 $\sigma^2=\xi\theta^2$ 求一次导数，乘 $\theta/2$，再减去 $\sigma^2\theta'+(a_1/2)\sigma^2\theta$，得 $G=(\xi'-a_1\xi)\theta^3/2=\phi\theta^3$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=350#L342)

### L354 CMLattice.phiThetaCube_sq_add

在 $z+t$ 格外，用 L342 将 L319 乘 $\theta^6$，以 $\sigma^2$ 代 $\xi\theta^2$、以 $G$ 代 $\phi\theta^3$。所得等式两边皆整，故由 eq_of_eq_off_lattice 推广。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=356#L354)

### L360 CMLattice.θ_two_mul

在 $z+t$ 格外，令 L323 中 $w=z$。左侧为 $\theta(2z)\theta(0)$，右侧用 L342 将 $\xi\theta^2$ 换成 $\sigma^2$。$\theta(0)=1$，得倍角公式，再以整性推广。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=361#L360)

### L363 CMLattice.multiplier_quadGen_mul

设 $a=\omega$ 或 $\bar\omega$，它及共轭均保持格，且模平方 $a\bar a=2(\lfloor d/8\rfloor+1)$ 为偶整数。若 $t+az/2\in\Lambda$，乘 $\bar a$ 并减去 $(a\bar a/2)z$，会得 $\bar a t\in\Lambda$，违背 CM 数据。故 $(2t+az)/2$ 在格外，L284 给乘子为 $1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=367#L363)

### L369 CMLattice.mul_mem_or_mul_sub_t_mem

设 $2x\in\Lambda$。因乘 $a$ 保持格，可在 $\frac12\Lambda/\Lambda$ 中取类 $[ax]$。对 $2x,2t,2(x-t)$ 用 L363 和 L284，分别知 $ax+t,at+t,a(x-t)+t$ 在格外。CM 数据保证 $t$ 和 $at$ 均在格外，而 $at+t$ 在格外说明它们的类不同。故 $[t]$ 和 $[at]$ 是相异非零类，商群的四个元素是 $0,[t],[at],[t]+[at]$。第一个和第三个格外条件排除 $[ax]=[t]$ 与 $[ax]=[t]+[at]$，剩下两类给出 $ax\in\Lambda$ 或 $a(x-t)\in\Lambda$。 [CM 数据中的二阶点条件](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l83-cmlattice) · [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=373#L369)

### L377 CMLattice.multiplier_eq_canonicalMultiplier

将 $z$ 写成 $\omega z+\bar\omega z$，两项都在格中且由 L363 乘子为 $1$。应用 Appell–Humbert 乘法律，剩下交叉指数 $\exp(\pi i E(\bar\omega z,z))$，由 $\omega=1-\bar\omega$ 和 $E$ 的交错性化简。这是所述 canonicalMultiplier。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=381#L377)

### L386 CMLattice.comp_mul_mem_sections

等式 $a\bar a\,\operatorname{area}(\Lambda)=N\operatorname{area}(\Lambda')$ 给 $H'(au,av)=NH(u,v)$。乘 $a$ 把格送到目标格并与 $\bar\omega$ 作用交换，故 L377 的规范乘子经拉回变为原乘子的 $N$ 次方。现在把目标 $k$ 次截面的变换律代入，得到形式 $kNH$ 和乘子 $\chi^{kN}$ 的变换律；复合仍整。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean&view=source&end=390#L386)
