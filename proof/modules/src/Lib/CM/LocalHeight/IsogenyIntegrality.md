# 共轭截面、局部高度与同源的整性

### L23 thetaQuotient

将 $C'$ 的 theta 函数在零点的泰勒级数，乘上 $C$ 的 theta 级数逐系数经 $\sigma$ 后的逆，定义为 thetaQuotient。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=24#L23)

### L26 taylorAtZero_monomialSection

记 $X,Y$ 为 translatedWp、translatedWpDeriv 的泰勒级数。两者常数项为零，满足 $X'=2Y+a_1X$、$Y'=1+3X^2-a_1Y$。系数同态 $\sigma$ 将这组方程送到 $C'$ 的方程。对次数归纳，利用系数公式 $[T^{n+1}]S=[T^n]S'/(n+1)$ 与乘积法则，逐系数得到 $C'$ 的 $X,Y$ 就是 $C$ 的对应级数经 $\sigma$ 的像。归纳可同时乘任意级数作前因子，此时 $X^2$ 项依次替换两个 $X$ 因子。

在零点附近，单项式截面以次数 $m$ 的 theta 幂乘 $X,Y$ 的对应单项式表达，这是 monomialSection_eq。两 theta 级数常数项为 $1$，故 $\theta'$ 级数等于 thetaQuotient 乘共轭 theta 级数。将此等式和 $X,Y$ 的比较代入单项式公式，提出 thetaQuotient 的 $m$ 次幂即得结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=34#L26)

### L39 exists_conjugate_section

先固定所需的 $y,\mu$，只比较次数 $1,2,3$ 的生成元 $\theta,\sigma_L^2,G$，其中 $\sigma_L$ 是格的 sigma 函数，$G$ 是 phiThetaCube。若 $z+C'.t$ 在目标格内，则取 $y=C.t$，两个 theta 值都为零。两点的 sigma 值非零，因为 $t$ 为非零二扭点。由 phiThetaCube_sq_add，两边都有 $G^2=\sigma_L^6$。令 $r$ 为 $G$ 值相对于共轭 $G$ 值的比，$q$ 为 sigma 值相对于共轭 sigma 值的比。于是 $r^2=q^6$，取 $\mu=r/q^2$，则 $\mu\ne0$、$\mu^2=q^2$、$\mu^3=r$。

若 $z+C'.t$ 在格外，将 $(X',Y')$ 的值用 $\sigma^{-1}$ 拉回。由 $a_1'=\sigma(a_1)$，它满足 $C$ 的曲线方程。用 exists_weierstrassP_eq_of_cubic 在 Weierstrass 坐标找出原像 $w$，置 $y=w-C.t$。两个 theta 值均非零，令 $\mu=\theta'(z)/\sigma(\theta(y))$。由 $\sigma_L^2=X\theta^2$、$G=Y\theta^3$，三个生成元各按对应的 $\mu,\mu^2,\mu^3$ 缩放。

同一组 $y,\mu$ 可用于所有次数。按同次数单项式截面的张成作归纳，同时保留可微性。单项式取 $C'$ 中相同指数的截面，Taylor 等式由 taylorAtZero_monomialSection 给出，点值等式由三个生成元的缩放给出。零截面取零，加法取两个提升之和，数乘用 $\sigma$ 变换系数。Taylor 级数和求值均与这些运算相容，给出所求截面。 [同次数单项式截面的张成](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean#l65-cmlatticesections_le_span_monomialsection) · [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=55#L39)

### L67 exists_val_coeff_le_val_eval

设 $V$ 为赋值环。对每个非零 $f_i$ 取赋值最大的非零系数 $c_i$，其余系数均为 $c_i$ 乘 $V$ 中元素。写 $f_i=c_i g_i$，使 $g_i$ 的相应系数为 $1$。若 $f_i=0$，可取 $c_i=0$、$g_i=1$。这样各 $g_i$ 在剩余域的约化均非零。$K$ 代数闭，其赋值环绝对整闭，故剩余域也代数闭，特别是无限域。约化多项式的有限积非零，在某个剩余域点取非零值。逐坐标提升到 $V$，则每个 $g_i$ 的取值为单位。另一方面所有原系数的赋值至多为 $v(c_i)$，而 $v(f_i(y))=v(c_i)$，故同一 $y$ 满足全部不等式。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=80#L67)

### L85 CMLattice.exists_eq_theta_pow_mul_of_norm_le

记 $\xi=\mathrm{translatedWp}$、$\varphi=\mathrm{translatedWpDeriv}$。由同次数的单项式张成，在 $\theta\ne0$ 处写
\[
 f=\theta^m\bigl(P_0(\xi)+\varphi P_1(\xi)\bigr).
\]
逐个单项式用 monomialSection_eq 得到这两个多项式，再在线性组合下累加。若 $m$ 为偶数，再把这些单项式在 $C.t$ 处求值。只有纯 $\sigma_L^{m}$ 的项可贡献，因为 $\theta(C.t)=0$，且在次数为偶数时含一个 $G$ 的标准单项式仍有正次 theta 因子。因此 $f(C.t)=[X^{m/2}]P_0\cdot\sigma_L(C.t)^m$。

令 $F(X)=4X^3+a_1^2X^2+4X$。用同时控制系数的求值引理，取一个 $p$ 进整数 $x$，使 $P_0,P_1,F$ 各自在 $x$ 的赋值支配其所有系数。必有 $\|\iota_p(F(x))\|\ge1$。否则，$F$ 的二次和一次系数的界使 $\|\iota_p(a_1^2)\|$ 与 $\|\iota_p(4)\|$ 都小于 $1$。非阿基米德三角不等式给出 $\|\iota_p(a_1^4-64)\|<1$，违背判别式的范数公式。取 $v$ 使 $v^2=F(x)$，于是 $\|\iota_p(v)\|\ge1$。 [同一点控制所有系数](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l67-exists_val_coeff_le_val_eval) · [判别式的范数](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l106-cmlatticenorm_disc_eq_one)

把 $x+\wp(t),v$ 代入 Weierstrass 三次方程，由 exists_weierstrassP_eq_of_cubic 取参数 $z$ 使 $\xi(z)=\xi(-z)=x$，且 $\varphi(-z)=\varphi(z)-v$。后一等式用 $\wp$ 偶、$\wp'$ 奇及 $2t$ 是周期。两个点都避开 theta 的零集。因 $\sigma_L^2=\xi\theta^2$ 且 $x$ 整，两点的朴素高度等于相应 theta 值的范数。题设在两点给出 $\|\iota_p(P_0(x)+\varphi(\pm z)P_1(x))\|\le1$。相减得 $vP_1(x)$ 整，再由 $\|\iota_p(v)\|\ge1$ 知 $P_1(x)$ 整。又由 naiveHeight_spec 的 $G$ 界和 $G=\varphi\theta^3$，$\varphi(z)$ 整，故 $P_0(x)$ 整。选点的系数控制于是使 $P_0,P_1$ 的全部系数整。

取 $u$ 为 $P_0(\xi)+\varphi P_1(\xi)$ 的 $p$ 进泰勒级数。由 $\xi$ 的级数属于 phiSeriesRing、$\varphi$ 是其生成参数，且两个多项式系数整，得到 $u$ 在该环内。在 $0$ 附近取泰勒级数便得 $f$ 的分解。若 $f$ 为偶函数，$\theta$ 也为偶函数，故两点的归一化 $f$ 值相等，推出 $vP_1(x)=0$。$v\ne0$，而该点控制 $P_1$ 的所有系数，所以 $P_1=0$。取 $P=P_0$，并用前述在 $t$ 处的求值式。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=117#L85)

### L122 congruencePart

令新级数的第 $n$ 项系数等于原系数，当 $n\equiv r\pmod m$ 时保留，否则置零。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=123#L122)

### L125 congruencePart_eq_sum

比较每个 $n$ 次系数。对输入乘 $\zeta^i$ 使系数乘 $(\zeta^i)^n$，外层权再乘 $(\zeta^i)^{-r}$。所得几何级数的公比为 $\zeta^n/\zeta^r$。因 $\zeta$ 为本原 $m$ 次根，公比为 $1$ 恰当 $n\equiv r\pmod m$，这时 $m$ 项汇总乘 $1/m$ 等于 $1$。否则公比的 $m$ 次幂为 $1$ 且公比非 $1$，几何和为零。遂得到所定义的系数。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=129#L125)

### L131 eq_sum_pow_of_sub_pow_eq

将 $x=s-s^{(d')^e}$ 两边取 $(d')^{el}$ 次幂。在特征 $d'$ 的 Frobenius 幂公式下，得到 $x^{(d')^{el}}=s^{(d')^{el}}-s^{(d')^{e(l+1)}}$。对 $l<B$ 求和，逐项消去相邻项，得到 $s-s^{(d')^{eB}}$，移项即得结论，$B=0$ 时和为空。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=133#L131)

### L140 CMLattice.rescale_translate_eq_theta_pow_mul

由平移截面的次数公式，$z\mapsto(U_y\theta)(\bar\delta z)$ 是次数 $N$ 的截面。由 $\delta y$ 在格内、$\delta\bar\delta=N$ 以及同源的格包含知 $Ny$ 在格内。面积公式和 $\delta\ne0$ 给出 $N>0$。theta 函数受朴素高度控制，局部高度估计给出这个拉回截面的范数至多为朴素高度的 $N$ 次幂。应用整性分解后，用线性换元在级数上等于 rescale，得到所需 $\theta^N u$。 [平移截面的次数](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean#l79-cmlatticetwistedtranslate_comp_mem) · [同源拉回的局部高度估计](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l190-cmlatticenorm_translate_le_naiveheight_pow) · [截面的整性分解](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l85-cmlatticeexists_eq_theta_pow_mul_of_norm_le) · [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=145#L140)

### L149 CMLattice.rescale_translatedWpDeriv_mem

同源的拉回将次数一的 $\theta'$ 与次数三的 $G'=\varphi'(\theta')^3$ 送到次数 $N$、$3N$。它们是单项式截面，由 norm_monomialSection_le 和 norm_translate_le_naiveHeight_pow 满足相应高度界。对两者应用 exists_eq_theta_pow_mul_of_norm_le，得到拉回级数分别为 $\theta^N U$ 与 $\theta^{3N}V$，其中 $U,V$ 在 phiSeriesRing 中。比较次数一分解的常数项，因归一化 theta 级数常数项为 $1$，有 $U(0)=1$。由生成级数的 exists_mul_eq_one，$U$ 在整级数环内有逆。由 $G'=\varphi'(\theta')^3$ 的泰勒等式，消去常数项为一的 $\theta^{3N}$ 后，得 $\varphi'$ 的同源拉回级数为 $VU^{-3}$，因此也整。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=159#L149)

### L163 CMLattice.norm_le_one_of_isogeny

由 exists_isIsogeny_of_mul_mem_lattice 将格包含补全为某个 $N$ 的同源条件。rescale_translatedWpDeriv_mem 给出拉回参数属于 phiSeriesRing，所以由生成级数的 norm_coeff_le_one，其一次系数范数至多 $1$。目标参数原先的一次系数为 $1$，换元乘 $a$ 后系数是 $\iota_p(a)$，得到结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean&view=source&end=165#L163)
