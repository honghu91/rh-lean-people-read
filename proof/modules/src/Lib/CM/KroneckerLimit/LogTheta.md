# Kronecker 第一极限公式与 CM theta 的对数

### L25 kronecker_limit

由 exists_lattice_eq_mul_tau 写出格 $\Lambda=a(\mathbf Z z+\mathbf Z)$，其中 $y=\Im(z)>0$，面积 $A=|a|^2y$。对 $m>0,\ n\in\mathbf Z$，令 $w=|mz+n|$，用
$$
D_{m,n}(s)=\int_0^1\bigl(w^{-2s}-|mz+n+u|^{-2s}\bigr)\,du
$$
比较每行与积分。对 $1\le s\le2$，除了有限多个 $(m,n)$，有 $w>2$，且积分中的模长皆至少为 $w/2$。在该区间用幂函数导数及均值估计，得 $|D_{m,n}(s)|\le4(w/2)^{-3}$。格上的三次倒幂可和，所以误差和在 $[1,2]$ 一致收敛，并连续到 $s=1$。

沿一行将单元区间拼成实轴。由 lintegral_norm_add_rpow，其积分为 $G(s)m^{1-2s}$，其中 $G(s)=\sqrt\pi\,\Gamma(s-\tfrac12)y^{1-2s}/\Gamma(s)$。正行的和是误差和加 $G(s)\zeta(2s-1)$，负行由对称性给同一和，零行是 $2\zeta(2s)$，原点项取零。将 $\zeta$ 写成极点项加正则部 $\zeta_0$，得到
$$
(s-1)\sum_{m,n}|mz+n|^{-2s}=(s-1)T(s)+G(s),
$$
其中 $T(s)=2\bigl(\sum_{m>0,n}D_{m,n}(s)+(2s-1)^{-1}+\Re\zeta_0(2s)+G(s)\Re\zeta_0(2s-1)\bigr)$ 右连续于 $1$。定义 $F(s)=(ky)^s((s-1)T(s)+G(s))$。格的参数化与面积公式消去 $|a|^2$，故这就是所给的归一化级数在 $1<s<2$ 的和，并且 $G(1)=\pi/y$ 给 $F(1)=\pi k$。

计算 $T(1)$ 时，对各正行用余切的部分分式展开。取虚部把成对倒数变为模长平方的倒数，余切在 $q=e^{2\pi iz}$ 下的常数项正好抵消行积分。其余几何级数给
$$
\sum_{m>0,n}D_{m,n}(1)=-\frac{2\pi}{y}\log|P|,\qquad P=\prod_{m>0}(1-q^m).
$$
这里 $\sum_{m,j\ge1}|q|^{mj}/m$ 收敛，故可交换和并用 $\log(1-w)=-\sum_{j\ge1}w^j/j$ 将其写成乘积。于是 $T(1)=2(-2\pi\log|P|/y+\pi^2/6+\pi\gamma/y)$。Gamma 在 $1/2$ 与 $1$ 的值和导数给 $G'(1)=-2\pi(\log2+\log y)/y$。由右连续性，$(s-1)T(s)$ 的右导数为 $T(1)$。再用乘积法则及判别式关系
$$
\log|\Delta|=12\log(2\pi/|a|)-2\pi y+24\log|P|
$$
化简，得 $F'_+(1)=\pi k(2\gamma-\log(A/(k\pi^2))-\log|\Delta|/6)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=88#L25)

### L93 类型类实例 L93

$p$ 在 $C_p$ 中的范数小于 $1$，故其在赋值环剩余域的像为零。因 $p$ 是素数，由 CharP.of_eq_zero 建立特征 $p$。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=94#L93)

### L97 map_sqrt_neg_sq

二次域元 $i\sqrt d$ 的平方为 $-d$。对该等式施 $p$ 进嵌入，利用保持乘法和整数得所求。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source#L97)

### L100 normPairClosure

取所有二次整数 $a$ 的数对 $(\iota_p(a),\iota_p(a\bar a))$ 在 $C_p\times C_p$ 中的闭包。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source#L100)

### L102 sqrt_neg_mem_quadInt

取二次域的代数整数 sqrtNegDInt 作代表，它在复嵌入下就是 $i\sqrt d$。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source#L102)

### L105 QuadField.exists_map_eq_and_map_star_eq_pow

设 $F(z)=z^p$、$e=\phi(c_0(d))$ 为整数基生成元的像。由 eq_map_c₀_pow_iff，Frobenius 在惰性情形将 $e$ 送到其共轭 $1-e$。在非惰性情形 $q=\mathrm{primeNorm}(d,p)=p$，因此 $z$ 已在素域中，取整数代表即可，其共轭像仍为 $z^p=z$。

惰性情形 $q=p^2$，故 $F^2z=z$。由平方根的 Legendre 符号公式，$2e-1$ 非零（$p=2$ 不会惰性），且它与 $z-Fz$ 都经 $F$ 变号。于是 $n=(z-Fz)/(2e-1)$ 被 $F$ 固定，$m=z-ne$ 也被 $F$ 固定。用 mem_bot_iff_intCast 分别取其整数代表。令 $a=m+n c_0(d)$，则 $\phi(a)=z$，共轭的像是 $m+n(1-e)=Fz$。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=113#L105)

### L115 mem_normPairClosure_of_pow_eq

令 $q=\mathrm{primeNorm}(d,p)$。对 $\zeta$ 的剩余类应用 exists_map_eq_and_map_star_eq_pow，取整数 $a$，使 $\iota_p(a)$、$\iota_p(\bar a)$ 分别与 $\zeta$、$\zeta^p$ 同余。两目标范数为 $1$，且被 $q$ 次幂固定。若 $x$ 与这类目标 $y$ 同余，则 $|x/y-1|<1$。由 continuousAddCharEquiv_of_norm_mul，$j\mapsto(x/y)^j$ 延拓为 $\mathbf Z_p$ 上连续的特征。因 $p\mid q$，$q^n\to0$，所以 $(x/y)^{q^n}\to1$，并有 $x^{q^n}\to y$。取二次整数 $a^{q^n}$，第一坐标趋于 $\zeta$，乘上共轭嵌入的第二坐标趋于 $\zeta\zeta^p$，故所求数对在闭包内。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=130#L115)

### L134 mv_constantCoeff_eq

一变量幂级数的常数系数定义为多变量形式中零指数向量的系数，两定义相同。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=135#L134)

### L144 CMLattice.exists_log_theta

记 $\Theta=\operatorname{taylorVia}(\iota_p,C.\theta)$。由 $\Theta(0)=1$，其逆存在。取 $L$ 为 $-\Theta'/\Theta$ 的逐项积分，常数项取零。故 $L'=-\Theta'/\Theta$。$\exp(-L)$ 和 $\Theta$ 的商的导数为零，常数项为 $1$，由特征零的幂级数系数计算得 $\Theta=\exp(-L)$。又 $\theta$ 是偶函数，$\theta'(0)=0$，所以 $[X]L=0$。

在 $\theta(z+w)\theta(z-w)$ 的加法公式中对 $w$ 求两次导数，再取 $w=0$。用 $\theta(0)=1$、$\theta'(0)=0$ 及 sigma 的零点和一阶导数，得到 $\theta'(z)^2=\theta(z)\theta''(z)+(-\theta''(0)+\mathrm{translatedWp}(z))\theta(z)^2$。把这条在零附近的等式转成 $\iota_p$ 下的 Taylor 级数。代入 $\Theta'=-\Theta L'$，消去 $\Theta^2$，得 $L''=\operatorname{C}(L_2)+\operatorname{taylorVia}(\iota_p,\mathrm{translatedWp})$，其中 $L_2=-\iota_p(\theta''(0))$。

对二次整数 $a$，乘 $a$ 保持 CM 格。取其自同源的次数 $N$，面积关系给 $N=a\bar a$。由 rescale_translatedWpDeriv_mem，参数在 $\iota_p(a)$ 下重标后属于 $\mathfrak o[[\phi]]$，且 $\Theta(\iota_p(a)X)=\Theta(X)^N v$，$v\in\mathfrak o[[\phi]]$。这给 $v=\exp(\iota_p(N)L-L(\iota_p(a)X))$。重标、标量乘和零常数项上的形式指数逐系数连续，$\mathfrak o[[\phi]]$ 由生成元的代换同构为闭子环，故参数和指数的两个结论延到 normPairClosure 中的所有 $(b,M)$。

令 $v=\exp(ML-L(bX))$。$v$ 的常数项为 $1$，因此在 $\mathfrak o[[\phi]]$ 中可逆。该环在形式微分下稳定，故用 $v^{-1}v'$ 得 $(ML-L(bX))'$ 亦在其中。再对来自整数 $a$ 的数对求一次导数并取常数项，平移后的 Weierstrass 函数常数项为零，得到 $\iota_p(a(\bar a-a))L_2$ 的范数至多 $1$。分别用整数生成元 $\beta$ 和其共轭，两式相减的乘子是 $\beta^2-\bar\beta^2=i\sqrt d$。因此 $\|\iota_p(i\sqrt d)L_2\|\le1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean&view=source&end=178#L144)
