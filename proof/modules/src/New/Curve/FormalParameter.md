# CM 形式参数、theta 整性与非分裂素数的正规形

### L27 CMLattice.jet_theta_prod_integral

设 $\delta$ 为基域中非零代数整数，$\delta y_i$ 属于 CM 格，并且 $c_{ix}/(\iota_p(\bar\delta)d)$ 在赋值环。记 $\theta=\exp(-L)$ 的形式对数。令 $S$ 为由以下级数在赋值环上生成的代数：$\phi$ 的整级数、$L'$ 和 $\exp(-L)$，分别代入 $\lambda_i=\sum_x c_{ix}X_x/\iota_p(\bar\delta)$。

这些生成元的常数项整。对偏导数用链式法则，将 $c_{ix}/\iota_p(\bar\delta)$ 分成一个整数因子与 $d$。$\phi$ 的整数级数在导数下封闭，$\exp(-L)$ 的导数是 $-L'\exp(-L)$。又 $L''=L_2+\xi$，$\xi$ 是 $\phi$ 的整级数，$\sqrt{-d} L_2$ 整，故 $dL''$ 也在允许的整代数中。于是 $S$ 对所有偏导稳定，且每个元素的常数项仍整。[Lean 源码 · 生成代数及偏导闭性](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=51#L24)

曲线同源映射的平移公式把 $(U_{y_i}\theta)(\bar\delta X)$ 写为 $\theta(X)^{\delta\bar\delta}$ 乘一个 $\phi$ 的整级数。代入 $\lambda_i$ 后每个因子均在 $S$ 中，故全乘积也在 $S$ 中。沿多项式的 jet 是有限多个迭代偏导的常数项之和，其系数由假设在赋值环。逐项应用闭性，得到所求整性。[同源平移的整级数公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l140-cmlatticerescale_translate_eq_theta_pow_mul) · [Lean 源码 · 对测试多项式归纳](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=55#L52)

[Lean 源码](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=55#L27)

### L59 exists_norm_eq_inv_pow_bounds

取 $a=v_p(x+1)$，则 $|x+1|_p=p^{-a}$。若 $a>1$，自然数 $x+1$ 至少为 $p^a>p$。若 $a>0$，将 $x+1+QJ=pt+\epsilon+Qk$ 模 $p$ 化简，因 $Q=p^e-1\equiv-1$，得 $k\equiv\epsilon+J$。最后在 $a>e$ 时，由 $\epsilon\le1$ 得

$$
p^e(k+t)\ge pt+Qk=x+1+QJ-\epsilon\ge p^a-1 .
$$

故整数 $k+t\ge p^{a-e}$，而 $n(a-e)\le p(a-e)\le p^{a-e}$。若 $a\le e$，自然数差 $a-e$ 为零。合起来得到全部指数界。[Lean 源码 · 赋值、同余与幂的不等式](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=66#L59)

### L72 norm_coeff_le_of_deriv

记 $Q=p^e-1$，$P=\varpi^Q$，所以 $|P|=p^{-e/2}$。只需估计 $k=p+1+QI$、$I\ge0$ 的系数。其余次数因同余投影或原级数在二次及以下为零。由 $\mu$ 的尺度和 $m'=nZ'$，

$$
k\mu_k=pP^I\sum_{i+QJ=k-1} n_i(Z')_{QJ}.
$$

其中 $i>0$。$n'$ 整给 $|n_i|\le p^{v_p(i)}$。$Z'$ 整；在 $J=1$ 时由 $Z_q=-P^{-1}$ 还有 $|(Z')_Q|=|P|$。若 $a=v_p(k)$、$b=v_p(i)$，每个求和项对 $|\mu_k|$ 给出的界为

$$
p^{-1-eI/2+a+b-(e/2)\mathbf1_{J=1}} .
$$

对 $I=0$，有 $a=0$，$b\le1$，故上界至多一。对 $I=1$，有 $a=1$；只在 $J=1$ 有 $b=1$，此项得到额外因子 $|P|$，同样至多一。对 $2\le I<p$，$a=0$ 且 $b\le1$，故上界至多 $|P|$。当 $I\ge p\ge13$，$k,i\le p^e(I+2)$ 给 $a+b\le2e+2\log_p(I+2)\le 1+e(I-1)/2$，其中可用 $\log_p(I+2)\le I/6$。仍得上界 $|P|$。因此仅允许 $p+1$ 及 $p+p^e$ 两次项是模 $P$ 的非零系数，且这两个系数整。[Lean 源码 · 将导数的卷积系数换成估值界](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=95#L68)

### L101 IsIntegralOnNullCone

给定配对指标变换 $\operatorname{pr}_j$、指数集 $S$ 和局部模元素 $\theta$。对每组常数项为零的整形式级数 $Z$，要求配对和 $\sum_{\sigma,c}Z_{\sigma,c}^{p^j}Z_{\operatorname{pr}_j(\sigma),c}$ 对每个 $j\in S$ 在模 $p,\theta$ 的像中消失。当这些条件成立时，$\Theta$ 代入 $\varpi Z$ 的所有总次数至多 $B$ 的系数都整。这就是在零配对锥上的截断整性。[Lean 源码 · 配对消失的量词与结论](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=105#L99)

### L119 coeff_subst_tangent

若 $Z-X$ 被 $X^{m+1}$ 整除，则对 $j\ge2$，$Z^j-X^j=(Z-X)\sum_{a=0}^{j-1}Z^a X^{j-1-a}$ 被 $X^{m+2}$ 整除，因为 $Z$ 和 $X$ 均无常数项。故模 $X^{m+2}$，$g(Z)-g(X)$ 只留下线性项 $g_1(Z-X)$。取任意次数 $k\le m+1$ 的系数，即得公式。[Lean 源码 · 按一次项和高次项比较系数](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=123#L117)

### L132 CMLattice.exists_formal_parameter

**选择形式坐标。** 令 $q=p^e=\mathrm{primeNorm}(d,p)$、$Q=q-1$。分裂和惰性时取基域整数 $a=p$，分歧时取 $a=\sqrt{-d}$。置 $|\iota_p(a)|^2=p^{-s}$，则 $\rho_p=s/(2Q)$。用原始 $Q$ 次单位根对 $\phi=\mathrm{Taylor}(\wp'_{\rm tr})$ 作平均，留下次数同余 $1\bmod Q$ 的部分 $T$。因为这些单位根的缩放属于基域范数对的闭包，$\phi$ 的整数级数环在此平均下保持，且 $Q$ 是 $p$ 进单位。$T$ 的一次系数为一，给出新的形式坐标；其逆 $Z$ 的次数也全为 $1\bmod Q$，且任何 $\phi$ 的整级数代入 $Z$ 后逐系数整。[Lean 源码 · 按分裂型选 $a$，再取正规坐标](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=177#L125)

**确定第一个非线性项的大小。** 在坐标 $T$ 中，$a$ 的作用是整级数 $T(\iota_p(a)Z)$。一次项模小于一。由 L119，次数 $q$ 的系数模等于 $|\iota_p(a) Z_q|$，因为 $|\iota_p(a)^Q-1|=1$。这个系数是单位。对于不分裂素数，这是 CM 形式群的高度判据，因为在一次与 $q$ 次之间没有别的项。分裂时若该模小于一，则对每个 $\phi$ 的整级数 $f$，代入 $Z$ 后的整性和 L119 会推出 $|p f_p|<1$，而曲线系数判据会强迫 $p$ 不分裂。因此两种情形都有 $|\iota_p(a) Z_q|=1$。[不分裂时的高度判据](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l172-cmlatticeexists_unit_coeff_degree_le) · [Lean 源码 · 两种情形确定系数模](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=192#L178)

取 $\varpi^Q=-1/Z_q$，所以 $|\varpi|=p^{-\rho_p}$。在 $\varpi^{-1}Z(\varpi X)$ 中，一次项是 $X$、$q$ 次项是 $-X^q$。之后的每个非零系数在 $\pi=\varpi^Q$ 的理想内，因为 $Z'$ 整，L59 比较由微分次数带来的分母与额外的 $\varpi$ 幂。这个缩放后的 $Z$ 是切于恒等的整级数，有整的代入逆 $S$，于是

$$
T(\varpi X)=\varpi S,\qquad S-S^q\equiv X\pmod{\pi}.
$$

同时 $p^{-1}\le|\pi|<1$。[Lean 源码 · 估计高次系数并反解整级数](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=211#L193)

**不分裂时找出支配对数项。** 下设 $p$ 不分裂且 $p\ge13$。写 $\theta=\exp(-L)$。先从 $L$ 去掉二次项，余下 $L_1$ 的二阶导数是平移后的 $\wp$，在 $\phi$ 级数环内。将 $L_1$ 代入 $Z$，得导数形如 $(L_1'\circ Z)Z'$，其中前一因子的导数和 $Z'$ 均整。对次数同余 $p+1\bmod Q$ 的部分应用 L72，再由 $S$ 换回原变量。用 $\kappa_*=\varpi^{p+1}/p$ 归一化该对数部分，所得整级数 $\psi$ 满足

$$
\psi\equiv u_0 X^2+u_1 S^{p+1}+u_2 S^{p+q}\pmod{\pi}.
$$

在惰性情形，二次项不在所取同余类，故 $u_0=0$。而 $p+1<q$，此次数上 $Z$ 仍等于恒等的代入。平移 $\wp$ 的第 $p-1$ 系数判据及归一化给 $|u_1|=1$。分歧情形二次项保留，其整性来自 $\sqrt{-d}\,L_2$ 的界。[Lean 源码 · 去掉二次项、应用导数估计并确定单位系数](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=248#L212)

**恢复扭转平移的 theta。** 设 $p\nmid n$、$ny$ 属于曲线格。以 $nQ$ 的同源映射应用缩放平移公式，将 $(U_y\theta)((nQ)X)$ 写成 $\theta(X)^{(nQ)^2}$ 乘一个整 $\phi$ 级数。对单位根使用范数对的对数差整性，乘这些整级数可把 $L$ 中除了同余 $p+1$ 的部分吸收到整因子。最后代入 $\varpi X/(nQ)$，得到一个模一的尺度 $N=(nQ)^{-1}$ 和

$$
(U_y\theta)(\varpi X)=
\left(\exp(\kappa\psi)\,V\right)(NX),\qquad
\kappa=-(nQ)^2\kappa_*,
$$

其中 $V$ 整。由 $|nQ|=1$ 和 $\rho_p$ 的各情形公式，$|\kappa|=p^{(1-(p/d))/2-1/(p-1)}$，完成正规形。[Lean 源码 · 同源平移、单位根平均和尺度](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=248#L221)

[Lean 源码](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=248#L132)
