# CM 形式参数、theta 整性与非分裂素数的正规形

### L27 CMLattice.jet_theta_prod_integral

设 $\delta$ 是基域中的非零代数整数，$\delta y_i$ 属于 CM 格，且 $c_{ix}/(\iota_p(\bar\delta)d)$ 在赋值环中。取 $\theta=\exp(-L)$ 的形式对数分解。令 $S$ 为如下级数在赋值环上生成的代数：将 $\phi$ 的整级数、$L'$ 和 $\exp(-L)$ 分别代入 $\lambda_i=\sum_x c_{ix}X_x/\iota_p(\bar\delta)$。 [theta 的形式对数](/proof/notes?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean#l144-cmlatticeexists_log_theta)

这些生成元的常数项整。对偏导数用链式法则，将 $c_{ix}/\iota_p(\bar\delta)$ 分成一个整数因子与 $d$。$\phi$ 的整数级数在导数下封闭，$\exp(-L)$ 的导数是 $-L'\exp(-L)$。又 $L''=L_2+\xi$，$\xi$ 是 $\phi$ 的整级数，$\sqrt{-d} L_2$ 整，故 $dL''$ 也在允许的整代数中。于是 $S$ 对所有偏导稳定，且每个元素的常数项仍整。[Lean 源码 · 生成代数及偏导闭性](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=51#L24)

曲线同源映射的平移公式把 $(U_{y_i}\theta)(\bar\delta X)$ 写为 $\theta(X)^{\delta\bar\delta}$ 乘一个 $\phi$ 的整级数。代入 $\lambda_i$ 后每个因子均在 $S$ 中，故全乘积也在 $S$ 中。沿多项式的 jet 是有限多个迭代偏导的常数项之和，其系数由假设在赋值环。逐项应用闭性，得到所求整性。[同源平移的整级数公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l140-cmlatticerescale_translate_eq_theta_pow_mul) · [Lean 源码 · 对测试多项式归纳](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=55#L52)

[Lean 源码](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=55#L27)

### L59 exists_norm_eq_inv_pow_bounds

设 $e>0$、$Q=p^e-1$、$\epsilon\le1$，且 $x+1+QJ=pt+\epsilon+Qk$。取 $a=v_p(x+1)$，则 $|x+1|_p=p^{-a}$。若 $a>1$，因 $p^a\mid x+1$，有 $x+1\ge p^a>p$。若 $a>0$，将给定等式模 $p$ 化简，由 $Q\equiv-1$ 得 $k\equiv\epsilon+J$。当 $a>e$ 时，由 $\epsilon\le1$ 得

$$
p^e(k+t)\ge pt+Qk=x+1+QJ-\epsilon\ge p^a-1 .
$$

因左边的和是整数，得到 $k+t\ge p^{a-e}$。当 $n\le p$ 时，有 $n(a-e)\le p(a-e)\le p^{a-e}$，末步用对正整数 $r$ 归纳得到的 $r\le p^{r-1}$。若 $a\le e$，自然数差 $a-e$ 为零。合起来得到全部指数界。 [Lean 源码 · 赋值、同余与幂的不等式](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=66#L59)

### L72 norm_coeff_le_of_deriv

设 $p\ge13$，$e\in\{1,2\}$，$Q=p^e-1$，$P=\varpi^Q$，并有 $|P|=p^{-e/2}$。假设 $m'=nZ'$，$n(0)=0$，且 $n'$、$Z'$ 整。$Z$ 在正次数中只取同余 $1\bmod Q$ 的项，并满足 $Z_{Q+1}=-P^{-1}$。设 $\mu$ 是把 $m$ 在同余 $p+1\bmod Q$ 的部分代入 $\varpi X$ 后乘 $p/\varpi^{p+1}$ 所得。因 $m$ 在二次及以下为零，只需估计 $k=p+1+QI$、$I\ge0$ 的系数。由导数等式有

$$
k\mu_k=pP^I\sum_{i+QJ=k-1} n_i(Z')_{QJ}.
$$

卷积中 $i>0$。$n'$ 整给 $|n_i|\le p^{v_p(i)}$，而 $Z'$ 整给各项系数模至多为一。在 $J=1$ 时，由 $Z_q=-P^{-1}$ 及 $|q|_p=|P|^2$ 得 $|(Z')_Q|=|P|$。记 $a=v_p(k)$、$b=v_p(i)$。除以 $k$ 后，每一项对 $|\mu_k|$ 给出的界为

$$
p^{-1-eI/2+a+b-(e/2)\mathbf1_{J=1}} .
$$

当 $I=0$，有 $a=0$ 且 $i\le p$，从而 $b\le1$。当 $I=1$，有 $a=1$，而 $i=p+Q(1-J)$ 被 $p$ 整除只可能在 $J=1$，此时 $i=p$，由该项额外因子 $|P|$ 得上界仍至多为一。若 $2\le I<p$，则 $a=0$，且 $i=p+Q(I-J)$ 被 $p$ 整除时 $J=I$，故 $b\le1$，上界至多为 $|P|$。这里用到 $J\le I+1$，由 $i>0$ 得到。

若 $I\ge p\ge13$，因 $k,i\le p^e(I+2)$ 有 $a+b\le2e+2\log_p(I+2)\le1+e(I-1)/2$。末步用 $\log_p(I+2)\le I/6$：可先取底数 $13$，在 $I=13$ 验证，两边对 $I$ 的导数比较后保持。故此时也有上界 $|P|$。由超度量三角不等式，只有在 $p+1$ 和 $p+p^e$ 两个次数的系数可能不被 $P$ 整除，且两系数仍整。 [Lean 源码 · 将导数的卷积系数换成估值界](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=95#L68)

### L101 IsIntegralOnNullCone

给定配对指标变换 $\operatorname{pr}_j$、指数集 $S$ 和局部模元素 $\theta$。对每组常数项为零的整形式级数 $Z$，要求配对和 $\sum_{\sigma,c}Z_{\sigma,c}^{p^j}Z_{\operatorname{pr}_j(\sigma),c}$ 对每个 $j\in S$ 在模 $p,\theta$ 的像中消失。当这些条件成立时，$\Theta$ 代入 $\varpi Z$ 的所有总次数至多 $B$ 的系数都整。这就是在零配对锥上的截断整性。[Lean 源码 · 配对消失的量词与结论](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=105#L99)

### L119 coeff_subst_tangent

若 $Z-X$ 被 $X^{m+1}$ 整除，则对 $j\ge2$，$Z^j-X^j=(Z-X)\sum_{a=0}^{j-1}Z^a X^{j-1-a}$ 被 $X^{m+2}$ 整除，因为 $Z$ 和 $X$ 均无常数项。故模 $X^{m+2}$，$g(Z)-g(X)$ 只留下线性项 $g_1(Z-X)$。取任意次数 $k\le m+1$ 的系数，即得公式。[Lean 源码 · 按一次项和高次项比较系数](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=123#L117)

### L132 CMLattice.exists_formal_parameter

**选择形式坐标。** 令 $q=p^e=\mathrm{primeNorm}(d,p)$、$Q=q-1$。分裂和惰性时取 $a=p$，分歧时取 $a=\sqrt{-d}$。记 $|\iota_p(a)|^2=p^{-s}$，于是 $\rho_p=s/(2Q)$。用原始 $Q$ 次单位根给 $\phi=\mathrm{Taylor}(\wp'_{\rm tr})$ 作同余投影，保留次数 $1\bmod Q$ 的部分 $T$。单位根缩放来自基域范数对的闭包，因而保持 $\phi$ 的整级数环。除以 $Q$ 也保持整性，因为它是 $p$ 进单位。$T$ 的一次系数是一，故可作形式坐标，且任何 $\phi$ 的整级数代入其逆 $Z$ 后仍整。$T$ 与单位根缩放交换，逆坐标也如此，所以 $Z$ 的次数仍在同一同余类。 [单位根给出的范数对](/proof/notes?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean#l115-mem_normpairclosure_of_pow_eq) · [Lean 源码 · 按分裂型选 $a$，再取正规坐标](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=177#L125)

**确定第一个非线性项的大小。** 在坐标 $T$ 中，乘 $a$ 给出整级数 $T(\iota_p(a)Z)$，其一次项模小于一。逆坐标关系给 $T_q=-Z_q$，故次数 $q$ 的系数是 $\iota_p(a) Z_q(1-\iota_p(a)^Q)$，末因子为单位。不分裂时，形式群高度判据要求到 $q$ 次为止有一个单位系数，而中间次数都为零。分裂时 $q=p$。若 $|\iota_p(a) Z_q|<1$，对每个 $\phi$ 的整级数 $f$，由 $f(Z)$ 的整性和切于恒等的代入公式可得 $|p f_p|<1$。事实上，$p f_p$ 是整的 $p[X^p]f(Z)$ 减去 $p f_1 Z_p$，这两项的模均小于一。曲线系数判据此时会推出 $p$ 不分裂，矛盾。因此 $|\iota_p(a) Z_q|=1$。 [切于恒等的代入公式](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l119-coeff_subst_tangent) · [平移 Weierstrass 级数的系数判据](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l135-cmlatticeone_le_norm_coeff_translatedwp_nonsplit) · [不分裂时的高度判据](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l172-cmlatticeexists_unit_coeff_degree_le) · [Lean 源码 · 两种情形确定系数模](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=192#L178)

取 $\varpi^Q=-1/Z_q$，则 $|\varpi|=p^{-\rho_p}$。置 $\pi=\varpi^Q$，有 $|\pi|=p^{-s/2}$。级数 $\varpi^{-1}Z(\varpi X)$ 的一次项为 $X$，$q$ 次项为 $-X^q$。又由 $(T'\circ Z)Z'=1$，左因子整且常数项为一，故 $Z'$ 整。对更高次数 $1+jQ$，$j\ge2$，记 $a_j=v_p(1+jQ)$。微分整性给缩放后系数模至多 $p^{a_j-sj/2}$。若 $a_j>0$，则 $j\equiv1\bmod p$，从而 $j\ge p+1$，上面的估值引理给 $p(a_j-e)\le j$。当 $s=2$，分裂情形 $e=1$、$p\ge2$ 和惰性情形 $e=2$、$p\ge3$ 都有 $p(j-e)>j$，故整数 $a_j\le j-1$。分歧时 $s=e=1$、$p\ge7$，有 $a_j\le1+j/p\le(j-1)/2$。若 $a_j=0$ 同样满足 $a_j\le s(j-1)/2$。所以这些系数均被 $\pi$ 整除。缩放后的逆坐标切于恒等，取其整代入逆 $S$，得到 [按次数的估值比较](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l59-exists_norm_eq_inv_pow_bounds)

$$
T(\varpi X)=\varpi S,\qquad S-S^q\equiv X\pmod{\pi}.
$$

同时 $p^{-1}\le|\pi|<1$。[Lean 源码 · 估计高次系数并反解整级数](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=211#L193)

**不分裂时找出对数的主项。** 设 $p$ 不分裂且 $p\ge13$，写 $\theta=\exp(-L)$。去掉二次项得到 $L_1$，其二阶导数是平移的 $\wp$，属于 $\phi$ 的整级数环。令 $m=L_1\circ Z$，则 $m'=nZ'$，其中 $n=L_1'\circ Z$ 的导数整，且 $n(0)=0$。代入 $Z$ 保持按 $Q$ 的同余类，因为 $Z$ 与单位根缩放交换。对 $m$ 应用导数卷积估计，再用 $S$ 换回原变量。把 $L$ 的所选同余部分在尺度 $\varpi$ 上以 $\kappa_*=\varpi^{p+1}/p$ 归一化，所得整级数 $\psi$ 满足 [导数的卷积估计](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l72-norm_coeff_le_of_deriv)

$$
\psi\equiv u_0 X^2+u_1 S^{p+1}+u_2 S^{p+q}\pmod{\pi}.
$$

惰性时二次项不在所选同余类，故 $u_0=0$。又 $p+1<q$，所以这个次数下 $Z$ 的代入与恒等代入相同。于是 $u_1=p[X^{p+1}]L_1$。平移 $\wp$ 在 $p-1$ 次的系数模至少为一，而此系数为 $(p+1)u_1$，且 $|p+1|_p=1$，故 $|u_1|=1$。分歧时二次项的原系数为 $L_2/2$，因为平移 $\wp$ 的常数项为零。归一化因子的模为 $p^{-1/2}=|\sqrt{-d}|_p$，而 $2$ 是单位，故 $\sqrt{-d}\,L_2$ 的整性给出该项的整性。 [Lean 源码 · 去掉二次项、应用导数估计并确定单位系数](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=248#L212)

**恢复扭转平移的 theta。** 设 $p\nmid n$ 且 $ny$ 属于曲线格。用 $nQ$ 的同源映射，将 $(U_y\theta)((nQ)X)$ 写为 $\theta(X)^{(nQ)^2}$ 乘整 $\phi$ 级数。记 $\tilde L$ 为 $L$ 中次数同余 $p+1\bmod Q$ 的部分。对原始单位根 $\zeta$，范数对的对数差整性给出各个 $\exp(\zeta^{-j(p+1)}L(\zeta^j X)-L(X))$ 都是整 $\phi$ 级数。跨 $Q$ 个根相乘得 $\exp(Q(\tilde L-L))$。再取 $n^2Q$ 次幂，可把 $(nQ)^2(\tilde L-L)$ 的指数吸收进整因子。用 $Z(\varpi S)=\varpi X$，可见整 $\phi$ 级数代入 $\varpi X$ 后仍整。最后把输入改为 $\varpi X/(nQ)$，得到模一尺度 $N=(nQ)^{-1}$ 和 [同源映射的缩放平移公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l140-cmlatticerescale_translate_eq_theta_pow_mul)

$$
(U_y\theta)(\varpi X)=
\left(\exp(\kappa\psi)\,V\right)(NX),\qquad
\kappa=-(nQ)^2\kappa_*,
$$

其中 $V$ 整。由 $|nQ|=1$ 和 $\rho_p$ 的各情形公式，$|\kappa|=p^{(1-(p/d))/2-1/(p-1)}$，完成正规形。[Lean 源码 · 同源平移、单位根平均和尺度](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=248#L221)

[Lean 源码](/?file=src%2FNew%2FCurve%2FFormalParameter.lean&view=source&end=248#L132)
