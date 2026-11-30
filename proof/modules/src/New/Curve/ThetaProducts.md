# 紧框架 theta 乘积中的 Frobenius 配对

### L19 sum_pow_eq_zero_of_null

在特征 $p$ 的环中，迭代 $t_i-t_i^{p^e}=L_i$。由足够高的 Frobenius 幂为零，得 $t_i=\sum_{a<B}L_i^{p^{ea}}$。将 $t_i^{p+1}$ 和 $t_i^{p+p^e}$ 按此展开并对 $i$ 求和。得到的每种和均为

$$
\sum_i L_i^{p^a}L_i^{p^b}
=\left(\sum_i L_i^{p^{|a-b|}}L_i\right)^{p^{\min(a,b)}}.
$$

若 $e=2$，每项的两个 Frobenius 指数奇偶不同，所以 $|a-b|$ 为奇数。若 $e=1$ 且 $\rho$ 成立，假设允许所有指数差。因此内和都为零，得到两个所求幂和同时消失。[Lean 源码 · 展开迭代并用特征 $p$ 的 Frobenius](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=25#L16)

### L30 coeff_sum_frob_ne_zero_iff

在 $t_i-t_i^{p^2}=\sum_v r_{vi}X_{v,c}$ 的等式上逐次用 $p^2$ 次幂。$t_i$ 常数项为零，故对任意固定次数，足够高的幂不贡献。其 $p$ 次幂是

$$
t_i^p=\sum_{a\ge0}\sum_v r_{vi}^{p^{2a+1}}\,X_{v,c}^{p^{2a+1}} .
$$

将此式乘 $r_{xi}$ 并对 $i$ 求和。不同的 $(a,v)$ 对应不同的单项式，因此系数非零当且仅当该项的配对和 $\sum_i r_{vi}^{p^{2a+1}}r_{xi}$ 非零。[Lean 源码 · 在固定次数截断并逐项比系数](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=39#L27)

### L48 Parameters.thetaProducts

选长度 $M$ 的紧框架 $w_i$。对每个框架指标 $i$ 及矩阵列 $k$，在曲线上取平移 $U_{y_{ik}}\theta$ 的 Taylor 级数，并代入线性形式 $\sum_\tau\iota_p(b\,\overline{\Phi_\tau(w_i)})z_{\tau k}$。将所有因子相乘。要求 $p\nmid Mn$、$|\iota_p(b)|=r$ 且 $n\delta y_{ik}$ 属于曲线格。符合这些条件的乘积组成 $\mathrm{thetaProducts}(\delta,r)$。[Lean 源码 · 框架、移量与乘积条件](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=51#L45)

### L57 Parameters.exists_frame_rows_frob

设 $p$ 不分裂。由于 $N_1$ 的素因子均在基域分裂，$N_1$ 是 $p$ 进单位。紧框架的整条件给 $N_1 w_i$ 是代数整数，于是 $z_{\tau i}=\beta\iota_p(\overline{\Phi_\tau(w_i)})$ 整。取特征 $p$ 的约化，消去所有范数至多 $p^{((p/d)-1)/2}$ 的元素。在此约化下，对允许的奇数 $j$，或 $p=d$ 时的任意 $j$，Frobenius 交换把共轭坐标的 $p^j$ 次幂写成 $\operatorname{pr}_j(\tau)=(-p^j)\tau$ 对应的非共轭坐标。在分歧处，所用约化同时消去 $\sqrt{-d}$。这样配对和化为紧框架的 Hermitian 正交和：

$$
\sum_i \bar z_{\tau i}^{p^j}\bar z_{\tau' i}
=\mathbf1_{\tau'=\operatorname{pr}_j(\tau)}\,
\bar\beta^{p^j+1}\,M .
$$

这里横线表示所取的约化。共同整数 $N_1$ 可消去，得到所述公式。[Lean 源码 · 先清分母，再用 Frobenius 和框架正交](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=77#L53)

### L86 Parameters.thetaProducts_normal_form

**先作逐因子正规化。** 对不分裂的 $p$，用曲线形式参数定理固定 $\varpi,\pi$，满足 $|\varpi|=p^{-\rho_p}$、$|\pi|=p^{((p/d)-1)/2}$。对 $\Theta\in\mathrm{thetaProducts}(1,r)$、$r\le1$，每个一变量平移因子在 $\varpi$ 尺度上是 $\exp(\kappa\psi)$ 乘整级数。其单位缩放吸收到紧框架坐标的共同因子 $\beta$。将 $\psi$ 代入各线性形式 $\ell_{ik}$ 后求和，得 $\Psi$，其常数项为零。整因子的乘积记为 $V$，于是 $\Theta(\varpi z)=\exp(\kappa\Psi(z))V(z)$。[单曲线的正规形](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l132-cmlatticeexists_formal_parameter) · [Lean 源码 · 展开整个框架乘积](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=107#L79)

**零配对时的整性。** 对输入 $Z$ 作代入，模 $\pi$ 并截断到待估次数。此商环有特征 $p$。每个代入后的 $S_i$ 满足 $S_i-S_i^{p^e}=\ell_i(Z)$，且足够高的 Frobenius 幂在截断中为零。用 L57 展开 $\sum_i\ell_i(Z)^{p^j+1}$，它等于常数乘给定的位点配对和。当 $j\le\lfloor\log_p B\rfloor$ 且其奇偶性符合条件时，配对和由假设消失；更大 $j$ 因次数过高也消失。故 L19 给 $\sum_i S_i^{p+1}=\sum_i S_i^{p+p^e}=0$。分歧时可能多出的平方项，用同一配对在 $j=0$ 的条件消去。因此 $\Psi(Z)$ 在所取次数范围内系数均被 $\pi$ 整除。由 $\|\kappa\|=p^{(1-(p/d))/2-1/(p-1)}$，指数级数的每项 $(\kappa\Psi(Z))^n/n!$ 在这个范围内整，因 $|\kappa\pi|=p^{-1/(p-1)}$ 且 $|n!|_p\ge p^{-n/(p-1)}$。再乘整的 $V(Z)$，得零配对条件下的截断整性。[Lean 源码 · 构造截断商并验证配对消失](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=127#L108) · [Lean 源码 · 用阶乘下界控制指数项](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=135#L128)

**惰性且 $r=1$ 时的导数支撑。** 此时 $e=2$，平方项为零，$S^{p+p^2}$ 在特征 $p$ 下导数为零。$S^{p+1}$ 的导数是 $S^p dS$，而 $dS=d\ell$。因而 $\partial_x\bar\Psi$ 是模单位乘 $\sum_i r_{xi}S_i^p$。用 L30 和 L57，非零单项式恰为 $z_y^{p^j}$，其中 $j$ 为奇数、$\operatorname{pr}_j(y)$ 等于 $x$ 的位点，且列指标相同。对应系数是单位，因为 $r=1$、$p\nmid M$ 及一变量的 $u_1$ 为单位。[Lean 源码 · 微分后用框架正交精确识别支撑](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=143#L136)

[Lean 源码](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=143#L86)
