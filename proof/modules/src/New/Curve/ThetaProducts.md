# 紧框架 theta 乘积中的 Frobenius 配对

### L19 sum_pow_eq_zero_of_null

在特征 $p$ 的环中，设 $e=2$，或 $e=1$ 且条件 $\rho$ 成立。假设 $\sum_i L_i^{p^j}L_i=0$ 对所有奇数 $j$ 成立，若 $\rho$ 成立则对所有 $j$ 成立。迭代 $t_i-t_i^{p^e}=L_i$。当 $n\ge B$ 时有 $t_i^{p^n}=0$，故 $t_i=\sum_{a<B}L_i^{p^{ea}}$。将 $t_i^{p+1}$ 和 $t_i^{p+p^e}$ 以此展开并对 $i$ 求和，所得各和均为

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

设 $p$ 不分裂，且 $\beta$ 为 $p$ 进整元。$N_1$ 的素因子均在基域分裂，故 $N_1$ 是 $p$ 进单位。由框架的整性，$N_1 w_i$ 是代数整数，所以 $z_{\tau i}=\beta\iota_p(\overline{\Phi_\tau(w_i)})$ 整。取任意到特征 $p$ 环的系数映射，假定它消去范数至多 $p^{((p/d)-1)/2}$ 的元素。奇数 $j$ 时，或 $p=d$ 的任意 $j$，Frobenius 把共轭坐标的 $p^j$ 次幂变成 $\operatorname{pr}_j(\tau)=(-p^j)\tau$ 所对应的非共轭坐标。在分歧处，该映射消去范数为 $p^{-1/2}$ 的 $\sqrt{-d}$，因此在基域上的共轭给出相同值。由紧框架的 Hermitian 正交性得

$$
\sum_i \bar z_{\tau i}^{p^j}\bar z_{\tau' i}
=\mathbf1_{\tau'=\operatorname{pr}_j(\tau)}\,
\bar\beta^{p^j+1}\,M .
$$

这里横线表示所取的约化。共同整数 $N_1$ 可消去，得到所述公式。[Lean 源码 · 先清分母，再用 Frobenius 和框架正交](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=77#L53)

### L86 Parameters.thetaProducts_normal_form

**先作逐因子正规化。** 对不分裂的 $p$，用曲线形式参数定理固定 $\varpi,\pi$，满足 $|\varpi|=p^{-\rho_p}$、$|\pi|=p^{((p/d)-1)/2}$。对 $\Theta\in\mathrm{thetaProducts}(1,r)$、$r\le1$，每个一变量平移因子在 $\varpi$ 尺度上是 $\exp(\kappa\psi)$ 乘整级数。其单位缩放吸收到紧框架坐标的共同因子 $\beta$。将 $\psi$ 代入各线性形式 $\ell_{ik}$ 后求和，得 $\Psi$，其常数项为零。整因子的乘积记为 $V$，于是 $\Theta(\varpi z)=\exp(\kappa\Psi(z))V(z)$。[单曲线的正规形](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l132-cmlatticeexists_formal_parameter) · [Lean 源码 · 展开整个框架乘积](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=107#L79)

**零配对时的整性。** 代入常数项为零的整序列 $Z$。对任一总次数至多 $B$ 的待估系数，模 $\pi$ 并截断到其指数的逐坐标下集。此商环有特征 $p$。每个代入后的 $S_i$ 满足 $S_i-S_i^{p^e}=\ell_i(Z)$，且足够高的 Frobenius 幂在截断中为零。用框架配对公式展开 $\sum_i\ell_i(Z)^{p^j+1}$，得到常数乘位点配对和。当 $j\le\lfloor\log_p B\rfloor$ 且满足奇偶条件时，配对和由零配对假设消失。更大 $j$ 的次数过高，截断后也为零。因此幂和引理给 $\sum_i S_i^{p+1}=\sum_i S_i^{p+p^e}=0$。分歧时可能多出的平方项由 $j=0$ 的配对消去。

故 $\Psi(Z)$ 在所取指数范围内的系数均被 $\pi$ 整除。因 $\|\kappa\|=p^{(1-(p/d))/2-1/(p-1)}$，有 $|\kappa\pi|=p^{-1/(p-1)}$。又 $|n!|_p\ge p^{-n/(p-1)}$，所以指数级数项 $(\kappa\Psi(Z))^n/n!$ 在这范围都整。再乘整的 $V(Z)$，得所需的截断整性。 [零配对整性的条件](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l101-isintegralonnullcone) · [零配对推出幂和消失](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l19-sum_pow_eq_zero_of_null) · [Lean 源码 · 构造截断商并验证配对消失](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=127#L108) · [Lean 源码 · 用阶乘下界控制指数项](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=135#L128)

**惰性且 $r=1$ 时的导数支撑。** 此时 $e=2$，平方项为零。模极大理想后，$S^{p+p^2}$ 的导数为零，$S^{p+1}$ 的导数为 $S^p dS$，而 $dS=d\ell$。故 $\partial_x\bar\Psi$ 是模单位乘 $\sum_i r_{xi}S_i^p$。用 Frobenius 幂的系数计算及紧框架配对，非零单项式恰为 $z_y^{p^j}$，其中 $j$ 奇，$\operatorname{pr}_j(y)$ 是 $x$ 的位点，且列指标相同。系数是单位，因为 $r=1$、$p\nmid M$，且一变量正规形的 $u_1$ 是单位。 [Frobenius 幂的精确系数](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l30-coeff_sum_frob_ne_zero_iff) · [紧框架配对公式](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l57-parametersexists_frame_rows_frob) · [Lean 源码 · 微分后用框架正交精确识别支撑](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=143#L136)

[Lean 源码](/?file=src%2FNew%2FCurve%2FThetaProducts.lean&view=source&end=143#L86)
