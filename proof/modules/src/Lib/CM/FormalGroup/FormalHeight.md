# 复乘的 theta 公式、Chowla–Selberg 面积与形式群系数

### L38 CMLattice.complex_multiplication_theta

记 $K=\mathbb Q(\sqrt{-d})$，原格为 $\Lambda_C=\Omega_0\mathcal O_K$，$D=C^\sigma$ 为 $K$ 上的 Galois 共轭。写 $\Lambda_D=v\mathfrak a$。类群的平方映射双射，故有非零整理想 $\mathfrak c$ 使 $[\mathfrak c]^2=[\mathfrak a]$。吸收主分式理想 $\mathfrak c^2/\mathfrak a$ 的生成元后，写成 $\Lambda_D=v'\mathfrak c^2$。令 $e=N(\mathfrak c)>0$、$\Omega=v'e$。面积公式给 $\mathrm{area}(D)=|\Omega|^2\sqrt d/2$。因 $e\in\mathfrak c$，有 $\Omega e=v'e^2\in\Lambda_D$，且该格包含于 $\Omega e^{-1}\mathcal O_K$。 [类群平方映射双射](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l43-quadfieldclassgroup_sq_bijective) · [吸收主分式理想的生成元](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l225-quadfieldexists_eq_scaledideal_mul_of_mk_eq_one)

对每个有限集 $S\subset K$，利用扭转平移的共轭定理，取周期 $u_S\in\Lambda_D$ 同时实现 $S$ 中全部 Taylor 级数等式。写 $u_S=\Omega a_S$，则 $a_S\in e^{-1}\mathcal O_K$，相应平移点为 $x\Omega a_S$。将 $a_S$ 送入有限阿代尔，像均落在紧集 $e^{-1}\widehat{\mathcal O}_K$。有限集按包含关系构成有向集，故该网有聚点 $\beta$。这给出所需的同一族乘子和聚点。 [扭转 theta 平移的共轭定理](/proof/notes?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean#l77-cmlatticeexists_taylorvia_twistedtranslate_theta) · [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=55#L38)

### L60 hasSum_ideal_classes

对每类代表 $\mathfrak b_c$，把 $y\in\mathfrak b_c$ 送到整理想 $(y)\mathfrak b_c^{-1}$。结果为整理想，因为 $(y)\subseteq\mathfrak b_c$，且其绝对范数由范数的乘法性为 $|N_{K/\mathbb Q}(y)|/N(\mathfrak b_c)$。用 HasSum.tsum_fiberwise 将每个和按这个映射的纤维重排，再对有限的 $c$ 求和。

固定非零整理想 $I$，纤维非空恰当于 $I\mathfrak b_c$ 为主理想。这只发生在代表 $[I]^{-1}$ 的唯一 $c$。选一个非零生成元 $z$，则全部生成元是 $u z$，$u\in\mathcal O_K^\times$，而且不同单位给出不同生成元。该纤维的常量和为 $\operatorname{Nat.card}(\mathcal O_K^\times)f(NI)$，由 tsum_const，包括无限单位群时的零基数约定。对零理想，所有项由 $f(0)=0$ 消去。于是重排后每项恰为所列权重，总和为 $\sum_c S_c$。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=76#L60)

### L82 CMLattice.chowla_selberg

令 $h$ 为类数，$k=2/\sqrt d$。先取每类的一个分式理想代表 $\mathfrak a_c$，再改用 $\mathfrak b_c=\mathfrak a_{c^2}/\mathfrak a_c$。因平方置换类群，$\mathfrak b_c$ 仍代表 $c$，其总积为单位理想。取 CM 数据 $D_c$ 使其格为 $u_c\mathfrak b_c\Lambda_C$，并选
$$
u^{12h}=\prod_c u_c^{12}\Delta(D_c),\qquad \Delta(D_c)=a_1(D_c)^4-64.
$$
因 $h>0$，所需的根存在。对任意题设的 $p$ 进嵌入，各个判别式的范数均为 $1$。同源的整性界保证所有 $u_c\mathfrak b_c$ 中的数在该嵌入下都整。用 $\prod_c\mathfrak b_c=(1)$，得到 $\prod_c u_c$ 的像整。反向格关系给出逆倍数的同样整性，故 $\prod_c u_c^{-1}$ 的像也整。因此 $\prod_c u_c$ 的范数为 $1$，由定义 $u^{12h}$ 的等式得 $\|\iota_p u\|=1$。 [曲线判别式的进单位性](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l106-cmlatticenorm_disc_eq_one) · [同源倍数的整性](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l163-cmlatticenorm_le_one_of_isogeny)

对任意 $\sigma$，将两个方向的格包含式共轭，得到 $\Lambda_{D_c^\sigma}=\sigma(u_c)\mathfrak b_c\Lambda_{C^\sigma}$。这些格的分式理想部分仍遍历每个类一次。把面积公式、$\prod_c N(\mathfrak b_c)=1$ 和 $u^{12h}$ 的等式合起来，得到 [同源对格包含式的共轭](/proof/notes?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean#l19-conj_isogeny_mem_lattice)
$$
\prod_c \mathrm{area}(D_c^\sigma)|\Delta(D_c^\sigma)|^{1/6}
=\left(\mathrm{area}(C^\sigma)|\sigma u|^2\right)^h.
$$
例如将两侧取六次幂即可逐因子验证，且两侧为正。

对 $E_c=D_c^\sigma$ 的格分别应用 Kronecker 第一极限公式，记所得函数为 $F_c(s)$。它在 $1$ 处等于 $\pi k$，右导数是 $\pi k$ 乘以 [Kronecker 第一极限公式](/proof/notes?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean#l25-kronecker_limit)
$$
2\gamma-\log\!\frac{\mathrm{area}(E_c)}{k\pi^2}-\tfrac16\log|\Delta(E_c)|.
$$
在 $1<s<2$，面积公式把每个格的归一化长度平方写作 $|N(y)|/N(\mathfrak b)$。由 L60 和二次域 zeta 分解，得 $\sum_c F_c(s)=w\,\zeta_1(s)L(s,\chi_K)$，其中 $w=|\mathcal O_K^\times|$、$\zeta_1(s)=(s-1)\zeta(s)$。比较连续延拓在 $1$ 的值，得 $w L(1,\chi_K)=h\pi k$。比较右导数，利用 $\zeta_1'(1)=\gamma$，得到上面各括号项的平均为 $\gamma+\operatorname{Re}(L'/L)(1,\chi_K)$。对面积乘积等式取对数，再代入该平均式，得到 [二次域 zeta 函数分解](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l63-quadfieldeulerprod_one_eq_zeta_mul)
$$
\log\!\left(\mathrm{area}(C^\sigma)|\sigma u|^2\right)
=\gamma-\operatorname{Re}(L'/L)(1,\chi_K)+\log(k\pi^2).
$$
因各面积正且判别式及 $u$ 非零，对数计算成立。取指数就是所求常数。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=128#L82)

### L135 CMLattice.one_le_norm_coeff_translatedWp_nonsplit

设 $h$ 表示 $\mathcal O[[\phi]]$ 中每个级数的导数在 $X^{p-1}$ 处的系数范数小于一。记 $x=\operatorname{taylorVia}_{\iota_p}(\mathrm{translatedWp})$，$y$ 为对应的导数坐标级数，$A=\iota_p(a_1)$。两者常数项为零，且 $y_1=1$。曲线和微分公式给 $x'=2y+Ax$、$y'=1+3x^2-Ay$。故 $x$ 被 $X^2$ 整除，且 $x_2=1$。若 $p=2$，对 $-y$ 用 $h$，其导数的一次系数为 $A$，于是 $|A|_p<1$。由 $|2|_p<1$ 得 $|A^4-64|_p<1$，与判别式是单位矛盾。故 $p=2m+1$ 为奇素数。

若 $|[X^{p-1}]x|_p<1$，归纳证明对所有 $j\le m$，$|[X^{p-1}]x^j|_p<1$。$j=0,1$ 已知。曲线式给出 $(x')^2=4x^3+A^2x^2+4x$，而 $x''=6x^2+A^2x+2$，故
$$
(x^n x')'-(n+1)A^2 x^{n+1}-(4n+2)x^n=(4n+6)x^{n+2}.
$$
当 $n+2\le m$ 时，$p$ 不整除 $4n+6=2(2n+3)$，故其范数为 $1$。$x^n x'$ 属于 $\mathcal O[[\phi]]$，由 $h$ 第一项的所取系数范数小于 $1$。其余两项由归纳假设和标量整性也小于 $1$。超度量不等式完成归纳。然而 $[X^{p-1}]x^m=x_2^m=1$，矛盾，故 $|[X^{p-1}]x|_p\ge1$。

令 $a=\iota_p(\sqrt{-d})$。CM theta 的对数定理给 $L''=L_2+x$，并且因 $\sqrt{-d}$ 是整数，$f=(d L-L(aX))'\in\mathcal O[[\phi]]$。由 $a^2=-d$，其导数 $f'$ 的 $X^{p-1}$ 系数为 $d(1+a^{p-1})[X^{p-1}]x$。该次数为正，所以 $L_2$ 不贡献。若 $\chi_K(p)=1$，Legendre 符号公式给剩余类满足 $\bar a^{p-1}=1$。因此 $\bar a\ne0$ 且 $d(1+a^{p-1})$ 是单位，其中使用了剩余特征 $p$ 为奇数。这与 $h$ 和刚得到的系数下界矛盾。 [CM theta 对数的整性](/proof/notes?file=src%2FLib%2FCM%2FKroneckerLimit%2FLogTheta.lean#l144-cmlatticeexists_log_theta) · [平方根的 Legendre 符号公式](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l45-quadfieldlegendresym_eq_pow_of_sq_eq_neg) · [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=161#L135)

### L172 CMLattice.exists_unit_coeff_degree_le

记 $x=\xi(Z)$，其中 $\xi$ 是 translatedWp 的 $\iota_p$ 级数，$x$ 按 $h_Z$ 有整系数。由曲线方程 $y^2+a_1xy=x^3+x$，对 $Z$ 代入后比较二次项。$y=\phi(Z)$ 的一次系数为 $1$，且 $x$ 的常数和一次项为零，故 $[X^2]x=1$。因此剩余域上的 $\bar x$ 恰有二阶。

沿次数 $q$ 的同源拉回，$\sigma(az)^2$ 是 $2q$ 次截面。其单项式高度界与 theta 多项式展开定理给出进整系数的多项式 $Q$ 和等式 [有高度界的截面的 theta 多项式展开](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l85-cmlatticeexists_eq_theta_pow_mul_of_norm_le)
$$
\sigma(az)^2=\theta(z)^{2q}Q(\xi(z))
$$
在零点的泰勒级数上成立，且偶截面的特殊值公式给出 $\sigma(at)^2=Q_q\sigma(t)^{2q}$。证明 $Q_q$ 是进单位。$\theta(az)$ 为 $q$ 次截面，$\chi(2t)=-1$，所以其平移律在 $-t$ 处连同偶性和 $q$ 为奇数，给出 $\theta(at)=0$。在 $0$ 处的平移律，与 $\theta^q$ 的同一平移律相比，给出 $\theta(2at)=\theta(2t)^q$。用 $\theta(2z)=\theta(z)^4-\sigma(z)^4$，以及 $\theta(t)=\theta(at)=0$，得到 $\sigma(at)^4=\sigma(t)^{4q}$。因 $\sigma(t)\ne0$，$Q_q^2=1$。令 $R$ 为 $Q$ 经 $\iota_p$ 后的整系数多项式，则 $\bar R$ 的 $q$ 次系数非零。

由同源重标的整性，$\theta(aX)/\theta(X)^q$ 作为进 Taylor 级数属于 $\mathcal O[[\phi]]$，在 $Z$ 处代入得整级数 $v$。将 $Z$ 代入 $\sigma^2=\theta^2\xi$ 和上述多项式等式。用 $Z(g)=\iota_p(a) Z$ 并约去常数项为 $1$ 的 theta 幂，得 $x(g)v^2=R(x)$。所以在剩余域的幂级数环中有 $\bar x(\bar g)\mid\bar R(\bar x)$。$\bar R$ 的 $q$ 次系数非零，故 $\bar R\mid X^q$，代入 $\bar x$ 得 $\bar R(\bar x)\mid\bar x^q$。又因 $\bar x$ 的阶为二，有 $\bar x^q\mid X^{2q}$。若 $g$ 到 $q$ 次的系数都非单位，它们约化为零，所以 $X^{q+1}\mid\bar g$，从而 $X^{2(q+1)}\mid\bar x(\bar g)$。这与 $\bar x(\bar g)\mid X^{2q}$ 矛盾。 [同源重标的参数与 theta 商整性](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l149-cmlatticerescale_translatedwpderiv_mem) · [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=204#L172)
