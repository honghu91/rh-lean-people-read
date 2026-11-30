# 复乘的 theta 公式、Chowla–Selberg 面积与形式群系数

### L38 CMLattice.complex_multiplication_theta

记 $K=\mathbb Q(\sqrt{-d})$、$D=C^\sigma$。先写 $\Lambda_D=v\mathfrak a$。类群的平方映射双射，故选非零整理想 $\mathfrak c$ 使 $[\mathfrak c]^2=[\mathfrak a]$。由 exists_eq_scaledIdeal_mul_of_mk_eq_one，吸收主分式理想 $\mathfrak c^2/\mathfrak a$ 的生成元，可写 $\Lambda_D=v'\mathfrak c^2$。令 $e=N(\mathfrak c)>0$、$\Omega=v'e$。面积公式给出 $\mathrm{area}(D)=|\Omega|^2\sqrt d/2$。因 $e\in\mathfrak c$，有 $\Omega e=v'e^2\in\Lambda_D$。该格也包含于 $\Omega e^{-1}\mathcal O_K$。

对每个有限 $S\subset K$，用 exists_taylorVia_twistedTranslate_theta，取一个在 $S$ 上同时实现所有泰勒级数等式的周期 $u_S\in\Lambda_D$。写 $u_S=\Omega a_S$，则 $a_S\in e^{-1}\mathcal O_K$，且相应平移点为 $x\Omega a_S$。这些 $a_S$ 的有限阿代尔像落在紧集 $e^{-1}\widehat{\mathcal O}_K$ 中。以有限集合按包含关系增大为网的方向，由 isCompact_Ô 取得聚点 $\beta$。这给出所需的同一族 $a_S$ 和有限阿代尔聚点。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=55#L38)

### L60 hasSum_ideal_classes

对每类代表 $\mathfrak b_c$，把 $y\in\mathfrak b_c$ 送到整理想 $(y)\mathfrak b_c^{-1}$。结果为整理想，因为 $(y)\subseteq\mathfrak b_c$，且其绝对范数由范数的乘法性为 $|N_{K/\mathbb Q}(y)|/N(\mathfrak b_c)$。用 HasSum.tsum_fiberwise 将每个和按这个映射的纤维重排，再对有限的 $c$ 求和。

固定非零整理想 $I$，纤维非空恰当于 $I\mathfrak b_c$ 为主理想。这只发生在代表 $[I]^{-1}$ 的唯一 $c$。选一个非零生成元 $z$，则全部生成元是 $u z$，$u\in\mathcal O_K^\times$，而且不同单位给出不同生成元。该纤维的常量和为 $\operatorname{Nat.card}(\mathcal O_K^\times)f(NI)$，由 tsum_const，包括无限单位群时的零基数约定。对零理想，所有项由 $f(0)=0$ 消去。于是重排后每项恰为所列权重，总和为 $\sum_c S_c$。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=76#L60)

### L82 CMLattice.chowla_selberg

令 $h$ 为类数，$k=2/\sqrt d$。先取每类的一个分式理想代表 $\mathfrak a_c$，再改用 $\mathfrak b_c=\mathfrak a_{c^2}/\mathfrak a_c$。因平方置换类群，$\mathfrak b_c$ 仍代表 $c$，其总积为单位理想。取 CM 数据 $D_c$ 使其格为 $u_c\mathfrak b_c\Lambda_C$，并选
$$
u^{12h}=\prod_c u_c^{12}\Delta(D_c),\qquad \Delta(D_c)=a_1(D_c)^4-64.
$$
$h>0$，故所需根存在。对任意题设的 $p$ 进嵌入，norm_disc_eq_one 给出每个判别式的范数为 $1$。由 norm_le_one_of_isogeny，每个 $u_c\mathfrak b_c$ 中的数进嵌入后整，将这些模相乘并用 $\prod_c\mathfrak b_c=(1)$，得 $\prod_c u_c$ 的范数至多 $1$。反向格关系给出各逆模，用同样的乘积得 $\prod_c u_c^{-1}$ 的范数至多 $1$。故 $\prod_c u_c$ 的范数为 $1$，取 $12h$ 次方的正实根知 $\|\iota_p u\|=1$。

对任意 $\sigma$，由 conj_isogeny_mem_lattice 将两个方向的格包含式共轭，得到 $\Lambda_{D_c^\sigma}=\sigma(u_c)\mathfrak b_c\Lambda_{C^\sigma}$。因此这些格的分式理想部分仍遍历每个类一次。把面积公式、$\prod_c N(\mathfrak b_c)=1$ 以及 $u^{12h}$ 的等式合起来，得到
$$
\prod_c \mathrm{area}(D_c^\sigma)|\Delta(D_c^\sigma)|^{1/6}
=\left(\mathrm{area}(C^\sigma)|\sigma u|^2\right)^h.
$$
例如将两侧取六次幂即可逐因子验证，且两侧为正。

对 $E_c=D_c^\sigma$ 的格分别应用 kronecker_limit，将所得函数记为 $F_c(s)$。它在 $1$ 处值为 $\pi k$，右导数为 $\pi k$ 乘
$$
2\gamma-\log\!\frac{\mathrm{area}(E_c)}{k\pi^2}-\tfrac16\log|\Delta(E_c)|.
$$
在 $1<s<2$，对每个格用面积公式把归一化长度平方写作 $|N(y)|/N(\mathfrak b)$，再用 L60 与 eulerProd_one_eq_zeta_mul，得 $\sum_c F_c(s)=w\,\zeta_1(s)L(s,\chi_K)$，其中 $w=|\mathcal O_K^\times|$，$\zeta_1(s)=(s-1)\zeta(s)$。比较连续延拓的值，得到 $w L(1,\chi_K)=h\pi k$。比较右导数并用 $\zeta_1'(1)=\gamma$，得上列括号内各项的平均为 $\gamma+\operatorname{Re}(L'/L)(1,\chi_K)$。取面积乘积等式的对数，代入该平均式，得到
$$
\log\!\left(\mathrm{area}(C^\sigma)|\sigma u|^2\right)
=\gamma-\operatorname{Re}(L'/L)(1,\chi_K)+\log(k\pi^2).
$$
因各面积正且判别式及 $u$ 非零，对数计算成立。取指数就是所求常数。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=128#L82)

### L135 CMLattice.one_le_norm_coeff_translatedWp_nonsplit

记 $x=\operatorname{taylorVia}_{\iota_p}(\mathrm{translatedWp})$、$y$ 为对应的 translatedWpDeriv 级数，$A=\iota_p(a_1)$。两者常数项为零，且 $y_1=1$。由曲线式及微分公式，有 $x'=2y+Ax$，$y'=1+3x^2-Ay$。于是 $x$ 被 $X^2$ 整除且 $x_2=1$。若 $p=2$，对 $-y$ 应用 $h$ 会得 $|A|_p<1$。因 $A$ 整且 $|2|_p<1$，这使 $|A^4-64|_p<1$，与 norm_disc_eq_one 矛盾。所以 $p=2m+1$ 为奇素数。

若 $|[X^{p-1}]x|_p<1$，归纳证明对所有 $j\le m$，$|[X^{p-1}]x^j|_p<1$。$j=0,1$ 已知。曲线式给出 $(x')^2=4x^3+A^2x^2+4x$，而 $x''=6x^2+A^2x+2$，故
$$
(x^n x')'-(n+1)A^2 x^{n+1}-(4n+2)x^n=(4n+6)x^{n+2}.
$$
当 $n+2\le m$ 时，$p$ 不整除 $4n+6=2(2n+3)$，故其范数为 $1$。$x^n x'$ 属于 $\mathcal O[[\phi]]$，由 $h$ 第一项的所取系数范数小于 $1$。其余两项由归纳假设和标量整性也小于 $1$。超度量不等式完成归纳。然而 $[X^{p-1}]x^m=x_2^m=1$，矛盾，故 $|[X^{p-1}]x|_p\ge1$。

令 $a=\iota_p(\sqrt{-d})$。用 exists_log_theta 取 $L$，满足 $L''=L_2+x$，且因 $\sqrt{-d}$ 是整数，$(d L-L(aX))'$ 属于 $\mathcal O[[\phi]]$。其导数在 $X^{p-1}$ 的系数为 $d(1+a^{p-1})[X^{p-1}]x$，这里 $a^2=-d$，且该次数为正，故常数 $L_2$ 不贡献。若 $\chi_K(p)=1$，由 legendreSym_eq_pow_of_sq_eq_neg，$a$ 的剩余类满足 $\bar a^{p-1}=1$，所以 $\bar a\ne0$，且 $d(1+a^{p-1})$ 是单位，因剩余特征 $p$ 为奇数。这与 $h$ 及刚得到的系数下界矛盾。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=161#L135)

### L172 CMLattice.exists_unit_coeff_degree_le

记 $x=\xi(Z)$，其中 $\xi$ 是 translatedWp 的 $\iota_p$ 级数，$x$ 按 $h_Z$ 有整系数。由曲线方程 $y^2+a_1xy=x^3+x$，对 $Z$ 代入后比较二次项。$y=\phi(Z)$ 的一次系数为 $1$，且 $x$ 的常数和一次项为零，故 $[X^2]x=1$。因此剩余域上的 $\bar x$ 恰有二阶。

由 comp_mul_mem_sections，$\sigma(az)^2$ 是 $2q$ 次截面。用其单项式的高度界及 exists_eq_theta_pow_mul_of_norm_le，得各系数都进整的多项式 $Q$ 及等式
$$
\sigma(az)^2=\theta(z)^{2q}Q(\xi(z))
$$
在零点的泰勒级数上成立，且偶截面的特殊值公式给出 $\sigma(at)^2=Q_q\sigma(t)^{2q}$。证明 $Q_q$ 是进单位。$\theta(az)$ 为 $q$ 次截面，$\chi(2t)=-1$，所以其平移律在 $-t$ 处连同偶性和 $q$ 为奇数，给出 $\theta(at)=0$。在 $0$ 处的平移律，与 $\theta^q$ 的同一平移律相比，给出 $\theta(2at)=\theta(2t)^q$。用 $\theta(2z)=\theta(z)^4-\sigma(z)^4$，以及 $\theta(t)=\theta(at)=0$，得到 $\sigma(at)^4=\sigma(t)^{4q}$。因 $\sigma(t)\ne0$，$Q_q^2=1$。令 $R$ 为 $Q$ 经 $\iota_p$ 后的整系数多项式，则 $\bar R$ 的 $q$ 次系数非零。

由 rescale_translatedWpDeriv_mem，$\theta(aX)/\theta(X)^q$ 属于 $\mathcal O[[\phi]]$，其中函数均取进泰勒级数。将其在 $Z$ 处代入得到整级数 $v$。在 $\sigma^2=\theta^2\xi$ 和上述多项式等式中代入 $Z$，利用 $Z(g)=\iota_p(a) Z$，并约去常数项为 $1$ 的 theta 幂，得到 $x(g)v^2=R(x)$。故在剩余域的幂级数环里，$\bar x(\bar g)\mid\bar R(\bar x)$。因 $\bar R$ 的 $q$ 次系数非零，$\bar R\mid X^q$，代入 $\bar x$ 得 $\bar R(\bar x)\mid\bar x^q$，而 $\bar x^q\mid X^{2q}$。若 $g$ 到 $q$ 次的各系数均非单位，它们作为整数都约化为零，于是 $X^{q+1}\mid\bar g$，从而 $X^{2(q+1)}\mid\bar x(\bar g)$。这与 $\bar x(\bar g)\mid X^{2q}$ 矛盾。 [Lean 源码](/?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean&view=source&end=204#L172)
