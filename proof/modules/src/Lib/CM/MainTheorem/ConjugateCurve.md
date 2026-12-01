# 共轭 CM 曲线、同源与 theta 平移

### L19 conj_isogeny_mem_lattice

在 $C'.t$ 处应用截面共轭引理。因为 $\theta_{C'}(C'.t)=0$，对应点是 $C.t$，并得到非零比例因子 $\mu$。将 $D$ 的单项式截面沿 $z\mapsto az$ 拉回到 $C$（comp_mul_mem_sections），再传输到 $C'$。从 $\sigma_D^2$ 与 $\theta_D$ 得到两个截面 $A,B$，次数分别为 $2N,N$。传输公式给出 $A(0)=0,\ B(0)=1$ 以及 $A(C'.t)=\mu^{2N}\sigma(\sigma_D(aC.t)^2)$。故 $A(C'.t)=0$ 蕴涵 $aC.t\in\Lambda_D$。 [截面共轭及取值公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l39-exists_conjugate_section)

由 taylorAtZero_monomialSection 与变量缩放和系数共轭的相容性，下列两个整函数的 Taylor 系数逐项相同。两边共有的源、目标 theta 商因子次数分别为 $2N$ 和 $2$。由 eq_of_taylorAtZero_eq 得
$$A(z)\theta_{D'}(\sigma(a)z)^2=\sigma_{D'}(\sigma(a)z)^2B(z)^2.$$
对 $\ell\in\Lambda_{C'}$，截面的周期变换律使 $A(\ell)=0$、$B(\ell)\ne0$。于是 $\sigma_{D'}(\sigma(a)\ell)=0$，得 $\sigma(a)\ell\in\Lambda_{D'}$。若 $\sigma(a)C'.t\in\Lambda_{D'}$，在此处 $\sigma_{D'}$ 为零而 $\theta_{D'}$ 非零，因为 $D'.t$ 非周期。代入等式得 $A(C'.t)=0$，进而 $aC.t\in\Lambda_D$。

在额外的共轭同源及 $a\ne0$ 条件下，$z\mapsto\theta_{D'}(\sigma(a)z)$ 是次数 $N$ 的截面。由上述等式，它的零点也是 $B$ 的零点，因为在这些点 $\sigma_{D'}$ 非零。截面除法适用，因为非零线性缩放后的 theta 零点仍为单根；商为次数零的周期整函数，因此是常数。在 $0$ 的取值使常数为 $1$。取 Taylor 级数代入 $B$ 的传输式，再消去常数项为 $1$ 的 $\sigma(\theta_D)$ 级数在缩放后的像，得到目标 theta 商缩放后等于源 theta 商的 $N$ 次幂。 [theta 截面的除法](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean#l49-cmlatticesection_division) · [Lean 源码](/?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean&view=source&end=36#L19)

### L39 map_eq_self_of_mem_quadInt

把 $a$ 表示成二次域的整数元在 $\mathbb C$ 中的像。$\sigma$ 是该二次域上的自同构，所以固定其像（AlgEquiv.commutes）。 [Lean 源码](/?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean&view=source&end=40#L39)

### L46 CMLattice.thetaQuotient_eq_one

设 $q=\mathrm{thetaQuotient}(C,\sigma,D)\ne 1$。由 max_power_factor 写 $q-1=X^n W$，其中 $W(0)\ne0$。对任意非零 $a\in\mathrm{quadInt}(d)$，$a$ 在 $C,D$ 上的自同源次数同为 $N=a\bar a$，且 $\sigma(a)=a$。由 conj_isogeny_mem_lattice 的末一结论，$q(aX)-1=q(X)^N-1$。分解右边为 $(q-1)\sum_{j<N}q^j$，用 $q(0)=1$ 比较第 $n$ 项，消去 $W(0)$ 得 $a^n=a\bar a$。取 $a=2$ 得 $n=2$。再取 $a=\mathrm{quadGen}(d)\ne0$，于是 $a=\bar a$，与该生成元具有非零虚部矛盾。 [Lean 源码](/?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean&view=source&end=54#L46)

### L60 CMLattice.exists_galConjugate

将格的判别式非零关系施以 $\sigma$，用 exists_lattice_of_g₂_g₃ 得具有共轭不变量的格 $L$。共轭后的三次方程仍由 $(\sigma(\wp_C(t)),0)$ 满足，故由 exists_weierstrassP_eq_of_cubic 取 $L$ 上一点 $t'$，其 $\wp$ 值是指定值，导数为零，且 $t'$ 不是周期。导数为零的判据给出 $2t'\in L$。共轭 $g_2$ 和 $a_1^2$ 的公式即给出暂时不要求复乘条件的 $d'=0$ 数据，参数为 $\sigma(a_1(C))$。

对每个二次整数 $a$，$C$ 上乘 $a$ 给出自同源。对暂取的数据使用 conj_isogeny_mem_lattice 的前两部分，又因 $a$ 被 $\sigma$ 固定，得乘 $a$ 保持 $L$，且若 $a t'\in L$ 则 $a t_C\in\Lambda_C$。分别取二次整数生成元及其复共轭，取逆否得到新点的两个非周期条件。这样把 $L,t',\sigma(a_1(C))$ 组装成所需的 $d$ 型数据。 [Lean 源码](/?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean&view=source&end=68#L60)

### L71 CMLattice.galConjugate

用 exists_galConjugate 选取一个参数 $a_1$ 等于 $\sigma(a_1(C))$ 的共轭 CM 数据。 [Lean 源码](/?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean&view=source#L71)

### L77 CMLattice.exists_taylorVia_twistedTranslate_theta

由 exists_integral_multiples 取非零整数 $n$，使所有 $x\in S$ 的 $nx$ 都是二次整数，写 $\Omega=2n^2u$。由格生成假设 $\Omega\in\Lambda_C$。用 $\sigma^{-1}$ 和 exists_conjugate_section 把 $D$ 的截面传输到 $C$，使 $u$ 对应 $D$ 中某点 $y$，比例因子 $\mu\ne0$。由 thetaQuotient_eq_one，传输后的级数就是逐系数共轭。若 $a$ 是二次整数，传输可对 $f(az)$ 使用 comp_mul_mem_sections。因为 $\sigma$ 固定 $a$， Taylor 唯一性把它识别成 $g(az)$，其中 $g$ 是 $f$ 的共轭截面。这样 $g(au)$ 与 $f(ay)$ 的共轭仅差非零因子 $\mu^{mN_a}$，其中 $m$ 是 $f$ 的次数、$N_a$ 是乘 $a$ 的自同源次数。对 $\sigma_C^2,\sigma_D^2$ 取 $a=2n^2$，由它们的零点判据得 $v=2n^2y\in\Lambda_D$。

固定 $x\in S$。在两边把以 $x\Omega$、$xv$ 平移的 theta 截面写成 $z\mapsto(U_{x\Omega}\theta_C)(nz)$ 与 $z\mapsto(U_{xv}\theta_D)(nz)$。由 $nx$ 为二次整数、$\Omega,v$ 是周期以及 twistedTranslate_comp_mem，两截面次数同为 $n^2$。令 $g$ 为后一截面逆共轭到 $C$ 所得的截面。若前一截面在 $z$ 为零，则 $nz+x\Omega+t_C\in\Lambda_C$。将该周期加上它与 $2t_C$ 之差，再乘 $n$，借助格生成假设可写 $z=(b-2nx)u$，其中 $b$ 为二次整数。此时 $nz+x\Omega=nbu$。对普通 $\theta$ 用乘 $nb$ 的传输，推出 $\theta_D(nby)=0$。这正是后一平移截面在 $(b-2nx)y$ 为零，故用乘 $b-2nx$ 的传输给出 $g(z)=0$。用 section_division 得 $g$ 是前一截面的常数倍 $c$。

记 $p_C=n^2xu,\ p_D=n^2xy$，两平移参数分别为 $2p_C,2p_D$。以乘 $-nx$ 的传输比较缩放后的平移截面在 $-nxu,-nxy$ 的取值；在未缩放的平移截面中，这对应输入 $-p_C,-p_D$。对缩放后的普通 theta 使用同一个传输因子。由 theta 的偶性和 $(U_{2p}\theta)(-p)=\theta(p)$，若 $\theta_C(p_C)\ne0$，消去共同的普通 theta 值即得 $c=1$。若该值为零，传输使 $\theta_D(p_D)$ 也为零。此时 $2p$ 是周期，thetaShift_of_mem 和 multiplier_eq_neg_sigmaSign 给出 $(U_{2p}\theta)(0)=-1$。比较共轭级数的常数项同样得到 $c=1$。最后施 $\sigma$ 并逐项消去非零的 $n^k$，去掉变量缩放，得同一个 $v$ 对所有 $x\in S$ 的结论。 [Lean 源码](/?file=src%2FLib%2FCM%2FMainTheorem%2FConjugateCurve.lean&view=source&end=109#L77)
