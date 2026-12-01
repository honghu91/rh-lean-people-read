# 周期格的 sigma 函数

### L16 eq_zero_of_entire_mul_eq_zero

取 $f(z)\ne0$ 的一点。由连续性，$f$ 在其某邻域处处非零，所以 $fg=0$ 给出 $g$ 在该邻域恒为零。全纯函数的恒等定理 AnalyticOnNhd.eq_of_eventuallyEq 将零等式推广到全空间。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=20#L16)

### L24 IsAppellHumbert.exists_apply_ne_zero

写次数为 $m+1$，其中 $m\ge1$，取非零的次数一 theta 函数 $f$。对任意平移量 $h$，分别将 $f^m$ 和 $f$ 作带因子的 theta 平移，平移量为 $h$ 和 $-mh$。由 thetaShift_mem 与乘积变换律，两项的附加相位互为逆，故乘积属于次数 $m+1$、乘子 $\chi^{m+1}$ 的空间。若该空间在 $z$ 有共同零点，去掉非零指数因子得对所有 $h$ 有 $f(z+h)^m f(z-mh)=0$。因 $m>0$，可去掉第一因子的幂。两因子关于 $h$ 都是整函数，且两次仿射换元都满射，故两者都非零。这与 eq_zero_of_entire_mul_eq_zero 矛盾。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=32#L24)

### L34 PeriodPair.eq_of_eq_off_lattice

被排除的位置是可数格点集平移 $-t$，其补集在 $\mathbb C$ 中稠密。$z\mapsto(f(z),g(z))$ 连续，对角线闭，故两值相等的位置是闭集。它包含上述稠密集，遂包含全空间。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=36#L34)

### L40 PeriodPair.area

面积定义为 $\left|\operatorname{Im}(\overline{\omega_1}\omega_2)\right|$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L40)

### L44 PeriodPair.hermitianForm

在线性映射层面先取第一变量的复共轭，再用复乘法得到关于第二变量的复线性映射，将第一变量的标量限制为实数，最后乘 $\pi/L.\mathrm{area}$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=45#L44)

### L49 PeriodPair.IsIsogeny

要求所有 $x\in\Lambda_L$ 都满足 $ax\in\Lambda_M$，并且 $a\bar a\,L.\mathrm{area}=N\,M.\mathrm{area}$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=50#L49)

### L52 area_pos

$\omega_1,\omega_2$ 是 $\mathbb C$ 的一组实基，向基 $(1,i)$ 换基的行列式非零。展开这个二阶行列式即为 $\operatorname{Im}(\bar\omega_1\omega_2)$，故取绝对值所得面积严格为正。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=53#L52)

### L57 sigmaSign

若 $w/2\in L.\mathrm{lattice}$，定义 $\operatorname{sigmaSign}_L(w)=1$，否则定义为 $-1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L57)

### L59 hermitianForm_apply

展开 hermitianForm，第一变量取共轭、第二变量乘上它，得 $H(l,z)=(\pi/L.\mathrm{area})(z\bar l)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=60#L59)

### L64 riemannForm_hermitianForm

由黎曼形式的定义取 $H(u,v)$ 的虚部再除以 $\pi$，代入 hermitianForm_apply 并约去 $\pi$，得到 $\operatorname{Im}(\bar u v)/L.\mathrm{area}$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=65#L64)

### L67 exists_riemannForm_periods_eq_sign

在 $u=\omega_1,v=\omega_2$ 代入公式，分母是分子的绝对值且为正。分子为正时取 $k=1$，分子为负时取 $k=-1$，都有 $E(\omega_1,\omega_2)=k$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=68#L67)

### L70 half_mem_lattice_iff_even

在实基 $(\omega_1,\omega_2)$ 上，给定向量除以 $2$ 的坐标恰为 $m/2,n/2$。由周期格的基判据它属格当且仅当两坐标都是整数，也就是 $2$ 同时整除 $m,n$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=73#L70)

### L80 isAppellHumbert_hermitianForm

$H$ 的实部对称，$\operatorname{sigmaSign}$ 在格上模长为一。取两格向量的坐标为 $(a,b),(c,d)$。$E$ 在两向量上的整数值，按相应顺序，为 $k(cb-da)$，其中 $k=\pm1$，故指数因子为 $(-1)^{k(cb-da)}$。按 half_mem_lattice_iff_even，每个向量的符号只由模 $2$ 的坐标决定。模 $2$ 时，符号的指数可写为 $a+b+ab$。对两向量相加，此指数与各自指数之和的差为 $ad+bc$，与 $k(cb-da)$ 同奇偶。故对格向量的和满足半特征律，三条条件给出 Appell–Humbert 数据。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=86#L80)

### L90 exists_isIsogeny_of_mul_mem_lattice

$a\omega_1,a\omega_2$ 属于 $\Lambda_M$，故由 $M$ 上的 Appell–Humbert 条件，其黎曼配对为某整数 $j$。按显式公式，它等于 $|a|^2\operatorname{Im}(\bar\omega_1\omega_2)/M.\mathrm{area}$。因分母为正，取绝对值并乘回分母，得 $a\bar a\,L.\mathrm{area}=|j|\,M.\mathrm{area}$。取 $N=j.\mathrm{natAbs}$，并保留给定的格包含。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=93#L90)

### L95 类型类实例 L95

对 $u\ne0$，黎曼正性式 $E(u,iu)$ 化为 $|u|^2/L.\mathrm{area}>0$，所以该形式为正。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L95)

### L97 IsAppellHumbert.finrank_thetaSpace_nsmul

用 finrank_sq_eq_relIndex 将维数的平方写成 $mH$ 的对偶格 $\Lambda'$ 对周期格 $\Lambda$ 的指数。$\Lambda=m\Lambda'$。一方面，$l\in\Lambda$ 时 Appell–Humbert 的整性给出 $l/m\in\Lambda'$。另一方面，若 $x\in\Lambda'$，则 $mx$ 与 $\omega_1,\omega_2$ 的 $H$-黎曼配对是两个整数 $a,b$。写 $k=E(\omega_1,\omega_2)=\pm1$，由交替性和实基坐标得 $mx=kb\omega_1-ka\omega_2$，所以 $mx\in\Lambda$。由 index_range_nsmul，秩二的 $\Lambda'$ 中这个指数为 $m^2$，维数为自然数，故等于 $m$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=107#L97)

### L112 IsAppellHumbert.thetaSpace_two_eq_span

记 $Q(z)=\wp(z)f(z)^2$ 于格外，并在格点定义为 $f'(z)^2$。theta 变换律把 $f(0)=0$ 传到所有格点。对格点 $z_0$，在其邻域分离 $\wp$ 的该项二阶极点，用解析差商 $\operatorname{dslope}(f,z_0)$ 将乘积改写为
\[
 \operatorname{dslope}(f,z_0)^2-(z_0^{-1}f)^2+\wp_{L\setminus\{z_0\}}f^2 .
\]
这里最后一项的 $\wp$ 是去掉 $z_0$ 的极点项后的求和函数。在 $z_0$ 处公式给出 $f'(z_0)^2$。格外 $\wp$ 局部全纯，故 $Q$ 处处全纯。格外用 $\wp$ 的周期性及 $f$ 的变换律，得到 $Q$ 的次数二变换律，再由 eq_of_eq_off_lattice 推广到格点。$f^2$ 也有同一变换律。

若 $Q=cf^2$，由原点处 $\wp$ 的极点，充分靠近原点的穿孔邻域中 $\wp$ 避开 $c$。格外这些点上 $f$ 必为零，格点上已知为零。恒等定理推出 $f=0$，矛盾。因此 $Q,f^2$ 线性无关，由 finrank_thetaSpace_nsmul 的维数二结论张成次数二空间。该空间无共同零点，这是 exists_apply_ne_zero 应用于次数二。若格外某点 $f=0$，则 $Q$ 也为零，矛盾；若格点处 $f'=0$，则按定义 $Q=0$，也矛盾。于是恰在格点有零点，且都是单零点。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=131#L112)

### L138 exists_sigma

取非零的次数一 theta 函数 $f$。由于 $\operatorname{sigmaSign}$ 在取反下不变，$f(-z)$ 满足相同变换律，故 $g(z)=f(z)-f(-z)$ 仍在此空间且为奇函数。若 $g=0$，则 $f$ 为偶函数。令 $\lambda=m\omega_1+\omega_2$，在 $-\lambda/2$ 代入平移 $\lambda$ 的变换律，其指数为零、符号为 $-1$，所以偶性迫使 $f(\lambda/2)=0$。取 $m=0,1$，对 $f$ 作 $\omega_2/2$ 的 theta 平移，得非零的次数一函数，在 $0$ 与 $\omega_1/2$ 都为零。thetaSpace_two_eq_span 适用于其平移后乘子，迫使 $\omega_1/2$ 属于格，违背半格判据。故 $g\ne0$。它在 $0$ 为零，由同一引理有 $g'(0)\ne0$，乘以 $g'(0)^{-1}$ 即得归一化的奇函数。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=146#L138)

### L150 PeriodPair.σ

用 exists_sigma 选取一个奇的 theta 函数，其在零点的导数为 $1$，定义为 $L.\sigma$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L150)

### L154 sigma_mem_thetaSpace

展开 $L.\sigma$ 的选取，exists_sigma 的见证所附的第一个性质就是属于该 theta 空间。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L154)

### L156 differentiable_sigma

theta 空间成员条件的首项是复可微性，应用于 sigma_mem_thetaSpace。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L156)

### L159 sigma_neg

exists_sigma 的奇性条件在 $z$ 处给出 $\sigma(-z)=-\sigma(z)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L159)

### L161 sigma_apply_zero

在 sigma_neg 中取 $z=0$，得 $\sigma(0)=-\sigma(0)$，而复数域中 $2\ne0$，故 $\sigma(0)=0$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L161)

### L164 deriv_sigma_zero

展开 $L.\sigma$ 的选取，exists_sigma 的归一化条件给出 $\sigma'(0)=1$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L164)

### L167 PeriodPair.σ_ne_zero

若 $\sigma$ 恒为零，则其在 $0$ 处的导数为零，违背 deriv_sigma_zero。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source#L167)

### L169 sigma_eq_zero_iff

把 sigma_mem_thetaSpace、$\sigma\ne0$ 和 $\sigma(0)=0$ 代入 thetaSpace_two_eq_span，取第一项即得零点判据。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=170#L169)

### L177 sigma_add_mul_sigma_sub

固定 $v\notin\Lambda$。函数 $F(z)=\sigma(z+v)\sigma(z-v)$ 是整函数，且两个 sigma 变换的指数中与 $v$ 有关的项抵消，故它满足次数二的变换律。由 thetaSpace_two_eq_span，$F=AQ+B\sigma^2$，其中 $Q$ 在格外为 $\wp\sigma^2$、在格点为 $\sigma'^2$。在 $0$ 处，$Q(0)=1,\sigma(0)=0$，且 $F(0)=-\sigma(v)^2$，故 $A=-\sigma(v)^2$。在 $v$ 处，$F(v)=0$ 且 $\sigma(v)\ne0$，故 $B=\wp(v)\sigma(v)^2$。在 $u\notin\Lambda$ 处代入这两个系数，得到 $\sigma(u+v)\sigma(u-v)=\sigma(u)^2\sigma(v)^2(\wp(v)-\wp(u))$。 [次数二的 theta 空间由这两个函数张成](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l112-isappellhumbertthetaspace_two_eq_span) · [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean&view=source&end=183#L177)
