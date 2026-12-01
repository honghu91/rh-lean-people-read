# theta 截面的除法、生成元和 Taylor 级数

### L18 CMLattice.monomialDeg

三元指数 $(a,b,c)$ 的次数定义为 $a+2b+3c$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source#L18)

### L22 CMLattice.monomialSection

取整函数的逐点乘积 $\theta^a(\sigma^2)^bG^c$，其中 $\sigma$ 是格的 sigma 函数，$G$ 是 phiThetaCube。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=23#L22)

### L25 CMLattice.differentiable_monomialSection

$\theta,\sigma,G$ 都是整函数，其非负整数次幂和有限乘积仍整，所以每个单项式截面可微。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=26#L25)

### L30 CMLattice.monomialSection_eq

当 $z+t\notin\Lambda$，代入 $\sigma(z)^2=\theta(z)^2\,\mathrm{translatedWp}(z)$ 和 $G(z)=\theta(z)^3\,\mathrm{translatedWpDeriv}(z)$。将 theta 的幂合并，所得指数为单项式的次数。 [第三次 theta 乘积与 Weierstrass 导数](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l342-cmlatticephithetacube_spec) · [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=32#L30)

### L36 CMLattice.monomialSection_mem

L25 给出可微性。对任意周期 $\ell$，先在 $z+t\notin\Lambda$ 应用 L30。两个平移后的 Weierstrass 坐标都是周期函数，因此 theta 在 $z+\ell$ 的变换因子升为 $a+2b+3c$ 次幂。两边为整函数，格外的等式延拓到全部 $z$。 [从格点之外延拓恒等式](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l34-periodpaireq_of_eq_off_lattice) · [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=39#L36)

### L43 CMLattice.sections_zero_le_const

零次截面是整函数且以给定格为周期。零次情形的截面定理给出它处处等于在 $0$ 的值，故属于常函数张成的子模。 [非正次数截面的定理](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l81-isappellhumbertapply_smul_of_nonpos) · [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=44#L43)

### L49 CMLattice.section_division

设 $g(z)=(U_y\theta_D)(az)$ 为次数 $m$ 的截面，其中 $a\ne0$。设 $f$ 是次数 $m+k$ 的截面，且在 $g$ 的每个零点消失。theta 是平移的 sigma 与处处非零指数因子的乘积。sigma 的零点都是单零点，故乘积法则和链式法则给出 $g$ 在其零点的导数非零。 [sigma 零点的单重性](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l112-isappellhumbertthetaspace_two_eq_span)

在 $g$ 非零处令 $c=f/g$，在 $g(z)=0$ 处令 $c(z)=f'(z)/g'(z)$。在后一情形，因 $f(z)=g(z)=0$，用两函数在 $z$ 的差商分别延拓除以变量差的函数。延拓差商可微，分母差商在 $z$ 非零，故邻域内它们的比可微并给出 $c$。在 $g$ 非零处普通商可微。再对周期 $\ell$ 比较两函数的变换律：非零处直接相除，零点处对变换律求导，因原函数在该点为零，变换因子导数乘原函数的项消失。两种情形的因子比都为 $k$ 次截面的变换因子。因此 $c$ 是次数 $k$ 的截面，属于 $S$。在非零处分式给 $cg=f$，在零点处两边都为零。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=61#L49)

### L65 CMLattice.sections_le_span_monomialSection

对次数作两步归纳。零次由 L43，用单项式 $1$。正次数的维数公式给一次空间维数为一，而它含非零的 $\theta$，故由 $\theta$ 张成。 [正次数 theta 空间的维数](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l97-isappellhumbertfinrank_thetaspace_nsmul)

对次数 $m+2$，取指数 $(0,\lfloor m/2\rfloor+1-(m\bmod2),m\bmod2)$ 的单项式 $P$。它无 theta 因子，末指数至多 $1$，次数为 $m+2$。在 $-t$，sigma 非零，phiThetaCube_sq_add 和 $\theta(-t)=0$ 也使 $G(-t)\ne0$，故 $P(-t)\ne0$。从任意截面 $f$ 减去 $(f(-t)/P(-t))P$，余项在 $-t$ 为零。准周期变换律使余项在整个 $-t+\Lambda$ 上为零，这正是 theta 的零点。用 section_division 除以 $\theta$，商落入由归纳假设给出的次数 $m+1$ 的单项式张成空间。乘回 $\theta$ 只将第一指数加一，最后加回先减去的单项式，即得到所求展开。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=76#L65)

### L79 CMLattice.twistedTranslate_comp_mem

同源次数与面积的关系给 $\delta\bar\delta=N$。沿 $\bar\delta$ 拉回 $\theta$，得到次数 $N$ 的截面。取平移参数 $b=y/\bar\delta$。由 $Nb=\delta y\in\Lambda$ 和 Appell–Humbert 整性，$b$ 属于次数 $N$ 的形式的对偶格。故沿 $b$ 的 theta 平移保持截面条件。展开平移公式，由 $\bar\delta b=y$ 及 $\delta\bar\delta=N$，它等于先将原函数沿 $y$ 平移，再代入 $\bar\delta z$。 [沿同源拉回截面](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l386-cmlatticecomp_mul_mem_sections) · [倍乘形式的对偶格](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l148-mem_duallattice_nsmul) · [对偶格平移保持截面](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l200-isappellhumbertthetashift_mem_of_dual) · [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=83#L79)

### L87 coeff_taylorAtZero

taylorAtZero 由系数序列定义，故 coeff_mk 给出第 $n$ 项 $f^{(n)}(0)/n!$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=88#L87)

### L90 constantCoeff_taylorAtZero

常数项对应 $n=0$，第零次迭代导数为 $f$，且 $0!=1$，因此是 $f(0)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=91#L90)

### L93 taylorAtZero_const

比较两边各项。第零项是 $c$，所有正阶迭代导数都为零，所以得到常数级数 $\mathrm C(c)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=94#L93)

### L96 taylorAtZero_comp_mul

按导数阶数归纳。第零阶在原点的值不变。由 deriv_comp_mul_left，求一次导数多出一个标量 $a$，再对导函数用归纳假设，故第 $n$ 阶在零点的导数乘上 $a^n$。对两边除以 $n!$，就是 rescale 的系数规则。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=98#L96)

### L100 eq_of_taylorAtZero_eq

等式给出两函数在 $0$ 的所有 Taylor 系数一致。两函数在整个复平面可微，故为整函数。应用 taylorSeries_eq_of_entire' 的唯一性，得逐点相等。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=102#L100)

### L104 taylorAtZero_add

在 $0$ 解析保证任意阶所需的光滑性。迭代导数对加法逐阶分配（iteratedDeriv_fun_add），再除以同一个 $n!$，得到级数加法的逐系数等式。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=106#L104)

### L108 taylorAtZero_mul

在 $0$ 解析使迭代 Leibniz 公式适用。第 $n$ 阶乘积导数按 $i+j=n$ 求和，每项除以 $n!$ 后由 $\binom{n}{i}/n!=1/(i!j!)$ 化为两 Taylor 系数的积。这是形式幂级数的卷积项 coeff_mul，故级数相等。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=111#L108)

### L113 taylorAtZero_eval

对多项式作 Horner 归纳。常数项用 taylorAtZero_const，加法和乘以 $f$ 分别用 taylorAtZero_add 与 taylorAtZero_mul。由解析性这些运算仍在 $0$ 解析，故 Taylor 级数满足相同的 Horner 递推，即把变量替换成 $f$ 的 Taylor 级数。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=115#L113)

### L117 taylorAtZero_pow

在 taylorAtZero_eval 中取多项式 $X^n$。两侧求值分别化为函数逐点幂和级数的 $n$ 次幂。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=118#L117)

### L121 valRingCp

取 $\mathbb C_p$ 的范数赋值的整数子环，即范数至多为 $1$ 的元素构成的子环。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source#L121)

### L125 seriesToCp

用 MvPowerSeries.map 按系数施用包含同态 $\mathrm{valRingCp}(p)\hookrightarrow\mathbb C_p$。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source#L125)

### L127 seriesToCp_smul

取任意系数。先在整数环乘 $k$ 再取包含像，就是用 $k$ 在 $\mathbb C_p$ 中的像乘该系数的像。两个操作按定义逐系数相同。 [Lean 源码](/?file=src%2FLib%2FCM%2FSigma%2FPadicSeriesDefs.lean&view=source&end=128#L127)
