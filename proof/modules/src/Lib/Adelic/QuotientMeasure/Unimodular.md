# 格的覆盖半径与离散群的商测度

一部分引理比较欧氏格、对偶格与覆盖半径，另一部分把离散群轨道上的求和化为积分，并比较商测度与 Haar 测度。写 $\overline\mu$ 为由 $\Gamma$ 的计数测度和 $G$ 的 Haar 测度 $\mu$ 所得的轨道测度，在 $\Gamma$ 不变函数上给出 $\Gamma\backslash G$ 的积分。 [离散群的展开公式](#l92-integral_quotmeasure_tsum)

## 计数测度与展开

### L30 measurePreserving_count

双射 $e:I\to H$ 将每个 Dirac 质量 $\delta_i$ 送到 $\delta_{e(i)}$。计数测度是这些质量之和，指标经双射重排后得到 $H$ 的计数测度。 [Lean 源码 · 双射推前计数测度](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=31#L30)

### L35 integral_count_eq_tsum

计数测度上的积分等于逐点 Dirac 积分的和，每个 Dirac 积分给出该点的值。因此等于 $\sum_i f(i)$。若函数对计数测度不可积，绝对可和性也失败，两边依总积分和总和的约定都取零。 [Lean 源码 · 把计数积分改写成可数求和](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=36#L35)

### L38 tsum_toReal_smul_of_tsum_eq_one

若非负扩展实数 $f_i$ 的总和为 $1$，则每个 $f_i$ 有限，实数化后的和仍为 $1$。将固定复数 $z$ 提出，得到 $\sum_i f_i z=(\sum_i f_i)z=z$。 [Lean 源码 · 在有限非负总和中取实数并提出常数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=40#L38)

### L43 hasCutoff_of_proper

设 $H$ 在可数紧覆盖空间 $X$ 上的作用是固有的，且 $\nu$ 右不变、非零。以紧集 $K_m$ 覆盖 $X$，令 $a_m(x)=\nu\{h:h x\in K_m\}$。这些函数可测，轨道映射在紧集上的原像紧，所以 $a_m(x)<\infty$。对每个 $x$，至少一个 $a_m(x)>0$，因为这些原像覆盖 $H$，而 $\nu$ 非零。取最小的这样的指标 $m(x)$。右不变性使每个 $a_m$ 及 $m(x)$ 在轨道上恒定。 [Lean 源码 · 取轨道测度正且有限的第一个紧集](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=50#L42)

定义 $\beta(x)=1_{K_{m(x)}}(x)/a_{m(x)}(x)$。可测性来自对可数个指标的可测分段。沿一条轨道积分时，指标和分母固定，指示函数的轨道积分正是 $a_{m(x)}(x)$，故 $\int_H\beta(hx)\,d\nu(h)=1$。这就是所需截断函数。 [Lean 源码 · 归一化指示函数的轨道积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=54#L51)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=54#L43)

### L56 离散群的计数测度是 Haar 测度

左平移是双射，所以保持计数测度。离散群的每个非空开集至少含一个点，有正的计数测度。紧集在离散空间中有限，故其测度有限。这给出 Haar 测度的条件。 [Lean 源码 · 利用离散紧集有限验证 Haar 性质](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=57#L56)

### L61 cosetProdEquiv

对陪集 $q\in G/N$ 取代表 $r_q$。映射 $(q,u)\mapsto u r_q^{-1}$ 的逆可显式写出。给定 $g$，取 $q=[g^{-1}]$，则 $r_q\in g^{-1}N$，故 $u=g r_q\in N$。这样 $u r_q^{-1}=g$。从 $(q,u)$ 出发，所得 $g^{-1}=r_q u^{-1}$ 在同一个陪集中，并能恢复原来的 $u$。 [Lean 源码 · 写出陪集与子群乘积的双射](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=62#L59)

### L64 子群限制继承离散拓扑

在 $N$ 内取属于 $\Gamma$ 的子群。它连续且单射地映入离散的 $\Gamma$，单点是 $\Gamma$ 中开集的原像，所以该子群也离散。 [Lean 源码 · 沿连续单射拉回离散性](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=65#L64)

### L67 子群交的离散性

$\Gamma\cap N$ 在环境群中是离散子空间 $\Gamma$ 的子集，子空间拓扑下仍离散。 [Lean 源码 · 继承离散子空间的性质](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source#L67)

### L74 离散子群可数

$G$ 二可数，故子空间 $\Gamma$ 二可数，因而 Lindelöf。由所有单点开集形成的覆盖有可数子覆盖，所以离散的 $\Gamma$ 可数。 [Lean 源码 · Lindelöf 离散空间可数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source#L74)

### L76 子空间二可数

将环境空间的可数拓扑基逐个与子空间相交，得到子空间的可数拓扑基。 [Lean 源码 · 子空间继承二可数性](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=77#L76)

### L79 闭子空间局部紧

在闭子空间中取一点，以环境空间中该点的紧邻域与闭子空间相交。所得交集仍紧且是子空间中的邻域，故闭子空间局部紧。 [Lean 源码 · 从环境空间继承局部紧性](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=80#L79)

### L82 hasCutoff_count

离散子群 $\Gamma$ 在局部紧 Hausdorff 群中闭。其左平移作用的映射 $(\gamma,g)\mapsto(\gamma g,g)$ 将 $\Gamma\times G$ 识别为 $G\times G$ 中满足 $xy^{-1}\in\Gamma$ 的闭子集，因此作用是固有的。计数测度右不变、非零且在紧集上有限，因而可应用固有作用的截断构造。 [Lean 源码 · 对离散子群应用截断实例](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source#L82)

### L84 quotMeasure_bot

平凡子群只含单位元，计数测度为该点的 Dirac 质量。对轨道求和只有原函数本身，商积分与原来 $\mu$ 的积分相同，因此轨道测度就是 $\mu$。 [Lean 源码 · 轨道乘积在平凡子群时退化为恒等](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=85#L84)

### L92 integral_quotMeasure_tsum

展开定理给出 $(\gamma,g)\mapsto\gamma g$ 将计数测度与轨道测度的乘积推到 $\mu$。若 $f$ 对 $\mu$ 可积，$f(\gamma g)$ 对该乘积测度可积。用 Fubini 先积分 $\gamma$，计数积分即 $\sum_{\gamma\in\Gamma} f(\gamma g)$。所以该和对轨道测度可积，且其积分为 $\int_G f\,d\mu$。 [Lean 源码 · 用轨道乘积测度与 Fubini 展开](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=95#L92)

## 对偶格与覆盖半径

### L100 minkowski_pow_le_abs_det

设实维数为 $m\ge1$，每个非零格向量长度至少为 $\rho>0$。用正交坐标考虑开立方体 $|x_i|<\rho/\sqrt m$，其中向量的欧氏长度严格小于 $\rho$。它是中心对称凸体，体积为 $(2\rho/\sqrt m)^m$。若格的共体积 $|\det B|$ 小于 $(\rho/\sqrt m)^m$，该立方体的体积大于 $2^m|\det B|$。Minkowski 凸体定理给出其中的非零格向量，矛盾。因此

$$
|\det B|\ge(\rho/\sqrt m)^m.
$$

[Lean 源码 · 在正交坐标中应用 Minkowski 凸体定理](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=108#L97)

### L112 weak_transference

设 $\Lambda^*$ 中每个非零向量长度至少为 $\rho>0$。反设 $\Lambda$ 没有长度严格小于 $2m/\rho$ 的非零向量，则正的间隔使 $\Lambda$ 离散。其张成的正交补包含于 $\Lambda^*$，若这个正交补非零，就可在其中任意缩短向量，违背对偶的下界。所以 $\Lambda$ 满秩，是一个格。 [Lean 源码 · 从两个最短向量条件取得满秩格](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=119#L110)

在正交坐标中，格基矩阵与对偶格基矩阵互为逆转置，故两者共体积的积为 $1$。对 $\Lambda$ 与 $\Lambda^*$ 分别应用 Minkowski 下界，得到其共体积积至少为

$$
\left(\frac{2m}{\rho\sqrt m}\right)^m
\left(\frac{\rho}{\sqrt m}\right)^m=2^m>1.
$$

矛盾给出所需非零短向量。 [Lean 源码 · 用对偶基行列式与 Minkowski 界矛盾](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=127#L120)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=127#L112)

### L135 weak_transference_covering_radius

对维数 $m$ 归纳。零维取零向量。若 $m\ge1$，由弱传递定理取非零 $b\in\Lambda$，满足 $\|b\|<2m/\rho$。将 $\Lambda$ 正交投影到 $b^\perp$。若 $y\in b^\perp$ 与投影子群的各向量的内积均为整数，则它与原子群的各向量的内积也为整数，因为投影前后的差与 $y$ 正交。因此投影子群在 $b^\perp$ 内的对偶也有非零长度下界 $\rho$。由归纳，给定 $u$ 的投影与某个 $x\in\Lambda$ 的投影之差的长度至多为 $(m-1)^2/\rho$。 [Lean 源码 · 投影到短向量的正交补并应用归纳](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=143#L135)

沿 $b$ 的方向，把 $u-x$ 的坐标四舍五入到最近的整数倍 $k b$。剩余误差至多 $\|b\|/2<m/\rho$。因此

$$
\|u-(x+k b)\|\le\frac{(m-1)^2+m}{\rho}\le\frac{m^2}{\rho}.
$$

因 $x+k b\in\Lambda$，得到覆盖半径界。 [Lean 源码 · 以整数倍短向量调整剩余方向](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=145#L144)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=145#L135)

## 商测度和右不变性

### L153 identDistrib_orbitMeasure_comp

设 $T$ 与 $\sigma$ 保持相应测度且 $T(hx)=\sigma(h)T(x)$。取目标空间的截断函数 $\beta'$。它的拉回 $\beta'\circ T$ 在源轨道上的积分为 $1$，因为可以沿 $\sigma$ 推前轨道积分。对目标轨道上的任一非负可测函数 $\Phi(F)$，商积分可用相应截断函数写成环境空间上的积分。此时由 $T$ 保测，

$$
\int \beta'(T x)\Phi(F(Tx))\,d\mu(x)
=\int \beta'(y)\Phi(F(y))\,d\mu'(y).
$$

因此 $F\circ T$ 与 $F$ 关于各自的商测度有相同分布。 [Lean 源码 · 保测映射与轨道展开相容](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=160#L150)

### L168 identDistrib_orbitMeasure_mul_right

取 $T(x)=xg$，$\sigma$ 为恒等。右不变性给出 $T$ 保测，而作用与右乘交换，所以 $T$ 等变。应用上一条，$F(xg)$ 与 $F(x)$ 有相同商测度分布。 [Lean 源码 · 将等变保测引理用于右平移](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=171#L165)

### L173 商测度非零

若商测度为零，计数测度与商测度的乘积也为零。轨道展开把该乘积推到 Haar 测度，所以 $\mu$ 会为零。Haar 测度非零，故商测度非零。 [Lean 源码 · 用轨道乘积的保测性推出商测度非零](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=174#L173)

### L179 isMulRightInvariant_of_finite_covolume

设 $\overline\mu(\Gamma\backslash G)$ 有限。右乘 $g$ 将左 Haar 测度推到 $\Delta_g\mu$，其中 $\Delta_g>0$ 为模特征的相应因子。右乘与左 $\Gamma$ 作用交换，因此商测度同样乘以 $\Delta_g$。对常数函数 $1$ 比较两侧，得到 $\overline\mu(\Gamma\backslash G)=\Delta_g\overline\mu(\Gamma\backslash G)$。商测度总量正且有限，故 $\Delta_g=1$。这对每个 $g$ 成立，所以 $\mu$ 右不变。 [Lean 源码 · 在商空间比较常数函数的积分，消去有限正体积](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=183#L176)

### L185 紧群的 Haar 测度右不变

针对平凡子群，商测度就是 $\mu$。若 $G$ 紧，它的 Haar 测度总量有限。由有限商体积的引理，$\mu$ 右不变。 [Lean 源码 · 在紧群中取平凡子群](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=186#L185)

### L188 左右不变 Haar 测度在取逆下不变

取逆将左平移变成右平移，故当 $\mu$ 左右不变时，逆测度也是左 Haar 测度。由 Haar 测度的唯一性，它是 $\mu$ 的正倍数。再次取逆恢复 $\mu$，所以这个倍数的平方为 $1$，即倍数等于 $1$。 [Lean 源码 · 比较原测度与逆测度的 Haar 归一化](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=190#L188)

### L197 isFiniteMeasure_quotMeasure_of_cocompact

设紧集 $C$ 与每条 $\Gamma$ 轨道相交。对每个 $g$，有 $\sum_{\gamma\in\Gamma}1_C(\gamma g)\ge1$。对轨道测度积分并用展开公式，得到 $\overline\mu(\Gamma\backslash G)\le\mu(C)$。右边有限，故商测度有限。 [Lean 源码 · 用覆盖所有轨道的紧集估计商体积](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=201#L194)

### L205 exists_eq_smul_haar

设 $\mu$ 是左右不变的 Haar 测度，$\nu$ 是可写为可数个有限测度之和的右不变测度。选非负函数 $\phi$，使 $\int\phi\,d\mu=1$。对非负可测 $f$，先在 $\nu$ 的积分中插入恒等式 $\int \phi(yx^{-1})\,d\mu(x)=1$，它由 $\mu$ 的取逆和左平移不变性得到。用 Tonelli 交换积分，并对每个 $x$ 以 $y=zx$ 变换 $\nu$ 的积分，得到

$$
\int f(y)\,d\nu(y)
=\int\!\!\int f(zx)\phi(z)\,d\mu(x)\,d\nu(z)
=\left(\int\phi\,d\nu\right)\int f\,d\mu .
$$

最后一步用 $\mu$ 左不变。取 $f$ 为可测集的指示函数，即得到 $\nu=d\,\mu$，其中 $d=\int\phi\,d\nu$ 可以是扩展非负实数。源码通过同样的商积分换元建立该等式。 [Lean 源码 · 用商积分和右平移给出 Haar 倍数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=208#L203)
