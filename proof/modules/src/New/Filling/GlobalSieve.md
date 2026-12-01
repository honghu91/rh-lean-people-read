# 从局部筛系统到阿代尔上的逐坐标筛

令 $T$ 为共轭稳定的有限位集，$A_T=\prod_{w\in T}E_w$，$R_T=\prod_{w\in T}\mathcal O_w$。在 $T$ 外整的有理元素称为 $T$ 整元素。若一个非零元素及其逆都在 $T$ 外整，则称它为 $T$ 单位。记 $n=o+1$、$k=|\kappa|$、$f=|\Sigma_\infty(E)|$，记 $\ell_{v,a}=\mathrm{frameScaleSq}(v,a)>0$ 为框架缩放的平方。

## 字符与频率和

### L26 Filling.charOnPlaces

对 $x\in A_T$ 在 $T$ 外补零，再施加有限阿代尔的自对偶字符 $\psi_f(-x/\varpi)$。这个复值加法特征记为 $\psi_T$。 [Lean 源码 · 将局部值以零延拓后取字符](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=27#L24)

### L29 Filling.charOnPlaces_evalPlaces

若 $x$ 在 $T$ 外整，$x$ 与其 $T$ 分量的零延拓之差是整有限阿代尔。自对偶字符在整有限阿代尔上取一，故 $\psi_T(x_T)=\psi_f(-x/\varpi)$。 [Lean 源码 · 用差属于整环比较两个字符](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=31#L29)

### L35 Filling.frequencyGain

有限位频率因子为

$$
\beta_T(\xi)=\frac{\sqrt{[\xi]}^{\,k-n^7}}{\operatorname{denomIndex}(\xi)^6}\,b^{n^9 f},
$$

其中 $[\xi]$ 是广义指数，分母指数为 $[R_T:R_T\cap\xi^{-1}R_T]$。 [Lean 源码 · 有限频率权重](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=36#L33)

### L40 Filling.ratPoint

带各无穷位尺度 $(r_v)_v$ 的有理点 $t$ 写成 $((r_v\Phi_v(t))_v,t_T)$，同时记录实位和选定有限位的像。 [Lean 源码 · 有理点的带尺度嵌入](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=40#L38)

### L49 Filling.sum_frequencies_le

对有限集中的每个非零 $T$ 整元素 $y$，取 $E^2$ 中直线 $L_y=E(1,y)$。这些直线两两不同。令 $I(y)$ 为使 $a$ 和 $ay$ 都在整有限阿代尔中的标量 $a$ 所成的格。它有基 $m_y$，因为向量 $(1,y)$ 有左逆，可以用整格原像引理。$y$ 在 $T$ 外整，所以 $I(y)$ 的相对指数由 $T$ 内条件确定，至多 $\operatorname{denomIndex}(y_T)$。对列 $(1,y)m_y$ 计算 Gram 行列式的广义指数，子格判别式界给出

$$
d(L_y)\le [m_y]\prod_v(1+|\Phi_v(y)|^2)
\le \operatorname{denomIndex}(y_T)\prod_v(1+|\Phi_v(y)|^2).
$$

[数学证明 · 子格判别式与 Gram 行列式的比较](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l64-fillingsublatticedisc_mul_index_sq_le) · [Lean 源码 · 构造直线的整系数格和分母指数](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=80#L60)

令 $\mathscr L_h(r)=r^h\min(1,r)^6$。对非零 $T$ 整元素，乘积公式给出 $\sqrt{[y_T]}\le\prod_v|\Phi_v(y)|$，抵消各 $\mathscr L_h$ 中的 $|\Phi_v(y)|^{-h}$。若 $|c_v|^{-1}\le|x_v|\le B$ 且 $B\ge1$，还有

$$
\min(1,|c_v|^{-1}/|\Phi_v(y)|)^6
\le\left(\frac{b B^2}{1+|\Phi_v(y)|^2}\right)^3.
$$

当 $|\Phi_v(y)|\le B$ 时用 $1+|\Phi_v(y)|^2\le2B^2$。当它大于 $B$ 时用 $1+|\Phi_v(y)|^2\le2|\Phi_v(y)|^2$。两处都用 $b\ge2$。合并分母指数的六次倒幂，利用分母指数至少一，得到每项至多 $\bigl(\prod_v (|x_v|^h(bB^2)^3)\bigr)d(L_y)^{-3}$。 [引用引理 · 广义指数的乘积公式界](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l134-sqrt_genindex_le_prod_norm) · [Lean 源码 · 在两种大小情形下界住阻尼因子](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=75#L68)

将有限和扩大到所有 $E^2$ 中直线的判别式倒数三次方之和。对秩二、余维一应用 Siegel 引理后的子空间和界，得 $(400f\,\mathrm{rd}_E)^{3f}$。因 $f\le b/1000$，这个因子至多 $(b\,\mathrm{rd}_E)^{3f}$，所以获得所需频率和上界。 [数学证明 · 余维一子格判别式倒数和](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l65-fillingtsum_sublatticedisc_inv_le) · [Lean 源码 · 从有理元素注入直线并使用判别式和](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=59#L49)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=80#L49)

## 每个公共坐标上的 Poisson 不等式

### L92 Filling.one_sided_poisson

设局部筛系统的底层界为 $E_0$，头参数权为 $\Lambda_i$，且输入的有限字母集 $A$ 只含 $T$ 单位，$g^{-1}$ 也是 $T$ 整元素。在第 $i$ 层，把前 $i$ 项取遍 $A^i$，末项取相同变量 $x$，按双方前缀求和，得函数 $F_i(x)$。筛系统的半正定性向下传播，给出 $F_i\ge0$。传播过程在每一步把它写成上一层非负函数的积分，并用 Fatou 得到前缀连续处的下半连续性。该函数可积，其积分等于去掉公共变量后 $J_i$ 的前缀和。 [数学证明 · 逐层积分、非负性与下半连续性](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l125-sievesystemnonneg_and_lowersemicontinuous) · [Lean 源码 · 应用于全部有理前缀](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=110#L103)

把 $F_i$ 拉回 $\mathbb A_E$，仅保留有限位在 $T$ 外整的部分。取分量映射为

$$
(z_\infty,z_f)\longmapsto
\bigl((\ell_{v,i}z_v)_v,\,(z_f)_T\bigr).
$$

在复位每个尺度的实 Jacobian 是 $\ell_{v,i}^2$，而有限位限制在 $T$ 外整后，推出 Haar 测度乘以 $\operatorname{vol}(\widehat{\mathcal O})$。所以推出总测度因子为

$$
c_i=\operatorname{vol}(\widehat{\mathcal O})\big/\prod_v\ell_{v,i}^2 .
$$

对每个要取和的有理点 $t\in V\subset A$，有限位的支撑条件是开条件，单位选择在相应坐标连续，因此拉回函数在 $t$ 下半连续。 [引用引理 · 取有限位分量时的体积因子](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l67-map_evalplaces_restrict_volume) · [Lean 源码 · 整体推出测度与有理采样点](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=129#L111)

应用单侧 Poisson 不等式。将有理对偶频率写为 $y/\varpi$。在有限位，拉回函数在支撑于 $T$ 外的整阿代尔平移下保持不变。对任意 $r\in\widehat{\mathcal O}$，这样的平移可取 $r-\operatorname{ext}_T(r_T)$。因此一个非零 Fourier 系数要求频率在这些平移上的字符全为一。用整有限阿代尔的自对偶性，推出 $y$ 在 $T$ 外整。其频率在实位与有限位的转写为

$$
\left(\left(\frac{2\pi i\,\Phi_v(y)}{\Phi_v(\varpi)\ell_{v,i}}\right)_v,y_T\right).
$$

这是换元后的同一字符，因为无穷位使用 $\exp(c-\bar c)$，而 $\kappa_v$ 的定义给出 $|2\pi i/\Phi_v(\varpi)|^{-1}=|\kappa_v|/g$。 [数学证明 · 非负函数的单侧 Poisson](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean#l16-isdualfamilysum_le_of_fourier) · [Lean 源码 · 频率换元与 $T$ 外整性筛选](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=147#L130)

由于 $F_i\ge0$，零频率的绝对值就是积分，等于 $c_i$ 乘 $J_i$ 的前缀和。非零频率的权之和按假设至多 $\varepsilon$，而每个 Fourier 系数还乘前缀权重和的平方，其上界为 $\Gamma\prod_{a<i}c_a$。所以第 $i$ 步的一个误差项是 $\Gamma\varepsilon\prod_{a\le i}c_a$。 [Lean 源码 · 分开零频率并对非零频率用预设上界](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=149#L127)

对 $J_i$ 的前缀和递推。若 $i=0$，它由 $E_0$ 控制。若 $i>0$，在最后一对头项 $t,t'$ 上拆成相等和不等两部分。相等部分是上一层对公共变量取遍 $A$ 的和，可用归纳假设。不等时取频率 $y=g^{-1}(t^{-1}-(t')^{-1})$，它非零且在 $T$ 外整。相应无穷位差频率正是 $g\Phi_v(y)/\ell_{v,i-1}$，且 $1/g\le|\kappa_v|/g$，所以频率和假设用于单元素集，给出每对头权的因子至多 $\varepsilon$。于是非对角部分引入另一个 $\Gamma\varepsilon$。归纳得到

$$
\Re\sum_{t\in V}\sum_{p,q\in A^i}
J_{i+1}(p,t;q,t)\le
\left(\prod_{a\le i}c_a\right)\bigl(E_0+(2i+1)\Gamma\varepsilon\bigr).
$$

[Lean 源码 · 上一层对角项与不等项的频率界](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=164#L148)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=164#L92)

### L172 Filling.sieve

将无穷位的 Bessel 频带系统与有限位筛系统相乘。记 $d=k-n^7$、$K=n^6$、$\mathrm{Deg}=\prod_v\deg_v$。底层界为 $e\prod_v\bigl((1+b^{-10})/\deg_v\bigr)$，其中 $e$ 是有限位的底层界。还需验证非零频率和的 $\varepsilon$ 界，以及前缀权重和平方的 $\Gamma$ 界。 [数学证明 · 各局部筛系统的乘积](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l96-sievesystempi) · [实位频带系统的频率权](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l74-hasbandlimits) · [Lean 源码 · 把乘积系统送入 Poisson 筛](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=190#L172)

对任何满足上条条件的实位频率尺度 $c_v$，$\ell_{v,a}/|c_v|\le|\kappa_v|^{2o+1}/(gN)$。取 $X_v=|\kappa_v|^{2o+1}/(gN)$、$B=b^{46n}$，满足 $|X_v|\le B$。用频率和引理，得到 $(\prod_v X_v^d)(bB^2)^{3f}(b\,\mathrm{rd}_E)^{3f}$。再乘各无穷位频率常数的乘积 $\prod_v(\mathrm{bandConst}\, b^{2000n^9})$ 与有限位的 $b^{n^9 f}$。可容许性给出 $\prod_v(\mathrm{bandConst}\,b^{7k}X_v^d)\le \mathrm{Deg}^{-1}$。用 $\mathrm{rd}_E\le b$，可取

$$
\varepsilon=\mathrm{Deg}^{-1}b^{f(-7k+2001n^9+276n+9)}.
$$

[Lean 源码 · 对非零频率用直线判别式和](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=189#L184) · [频带与形式度的比较假设](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l301-fillingisadmissible)

对前 $i$ 项，按其各前导乘积 $M_l=\prod_{a<l}p_a$（$1\le l\le i$）重编指标。这组乘积恢复原前缀，因为 $p_a=M_{a+1}/M_a$。若一个乘积在 $T$ 内不整，有限头权为零。其余乘积在 $T$ 内外均整，分母指数为一。把前缀和扩大到各前导乘积有限集的直积，按 $l$ 分离求和。每一份用频率和引理，其中指数为 $K$、无穷位乘积尺度的倒数至多 $N^i$。故每一份至多 $b^{f(60niK+360ni+9)}$，用到了 $N\le b^{60n}$。 [Lean 源码 · 用前导乘积重编指标并分别估计](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=208#L191)

前缀和的平方至多上述 $i$ 份乘积的平方。再除以 $\prod_{a<i}c_a$，用 $\ell_{v,a}\le b^{46n}$ 和 $\operatorname{vol}(\widehat{\mathcal O})^{-1}=(\mathrm{rd}_E/2)^f$，所得幂指数至多 $f(120n^9+720n^3+92n^2+19n)$。因此可取 $\Gamma=b^{1000n^9 f}$。最后，$2o+1\le b$ 且 $k\ge1000(2n)^9$，故

$$
(2o+1)\Gamma\varepsilon
\le\mathrm{Deg}^{-1}b^{-6kf-10}.
$$

将此与乘积系统的底层常数代入逐坐标 Poisson 界，得到全部振幅参数的筛上界。 [Lean 源码 · 检查尺度、秩与最终指数](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=213#L195)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=213#L172)
