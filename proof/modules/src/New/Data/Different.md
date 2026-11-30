# 圆分扩张、无穷位及不同理想

分圆扩张的两个整数环生成元用于计算有限域上的 Frobenius，不同理想的生成元则确定 Weil 数据在有限位点的尺度。 [数学证明 · Frobenius 的计算](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l46-parametersfrob_ext) · [数学证明 · Weil 数据的构造](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l225-parametersinstweildatae)

## 同余条件与扩张次数

### L23 Parameters

固定 $P=(N_0,d)$，其中 $18480\mid N_0$，$d$ 是素数，且 $N_0\mid2(d+1)$、$N_0\nmid d+1$。由于 $N_0$ 为正偶数，这两个整除条件等价于 $d\equiv N_0/2-1\pmod{N_0}$。 [Lean 源码 · 固定参数的条件](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=28#L21)

### L34 参数模数非零

若 $N_0=0$，则 $N_0\mid2(d+1)$ 意味着 $2(d+1)=0$。由于 $d$ 是自然数，矛盾。因此参数模数非零。 [Lean 源码 · 从参数的整除条件排除零](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=34#L23)

### L36 Parameters.instHeegD

$d$ 已是素数。因为 $16\mid18480\mid N_0$，由 $N_0\mid2(d+1)$ 得 $8\mid d+1$，即 $d\equiv7\bmod8$。所以相应的素数及同余条件都成立。 [Lean 源码 · 由参数整除推出模八条件](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=37#L34)

### L41 towerDeg

给定指数 $s$，设 $c_s=\lfloor\log_3s\rfloor+5$，并在 $s=0$ 时取 $c_s=5$。塔的放大倍数为 $3^{c_s}2^s$。当 $s\ge1$，由 $3^{c_s-5}\le s<3^{c_s-4}$ 得 $81s<3^{c_s}\le243s$。 [Lean 源码 · 塔的倍数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=41#L39)

### L44 Parameters.N₁

取 $N_1=N_0\,3^{c_s}2^s$ 为所加入的本原单位根的阶。 [Lean 源码 · 扩张模数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=44#L43)

### L47 Parameters.dvd_norm_c₀

设素数 $p\mid N_1$。因为额外因子 $3^{c_s}2^s$ 的素因子 $2,3$ 已经整除 $N_0$，所以 $p\mid N_0$。若 $p$ 为奇数，则 $p\mid2(d+1)$ 推出 $p\mid d+1$，并因 $4\mid d+1$、$p\nmid4$ 得 $p\mid(d+1)/4$。若 $p=2$，则 $8\mid d+1$ 直接给出结论。 [Lean 源码 · 分开处理 $2$ 及其他整除模数的素数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=50#L46)

### L52 Parameters.lt_d

$N_0\ge18480$，且正数 $2(d+1)$ 是 $N_0$ 的倍数。因此 $d+1\ge9240$，特别地 $d>64$。 [Lean 源码 · 从正倍数得到 $d$ 的下界](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L52)

### L55 Parameters.chiK_eq_one_of_dvd

设 $p\mid N_1$ 为素数。上面的整除给出 $-d\equiv1\bmod p$。若 $p$ 为奇数，二次互反律在 $d\equiv3\bmod4$ 时给出 $(p/d)=(-d/p)=(1/p)=1$。若 $p=2$，由 $d\equiv7\bmod8$ 得 $(2/d)=1$。因此这些素数都具有 $\chi_K(p)=1$。 [数学证明 · 二次域的 Frobenius 与二次互反](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l45-quadfieldlegendresym_eq_pow_of_sq_eq_neg) · [Lean 源码 · 化简 Jacobi 与 Legendre 符号](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=58#L54)

### L60 Parameters.thirteen_le_of_chiK_ne_one

小于 $13$ 的素数是 $2,3,5,7,11$，都整除 $18480$，从而整除 $N_0$ 及 $N_1$。由上一条，它们的 $\chi_K$ 值全为 $1$。因此 $\chi_K(p)\ne1$ 的素数至少为 $13$。 [Lean 源码 · 枚举小于 $13$ 的素数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=61#L60)

### L64 Parameters.K

固定底域为复数中的虚二次域 $K=\mathbb Q(i\sqrt d)$。 [Lean 源码 · 二次底域](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=64#L63)

### L68 Parameters.Mω

取 $M_\omega=(N_0d)^{s+6}$，用作选定位点的有限角色 $\omega_w$ 的阶。它非零，因为底数 $N_0d$ 非零。 [Lean 源码 · 角色阶的尺度](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=68#L66) · [角色阶的计算](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l79-dataorderof_ω)

### L71 Parameters.N₁_mul_d_dvd_M_omega

$c_s\le s+5$，且 $2$、$3$ 都整除 $N_0d$。因此 $3^{c_s}2^s\mid (N_0d)^{s+5}$。再乘 $N_0d$，得到 $N_1d\mid (N_0d)^{s+6}=M_\omega$。 [Lean 源码 · 比较指数并乘回 $N_0d$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=72#L66)

### L74 Parameters.coprime_N₁_d

若素数 $d$ 整除 $N_1$，则 $\chi_K(d)=1$。但 Legendre 符号 $(d/d)=0$，矛盾。所以 $d$ 与 $N_1$ 互素。 [Lean 源码 · 用二次特征标排除 $d\mid N_1$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=75#L74)

### L79 Parameters.E

在 $K$ 上取 $N_1$ 次分圆扩张 $E=K(\zeta)$，其中 $\zeta$ 是本原 $N_1$ 次单位根。 [Lean 源码 · 扩张域](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=79#L77)

### L83 Parameters.Φ

用 $\Phi$ 表示 $E$ 的无穷位点集，也就是复嵌入按复共轭识别后的位点。下文由 $\operatorname{Gal}(E/K)$ 给它群结构。 [Lean 源码 · 位点集](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=83#L81)

### L87 Parameters.bigOmega

令 $\gamma_{\rm E}$ 为欧拉常数，$\ell_d=\gamma_{\rm E}-\operatorname{Re}(L'(1,\chi_K)/L(1,\chi_K))$。喷射尺度用

$$
\Omega=e^{\ell_d}\,\frac{2\pi}{|\Delta_E|^{1/[E:\mathbb Q]}}.
$$

[Lean 源码 · Chowla–Selberg 因子和根判别式](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=87#L85)

### L89 圆分扩张实例

$E$ 定义为 $N_1$ 次圆分多项式在 $K$ 上的分裂域。该构造自带 $N_1$ 次圆分扩张结构。 [Lean 源码 · 圆分域构造提供相应实例](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=89#L77)

### L92 Parameters.irreducible_cyclotomic

取 $M=\mathbb Q(\zeta_d)$。二次 Gauss 和给出嵌入 $K\hookrightarrow M$。令 $L=M(\zeta_{N_1})$。因为 $d,N_1$ 互素，$L$ 中两种本原单位根给出次数下界 $[L:\mathbb Q]\ge\varphi(d)\varphi(N_1)$。而 $[M:\mathbb Q]=\varphi(d)$，所以 $[L:M]\ge\varphi(N_1)$。另一方面，$\zeta_{N_1}$ 在 $M$ 上的最小多项式整除 $\Phi_{N_1}$，次数不超过 $\varphi(N_1)$。故其次数恰相等，两个首一多项式相同。因此 $\Phi_{N_1}$ 在 $M$ 上不可约，也在嵌入进去的 $K$ 上不可约。 [数学证明 · Gauss 和嵌入](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l94-quadfieldnonempty_alghom_of_isprimitiveroot) · [Lean 源码 · 次数下界与最小多项式](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=100#L91)

### L104 Parameters.toCycloField

令 $F=\mathbb Q(\zeta_{N_1d})$。选定的本原根的 $N_1$ 次幂有阶 $d$，所以它通过 Gauss 和给出 $K$ 到 $F$ 的嵌入。该根的 $d$ 次幂有阶 $N_1$，它的幂给出全部本原 $N_1$ 次单位根。因此 $\Phi_{N_1}$ 在 $F$ 中分裂。把 $E$ 看成这个多项式在 $K$ 上的分裂域，就可将它嵌入 $F$。 [Lean 源码 · 两类单位根及分裂域的映射](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=108#L102)

### L110 对有理数是交换 Galois 扩张

$F=\mathbb Q(\zeta_{N_1d})$ 对 $\mathbb Q$ 是交换 Galois 扩张。$E$ 经上一条视为其子域。因 Galois 群交换，固定 $E$ 的子群正规，因此 $E/\mathbb Q$ 是 Galois，且其群是交换群的商。 [Lean 源码 · 沿嵌入把交换 Galois 性传给子域](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L110)

### L112 对二次域是交换 Galois 扩张

$K$ 是 $\mathbb Q\subseteq K\subseteq E$ 的中间域，故 $E/K$ 是 Galois，并且 $\operatorname{Gal}(E/K)$ 是交换群 $\operatorname{Gal}(E/\mathbb Q)$ 的子群。 [Lean 源码 · 中间域上方的交换 Galois 扩张](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L112)

### L114 圆分扩张全虚

若 $E$ 有实嵌入，限制到 $K$ 便给出 $K$ 的实嵌入。但 $K$ 是虚二次域。因此 $E$ 也是全虚数域。 [Lean 源码 · 全虚底域的扩张全虚](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L114)

## 无穷位的群结构

### L116 Parameters.algHom_eq_of_mk_eq

若两个 $K$-嵌入 $E\to\mathbb C$ 给出同一个无穷位，则它们相等或互为复共轭。后一种情形在 $K$ 上也有相同的共轭关系。但二者都限制为固定的 $K\subset\mathbb C$，而共轭改变虚二次生成元的符号，所以只能相等。 [Lean 源码 · 同位点的两个代表及在 $K$ 上的限制](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=117#L116)

### L120 无穷位的交换群结构

固定一个 $K$-嵌入 $\iota:E\hookrightarrow\mathbb C$。令 $\sigma\in\operatorname{Gal}(E/K)$ 对应无穷位 $[\iota\circ\sigma]$。若两者给出同一位点，由上一条它们作为嵌入就相等，再用 $\iota$ 单射得到两个自同构相等。反之，任一无穷位可取一个嵌入代表。其在 $K$ 上的限制是给定嵌入或其共轭，必要时改取共轭代表，得到一个 $K$-嵌入。$E/K$ 的 Galois 性再将它写成 $\iota\circ\sigma$。因此上述对应是双射，沿它转移 $\operatorname{Gal}(E/K)$ 的乘法，得到无穷位的交换群结构。 [Lean 源码 · 在无穷位上构造简单传递的作用](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=123#L119)

### L127 Parameters.galOfPlace

对每个无穷位 $v$，取唯一的 $K$ 自同构 $\sigma_v$，使指定 $K$ 嵌入与 $\sigma_v$ 的复合代表 $v$。这是从位点群到 $\operatorname{Gal}(E/K)$ 的群同构。 [Lean 源码 · 由群结构得到自同构](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=127#L125)

### L131 Parameters.placeMulEquiv

在上一同构后，按 $\sigma_v(\zeta)=\zeta^a$ 取指数单位类 $a$。$N_1$ 次分圆多项式在 $K$ 上不可约，保证每个模 $N_1$ 的单位类都出现，得到 $\Phi\simeq(\mathbb Z/N_1\mathbb Z)^\times$。 [Lean 源码 · 取分圆自同构的单位类](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=131#L129)

### L135 Parameters.placeOfInt

若整数 $\nu$ 给出模 $N_1$ 的单位类，取该类对应的位点，否则令取值为群单位元。 [Lean 源码 · 整数所命名的位点](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=135#L133)

### L139 Parameters.placeClass

对 $m\mid N_1$，先取位点的模 $N_1$ 单位类，再约化到模 $m$ 单位类。这是群同态。 [Lean 源码 · 位点类的约化](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=139#L137)

### L142 Parameters.ζ

选定扩张域 $E$ 中的一个本原 $N_1$ 次单位根 $\zeta$。后面用它检测自同构的分圆分量。 [Lean 源码 · 选定本原根](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=142#L141)

### L145 每个无穷位的指定复嵌入

对无穷位 $v$，用上面的对应取 $\sigma_v\in\operatorname{Gal}(E/K)$，指定 $\Phi_v=\iota\circ\sigma_v$。双射的逆关系保证由 $\Phi_v$ 得到的位点确为 $v$，所以定义给出一个 CM 型。 [Lean 源码 · 以复合嵌入给出 CM 型并检查位点](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=146#L144)

### L148 Parameters.phi_algebraMap

$\sigma_v$ 固定 $K$，而 $\iota$ 在 $K$ 上是指定包含。故 $\Phi_v=\iota\circ\sigma_v$ 也在 $K$ 上取原值。 [Lean 源码 · 两个复合映射的基域限制](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L148)

### L156 Parameters.expand_pow_cyclotomic

若 $N=0$，两边的圆分多项式均为常数 $1$。设 $N>0$，且素数 $p\mid N$。若复数 $\alpha$ 的 $p$ 次幂有阶 $N$，则 $\alpha$ 有有限阶。取 $p$ 次幂会把元素的阶除以它与 $p$ 的最大公因数，所以 $\alpha^p$ 的阶为 $N$ 当且仅当 $\alpha$ 的阶为 $pN$。因此 $\Phi_N(X^p)$ 与 $\Phi_{pN}(X)$ 的复根相同。后者的根均为单根，前者的根也为单根，因为 $\Phi_N$ 的根为单根且 $X^p$ 的导数在非零根处非零。两者均首一，故相等。比较整数系数，再映入任意交换环。重复 $k$ 次即得 $\Phi_N(X^{p^k})=\Phi_{Np^k}(X)$，$k=0$ 时是恒等式。 [Lean 源码 · 单步的圆分展开与对 $k$ 归纳](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=158#L154)

### L162 Parameters.expand_towerDeg_cyclotomic

$2,3$ 都整除 $N_0$，因此可将上一式分别用于 $2^s$ 和 $3^{c_s}$。合成两次变量代换得 $\Phi_{N_0}(X^{3^{c_s}2^s})=\Phi_{N_1}(X)$。 [Lean 源码 · 复合两个素数幂的展开](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=164#L162)

### L168 Parameters.card_infinitePlace_E

通过圆分特征标，无穷位群同构于 $(\mathbb Z/N_1\mathbb Z)^\times$，所以其基数是 $\varphi(N_1)=\deg\Phi_{N_1}$。上一条的变量代换将次数乘 $3^{c_s}2^s$，故

$$
|\Phi|=\varphi(N_1)=3^{c_s}2^s\varphi(N_0).
$$

[圆分特征标给出的位点群同构](#l131-parametersplacemulequiv) · [Lean 源码 · 计算无穷位数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=170#L166)

### L174 Parameters.card_placeClass_eq

模 $N_1$ 的单位降到模 $N_0$ 给出满射。这里 $N_1,N_0$ 的素因子相同，所以任一模 $N_0$ 单位的整数代表也是模 $N_1$ 的单位。因而同余类为 $1$ 的位点就是此群同态的核，其基数为 $\varphi(N_1)/\varphi(N_0)=3^{c_s}2^s$。 [Lean 源码 · 单位降模的满射与核的指数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=176#L172)

### L180 Parameters.isPrimitiveRoot_zeta

$\zeta$ 是圆分扩张构造选定的根，满足 $\zeta^{N_1}=1$ 且没有更小的正指数使其为 $1$，即为本原 $N_1$ 次单位根。 [Lean 源码 · 圆分扩张中选定根的规范](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=181#L178)

### L183 Parameters.phi_mul

无穷位乘法由 Galois 群转移，故 $\sigma_{vv'}=\sigma_v\circ\sigma_{v'}$。代入 $\Phi_v=\iota\circ\sigma_v$，得到 $\Phi_{vv'}(x)=\Phi_v(\sigma_{v'}(x))$。 [Lean 源码 · 位点乘法转化为自同构复合](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L183)

### L185 Parameters.star_ζ

在指定的复嵌入中，$\zeta$ 的像是单位根，所以其模为 $1$，共轭等于逆。复嵌入与 CM 共轭相容且单射，故 $\bar\zeta=\zeta^{-1}$ 在 $E$ 中成立。 [Lean 源码 · 在复嵌入中比较单位根的共轭与逆](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=187#L185)

### L189 Parameters.galOfPlace_zeta

位点 $v$ 的模 $N_1$ 的类，定义为其自同构的圆分特征标。这个类的整数代表 $a$ 恰满足 $\sigma_v(\zeta)=\zeta^a$，即所求等式。 [Lean 源码 · 圆分特征标的指数定义](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=190#L189)

### L193 Parameters.two_pow_dvd_N₁

$2\mid N_0$，而 $N_1$ 还含有因子 $2^s$。故 $2^{s+1}\mid N_1$。 [Lean 源码 · 模数含有要求的二次幂](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=194#L192)

### L196 Parameters.placeOfInt_pow

若 $\nu\bmod N_1$ 是单位，无穷位由单位群同构给出，故取幂与这条对应相容。若它是非单位，那么对正整数 $i$，$\nu^i$ 仍为非单位，两边都按定义取单位位点。$i=0$ 时两边也都是单位位点。 [Lean 源码 · 按是否为单位以及指数是否为零展开](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=197#L196)

### L199 Parameters.placeClass_placeOfInt

若 $\nu$ 与 $N_0$ 互素，则也与素因子相同的 $N_1$ 互素。此时 $\operatorname{placeOfInt}(\nu)$ 由模 $N_1$ 的单位 $\nu$ 给出，沿 $m\mid N_1$ 降模后自然得到 $\nu\bmod m$。 [Lean 源码 · 用素因子相同验证单位并计算降模](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=202#L199)

### L206 Parameters.galOfPlace_placeOfInt_zeta

在 $\nu$ 与 $N_0$ 互素时，上一条说明其位点的圆分特征标是 $\nu\bmod N_1$。因 $\zeta^{N_1}=1$，整数指数只依赖模 $N_1$ 的类。故该位点的自同构将 $\zeta$ 送到 $\zeta^\nu$，包括 $\nu$ 为负的情况。 [Lean 源码 · 将剩余类的自然指数换成整数指数](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=209#L204)

### L212 Parameters.pow_d_ne_neg_one

参数给出 $d\equiv N_0/2-1\bmod N_0$。因为 $4\mid N_0$，$(N_0/2)^2$ 是 $N_0$ 的倍数，于是 $d^2\equiv1\bmod N_0$。偶次幂的类为 $1$，奇次幂的类为 $d$。$N_0>2$ 保证 $1\ne-1$，而参数还给出 $d\ne-1$。所以所有幂都不等于 $-1$。 [Lean 源码 · 按指数的奇偶性归纳](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=215#L211)

### L217 Parameters.placeClass_placeOfInt_eq_neg_one

若 $\nu\bmod N_1$ 为单位，位点的模 $N_0$ 的类就是 $\nu\bmod N_0$，所以两边等价。若它为非单位，则模 $N_0$ 也为非单位，因而该剩余类不会等于单位 $-1$。此时位点按定义为单位位点，其类为 $1\ne-1$，两边都不成立。 [Lean 源码 · 单位情形与默认位点情形](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=220#L217)

### L224 Parameters.placePerm

对固定 $K$ 的复域自同构 $\sigma$，令 $a$ 是 $\sigma\circ\Phi_1$ 代表的位点。置换 $v\mapsto av$ 用群结构把 $a$ 的作用送到全体无穷位点。 [Lean 源码 · 由位点左乘得到置换](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=224#L222)

### L229 Parameters.placePerm_spec

设 $\sigma$ 是固定 $K$ 的复数自同构。令 $w$ 为嵌入 $\sigma\circ\Phi_1$ 给出的位点。这个嵌入与 $\Phi_w$ 给出相同位点，且都在 $K$ 上取原值，由位点的唯一性有 $\sigma\circ\Phi_1=\Phi_w$。对任意 $v$ 再与 $\sigma_v$ 复合，得 $\sigma\circ\Phi_v=\Phi_w\circ\sigma_v=\Phi_{wv}$。所以 $\sigma$ 诱导的无穷位置换是左乘 $w$。 [Lean 源码 · 在单位位点识别嵌入并再复合自同构](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=231#L222)

### L239 Parameters.exists_zeta_pow_eq

把 $E$ 嵌入偶阶的圆分域 $\mathbb Q(\zeta_{N_1d})$。这个圆分域的单位根群阶为 $N_1d$，所以 $E$ 中任一单位根 $y$ 的阶 $t$ 都整除 $N_1d$。若 $t\nmid N_1$，因 $d$ 为素数且与 $N_1$ 互素，必有 $d\mid t$。于是 $y^{t/d}$ 是 $E$ 中的本原 $d$ 次单位根。将它与本原 $N_1$ 次根同时用于圆分次数下界，会得到 $[E:\mathbb Q]\ge\varphi(N_1)(d-1)$。但已知 $[E:\mathbb Q]=2\varphi(N_1)$ 且 $d>64$，矛盾。因此 $y^{N_1}=1$，由 $\zeta$ 本原，$y=\zeta^k$ 对某个 $0\le k<N_1$ 成立。 [Lean 源码 · 单位根群的阶及圆分次数矛盾](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=247#L237)

### L249 Parameters.prod_phi_eq_norm

范数 $N_{E/K}(y)$ 是 $\prod_{\sigma\in\operatorname{Gal}(E/K)}\sigma(y)$。无穷位与该 Galois 群一一对应，且 $\Phi_v=\iota\circ\sigma_v$，所以在复数中 $\prod_v\Phi_v(y)=\iota(N_{E/K}(y))$。$\iota$ 在 $K$ 上是指定的包含，因此就是所写的范数等式。 [Lean 源码 · 按无穷位重编号后的 Galois 乘积](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=250#L249)

## 相对不同理想与纯虚生成元

### L260 Parameters.zetaInt

本原根 $\zeta$ 满足首一多项式 $X^{N_1}-1$，所以它是代数整数。将其视为 $\mathcal O_E$ 的元素记为 $\zeta_{\rm int}$。 [Lean 源码 · 将单位根置于整数环](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=260#L258)

### L262 Parameters.coe_zetaInt

$\zeta$ 是首一整数多项式 $X^{N_1}-1$ 的根，因此可视为 $\mathcal O_E$ 的元素。再把这个整元映回 $E$，按构造就是原来的 $\zeta$。 [Lean 源码 · 将本原根视作整元](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=262#L258)

### L264 Parameters.isPrimitiveRoot_zetaInt

$\mathcal O_E\to E$ 是单射，保持乘法、整数次自然幂和单位元 $1$。所以整元 $\zeta$ 的幂等于 $1$ 恰当且仅当它在 $E$ 中的像满足同一等式，阶仍为 $N_1$。 [Lean 源码 · 在整数环中保持本原性](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=265#L264)

### L268 Parameters.c₀InE

二次整数环的生成元 $c_0=(1+\sqrt{-d})/2$ 经 $\mathcal O_K\hookrightarrow\mathcal O_E$ 得到 $c_0$ 在 $E$ 中的整数实现。 [Lean 源码 · 包含二次整数环的生成元](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=268#L267)

### L271 Parameters.sqrtNegDInE

同一整数环包含映射将 $2c_0-1=\sqrt{-d}$ 送到 $\mathcal O_E$。 [Lean 源码 · 二次根在整数环中的像](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=271#L270)

### L276 Parameters.coe_sqrtNegDInE

在 $K$ 中，整数环的元素 $2c_0-1$ 等于 $\sqrt{-d}$。先沿整数环的包含送到 $\mathcal O_E$ 再进 $E$，或者先送到 $K$ 再进 $E$，两种复合相同。所得元素都是 $E$ 中的 $\sqrt{-d}$。 [Lean 源码 · 比较整数环与数域的两条包含](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=277#L270)

### L279 Parameters.star_sqrtNegDInE

$K$ 中的 $\sqrt{-d}$ 取共轭变为负数。$K\hookrightarrow E$ 与 CM 共轭相容，故相应的整元在 $\mathcal O_E$ 中同样满足 $\bar\omega=-\omega$。 [Lean 源码 · 包含映射与共轭交换](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=280#L279)

### L282 Parameters.star_zetaInt_pow_mul

因 $\bar\zeta=\zeta^{-1}$，有 $\bar\zeta^c\zeta^c=(\bar\zeta\zeta)^c=1$。等式可在 $E$ 中核对，再以整数环包含的单射性拉回。 [Lean 源码 · 单位根和共轭逆的幂](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=283#L282)

### L285 Parameters.sqrtNegDInE_dvd

写 $\omega$ 为 $\mathcal O_E$ 中的 $\sqrt{-d}$。因为 $\omega^2=-d$，有 $d=\omega(-\omega)$，故 $\omega\mid d$。 [Lean 源码 · 从平方关系给出整除](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=286#L285)

### L288 Parameters.c₀InE_mul_one_sub

在 $\mathcal O_K$ 中有 $c_0(1-c_0)=(d+1)/4$。将此式沿整数环包含传到 $\mathcal O_E$，得到同一乘积等式。 [Lean 源码 · 将二次域整数的等式映入扩张域](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=289#L288)

### L291 Parameters.star_c₀InE

$c_0=(1+\omega)/2$ 在 $E$ 中成立，且 $\bar\omega=-\omega$，所以 $\bar c_0=(1-\omega)/2=1-c_0$。由包含单射，等式也在 $\mathcal O_E$ 中成立。 [Lean 源码 · 用 $\sqrt{-d}$ 的共轭计算 $c_0$ 的共轭](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=292#L291)

### L294 包含本原 5040 次单位根

$18480=2^4\cdot3\cdot5\cdot7\cdot11$，而 $3^{c_s}$ 至少含因子 $3^5$。由于 $5040=2^4\cdot3^2\cdot5\cdot7$，得到 $5040\mid N_1$。于是 $\zeta^{N_1/5040}$ 是 $E$ 中的本原 $5040$ 次单位根，给出源码的相应实例。 [Lean 源码 · 以本原根取幂构造实例](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=295#L294)

### L299 Parameters.relDifferent_spec

设 $z\in\mathcal O_E$ 是本原 $N_1$ 次根，记 $F(X)=\Phi_{N_1}(X)$、$y=F'(z)$。要证 $y\mid N_1$、$\mathfrak D_{E/K}=(y)$ 及 $\mathcal O_E=\mathcal O_K[z]$。

**先证整除。** 写 $X^{N_1}-1=F(X)G(X)$，其中 $G\in\mathbb Z[X]$。在 $z$ 处取导数，有 $N_1z^{N_1-1}=F'(z)G(z)$。而 $z$ 是单位且 $z^{N_1}=1$，再乘 $z$ 得 $N_1=y\,zG(z)$。 [Lean 源码 · 对圆分多项式的整除式求导](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L302)

**比较两条子域的不同理想。** 令 $L=\mathbb Q(z)$。圆分域的整数环由 $z$ 生成，因此不同理想的导子公式在这里简化为 $\mathfrak D_{L/\mathbb Q}=(F'(z))=(y)$，因为导子是单位理想。沿 $L\subset E$ 延伸理想，$(y)$ 整除 $\mathfrak D_{E/\mathbb Q}$。另一方面，沿 $K\subset E$ 的塔公式给出 $\mathfrak D_{E/\mathbb Q}=(\omega)\mathfrak D_{E/K}$，其中 $\omega=\sqrt{-d}$。已知 $\omega\mid d$、$y\mid N_1$ 且 $(N_1,d)=1$，所以 $(y)$ 与 $(\omega)$ 互素。由 $(y)\mid(\omega)\mathfrak D_{E/K}$ 得 $(y)\mid\mathfrak D_{E/K}$。 [数学证明 · 虚二次底域的不同理想](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l134-quadfielddifferent_eq_span_and_adjoin_c%E2%82%80) · [Lean 源码 · 用圆分子域的不同理想并消去互素因子](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L303)

**应用导数判据。** 因 $z$ 是本原 $N_1$ 次根，它生成 $E/K$。取 $F$ 为 $\mathcal O_K[X]$ 上的消去多项式，导数值就是 $y$。前一步已经证明其主理想整除相对不同理想。由整生成元的导数判据，得到 $\mathfrak D_{E/K}=(y)$ 以及 $\mathcal O_E=\mathcal O_K[z]$。 [数学证明 · 导数、导子和不同理想的比较](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l15-differentideal_eq_span_of_dvd) · [Lean 源码 · 应用导数判据](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L308)

[Lean 源码](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L299)

### L317 Parameters.relDifferentGen

以 $P_1=\Phi_{N_1}$ 表示 $N_1$ 次分圆多项式。相对不同理想的候选生成元取整数 $P_1'(\zeta_{\rm int})$。前面的不同理想计算验证它确实生成 $\mathfrak D_{E/K}$。 [Lean 源码 · 导数在单位根处求值](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=317#L315) · [相对不同理想的计算](#l299-parametersreldifferent_spec)

### L319 Parameters.relDifferentGen_dvd_N₁

取 $z$ 为源码选定的本原根，则相对不同理想的生成元定义为 $y=\Phi_{N_1}'(z)$。上一条的第一个结论给出 $y\mid N_1$。 [Lean 源码 · 给定本原根代入相对不同理想规格](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=319#L315)

### L321 Parameters.relDifferentGen_ne_zero

$N_1$ 非零，并且 $y\mid N_1$，所以 $y$ 非零。整数环在数域中的像仍非零。 [Lean 源码 · 非零整元的因子非零](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=322#L321)

### L324 Parameters.different_eq_span_relDifferentGen_mul

不同理想在 $\mathbb Q\subset K\subset E$ 上满足塔的乘积公式。$\mathfrak D_{E/K}=(y)$，而 $\mathfrak D_{K/\mathbb Q}$ 的生成元 $\omega=\sqrt{-d}$ 映到 $E$ 后生成延伸理想。故 $\mathfrak D_{E/\mathbb Q}=(y\omega)$。 [Lean 源码 · 不同理想的塔公式及主理想的乘积](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=327#L324)

### L330 Parameters.cycloConductor_mem_different

已知 $y\mid N_1$、$\omega\mid d$，因此 $y\omega\mid N_1d$。上一条识别 $\mathfrak D_{E/\mathbb Q}=(y\omega)$，所以 $N_1d$ 属于不同理想。 [Lean 源码 · 两个整除式相乘](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=332#L329)

### L334 Parameters.exists_unit_mul_relDifferentGen_real

设 $z$ 为选定的本原 $N_1$ 次根，$y=\Phi_{N_1}'(z)$。把圆分多项式按本原根分解，并在 $z$ 处取导数，得到

$$
y=\prod_{\substack{a\in(\mathbb Z/N_1\mathbb Z)^\times\\ a\ne1}}(z-z^a).
$$

$N_1$ 为偶数，因此可取每个 $a$ 的奇数代表。由于 $E$ 含本原 $5040$ 次单位根，也含某个整元 $\iota$ 满足 $\iota^2=-1$、$\bar\iota=-\iota$。对每个因子乘单位 $u_a=\iota z^{-(a+1)/2}$。该单位满足 $\bar u_a u_a=1$，且

$$
u_a(z-z^a)=\iota\left(z^{(1-a)/2}-z^{(a-1)/2}\right)
$$

被共轭固定，因为括号中的两项互为共轭，取差后与 $\iota$ 一起变号。取 $c=\prod_{a\ne1}u_a$，得到 $\bar c c=1$，且 $cy$ 是这些共轭固定元的乘积，故 $\overline{cy}=cy$。 [引用引理 · 从本原根取得整元 $\iota$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lean 源码 · 对圆分根逐个调整相位](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=342#L334)

### L346 Parameters.ϖ

取前一存在引理给的单位 $c$，使 $cP_1'(\zeta_{\rm int})$ 在复共轭下固定。令 $\varpi_E=cP_1'(\zeta_{\rm int})\sqrt{-d}$。单位因子保持不同理想，纯虚二次根则使最终生成元的共轭变号。 [Lean 源码 · 乘单位得到纯虚生成元](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=347#L344) · [单位的存在性](#l334-parametersexists_unit_mul_reldifferentgen_real)

### L350 Parameters.star_ϖ

定义 $\varpi_E=c\,y\,\omega$，其中 $cy$ 被共轭固定，而 $\bar\omega=-\omega$。所以 $\bar\varpi_E=(cy)(-\omega)=-\varpi_E$。 [Lean 源码 · 纯虚生成元的定义和共轭](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=350#L344)

### L353 Parameters.different_eq_span_varpi

因 $\bar c c=1$，$c$ 是单位，故 $(cy\omega)=(y\omega)$。用塔公式给出的 $(y\omega)=\mathfrak D_{E/\mathbb Q}$，得到 $\varpi_E$ 仍生成同一个不同理想。 [Lean 源码 · 用单位替换不同理想的生成元](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=354#L352)

### L358 Parameters.prod_varpi_eq_rootDiscr_pow

全虚域的两个共轭嵌入在每个无穷位给出同样的模。因此

$$
\prod_{v}|\Phi_v(\varpi_E)|^2
=|N_{E/\mathbb Q}(\varpi_E)|
=N((\varpi_E))
=|\operatorname{disc}(E)|.
$$

最后一步用 $(\varpi_E)=\mathfrak D_{E/\mathbb Q}$。因为 $[E:\mathbb Q]=2|\Phi|$，右端也等于 $\operatorname{rd}(E)^{2|\Phi|}$。两边非负，取平方根得到 $\prod_v|\Phi_v(\varpi_E)|=\operatorname{rd}(E)^{|\Phi|}$。 [数学证明 · 复嵌入按共轭配对](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean#l14-prod_embeddings_eq_prod_pairs) · [Lean 源码 · 不同理想范数及平方根](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=362#L356)

### L364 Parameters.infinitePlace_apply_varpi

任一复嵌入都与共轭相容。所以 $\bar c c=1$ 使 $|\Phi_v(c)|=1$，而 $\omega^2=-d$ 使 $|\Phi_v(\omega)|=\sqrt d$。将这些模相乘，得到 $|\Phi_v(\varpi_E)|=|\Phi_v(y)|\sqrt d$。 [Lean 源码 · 在无穷位计算两个因子的模](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=366#L364)
