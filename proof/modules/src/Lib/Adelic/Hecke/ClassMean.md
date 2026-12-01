# 按稳定子加权的类积分与换层公式

对群 $G$、左子群 $\Gamma$ 和右层 $K$，每个双陪集取代表 $g_c$。类和定义为

$$
\mathrm{classSum}_{\Gamma,K}f=
\sum_{c\in\Gamma\backslash G/K}
\frac{f(g_c)}{|\Gamma\cap g_cKg_c^{-1}|}.
$$

分母是 $\Gamma$ 在点 $g_cK$ 的稳定子大小。类积分用这一加权和表示换到较细右层后的归一化平均。 [类和的稳定子权重](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l135-classsum)

## 右稳定子和双陪集

### L22 rightStab

$\operatorname{Stab}_R(f)$ 由所有满足 $f(gk)=f(g)$ 对任意 $g$ 成立的 $k$ 组成。单位元满足条件，两次右平移的复合仍保持函数。若 $k$ 保持函数，在原式中用 $gk^{-1}$ 代替 $g$，得到 $k^{-1}$ 也保持函数。因此这确是子群。 [Lean 源码 · 构造右平移的稳定子群](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=23#L21)

### L25 mem_rightStab

按定义，$k\in\operatorname{Stab}_R(f)$ 当且仅当每个 $g$ 都满足 $f(gk)=f(g)$。 [Lean 源码 · 将子群成员条件展开](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source#L25)

### L32 classIntegral

令 $K_f=K\cap\operatorname{Stab}_R(f)$，则

$$
\mathrm{classIntegral}_{\Gamma,K}f
=[K:K_f]^{-1}\mathrm{classSum}_{\Gamma,K_f} f .
$$

这里把基准层 $K$ 的体积归一为一，$K_f$ 上每个类的权相应多一个 $[K:K_f]^{-1}$。 [Lean 源码 · 用相对指数归一化类和](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=32#L30)

### L36 HasFiniteType

有限型条件要求 $K$ 紧开、$\Gamma\backslash G/K$ 有限，且每个 $\Gamma\cap gKg^{-1}$ 有限。这样类和是有限和，且每个分母为正整数。 [Lean 源码 · 有限型的四个条件](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=40#L34)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=45#L36)

### L52 surjective_doubleCoset_mk_mul

给一个 $\Gamma\backslash G/K'$ 类，取其中元素 $g$。令 $x$ 为 $g$ 在 $\Gamma\backslash G/K$ 中的代表，写 $g=\gamma x k$，其中 $k\in K$。再选 $K/(K\cap K')$ 的代表 $q$，使 $k=qk'$ 且 $k'\in K\cap K'$。于是 $g$ 与 $xq$ 在 $\Gamma\backslash G/K'$ 中同类，故乘代表给出的映射是满射。 [Lean 源码 · 先取双陪集代表，再按右层取代表](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=55#L51)

### L59 smoothInvariants

这里的光滑不变函数是左 $\Gamma$ 不变且右稳定子开的函数。后一个条件允许将函数放在一个开右层上作类和。 [Lean 源码 · 定义有开右稳定子的左不变函数](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=59#L57)

### L64 exists_transporter

给定单射 $u:\Delta\to G$，其像包含 $\Gamma$。要计数使 $u(\delta)\in\Gamma$ 及 $g^{-1}u(\delta)h\in K$ 的 $\delta$。这等价于 $\Gamma$ 中将点 $hK$ 送到 $gK$ 的元素。若二者的双陪集不同，集合为空。若相同，固定一个这样的 $\gamma_0$，所有这样的元素恰为 $(\Gamma\cap gKg^{-1})\gamma_0$。确实，再右乘 $\gamma_0^{-1}$ 后就是固定 $gK$ 的元素。此陪集与稳定子等势且有限。通过 $u$ 取唯一原像，得到所需的有限指标集和基数。 [Lean 源码 · 将搬移元素的集合写成稳定子陪集并取原像](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=70#L61)

### L78 card_classAut_out

若 $g=\gamma g_c k$，其中 $g_c$ 是双陪集的代表，则 $gKg^{-1}=\gamma g_cKg_c^{-1}\gamma^{-1}$。因 $\gamma\in\Gamma$，与 $\Gamma$ 相交后两个稳定子仍由 $\gamma$ 共轭，故基数相等。 [Lean 源码 · 以左侧的 $\gamma$ 共轭稳定子](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=80#L78)

### L82 classIntegral_const_mul

若 $\beta\in\mathbb C$ 非零，则 $f$ 与 $\beta f$ 有相同右稳定子。类和的每一项可提出 $\beta$，指数归一化也相同，故 $\int\beta f=\beta\int f$。若 $\beta=0$，两边都为零。 [Lean 源码 · 对非零标量复用层，对零标量直接计算](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=83#L82)

### L86 classIntegral_eq_classSum

若 $f$ 右 $K$ 不变，则 $K_f=K$，并且 $[K:K_f]=1$。类积分的定义立即化为原层 $K$ 上的类和。 [Lean 源码 · 用完整的右稳定层化简指数](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=87#L85)

### L91 apply_doubleCoset_out

若 $f$ 左 $\Gamma$、右 $K$ 不变，写 $g=\gamma g_c k$，两次用不变性，得 $f(g)=f(g_c)$。 [Lean 源码 · 把函数值换为双陪集代表值](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=91#L89)

### L99 HasFiniteType.of_le

若 $K'\subseteq K$ 且 $K'$ 开，则紧群 $K$ 的商 $K/K'$ 是有限离散空间。每个粗双陪集可用有限多个这样的右层陪集细分，故 $\Gamma\backslash G/K'$ 有限。新稳定子包含于相应的旧稳定子，所以有限。开子群也闭，因而 $K'$ 作为 $K$ 的闭子集紧。故 $K'$ 仍满足有限型条件。 [Lean 源码 · 用有限陪集细分并继承稳定子有限性与紧性](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=102#L97)

### L108 card_classes_eq_classSum

若所有类稳定子都平凡，每个权重等于一，所以常函数 $1$ 的类和就是双陪集个数。 [Lean 源码 · 逐项消去平凡稳定子的权重](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=108#L106)

### L114 classIntegral_mem_nsmul

设类稳定子平凡且 $f$ 右 $K$ 不变。由类积分与类和的等式，积分是每个双陪集各选其代表值的普通和。若所有函数值都在集合 $A$，这个和就是 $A$ 的 $\#(\Gamma\backslash G/K)$ 次 Minkowski 加法中的元素。 [Lean 源码 · 对有限类集逐项使用 $f(g_c)\in A$](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=116#L110)

## 换层和右平移

### L123 classSum_eq_relIndex_smul

设 $L=a^{-1}K'a\subseteq K$，并令 $F(g)$ 是 $ga$ 的 $\Gamma,K$ 双陪集代表处的函数值。右乘 $a$ 将 $\Gamma\backslash G/K'$ 双射到 $\Gamma\backslash G/L$，而且保持点稳定子，因为 $gK'g^{-1}=(ga)L(ga)^{-1}$。所以只需考虑由 $K$ 细化到 $L$。 [Lean 源码 · 让右平移将新层搬到 $K$ 内](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=132#L120)

固定旧类代表 $g_c$ 和稳定子 $A_c=\Gamma\cap g_cKg_c^{-1}$。此类下面的细类对应 $A_c$ 在有限集 $K/L$ 上的轨道，作用通过 $g_c^{-1}A_cg_c$ 的左乘给出。轨道 $\mathcal O$ 中一点的稳定子就是相应细类的稳定子。由轨道与稳定子的等式，其倒数权为 $|\mathcal O|/|A_c|$。因此同一个旧类下面的权和为

$$
\frac{\sum_{\mathcal O}|\mathcal O|}{|A_c|}
=\frac{[K:L]}{|A_c|}.
$$

该处所有函数值都是 $f(g_c)$。乘上函数值再对旧类求和，就得到 $\mathrm{classSum}_{\Gamma,K'}F=[K:L]\,\mathrm{classSum}_{\Gamma,K}f$。源码按有限搬移集合的基数作这项计数。 [Lean 源码 · 交换有限计数与类和，得到相对指数因子](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=135#L127)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=135#L123)

### L138 classSum_pos

若 $f\ge0$，所有类的加权项都非负。一个代表处 $f(g_c)>0$，而其稳定子是非空有限群，因此它的倒数权正，对应项严格正，故总和严格正。 [Lean 源码 · 找到严格正的一项](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=140#L137)

### L142 classSum_one_of_le

对 $K'\subseteq K$ 在换层等式中取 $a=1$、$f=F=1$，就得到常函数的类和在细化后乘以 $[K:K']$。 [Lean 源码 · 把单位函数代入换层公式](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=143#L142)

### L146 classSum_one_pos

双陪集集中至少有单位元的类。常函数 $1$ 在该处为正，所有其他项非负，所以其类和正。 [Lean 源码 · 单位双陪集贡献一个正权重](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=146#L145)

### L149 classIntegral_eq_classSum_mul

设 $f$ 左 $\Gamma$ 不变，$K'\subseteq K$，并设 $L=a^{-1}K'a\subseteq K_f=K\cap\operatorname{Stab}_R(f)$。由于 $L$ 开，$K_f$ 也开。对基准层 $K_f$ 应用换层公式，得到

$$
\mathrm{classSum}_{\Gamma,K'}(f(\,\cdot\,a))
=[K_f:L]\,\mathrm{classSum}_{\Gamma,K_f}f.
$$

另一方面，以 $K$ 为基准，对常函数 $1$ 分别用平移 $a$ 和单位平移，得到 $[K:L]=[K:K']$，因为同一个正类和 $\mathrm{classSum}_{\Gamma,K}1$ 可约去。由 $[K:L]=[K:K_f][K_f:L]$，除以 $[K:K']$ 后，上式正好给出 $\mathrm{classIntegral}_{\Gamma,K}f$。 [Lean 源码 · 用常函数确定分母，再用指数乘法消去换层因子](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=156#L148)

### L158 classIntegral_eq_of_le

若 $K'\subseteq K$ 且 $f$ 右 $K'$ 不变，取 $a=1$，满足上一条的子群条件。因此 $\mathrm{classIntegral}_{\Gamma,K}f=[K:K']^{-1}\mathrm{classSum}_{\Gamma,K'}f$。 [Lean 源码 · 取单位平移得到共同细层的公式](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=160#L158)

### L165 classIntegral_sum

设 $F(g)=\sum_i L_i(f_i(ga_i))$，各 $L_i$ 可加，各 $f_i$ 左 $\Gamma$ 不变并有开右稳定子。取共同细层

$$
K''=K\cap\bigcap_i a_i\bigl(K\cap\operatorname{Stab}_R(f_i)\bigr)a_i^{-1}.
$$

这是有限个开子群的交，且每个 $f_i(\cdot a_i)$ 都右 $K''$ 不变。在 $K''$ 上写出 $F$ 的归一化类和，交换两个有限求和。两个有理向量空间之间的可加映射与有理数倍相容，因为除以非零整数所得的元素唯一。故可将可加映射移过有理数权重。对每个 $f_i(\cdot a_i)$ 应用带平移的换层公式，就得到 $\int F=\sum_iL_i(\int f_i)$。 [Lean 源码 · 选公共开层，在同一类和中交换有限求和](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=174#L162)

### L176 classIntegral_add

在有限和公式中取两个函数、单位平移与恒等映射，得到两个光滑左不变函数的类积分对加法线性。 [Lean 源码 · 对两个指标应用类积分和公式](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=178#L176)

### L180 map_classIntegral

在同一公式中只取一个函数。若 $F(g)=L(f(ga))$，则 $\mathrm{classIntegral}_{\Gamma,K}F=L(\mathrm{classIntegral}_{\Gamma,K}f)$。 [Lean 源码 · 对一个指标留下单项](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=182#L180)

### L188 smoothFunctions

右正则表示中，取所有右稳定子开的函数。零函数满足条件，两函数的线性组合至少由两个右稳定子的交固定，因此仍有开右稳定子。右移 $f(\cdot a)$ 时，$a\operatorname{Stab}_R(f)a^{-1}$ 固定它，是开子群。故这些函数组成右正则表示的子表示。 [Lean 源码 · 验证零元、线性组合及右平移的闭合性](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=191#L186)
