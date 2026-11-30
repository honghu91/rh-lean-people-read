# 离散群模、原始关系与带平凡化的余循环

### L23 exists_primitive_relation

设 $R_0=\mathbb Z/\ell^r\mathbb Z$、$D=R_0^\iota$。考虑加法映射
$$
\Phi(n)=\bigl(x\mapsto p(x)\cdot n,\ j\mapsto n(t(j))\bigr)
$$
到 $\operatorname{Hom}(Y,R_0)\times R_0^k$。若不存在所求向量，$\ker\Phi$ 的每个向量的所有坐标均为非单位。因 $\ell$ 为素数且 $r>0$，这些坐标都在 $\ell R_0$ 内，所以 $\ker\Phi\subseteq\ell D$。令 $H=\Phi(D)$。商同构 $D/\ell D\simeq H/\ell H$ 给 $[H:\ell H]=\ell^{|\iota|}$。$H$ 有限，故乘 $\ell$ 的核与余核同阶，即 $|H[\ell]|=\ell^{|\iota|}$。

$H[\ell]$ 的第一分量被 $\ell$ 杀掉，故经 $Y/\ell Y$ 分解。把 $R_0$ 嵌入 $\mathbb Q/\mathbb Z$，再用 `card_hom_QZ`，第一分量至多有 $|Y/\ell Y|=|Y[\ell]|$ 种可能。第二分量每个坐标有 $\ell$ 种可能。因此 $\ell^{|\iota|}\le |Y[\ell]|\ell^k$。而给定的界为 $|Y[\ell]|\ell^{k+1}\le\ell^{|\iota|}$，与 $\ell>1$ 及 $|Y[\ell]|\ge1$ 矛盾。故核内有向量至少一个坐标为单位。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=40#L23)

### L44 DiscreteModule

一个离散 $\Gamma$ 模由离散拓扑的 $R$ 模、其 $R$ 线性表示 $\rho$ 以及作用映射 $(g,v)\mapsto\rho(g)v$ 的连续性组成。构造时可利用系数空间离散，把最后一个条件化为对每个固定 $v$ 的轨道映射连续性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=52#L44)

### L58 subgroupIncl

沿 $U$ 的子类型包含映射 $u\mapsto u$。它保留单位元和乘法，且因子群带子空间拓扑而连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L58)

### L67 DiscreteModule.类型类实例 L67

将离散模视为其底层类型 $V$，因此模的元素与 $V$ 的元素相同。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L67)

### L71 DiscreteModule.Hom

模之间的同态取两表示的交织映射。它是 $R$ 线性映射 $u$，并满足 $u\rho_M(g)=\rho_A(g)u$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L71)

### L75 DiscreteModule.coboundary

把 $m$ 送到 $b_m(g)=gm-m$。轨道映射连续，减去常值后仍连续。计算 $b_m(gh)=gm-m+g(hm-m)$ 得一次余循环等式。由表示的线性性，$m\mapsto b_m$ 线性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L75)

### L78 DiscreteModule.H0

取各 $\rho(g)$ 的共同不动点形成的子模。由于每个 $\rho(g)$ 线性，不动点条件对加法和标量乘法封闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L78)

### L81 DiscreteModule.H2

对给定的表示 $\rho_A$，沿用连续二余循环模除以连续二上边界模得到的 $H^2(\Gamma,A)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L81)

### L85 DiscreteModule.restrictAlong

把 $g\in G$ 的作用定义为 $\rho_A(\varphi(g))$。群同态性质来自复合，连续性由 $\varphi$ 与原作用联合连续给出。底层模沿用 $A$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=86#L85)

### L91 DiscreteModule.restrictTo

在 L85 取连续子群包含 $U\hookrightarrow\Gamma$，所得作用是原作用在 $U$ 上的限制。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L91)

### L94 DiscreteModule.resH2

对二余循环沿 $U\hookrightarrow\Gamma$ 在两个群变量上限制。系数映射为恒等，它与受限作用相容。由 `pairMapH2`，该操作保留余循环与上边界，在商上给所需线性映射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L94)

### L98 DiscreteModule.Hom.mapH2

对二余循环的值逐点应用 $\iota$。因 $\iota$ 等变且线性，它与余边界交换，故得所需上同调映射。这是 `pairMapH2` 在群映射为恒等时的情形。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L98)

### L102 DiscreteModule.IsShortExact

短正合条件由三项组成。$\iota$ 单射，$\operatorname{im}\iota=\ker\pi$，且 $\pi$ 满射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L102)

### L104 DiscreteModule.IsShortExact.restrictAlong

沿 $\varphi$ 限制作用时，两条映射的底层函数原样使用。原等变式代入 $\varphi(g)$ 仍成立，而单射、像等于核和满射都是底层函数的性质，故短正合条件沿用原证明。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=106#L104)

### L110 DiscreteModule.submodule

令群作用在 $\Gamma$ 稳定子模 $W$ 上取限制。稳定性保证各 $\rho(g)$ 的像仍在 $W$ 中，线性性、表示等式和连续性均由原作用继承。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L110)

### L112 DiscreteModule.isShortExact_submodule

取包含 $W\hookrightarrow A$ 与商映射 $A\to A/W$。稳定性使商上的作用良定义，并使两映射等变。$A/W$ 是离散的。$\Gamma\times A\to\Gamma\times(A/W)$ 是开商映射，商作用与它复合后等于连续映射 $(g,a)\mapsto[\rho(g)a]$，故商作用连续。包含单射，商映射满射，且它的核恰为 $W$，所以序列短正合。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=115#L112)

### L121 DiscreteModule.funModule

在函数模上定义 $(gf)(x)=g(f(g^{-1}x))$。逐点线性，且 $(gh)^{-1}=h^{-1}g^{-1}$ 给出表示的复合式。陪集和系数均离散，对每个固定 $f$ 及每个 $x$ 的轨道连续。陪集有限，有限多个坐标的连续性给整个离散函数模上的轨道连续性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=122#L121)

### L126 DiscreteModule.const

把 $a$ 送到恒等于 $a$ 的函数。作用公式给 $(g\,\operatorname{const}a)(x)=ga$，故该线性映射等变。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L126)

### L131 DiscreteModule.sum

把 $f$ 送到 $\sum_{x\in\Gamma/U}f(x)$。求和是线性的，且对 $gf$ 求和时，可把 $g$ 提到和外，再以 $x\mapsto g^{-1}x$ 重排，故等变。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=132#L131)

### L136 DiscreteModule.Hom.mapZ1

逐点复合 $\iota$。其连续性、线性性与等变性保证所得仍是连续一次余循环。源码使用 `pairMapZ1`，群变量上的映射为恒等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L136)

### L138 DiscreteModule.card_eq_mul_of_exact

将 $g$ 限制到 $W$，其像为 $g(W)$，核是 $W\cap\ker g=W\cap\operatorname{im} f$。由 $f$ 单射，后一个群与 $f^{-1}(W)$ 同构。对限制映射应用群的阶等于核的阶乘像的阶，即得所求。源码的自然数基数约定也适用于无限群。若 $W$ 无限，两因子至少一个无限，因两个有限群的扩张有限。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=141#L138)

### L145 DiscreteModule.IsShortExact.card_eq_mul

在 L138 取 $W=N$。$\iota^{-1}(N)$ 为整个 $M$，且按满射性 $\pi(N)=P$，因此 $|N|=|M||P|$，使用同一自然数基数约定。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=146#L145)

### L148 DiscreteModule.Hom.card_eq_card_comap_mul_card_map

逐点使用 $\iota$ 的单射性，得 $\iota$ 诱导的余循环映射单射。若 $N$ 中的余循环 $z$ 经 $\pi$ 逐点为零，由 $\ker\pi=\operatorname{im}\iota$，每个 $z(g)$ 有唯一原像 $y(g)$。此 $y$ 连续，因为系数离散且 $y$ 在 $z$ 的每个纤维上恒定。$z$ 的余循环等式借助 $\iota$ 的等变性和单射性推出 $y$ 的余循环等式。反过来 $\pi\iota=0$，故诱导序列在中间正合。现在在余循环群上应用 L138。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=151#L148)

### L159 DiscreteModule.trivialisedCocycles

取所有函数对 $(f,z)$，要求 $z$ 连续、在 $I$ 上取零，且对每个 $g,x$ 有 $gf(x)=f(gx)+z(g)$。零函数对满足这些等式，点态相加和取负保留等式，因为作用是线性的，也保留 $z$ 的连续性，故这些函数对组成加法子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=160#L159)

### L164 DiscreteModule.HasFewCocycles

条件要求该群的自然数基数位于 $(0,|V|^k]$。正值保证群有限，上界给出允许的最大个数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L164)

### L169 DiscreteModule.trivialisedCocycles.map

将 $(f,z)$ 送到 $(u\circ f,u\circ z)$。后一个分量的连续性由离散系数和复合得到，在 $I$ 上仍为零。把 $u$ 作用于 $gf(x)=f(gx)+z(g)$，用等变性得到目标关系。逐点复合保留加法。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=171#L169)

### L173 DiscreteModule.trivialisedCocycles.card_eq_of_isShortExact

由 $\iota$ 单射，L169 诱导的映射在两分量上均单射。若 $(f,z)$ 经 $\pi$ 逐点为零，则每个值都在 $\iota$ 的像中，且有唯一原像。$z$ 的提升连续，因为它在原 $z$ 的每个纤维上恒定。用 $\iota$ 的等变性和单射性反推两条关系，提升后的函数对仍属于该群。反过来，来自 $A$ 的函数对经 $\pi\iota$ 归零。故诱导序列在中间正合，L138 取整个中间群就给出所求的基数乘积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=177#L173)

### L181 DiscreteModule.trivialisedCocycles.snd_mem_Z1

取 $x\in X$。依次用 $h$ 和 $g$ 的平凡化关系，得到 $(gh)f(x)=f(ghx)+z(g)+g z(h)$。再用 $gh$ 的关系并消去 $f(ghx)$，得到 $z(gh)=z(g)+g z(h)$。成员条件已给 $z$ 连续，故 $z$ 是连续一次余循环。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=182#L181)

### L187 DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps

每个 $y$ 可写成 $s x_i$，且轨道编号 $i$ 唯一。令 $f(y)=s m_i-z(s)$。若把 $s$ 换成 $su$，其中 $u$ 固定 $x_i$，则由 $z(su)=z(s)+s z(u)$ 和 $z(u)=u m_i-m_i$，所得值相同。用代表 $gs$ 计算 $f(gy)$，得到 $f(gy)=g f(y)-z(g)$，即所需平凡化关系。在 $x_i$ 取代表 $1$，用 $z(1)=0$ 得 $f(x_i)=m_i$。$z$ 的连续性及在 $I$ 上取零是给定的。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=194#L187)

### L199 DiscreteModule.trivialisedCocycles.corestrict_mem

设原函数对为 $(f,z)$。对 $G/P$ 取代表 $s_x$，令 $t_x(g)=s_x^{-1}g s_{g^{-1}x}\in P$，因为 $g s_{g^{-1}x}$ 与 $s_x$ 代表同一陪集。定义
$$
F(y)=\sum_x s_x f(s_x^{-1}y),\qquad Z(g)=\sum_x s_x z(t_x(g)).
$$
$P$ 开使陪集空间离散，故各 $t_x(g)$ 连续，$Z$ 是连续有限和。计算 $gF(y)$ 时，把原下标改为 $g^{-1}x$，用 $g s_{g^{-1}x}=s_x t_x(g)$。原平凡化关系把对应项化为 $s_x f(s_x^{-1}gy)+s_x z(t_x(g))$，求和得到 $gF(y)=F(gy)+Z(g)$。

若 $g\in I$，其所有共轭都在 $I$ 且属于 $P$，所以 $g$ 固定每个陪集。此时 $t_x(g)=s_x^{-1}g s_x\in I\cap P$，各项 $z(t_x(g))$ 均为零。于是 $(F,Z)$ 满足全部条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=207#L199)

### L212 DiscreteModule.trivialisedCocycles.card_le_of_isShortExact

记 $T_D$ 为系数 $D$ 的平凡化余循环群，$R_\pi$ 为 $T_B\to T_C$ 的像。由 L173，$|T_B|=|T_A||R_\pi|$，且 $|R_\pi|$ 是正整数，至多 $|T_C|$，因为 $T_C$ 有限。由 L145，$|B|^k=|A|^k|C|^k$。两端给定的界便推出 $0<|T_B|\le |B|^k$。

若还满足反向不等式，乘积必须达到上界。两个正因子分别不超过 $|A|^k$ 和 $|C|^k$，所以两者各自等于上界。特别地 $|R_\pi|=|T_C|$，因为 $|R_\pi|\le |T_C|\le |C|^k=|R_\pi|$。有限群中同阶子群即全群，因此映射满射，并有 $|A|^k\le |T_A|$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=219#L212)

### L221 DiscreteUnits.ext

加法记号下的离散单位仍由底层域元素决定。两者的底层元素相等时，由 `Units.ext` 得单位相等，因而原元素相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L221)

### L225 DiscreteUnits.ofNeZero

由 $a\ne0$ 构造单位 $a$，其乘法逆元为 $a^{-1}$，再把乘法群写作加法。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L225)

### L227 DiscreteUnits.val_ofNeZero

L225 构造单位时选的底层域元素就是 $a$，故取值后等式按定义成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L227)

### L232 DiscreteUnits.val_unitsRep

`unitsRep` 将单位送到经域自同构作用后的单位。因此将其写回乘法并取底层域元素，得到 $g$ 作用于原单位的值，这是定义等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=233#L232)

### L235 DiscreteUnits.val_ofBase

`ofBase` 用 $K\to\Omega$ 的代数映射送入单位群。忘掉不变量与单位结构后，所得底层域元素按定义就是代数映射的值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=236#L235)

### L238 DiscreteUnits.exists_nsmul

因 $n>0$，代数闭性给 $y_0^n=x$ 的一个域中根。$x$ 是单位，故 $y_0\ne0$。视 $y_0$ 为加法记号下的单位 $y$，乘 $n$ 对应取 $n$ 次幂，由 L221 得 $ny=x$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=239#L238)
