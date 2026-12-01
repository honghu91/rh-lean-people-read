# 挠群局部参数、绝对弗罗贝尼乌斯与 Drinfeld 提升

### L20 mem_powers_card_of_isLinearMap_pow

记 $q=|F|$。由线性映射把零送到零知 $i>0$，故 $qi\ge2$。$X^{qi}-X$ 的导数为 $-1$，且此多项式在 $k$ 中分裂，因此有 $qi$ 个不同的根。根集恰为 $F$-线性映射 $a\mapsto(a^q)^i$ 的不动子空间，故其基数为 $q^d$，其中 $d$ 是该子空间的 $F$-维数。由 $qi=q^d>1$ 得 $d>0$，约去 $q$ 即有 $i=q^{d-1}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=27#L20)

### L34 finrank_le_of_placeTorsion

设 $n=|D.\mathrm{Index}|$，$F=\mathcal O_E/\ker(x.\mathrm{baseHom})$，$q=|F|$，$r=\dim_F A_x[w](k)$。好约化假设给出非零素理想 $w$ 及其中的非零元 $p$。取相对零截面的切线 $Z(a)$，它可加，$\mathcal O_E$ 通过 $F$ 在 $k$ 中的像作用。在对偶数环中缩放 $\varepsilon$ 把 $Z(1)$ 送到 $Z(a)$，且 $Z(1)\ne0$。

用 Dedekind 环的二生成元引理写 $w=(p,c)$，取乘 $p$ 和乘 $c$ 的共同核。乘 $p$ 有限，故共同核由有限 $k$ 代数 $\Gamma$ 表示。在零点局部化得局部代数 $B$ 和通用点 $u$。从 $B$ 到任意 $k$ 代数的映射由 $u$ 的像决定。对局部 $C$ 和 $k$ 代数映射 $\pi:C\to k$，任何沿 $\pi$ 约化为零的点都来自 $B\to C$，因为 $\Gamma$ 上在零点非零的元素在 $C$ 中有非零剩余像，从而可逆。特别地，$Z(1)$ 来自 $s:B\to k[\varepsilon]$。置 $z=\operatorname{fst}\circ s$。 [有限核的表示环](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l155-exists_finite_kernel_ring)

应用局部参数引理。设所给约化同态为 $\nu:T\to A_x[w](k)$，则有 $\tau\in\ker z$ 使 $\tau^N=0$，其中 $N=|\ker\nu|$，且杀掉 $\tau$ 的基变换都把 $u$ 送到零。故商映射 $B\to B/(\tau)$ 和经 $z$ 再取常值的映射在 $u$ 上相同，从而两者相等。因此 $\ker z=(\tau)$。若 $s(\tau)$ 的 $\varepsilon$ 项为零，$s$ 会经该商映射取常值，从而 $Z(1)=0$，所以该项非零。反复将 $b\in B$ 写为 $z(b)+\tau b'$ 并用幂零性，得到 $B=k[\tau]$。$\tau$ 的最小多项式是 $X$ 的幂，故 $\tau\mapsto a\tau$ 对所有 $a\in k$ 都延拓为代数自同态，所得通用点的像沿 $s$ 映为 $Z(a)$。当 $\tau^i\ne0$ 时，乘 $\tau^i$ 的零化子属于 $\ker z$，因为单位不能使 $\tau^i$ 为零。所以在线性映射的像上定义取系数泛函，再延拓为 $\gamma_i:B\to k$，满足 $\gamma_i(\tau^i b)=z(b)$。 [挠群约化的局部参数](/proof/notes?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean#l207-exists_param_pow_card_eq_zero)

取 $C=k$、$\pi=\mathrm{id}$ 应用参数引理，每条 $\nu$ 的纤维都非空，否则幂零式的指数为零。由 card_torsionBySet_adelicTorsion，$q^n=Nq^r$。于是 $\tau^{q^j}\ne0$ 蕴含 $q^j<N$，即 $j<n-r$。特别地 $\tau\ne0$ 给出 $n-r>0$。把 $\ell\in W$ 送到它在所有 $k$-点上的取值所成的 $F$-线性泛函，以及所有 $0<j<n-r$ 的 $\gamma_{q^j}(f_B(u)(\ell))$。对恒为零的 $\tau^{q^j}$ 可任取相应泛函。这是到一个 $k$-维数为 $r+(n-r-1)=n-1$ 的空间的 $k$-线性映射。

证明它单射。设上述取值为零。若 $f_B(u)(\ell)\ne0$，由 $(\tau)$ 幂零，可写作 $\tau^i g$，且 $z(g)\ne0$、$\tau^i\ne0$。任取 $s$ 下像为 $Z(a)$ 的 $B$-点 $y$。它沿 $z$ 约化为零，故 $y=\phi_*u$。由 $u$ 的通用性，$s\phi$ 等于 $s$ 后缩放 $\varepsilon$ 的映射。写 $\phi(\tau)=\tau b$，比较 $s$ 的 $\varepsilon$ 项得 $z(b)=a$，并且 $z(\phi(g))=z(g)$。由 $f$ 的自然性，
$$
\gamma_i(f_B(y)(\ell))=a^i z(g).
$$
每个 $Z(a)$ 都有提升。将上式分别用于两个提升的和及 $\mathcal O_E$ 倍，利用 $Z$ 和 $f$ 的加性及标量律，得 $a\mapsto a^i$ 是 $F$-线性的。由 mem_powers_card_of_isLinearMap_pow，$i=q^j$。若 $i=1$，$s(f_B(u)(\ell))$ 的 $\varepsilon$ 项非零，与 $f$ 在零点切向量上为零矛盾。因此 $0<j<n-r$，相应取值为零却给出 $\gamma_i(\tau^i g)=z(g)\ne0$，仍是矛盾。

对任意有限局部 $k$-代数 $C$，其剩余域为 $k$，因为 $k$ 代数闭。每个 $C$-点是其剩余 $k$-点的常值提升与一个约化为零的点之和。前者的取值由零核条件及自然性为零，后者通过 $u$，也取零。分离假设于是给出 $\ell=0$，从该单射得到维数上界。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=110#L34)

### L115 natCast_eq_zero_of_over_charP

将 $k$ 的特征关系 $(l:k)=0$ 通过 $s:\operatorname{Spec}B\to\operatorname{Spec}k$ 对应的环同态送到 $B$，再用环同态保持自然数强制转换。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=116#L115)

### L120 absFrobenius

对每个仿射测试点 $t:\operatorname{Spec}B\to X$，取由 $b\mapsto b^{l^f}$ 诱导的谱态射，再接 $t$。L115 保证该幂映射定义为环同态。环态射交换此幂运算，故这些态射对仿射测试点的限制相容。以平凡线丛作为覆盖数据，应用 exists_hom_of_cover 取所得的全局态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=122#L120)

### L124 comp_absFrobenius

按 absFrobenius 的选择性质，在仿射测试点 $t$ 上求值，所得复合就是先施加 $B$ 的 $l^f$ 次幂所诱导的态射，再接 $t$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=126#L124)

### L128 absFrobenius_comm

用 hom_ext_of_cover 在每个仿射测试点 $t$ 上比较。由 comp_absFrobenius，两个复合都等于对 $t$ 的源环施加 $l^f$ 次幂所诱导的态射，再接 $t$ 和 $g$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=129#L128)

### L131 absFrobenius_apply

取 $x$ 对应的剩余域点 $\operatorname{Spec}\kappa(x)\to X$，它把唯一的谱点送到 $x$。由 comp_absFrobenius，施加绝对弗罗贝尼乌斯等于在源上预复合剩余域的幂映射诱导的谱态射。源只有一个点，所以像仍是 $x$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=132#L131)

### L134 picClass_pull_absFrobenius

用 picClass_pow 把左侧写成 $L^{\otimes l^f}$ 的 Picard 类。由 absFrobenius_apply，拉回后的平凡化开集仍是原开集。在线性系统的正则性假设下，在这些开集内用仿射测试点计算过渡函数。由 comp_absFrobenius，拉回把过渡值取 $l^f$ 次幂，这正是张量幂的过渡值。由 picClass_eq_of_le，两组数据定义同一 Picard 类。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=137#L134)

### L146 AgreeModEps

在每个经 $\operatorname{Spec}k\to\operatorname{Spec}k[\varepsilon]$ 映入 $T$ 的仿射测试概形上，限制两个点并用各自的群概形基变换等价将它们送到族中。要求所得的两个点相等。源的恒等态射用于识别两边的基底表示。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=148#L146)

### L150 exists_isSqZeroExt_mod_eps

令 $e=s^\#(\varepsilon)$、$B=C/(e)$，并取商映射 $\psi:C\to B$。由 $k\to k[\varepsilon]\to C\to B$ 定义 $b$。两条到 $\operatorname{Spec}k[\varepsilon]$ 的复合相等，因为在 $k$ 上一致且都杀掉 $\varepsilon$。$\psi$ 满射，核恰为 $e$ 的倍数，且 $e^2=0$，故为平方零扩张。若某个仿射点的复合经过特殊纤维，其环同态杀掉 $e$，即经过商环 $B$，给出所需分解。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=155#L150)

### L157 AgreeModEps.ringChar_smul_and_smul_eq_zero

由 hom_ext_of_cover 可在每个仿射测试点 $\operatorname{Spec}C\to T$ 上判定等式。用 L150 对结构映射构造 $\psi:C\to C/(e)$，原假设使限制的点 $y_C$ 在此平方零扩张下成为无穷小点。其加法由光滑群概形的切空间描述，故在 $C$ 中为零的整数杀掉 $y_C$。L115 说明 $\operatorname{char}k$ 在 $C$ 中为零，得第一式。

若 $x.\mathrm{baseHom}=\rho\circ x_0.\mathrm{baseHom}$，则 $\beta-b$、$c$ 在 $x$ 的基环中也为零。对 $y_C$ 取 exists_tangent_log 所给的切对数 $\omega$。$c y_C$ 仍为无穷小点，且 $\omega(c y_C)=x.\mathrm{baseHom}(c)\omega(y_C)=0$，标量在这里再送入 $C$。因此 $(\bar\beta-b)(c y_C)=0$。对所有仿射测试点应用此式，得到第二式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=166#L157)

### L171 drinfeld_lift

把 AgreeModEps 作为目标与源的点之间的关系。它在预复合下保持，因为仍可用同一批仿射测试点来检验，也在两对点相减下保持。由 $h_c$，关系中与零对应的目标点都被 $c$ 杀掉。

在源群概形上取仿射开覆盖 $j:\operatorname{Spec}C\to A_x$，使每片在公共族中的像落入一个 étale 坐标图。对每片用 L150 作平方零约化 $\operatorname{Spec}B\to\operatorname{Spec}C$。约化后的点在两种变形的公共特殊纤维上，故可视作在目标基底上的点。将它的坐标任意提升到 $C$，再由 étale 图的平方零提升性质得到目标纤维中的提升 $y'$。每个经特殊纤维进入此片的仿射测试点都经 $\operatorname{Spec}B$ 分解，故 $y'$ 与 $j$ 满足 AgreeModEps。

此开覆盖也是 fpqc 覆盖。由 exists_hom_of_rel，目标上的乘 $c$ 沿上述关系下降为加性态射 $F$，并对一切相关的点给出 $y\mathbin{\gg}F=c\,y'$。两条特殊纤维包含映入公共族后相同，因而也满足该关系。代入便得到 $F$ 在特殊纤维上的约化式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean&view=source&end=183#L171)
