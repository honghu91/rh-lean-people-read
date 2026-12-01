# 见证链、相对上同调与余循环的拉回

### L17 freeAb.desc

对各 $A$，将 $s_A$ 沿自由阿贝尔群的泛性质延为群同态 $[y]\mapsto s_A(y)$。沿 $A\to B$ 自然方块的两条复合在每个自由生成元上由 $h$ 相等，故在整个自由群上相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=18#L17)

### L20 freeAb.desc_of

由自由延拓 lift 的构造，对生成元 $[y]$ 求值就是 $s_A(y)$，定义中的零项由加零律消去。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L20)

### L22 freeAb.hom_ext

两自然变换若在每个对象的自由生成元上相等，由 lift_ext 其在每个对象是同一群同态，再由自然变换外延性整体相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=23#L22)

### L25 freeAb.map_of

freeAb.map 是在生成元上由 $y\mapsto u_A(y)$ 诱导的同态，所以生成元 $[y]$ 的像正是 $[u_A(y)]$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L25)

### L29 freeAb.homEquiv

自由阿贝尔群函子与遗忘函子的伴随，按对象组装为函子范畴的伴随。取它的 Hom 双射，就把从 $\mathbb Z[Y]$ 出发的群值自然变换识别为从 $Y$ 出发的集合值自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L29)

### L32 homReprEquiv

先用 freeAb.homEquiv，将从 $\mathbb Z[\mathrm{Hom}(A,-)]$ 出发的自然变换改写为可表函子出发的集合值自然变换，再用 uliftCoyonedaEquiv 在 $1_A$ 求值。该求值保持加法，故是到 $F(A)$ 的加法同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=33#L32)

### L35 类型类实例 L35

沿任一满态射 $N\to F$ 提升从 $\mathbb Z[\mathrm{Hom}(A,-)]$ 出发的态射。通过 homReprEquiv，问题变为提升 $F(A)$ 中的一个元素。函子范畴的满态射逐对象满，故有原像，再经同构逆送回所求提升。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=36#L35)

### L38 sum_app_apply

自然变换的加法逐对象计算，群同态的加法逐元素计算。先在 $A$ 取分量再在 $x$ 求值，两次求值都保持有限和。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=39#L38)

### L43 abCoker

在 $A$ 处取 $N(A)/\operatorname{im}\alpha_A$。对 $f\colon A\to B$，由 $\alpha$ 自然性，$N(f)$ 把 $\operatorname{im}\alpha_A$ 送入 $\operatorname{im}\alpha_B$，可下降成商映射。恒等和复合律在商类代表上分别来自 $N$ 的两条函子律。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=44#L43)

### L47 abCoker.π

取逐对象的商投影 $x\mapsto[x]$，与 abCoker 的态射相容，因为先映射后取商类与先取商类后用诱导映射相同。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L47)

### L49 类型类实例 L49

若两个自然变换在与商投影复合后相等，则对任一对象的每个商类，选其原代表后应用复合的相等式，得这两个变换在该商类处相等，故商投影为满态射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L49)

### L53 relFreeAb

将 $U\hookrightarrow Y$ 自由化，再取逐对象余核。所得 relFreeAb 在每个对象为 $\mathbb Z[Y(A)]$ 模掉由 $U(A)$ 的生成元张成的子群。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L53)

### L56 relFreeAb.π

使用 abCoker.π，把从 $\mathbb Z[Y]$ 出发的映射取为 mod $\mathbb Z[U]$ 的逐对象商投影。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L56)

### L59 relFreeAb.mk

对 $x\in Y(A)$ 先取自由生成元 $[x]$，再由 relFreeAb.π 取其相对商类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L59)

### L63 exact_of_app

逐对象正合给出每个 $g_A\alpha_A=0$，所以自然变换复合为零，构成三项复形。逐点求值函子联合反映同构，因而也反映复形的正合性（JointlyReflectIsomorphisms.exact_iff）。在阿贝尔群范畴，集合意义的像等于核就是正合所需条件，故该复形正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=65#L63)

### L69 shortExact_of_app

由 exact_of_app 取中项正合的复形。逐对象的单射和满射分别等价于逐对象的单态射和满态射，从而给出函子范畴的单态射和满态射。用 ShortExact.mk' 得短正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=71#L69)

### L74 abCoker.desc

因 $f\alpha=0$，每个 $f_A$ 杀掉 $\operatorname{im}\alpha_A$，所以降到 $N(A)/\operatorname{im}\alpha_A$。在商类的原代表上，由 $f$ 的自然性得出各下降映射仍自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=75#L74)

### L77 relFreeAb.hom_ext

先与相对商投影复合。假设使两个复合在每个自由生成元上相等，由 freeAb.hom_ext 得复合相等。消去满态射 abCoker.π，得原映射相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=78#L77)

### L92 witnessed

在 $A$ 取元组 $(x,(\ell_i)_{i\in\operatorname{Fin}(m)})$，其中每个 $(x,\ell_i)$ 属于 $R(A)$。$A\to B$ 分别经 $V,L$ 映射点和见证，由子函子 $R$ 的封闭性，所得元组仍符合条件。两个函子的恒等、复合律在每个坐标上给出 witnessed 的函子律。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=93#L92)

### L99 witnessed.reindexWitness

保留基点 $x$，把见证元组 $\ell$ 换为 $\ell\circ g$。对每个新指标的成员条件来自旧指标 $g(i)$ 的条件，且逐见证应用函子映射与重编号交换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=100#L99)

### L104 witnessed.boundary

写 $C_m=\mathbb Z[\mathrm{witnessed}(R,m)]$。从 $C_{m+1}$ 到 $C_m$，第 $j$ 个面映射通过 succAbove 删除第 $j$ 个见证，再自由化。对这些面映射以 $(-1)^j$ 加权相加给出边界。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source#L104)

### L108 witnessed.cokerBoundary

要使 $\partial_m$ 下降到 $C_{m+1}/\operatorname{im}\partial_{m+1}$，需 $\partial_m\partial_{m+1}=0$。$m=0$ 时，在两个见证上删去其一再丢弃另一，两项得到同一无见证生成元且符号相反。后续次数用由见证重编号构成的半单纯对象的 AlternatingFaceMapComplex.d_squared。再用 abCoker.desc 下降。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=110#L108)

### L114 witnessed.noWitness

零见证时，成员条件为空，空指标元组只有一个。由此逐对象忘掉空元组给出双射，逆为附上空元组。它们与底点的函子映射交换，故组装成自然同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=115#L114)

### L119 witnessed.proj_boundary_of_eq_zero

取 $t$ 的底点的一个见证 $\ell$。它组成单见证的生成元，其零级边界恰是 $[t]$，因为删掉唯一见证后空元组唯一。因此 $[t]$ 在边界的像中，其商类为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=121#L119)

### L126 witnessed.shortExact_cokerBoundary

记 $Q_j=C_j/\operatorname{im}\partial_j$，其中 $\partial_j\colon C_{j+1}\to C_j$。固定对象 $A$，对每个有见证的底点 $x$ 选一个见证 $\ell(x)$。定义 $h_j\colon C_j(A)\to C_{j+1}(A)$，在见证列表前添 $\ell(x)$，无见证时送零，并按自由群线性延拓。对 $C_{m+1}(A)$ 的生成元，底点已有见证。展开交错边界，删去新增首项得到原生成元，其余项和 $h_m\partial_m$ 的相应项异号，故 $\partial_{m+1}h_{m+1}+h_m\partial_m=1$ 在整个链群上成立。于是 $h_m$ 后接投影至 $Q_{m+1}$ 是下降边界 $Q_{m+1}\to C_m$ 的逐对象左逆，故下降边界单射。

$C_m\to Q_m$ 的核正是 $\operatorname{im}\partial_m$，也就是下降边界的像，因为 $C_{m+1}\to Q_{m+1}$ 满。$C_m\to Q_m$ 本身满。逐对象应用 shortExact_of_app 得短正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=136#L126)

### L143 witnessed.fromRel

先用 noWitness 的逆，将 $\mathbb Z[V]$ 映入零见证链，再取其边界商。若 $x\in U(A)$，由 $h_U$ 有见证，因此其生成元在边界商中为零（proj_boundary_of_eq_zero）。用自由生成元外延性，整个 $\mathbb Z[U]$ 被杀掉，故下降到 relFreeAb。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=144#L143)

### L148 witnessed.cocycleClass

写 $Q_j$ 为第 $j$ 级链的边界商。次数零从 fromRel 取 $\operatorname{Ext}^0(\mathbb Z[V]/\mathbb Z[U],Q_0)$ 的类。后继步把已构成的到 $Q_j$ 的类与 $0\to Q_{j+1}\to C_j\to Q_j\to0$ 的扩张类作 Yoneda 复合，得到到 $Q_{j+1}$ 的类。到第 $n$ 步后沿给定余循环 $Q_n\to F$ 推前。mk₀_add 和 Ext 复合的双可加性给出这是余循环上的加法映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=150#L148)

### L157 witnessed.exists_map_extClass_comp

由 $S.g$ 与 $T.g$ 的交换方块，以及 $S.g\,S.f=0$，$S.f$ 后接 $\gamma$ 落在 $T.g$ 的核，故借 $T$ 的正合性唯一提升为 $z_0\colon S_1\to T_1$（Exact.lift'）。取 $z=\beta z_0$。若 $T.f(t)=\gamma(S.f(s))$，$T.f$ 逐对象单射，故 $t=z_0(s)$，于是 $\beta(t)=z(s)$。由短正合序列态射 $(z_0,\gamma,y)$ 的 extClass_naturality，$T$ 扩张类沿 $y$ 的拉回等于 $S$ 扩张类沿 $z_0$ 的推前。再沿 $\beta$ 推前并与 $x$ 作 Yoneda 复合，由结合律得所求等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=164#L157)

### L166 witnessed.map_cocycleClass

记 $C_m,C'_m$ 为两侧的见证链，$\pi_m,\pi'_m$ 为边界商投影。$q_m\colon C'_m\to\Phi C_m$ 与所有见证重编号相容，取交错和得到与边界相容。因为 $\pi_m$ 杀掉边界，$q_m$ 后接 $\Phi\pi_m$ 也杀掉源边界，下降为 $k_m\colon Q'_m\to\Phi Q_m$。于是取 $y'=\beta\circ\Phi(y)\circ k_n$，与 $\pi'_n$ 复合给出所需的生成元公式。

先比较把目标余循环取为恒等时的通用类。次数零，$h_0$ 在每个相对自由生成元上给出 fromRel 的相容性，应用 relFreeAb.hom_ext。后继次数，$(k_{m+1},q_m,k_m)$ 构成源短正合序列到由正合函子 $\Phi$ 映出的短正合序列的态射，边界侧方块可在消去满的商投影后检验。由 extClass_naturality 及 Yoneda 结合律，通用类的相等从第 $m$ 次传到第 $m+1$ 次。最后沿 $\beta\circ\Phi(y)$ 推前，得一般余循环的等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=179#L166)

### L181 witnessed.pull_cocycleClass

在每个次数，把 $R'$ 的见证元组送到以 $u$ 作用于底点、以 $v$ 作用于每对底点和见证的元组。$h$ 保证它属于 $R$ 的见证函子。$u,v$ 的自然性使之为自然变换，而且它与见证重编号逐坐标交换。自由化得到 map_cocycleClass 所需的 $q_m$，取正合函子为沿比较函子的限制，系数映射为 $c.\mathrm{coeffHom}$。由 $h_\alpha$ 及空见证元组的唯一性，零级条件成立。该引理给出一个余循环，其与商投影复合后在每个自由生成元的值由 $e$ 等于 $y'$ 的对应值。由 freeAb.hom_ext 比较复合，再消去满的商投影，得到该余循环就是 $y'$。代入引理的类等式即为比较拉回公式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean&view=source&end=188#L181)
