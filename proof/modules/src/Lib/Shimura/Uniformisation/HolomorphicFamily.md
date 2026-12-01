# 复点的全纯族、无穷小喷流与一致化

### L17 ValuativeArc

一个赋值弧带有代数结构 $O\to\mathbb C$，要求 $O$ 是整环和赋值环，且其分式域为 $\mathbb C$。泛点态射 $\operatorname{Spec}\mathbb C\to\operatorname{Spec}O$ 定义为结构环映射在谱下的像，默认相等证明按定义成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=20#L17)

### L24 类型类实例 L24

当 $O=\mathbb C$ 时，该结构环映射是恒等，故谱态射也取恒等。specMap 的恒等律给出泛点字段的等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L24)

### L26 类型类实例 L26

赋值子环 $V\subseteq\mathbb C$ 已有整环、赋值环及分式域结构。取由包含映射诱导的谱态射作为泛点，字段等式自反。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L26)

### L29 ComplexPoint

复点定义为 $\mathbb C$ 上概形范畴中从单位对象 $\operatorname{Spec}\mathbb C$ 到 $A$ 的态射，亦即 $A$ 的结构态射的截面。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L29)

### L34 类型类实例 L34

因为 $O\to\mathbb C$ 单射且 $O$ 是整环，核包含在零根理想中。denseRange_comap_iff_ker_le_nilRadical 因此给出泛点的稠密性。由整环谱的约化性和 IsSchemeTheoreticallyDominant.of_isDominant，将其提升为概形论支配。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=35#L34)

### L40 bijective_restrict_genericPt

单射性用分离性。若两个截面在泛点相同，则沿 L34 的支配泛点限制相同，由 ext_of_isDominant_of_isSeparated 相等。满射性对泛点处给定的点和 $\operatorname{Spec}O$ 的基变换方块应用适当性的赋值判据。所得提升是基上的截面，且其泛点限制为给定点。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=44#L40)

### L48 atGeneric

将截面 $s(z)$ 沿泛点态射预复合，再取其底层态射。这是该族在泛点上的值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=49#L48)

### L51 atGeneric_eq

当基环是 $\mathbb C$ 时，L24 的泛点态射是恒等，L48 的值按定义即复点的底层态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L51)

### L59 HasGermAt

对每个包含 $\phi(w_0)$ 的开集 $U$，以及每个在 $U$ 正则的 $f$，要求 $\phi(w)$ 最终落在 $U$，并要求由 $f$ 在这些点处的求值得到的复函数满足性质 $Q$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=60#L59)

### L64 HolomorphicAt

在 L59 取 $Q$ 为在 $w_0$ 复解析。这给出复点族在 $w_0$ 全纯的定义。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L64)

### L68 IsJet

设 $\ell$ 为从参数空间复对偶到 $M$ 的线性映射。喷流 $\tau$ 必须落在每个包含 $\phi(w_0)$ 的开集内，并在每个正则截面 $s$ 上满足求值公式
$$
s(\tau)=\operatorname{inl}(s(\phi(w_0)))+
\operatorname{inr}\bigl(\ell(d(s\circ\phi)_{w_0})\bigr)
$$
于平方为零扩张 $\mathbb C\oplus M$ 中。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=70#L68)

### L74 IsFirstOrderConst

将 L68 的 $\ell$ 取为在方向 $v$ 求值，并将 $\tau$ 取为由 $\phi(w_0)$ 经过常项包含拉回的点。这定义了沿 $v$ 的一阶常值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L74)

### L78 IsHolImmersionAt

要求 $\phi$ 在 $w_0$ 全纯，且每个使 L74 成立的方向 $v$ 均为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L78)

### L83 Uniformisation

一致化数据由加性指数映射和满秩格 $L$ 组成。要求指数映射满射，核为 $L$，其泛点族逐点全纯且浸入。泛性质要求每个在零点全纯的加性映射都能写成此指数映射与一个连续复线性映射的复合。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=91#L83)

### L99 HasThetaCoords

给定线丛的截面系统 $N$ 与坐标族 $\theta$，要求 $N$ 是线性系统，$(B,\chi)$ 是指定格上的 Appell–Humbert 数据，每个 $\theta_i$ 属于相应 theta 空间，并且 $\theta(z)$ 给出 $\phi(z)$ 的齐次坐标。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=103#L99)

### L115 GermClass

对任意有限多个在 $w_0$ 处满足 $Q$ 的函数，要求它们合成的向量值函数在 $w_0$ 连续。若某函数在该点附近等于这些函数的一个解析复合，也要求它满足 $Q$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=117#L115)

### L119 类型类实例 L119

有限个在 $w_0$ 连续的坐标合成连续向量，解析函数在其像点连续，故复合连续。ContinuousAt.congr 将连续性传给与此复合邻域内相等的函数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L119)

### L123 HasGermAt.comp_hom

若目标上的正则函数定义在包含 $(f\circ\phi)(w_0)$ 的开集，其沿 $f$ 拉回后在相应逆像开集正则，并包含 $\phi(w_0)$。对该拉回用 L59，得到所需的最终落点条件和 $Q$ 性质。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=124#L123)

### L126 HasGermAt.exists_isHomogCoords

用 exists_landsIn 在 $\phi(w_0)$ 选一个坐标非零的标准开集。令 $p_j$ 为第 $j$ 个截面除以该非零截面的正则比值沿 $\phi$ 的求值。L59 给出每个 $p_j$ 的 $Q$ 性质，并保证附近的点落在此图表。线性系统公理给出这些比值在图表上组成所需的齐次坐标。 [复点落入线丛的一张坐标图](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean#l20-linebundleexists_landsin) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=128#L126)

### L134 HasGermAt.of_affine

设 $f$ 在 $V$ 正则且 $\phi(w_0)$ 落在 $V$。在仿射开 $U$ 内，选包含 $\phi(w_0)$ 且包含于 $V$ 的基本开 $D(H)$。由 exists_eq_pow_mul_of_isAffineOpen，在 $D(H)$ 上可写 $f=G/H^n$，其中 $G,H$ 是 $U$ 上的截面。$H(\phi(w_0))\ne0$，且 $G\circ\phi,H\circ\phi$ 连续于基点，因此在其附近 $H\circ\phi\ne0$。结合 $\phi$ 最终落在 $U$，得到它最终落在 $D(H)\subseteq V$。在此邻域，$f\circ\phi$ 是 $(G\circ\phi,H\circ\phi)$ 的解析函数 $(x,y)\mapsto x/y^n$。由 GermClass 取得其 $Q$ 性质。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=145#L134)

### L150 HasGermAt.of_isHomogCoords

选在 $w_0$ 非零的齐次坐标 $p_i$。由 GermClass 的连续性条件，它在附近保持非零。结合齐次坐标假设，$\phi(w)$ 最终落在投影嵌入的第 $i$ 个仿射图。该图坐标环由 $X_j/X_i$ 在基环上生成，基环系数经固定基点 $b$ 取复数值。因此任何图上截面的拉回在附近是各 $p_j/p_i$ 的多项式，属于 $Q$。用 L134。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=156#L150)

### L161 HasGermAt.of_jointly_mono

给每个目标选一个投影嵌入，再用 L126 得到各复合点族的局部齐次坐标。proper 性与联合单态条件由 isProjEmbedding_pi 给出源的乘积投影嵌入。其 Segre 坐标逐项是有限个目标坐标的乘积。GermClass 对有限阶解析复合封闭，逐坐标得到 $Q$。取所有局部坐标关系同时成立的邻域，乘积坐标在那里满足源的齐次关系。应用 L150。 [联合单态族给出的乘积射影嵌入](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l91-linebundleisprojembedding_pi) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=169#L161)

### L171 HasGermAt.lift

积的两个投影联合单态。给定的投影嵌入保证各目标及其乘积适当。将两个投影族的 L59 假设代入 L161，得到成对的复点族也满足 L59。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=174#L171)

### L181 类型类实例 L181

有限个解析坐标经 AnalyticAt.pi 组成解析向量，因而连续。与像点处解析的函数复合后仍解析，再由 AnalyticAt.congr 换成在邻域内相等的函数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=182#L181)

### L189 IsJet.unique

选包含 $\phi(w_0)$ 的仿射开 $U$。两个喷流都落在 $U$，且 L68 使其对 $U$ 的每个截面给出相同求值。由 point_eq_of_ofSection_eq，在仿射开内这些值决定点，故两喷流相等。 [仿射开中的点由截面求值确定](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean#l73-pointfnpoint_eq_of_ofsection_eq) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=190#L189)

### L192 IsJet.comp_hom

对目标的任一截面，沿 $p$ 拉到逆像开集。此开集包含族的基点，两次求值与复合相容，导数也作用于同一个拉回后的函数。对该截面应用已有喷流公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L192)

### L194 IsJet.congr

邻域内相等的两族在基点相等，正则截面与它们复合后仍在邻域内相等，因而在基点的全导数相等。L68 的每条等式因此传给 $\psi$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=195#L194)

### L197 IsJet.fst_comp

将 $\tau$ 沿 $\operatorname{Spec}\mathbb C\to\operatorname{Spec}(\mathbb C\oplus M)$ 约化，L68 只保留常项。选含基点的仿射开，由 point_eq_of_ofSection_eq，常项求值使约化点等于 $\phi(w_0)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=199#L197)

### L201 IsJet.comp_base_eq

用 L192 将喷流推到基底。该处族恒为 $b$，导数为零，从 $b$ 沿常项包含拉回的点也满足同一喷流关系。由 L189 唯一性，两者相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=202#L201)

### L206 HolomorphicAt.comp

沿连续的 $g$ 拉回 $\phi$ 的最终落点条件，并把各正则函数的复合再与解析的 $g$ 复合。邻域条件和解析性一起给出结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=207#L206)

### L211 HolomorphicAt.exists_isJet

对包含 $\phi(w_0)$ 的开集 $U$，将截面 $s$ 送到 L68 的右端。族在附近落于 $U$，且各截面求值在那里对复合的加法和乘法相容。全纯性给出可微性。和法则、乘积法则、$\ell$ 线性及 $M^2=0$ 表明这个映射加法和乘法相容，并把 $1$ 送到 $1$。若截面作限制，两个求值函数在邻域内相等，故基点值和导数都相同。因而这些环同态相容，沿茎的余极限给出 $\mathcal O_{X,\phi(w_0)}\to\mathbb C\oplus M$。用其谱映射再接茎到 $X$ 的标准态射，得到 $\tau$。对每个包含基点的开集，该标准态射落在开集内，截面在 $\tau$ 处的求值由余极限的相应分支给出，正是喷流公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=221#L211)

### L223 isJet_comp_iff

对每个正则截面，将其沿 $\phi$ 的求值函数用全纯性看作可微函数。复合的链式法则将沿 $v$ 的求值导数改写为原导数沿 $g'v$ 的求值。基点和开集条件在双方完全相同，故喷流关系等价。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=225#L223)

### L227 isFirstOrderConst_iff

在 L68 代入 L74 的常项点。它自动落在含 $\phi(w_0)$ 的各开集，且其每个截面的求值只有常项。平方为零分量等于零，恰好要求每个该截面拉回的方向导数为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=228#L227)

### L232 Uniformisation.immersive_of_isPullback

全纯性沿 $p$ 复合由 L123。设复合后的族沿 $v$ 一阶常值。用 L211 取原族在该方向的喷流。其推到 $p$ 的像由 L192 和 L189 等于复合族的常项点。推到结构基底的像也由 L201 与原族的常项点一致。拉回方块的 hom_ext 因此说明原喷流就是常项点。原族的浸入性推出 $v=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=235#L232)

### L240 HolomorphicAt.isFirstOrderConst_of_nsmul

用 L211 取 $\phi$ 沿 $v$ 的喷流 $\tau$。乘 $n$ 是基上的态射。用 L192 将倍数族的一阶常值假设推到基底，再用 L189 的唯一性，得 $\tau$ 与 $\phi(w_0)$ 的常项提升在基底上有相同的像。因此两者的差可在该基纤维内取出，并由 L197 知其为无穷小点。沿乘 $n$ 态射推前喷流由 L192 给出，再由 L189 的唯一性及一阶常值假设，两者的 $n$ 倍相等，故其差被 $n$ 杀掉。由于 $n\ne0$，它在 $\mathbb C\oplus M$ 中为单位。对光滑群概形用 IsInfinitesimal.nsmul_injective_and_eq_zero，得到差为零。故 $\tau$ 是常项提升。 [可逆整数倍在无穷小点上的单射性](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean#l178-isinfinitesimalnsmul_injective_and_eq_zero) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=248#L240)

### L253 Uniformisation.hasSignature_iff

对每个 $v\in V$，给指数映射在零点取方向 $v$ 的喷流 $\tau_v$。它在基上由 L201 固定，并由 L197 约化到单位截面，故经群基变换等价看成无穷小点。在 Lie 图表的各截面 $z_j$ 上，用 L192 与喷流公式，得其平方为零坐标是
$$
D(v)_j=d(z_j\circ p\circ\exp)_{0}(v).
$$
这是复线性映射 $D:V\to\mathbb C^g$。若 $Dv=0$，由图表的 eq_zero_of_tangentCoords，该无穷小点等于零点。L232 的基变换浸入性于是给出 $v=0$。由 $V$ 的维数为 $g$，$D$ 是线性同构。

由 $F_a$ 的相容性、L223 的链式法则和 L189 的唯一性，$\tau_{F_a v}=a\cdot\tau_v$。Lie 图表给出的矩阵作用遂得 $D(F_a v)=m(a)D(v)$。因此 $D$ 将 $F$ 的非零 $\rho$ 特征向量对应到 $m$ 的非零 $\rho$ 特征向量。复向量非零等价于有一个坐标为单位。将 $F_b-\rho(c)$ 写成 $w\mapsto\xi(w)Y$ 再沿 $D$ 共轭，正得到 HasSignature 中矩阵 $m(b)-\rho(c)I$ 的外积表示。逆方向沿 $D^{-1}$ 作同一计算。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=276#L253)
