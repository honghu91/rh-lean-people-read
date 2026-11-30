# 函子点上的正则函数与下降

### L15 LandsIn.mono

$U$ 包含于 $V$，所以像含于 $U$ 的任一态射的像也含于 $V$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L15)

### L17 landsIn_iff_mem

局部环 $B$ 的每个素理想都包含于其闭点对应的极大理想。开集在泛化下封闭，所以 $z^{-1}(U)$ 含闭点当且仅当它是整个 $\operatorname{Spec}B$（closed_point_mem_iff）。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=18#L17)

### L20 LineBundle.exists_landsIn

$t$ 将局部环谱的闭点送到 $Y$ 的一点，线丛 $M$ 的开覆盖包含该点于某个 $M.\mathrm{opens}(i)$ 中。用 landsIn_iff_mem 得 $t$ 的整个像都在该开集内。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=21#L20)

### L23 landsIn_fromSpec

仿射开集的典范态射 $h_U.\mathrm{fromSpec}:\operatorname{Spec}\Gamma(X,U)\to X$ 的像就是 $U$，与任意态射预合成后，像仍在 $U$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L23)

### L25 landsIn_opensRange

若 $t$ 的像在开浸入 $c$ 的开像内，用 IsOpenImmersion.lift 将 $t$ 分解经过 $c$。所得 $\operatorname{Spec}A\to\operatorname{Spec}R$ 由某个环同态 $\phi:R\to A$ 给出，因 $\operatorname{Spec}$ 在仿射概形间全忠实。反过来，$t=c\circ\operatorname{Spec}\phi$ 立即使其像在 $c$ 的开像内。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=26#L25)

### L28 landsIn_comp_incl

复合经过开子概形 $U$ 的包含态射，所以其像包含于 $U$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L28)

### L30 landsIn_iInf

有限个开集的下确界的底集是它们的交（coe_iInf）。一个态射的像包含于此交，当且仅当它包含于每个 $V_a$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=31#L30)

### L33 hom_ext_of_cover

取线丛开覆盖的仿射加细。每个仿射开片的包含态射都落在原来某个覆盖开集中，故由假设，两个态射限制到该仿射开片后相等。用覆盖的态射外延引理 Cover.hom_ext 得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=35#L33)

### L40 exists_hom_of_cover

先证明相容性。若 $t:\operatorname{Spec}A\to Y$ 和 $s:\operatorname{Spec}B\to Y$ 分别落在 $V_i,V_j$，则 $F_i(t)$ 和 $F_j(s)$ 沿纤维积的两个投影拉回后相等。用 hom_ext_of_cover 在单开集覆盖下测试该纤维积的任意仿射点。两个投影复合给出仿射概形间的态射，因而来自环同态；二者进一步复合到 $Y$ 是同一个落在 $V_j$ 的点。相容假设把两边都化为该点的 $F_j$ 值。

在覆盖 $V_i=M.\mathrm{opens}(i)$ 的一个仿射加细上，每个开片的包含态射 $u$ 按其所属的 $V_i$ 取 $F_i(u)$。上面的相容性使这些态射能用 Cover.glueMorphisms 粘成 $f:Y\to X$。对任意落在 $V_i$ 的 $t$，把仿射加细拉回到 $\operatorname{Spec}A$ 上。每片上由纤维积恒等式、$f$ 的粘合属性和刚证的相容性，$f\circ t$ 与 $F_i(t)$ 一致。再用 Cover.hom_ext 得所求的整体等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=46#L40)

### L48 le_of_cover

取 $x\in U$，令 $t=\mathrm{fromSpecStalk}(x):\operatorname{Spec}\mathcal O_{Y,x}\to Y$。它的闭点送到 $x$，故由 landsIn_iff_mem，$t$ 落在 $U$。由 LineBundle.exists_landsIn 它还落在某个覆盖开集。假设给出 $t$ 落在 $W$，再看闭点得 $x\in W$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=50#L48)

### L52 类型类实例 L52

准紧性给出 $p$ 经过其概形论像的分解，像包含态射是闭浸入。有效满态射是极端满态射，故该分解中的像包含态射是同构（ExtremalEpi.isIso）。它的核理想层为零，由像的定义即得 $p$ 的核理想层为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=53#L52)

### L57 PointFn.ofSection_eq

在 $t$ 落入 $U$ 的假设下，ofSection 定义中的条件式取求值这一分支，等于 $\mathrm{evalSection}(t,h)(s)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L57)

### L59 PointFn.ofSection_appLE

设 $W\subseteq p^{-1}U$ 且 $x$ 落在 $W$。于是 $p\circ x$ 落在 $U$。展开两边的 evalSection，限制截面的拉回按 appLE_comp_appLE 复合，再经 $\Gamma(\operatorname{Spec}A,\top)\simeq A$。所得正是先沿 $p$ 拉回并限制到 $W$ 再在 $x$ 求值，与直接在 $p\circ x$ 求值的等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=60#L59)

### L62 PointFn.isRegularOn_ofSection

给环态射 $\phi:A\to B$ 及落在 $U$ 的 $t$，将它预合成 $\operatorname{Spec}\phi$ 仍落在 $U$。由 ofSection_appLE 把这一预合成的求值写成全局截面的拉回；再由 ΓSpecIso_naturality，它在 $B$ 中等于将 $\phi$ 施于 $t$ 的 $A$ 值。这正是正则性的自然性条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=63#L62)

### L65 PointFn.ofSection_map

限制到 $V$ 等于沿 $\mathrm{id}_X$ 拉回后限制到 $V$。在落入 $V$ 的点上直接使用 ofSection_appLE。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=66#L65)

### L68 PointFn.landsIn_fromSpecStalk

$\operatorname{Spec}\mathcal O_{X,x}$ 的闭点被送到 $x$。由 $x\in U$ 和 landsIn_iff_mem 得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L68)

### L70 PointFn.map_evalSection_fromSpec

evalSection 是 $t$ 在 $U$ 上的截面拉回，再经仿射谱的全局截面同构。对仿射开集使用 IsAffineOpen.SpecMap_appLE_fromSpec，并用 IsAffineOpen.fromSpec_top 识别源仿射谱，得到 $\mathrm{fromSpec}_U\circ\operatorname{Spec}(\mathrm{evalSection}(t,h))=t$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=71#L70)

### L73 PointFn.point_eq_of_ofSection_eq

由 ofSection_eq，逐截面的值相同使两个求值环同态相等。对两者取谱并后接 $U$ 的典范态射，由 map_evalSection_fromSpec 恢复原来的点，故两点相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=75#L73)

### L77 PointFn.ofSection_map_fromSpec

由 map_evalSection_fromSpec，$t=\mathrm{fromSpec}_U\circ\operatorname{Spec}\phi$ 对应的求值环同态在取谱并后接 $\mathrm{fromSpec}_U$ 后给出同一个 $t$。消去这一开浸入，再用 Spec.map_injective，求值环同态等于 $\phi$，故所求的值是 $\phi(s)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=78#L77)

### L80 PointFn.ofSection_fromSpecStalk

由 landsIn_fromSpecStalk 可在 $U$ 上求值。展开 evalSection，利用 fromSpecStalk_app，把截面首先送到在 $x$ 的芽，再用仿射谱全局截面同构及其逆彼此消去，所得为截面 $s$ 在 $x$ 的芽。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=82#L80)

### L84 PointFn.landsIn_basicOpen

由 basicOpen_appLE，$t$ 拉回 $s$ 的基本开集得到 $\operatorname{Spec}A$ 上其值所确定的基本开集。它是全谱当且仅当该值为单位（PrimeSpectrum.iSup_basicOpen_eq_top_iff 的单元素情形），这就是所需等价。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=87#L84)

### L89 PointFn.ofSection_appTop

全局截面的求值按定义先取截面拉回再识别谱的全局截面；沿复合拉回等于依次拉回。公式在源码中由定义相等给出。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L89)

### L94 PointFn.exists_ofSection_glue

记 $W=Y\times_X U$，投影为 $\pi_Y,\pi_U$，目标仿射直线取 $\operatorname{Spec}\mathbb Z[T]$。对仿射点 $t:\operatorname{Spec}A\to W$，若 $\pi_Y\circ t$ 落在 $M.\mathrm{opens}(a)$，用环同态 $T\mapsto f_a(A,\pi_Y\circ t)$ 定义它到仿射直线的态射。纤维积恒等式保证 $p\circ\pi_Y\circ t$ 落在 $U$。换环时先用 $f_a$ 在 $p^{-1}U\cap M.\mathrm{opens}(a)$ 的正则性，若换到另一覆盖开片，再用题设在同像点上的相等。两边在生成元 $T$ 上的值相同，故满足 exists_hom_of_cover 的相容条件，得到 $q:W\to\operatorname{Spec}\mathbb Z[T]$。

若两个 $Z\to W$ 的态射复合 $\pi_U$ 后相同，分别拉回两套覆盖并取交，按 hom_ext_of_cover 在这些交集中的仿射点上比较它们与 $q$ 的复合。各点的两条路径在 $X$ 中同像且落在 $U$，题设使两边在 $T$ 上的值相同，故这两个复合相等。$\pi_U$ 是 $p$ 的基变，仍平坦、满射、准紧，因而是有效满态射（Mathlib.AlgebraicGeometry.Sites.Fpqc）。由 EffectiveEpi.desc 得 $d:U\to\operatorname{Spec}\mathbb Z[T]$，使 $d\circ\pi_U=q$。

取 $d^*T$，以开浸入给出的全局截面同构视为 $s\in\Gamma(X,U)$。对题设中的 $t:\operatorname{Spec}A\to Y$，先把 $p\circ t$ 分解为到 $U$ 的态射，再由纤维积将 $t$ 提升到 $W$。由下降等式和 $q$ 的求值公式，$s$ 在 $p\circ t$ 的值就是提升后拉回 $T$ 的值 $f_a(A,t)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=104#L94)

### L110 PointFn.IsRegularOn.exists_ofSection

在 exists_ofSection_glue 中取 $p=\mathrm{id}_X$ 和只有全开集的线丛覆盖，并在唯一开片取 $f$。正则性由假设给出，同像条件此时就是两点相等，所以所得截面在每个落入 $U$ 的点上给出 $f$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=111#L110)

### L113 PointFn.IsRegularOn.pull

若 $t$ 落入 $p^{-1}U$，则 $p\circ t$ 落入 $U$。在后一点上应用 $f$ 的正则性，利用预合成与 $p$ 的复合满足结合律，便得到 $f$ 的拉回的换环公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L113)

### L115 PointFn.IsRegularOn.mono

若 $V\subseteq U$，落在 $V$ 的任意点也落在 $U$。因此 $f$ 在 $U$ 上的换环等式适用于 $V$ 上所有测试点。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L115)

### L117 PointFn.IsRegularOn.mul

落在 $U\cap V$ 的点同时满足 $f$ 和 $g$ 的换环公式。相乘后用环态射保持乘法，得到逐点乘积的换环公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L117)

### L123 PointFn.IsRegularOn.ext_of_dominant

由正则性的 exists_ofSection，取表示 $f,g$ 在 $U$ 上取值的截面 $s,s'$。对 $x\in p^{-1}U$，其局部环谱点 $t$ 落在 $p^{-1}U$，也由 LineBundle.exists_landsIn 落在某个 $M.\mathrm{opens}(a)$。由 ofSection_fromSpecStalk 及 ofSection_appLE，$p^*s,p^*s'$ 在 $x$ 的芽分别等于 $f,g$ 在 $p\circ t$ 的值，按题设相等。section_ext 给出拉回截面相等。准紧且概形论占优时 $p$ 在截面上的拉回单射（p.app_injective），故 $s=s'$，那么 $f,g$ 在每个落在 $U$ 的点上取值相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=128#L123)
