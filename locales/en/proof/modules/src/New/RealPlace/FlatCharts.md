# Local coordinates, fiber mass, and bounds at near points

## Near points and the weights at each level

### L21 Size.mem_vecsOfSize_of_heisenbergElem

The level-$a$ Heisenberg element sends $e_a^*$ to the original vector plus the complementary vector $v$ and the $e_a$ term $\beta-\tau h(v,v)$. The earlier dual coordinates vanish. Thus left multiplication by an element of $\mathcal N_{<a}$ preserves the two parts just described. If the whole column difference divided by the unit $u$ has size $i$, reading these parts gives the same size bound for $v/u$ and $(\beta-\tau h(v,v))/u$. [Lean source · Expanding the Heisenberg column and removing the earlier-level action](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=26#L19)

### L28 Level.isNear_mul_iff

For $\xi\in Q_j$ one has $\{u\xi:u\in Q_j\}=Q_j$. Hence the left orbit $Q_j(\xi g)$ is $Q_jg$ and meets the box under the same condition. [Lean source · Changing the witness within the triangular subgroup](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=29#L28)

### L31 Level.IsNear.of_floorGroup_mul

If $xg$ is near at level $i$ and $j\le i$, then $Q_i\subseteq Q_j$, so $xg$ is near at level $j$. If $x\in H_j\subseteq Q_j$, left invariance of the near condition under $Q_j$ gives nearness of $g$ at level $j$. [Lean source · Nesting of the levels and invariance under left translation](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=33#L31)

### L35 Level.measurableSet_isNear

The near set is the product of $Q_j$ and the box. The entry conditions make $Q_j$ closed, and the box is compact. The product of a closed set and a compact set in a topological group is closed, so the near set is measurable. [Lean source · Writing the near set as the product of a closed set and a compact set](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=37#L35)

### L41 Level.upperMeasure_isNear_le

Assume each hyperbolic level has near-point mass bound $V$. Fix a base point $c$ and bound the upper measure of the elements $g$ for which $gc$ is near at level $\varrho+2$. For $l=\varrho+1$, the upper measure is $\mu_H$ and the set has mass at most $1$. At higher levels the upper measure is the point mass at the identity and also gives mass at most $1$. [Lean source · The top level and the empty convolution](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=45#L39)

At lower $l$, factor the upper measure as the convolution of the higher upper measure and $\theta_l$. The higher factor lies in $H_{l+1}$ almost everywhere. If multiplying $\sigma c$ by such a factor makes it near at the top level, then $\sigma c$ is already near at level $l+1$ by the preceding lemma. Restrict the outer integral to these $\sigma$, of mass at most $V$. The inner integral is at most $V^{n-l-1}$ by induction, giving $V^{n-l}$ for $n=\varrho+1$. [Lean source · Restricting by support and multiplying the consecutive mass bounds](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=51#L46)

[Lean source](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=51#L41)

### L53 Level.isOpen_floorValues

Suppose $w$ witnesses $c\in\mathfrak g_a(x,xy)$. When $c$ varies, replace just the dual coordinate of index $a$ of $w$ by the new value. The earlier dual coordinates remain zero. The two ball conditions are open under the continuous coordinate maps, so the modified vector remains a witness in a neighborhood of $(x,y,c)$. The joint relation for the possible values is therefore open. [Lean source · Continuously changing a single dual coordinate](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=55#L53)

### L57 Level.floorValues_mul

For $\xi\in Q_{a+1}$, replace the witness $w$ by $\xi w$ and $x$ by $\xi x$. Both local coordinate vectors are unchanged. Since the earlier dual coordinates vanish, triangularity preserves these zeros and the coordinate at $a$. The possible value is unchanged. Use $\xi^{-1}$ for the converse. [Lean source · Transporting the witness and preserving the early dual coordinates](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=61#L57)

### L63 Level.volume_floorValues_ne_zero_ne_top

The set of possible values is open and contains $0$, since the zero vector meets both ball conditions. It has positive volume. Every witness lies in $x\overline{\mathcal B}$, so its designated coordinate lies in the continuous image of that compact set. Compact sets have finite volume, hence so does the set of possible values. [Lean source · Positivity on an open set and finiteness from compactness](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=66#L63)

### L68 Level.floorWeight_succ

Passing from the product for the first $a$ levels to that for the first $a+1$ levels adds the volume of the possible values at level $a$ to the power $s$. [Lean source · Extracting the new factor of the product](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=70#L68)

### L72 Level.floorWeight_ne_zero_and_ne_top

Every set of possible values has positive finite volume, so every natural power of these volumes is positive and finite. A finite product retains both properties. [Lean source · The ranges of the individual factors and their product](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=73#L72)

### L76 Level.floorWeight_mul_left

If $\xi\in Q_j$ then $\xi\in Q_{a+1}$ for $a<j$. Left translation of $x$ preserves all the earlier value sets. Comparing the volume factors one at a time proves invariance of the weight. [Lean source · Applying invariance of the value set to every factor](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=77#L75)

### L80 Level.invWeight_mul

The near condition and the weight are both preserved by left translation under $Q_j$. The reciprocal on the near set and the zero value elsewhere are therefore preserved. [Lean source · Combining the two invariances for the inverse weight](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=81#L79)

[Lean source](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=83#L80)

### L84 measurable_floorWeight

The joint relation for the possible values is open and hence measurable. Taking the measure of the section in the last coordinate gives a measurable function of $(x,y)$. Natural powers and finite products preserve measurability. [Lean source · Measurability of the section volume](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=85#L83)

### L87 Level.measurable_invWeight

The weight has a measurable reciprocal. Multiplying by the measurable near-set indicator gives a measurable inverse weight. [Lean source · Measurable reciprocal and indicator](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=88#L87)

## Fiber bounds

### L92 Gauge.measurableSet_vecsOfSize

Each scalar size set $B_j$ is compact and measurable. Vectors of the specified size form the finite product of that measurable set, so this vector set is measurable. [Lean source · Finite product of compact coordinate sets](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=93#L92)

### L95 Gauge.mem_vecsOfSize_of_floorBasis_mulVec

Suppose $F_bx$ has size $j$. Apply $F_b^*J$. The adjoint of the basis matrix and the Gram matrix each have size $1$, so the two multiplications add at most $2$ each. The result has size $j+4$. In the standard block Gram matrix $F_b^*JF_b$, the hyperbolic blocks exchange paired coordinates and the orthonormal block is the identity. Thus the result only permutes the coordinates of $x$, giving the same bound for $x$. [Lean source · Recovering the coordinate bound from the Gram identity for the floor basis](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=99#L95)

### L103 Gauge.HasFibreBound

Use a measure-preserving chart $k((p,w),z)$ in the level-$b$ basis to describe the measure $q$. The fixed coordinates $p$ and orthonormal coordinates $w$ have their respective volume measures. The fiber coordinate $z$ has measure $\zeta$, a countable sum of finite measures. The indicated entries of the chart output recover $p,w$, and the pushforward to the original space is $q$. For fixed $p,w$, the fiber mass of points of size $j+4$ is at most $\mu(p)$, where $\mu$ is measurable and $\int\mu(p)\,dp\le M$. [Lean source · The chart, its pushforward, and the upper bound on each fiber](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=106#L101)

### L108 Gauge.setLIntegral_le_of_hasFibreBound

Consider the nonnegative integral of $\Phi$ over the size-$j$ set in the original space. Bound it by the integral in the measure-preserving chart. For $F_bx$ of size $j$, the coordinate estimate gives size at most $j+4$, where we have $\Phi(F_bx)\le G(p,w)$. Fixing $p,w$, the fiber integral is therefore at most $G(p,w)\mu(p)$. Integrate in $w$ using the bound $K$ and in $p$ using $M$. The result is $MK$. [Lean source · Integrating in the three coordinates and using the size restriction](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=118#L108)

### L123 Gauge.hasFibreBound_floorQuadric_of_le

Use flat coordinates for the quadric at this level. Hold fixed the free coordinate $t$ of the first hyperbolic pair, one half of the other hyperbolic coordinates, and the orthonormal coordinates $w$. The fiber variables are the other half of the hyperbolic coordinates and the skew coordinate. In a nonempty fiber choose one point and subtract its fiber coordinates from the others. This translation preserves fiber Haar measure. [Lean source · Flat coordinates and translation within the fiber](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=131#L120)

In the flat-coordinate formula the quadratic term in the fixed $w$ and the common quadric value cancel under subtraction. The other hyperbolic terms are linear in the fiber variables. Retain the original fixed hyperbolic coordinates and put the translated variables into the pure hyperbolic null quadric. The resulting varying coordinates are differences of the original coordinates, so size $j+4$ becomes at most $j+5$. The fixed coordinates obey that bound as well. Take the mass of this null-quadric fiber as $\mu(p)$, independent of $w$. Integration in $p$ with the product measure gives the hypothesized mass of the null-quadric size set, at most $M$. [Lean source · Placing the fiber differences in the size set of the null quadric](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=131#L125)

### L135 Gauge.hasFibreBound_floorQuadric

The number of hyperbolic pairs in the flat coordinates besides the first one lies in $[m,m+\varrho]$. Apply the gauge condition for null-quadric mass to the preceding lemma at size $j+5$, giving $M=\Lambda^{99n(j+6)}$. [Lean source · Applying the gauge bound for a pure hyperbolic null quadric](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=136#L133)

### L141 Gauge.hasFibreBound_floorVolume

The floor basis pushes the coordinate product measure to the floor volume. Reorder the coordinates into fixed, orthonormal, and remaining coordinates. Bound the last group by the corresponding size box. After integrating the fixed coordinates, every nonorthonormal coordinate contributes at most $\operatorname{vol}(B_{j+4})\le\Lambda^{j+5}$. There are at most $2+2(m+\varrho)\le20n$ of them. The resulting bound is $\Lambda^{20n(j+5)}\le\Lambda^{99n(j+6)}$. [Lean source · Bounding the nonorthonormal coordinates by a product box](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=148#L138)

### L153 Gauge.lintegral_heisenbergMeasure_le

Suppose whenever $\Phi(\nu(v,\beta))\ne0$ there is an earlier unipotent element $\nu'$ with $(\nu'\nu(v,\beta)^{-1}-I)e_a^*/u$ of size $j$, and $\Phi(\nu(v,\beta))\le C\Psi(v/u)$ for nonnegative measurable $\Psi$. Write $\eta_a$ as the pushforward of the product measure of $v,\beta$ by $\nu(v,\beta)$. The inverse has coordinates $-v$ and $\operatorname{skewPart}(\tau h(v,v))-\beta$. The earlier column size lemma applied to the inverse gives size $j$ for $u^{-1}v$. The inverse's second coordinate minus $\tau h(v,v)$, divided by $u$, also has size $j$. [Reading coordinate sizes from the Heisenberg column](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l21-sizemem_vecsofsize_of_heisenbergelem) · [Coordinates of the inverse](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l211-heisenbergelem_inv) · [Lean source · Reading the sizes from the support condition](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=165#L150)

Fix $v$ and let $S$ be the set of allowed skew coordinates. For $\beta_1,\beta_2\in S$, the common quadratic term in the inverse cancels, giving $(\beta_1-\beta_2)/u\in B_{j+1}$. In the skew decomposition for differences of two points of $S\times S$, one difference is multiplied by $\tau\delta^{-1}$ of size $1$ and combined with the other. After division by $u$ the result belongs to $B_{j+3}$. The difference-set bound for the skew measure gives the fiber mass bound

$$
\operatorname{md}(u)^{1/2}\operatorname{vol}(B_{j+3})^{1/2}
\le \operatorname{md}(u)^{1/2}\Lambda^{j+2}.
$$

The substitution $v=uw$ also gives $\operatorname{md}(u)^{k+1+2(\varrho-a-1)}$. The two modulus factors combine into $\operatorname{floorModulus}(a,u)$. The inequality $\Phi\le C\Psi(w)$, the size restriction on $w$, and the bound $M$ on the integral of $\Psi$ there give the required upper bound $C\operatorname{floorModulus}(a,u)\Lambda^{j+2}M\le CK$. [Difference-set bound for the skew measure](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l176-placeskewmeasure_le_of_sub_mem) · [Lean source · Changing variables, bounding the fiber mass, and comparing constants](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=173#L159)

[Lean source](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=173#L153)

### L175 Gauge.setLIntegral_orthonormalPart_le

The Gram matrix of the floor basis is the identity on the orthonormal block. In chart coordinates $x$, the expression $F_{\mathrm{orth}}^*JF_bx$ is exactly the coordinate $w$. Apply the fiber integral bound with $G(p,w)=\mathbf 1_{B_{j+4}^{\,\iota}}(w)\phi(w)$. The pullback domain already puts $w$ in this size set, and for every $p$ the integral of $G$ is at most $K$. The resulting bound is $MK$. [Lean source · Applying the fiber estimate to the orthonormal coordinates](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=181#L175)

### L183 Gauge.measurableSet_positionsOfSize

The position set is measurable. Intersect it with the preimage of the compact coordinate set $B_1$ under the continuous map $x\mapsto (x-I)/g_0$ applied to the entries. Thus positions of the required size are measurable. Here $g_0$ is the scale unit of the level. [Lean source · Intersecting the position set with a compact size preimage](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=184#L183)

### L188 Gauge.conj_mul_inv_close_to_one

Let $h$ lie in the box, let $g_0$ be the unit of the level, and suppose the positions $x,y$ satisfy that $(x-I)/g_0,(y-I)/g_0$ both have size $1$. From $y=I+g_0((y-I)/g_0)$, the size of $y$ is $3$, so $hy$ has size at most $5$ and its inverse has size at most $9$. Meanwhile $(x-y)/g_0$ is the difference of two matrices of size $1$, so it has size at most $2$. Multiplying on the left by $h$ gives size at most $4$. Use the identity

$$
\frac{hx(hy)^{-1}-I}{g_0}
=h\frac{x-y}{g_0}(hy)^{-1}
$$

to get the final bound $4+9+1=14$. [Lean source · Sizes of a matrix product and inverse](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=192#L186)

### L196 Gauge.orbitPoint_mem_vecsOfSize

Since $\sigma g$ is near at level $b+1$, take $\xi\in Q_{b+1}$ with $k=\xi\sigma g$ in the box. On the retained floor coordinates the orbit point agrees with $\sigma^{-1}\xi^{-1}f_{b+1}=gk^{-1}f_{b+1}$, and the other coordinates are zero. The matrix $k$ has size $1$, so $k^{-1}$ has size $5$. If $g$ has size $i$, the product $gk^{-1}$ has size $i+6$. The vector $f_{b+1}$ is a basis vector, so extracting the corresponding column and discarding coordinates preserves that bound. [Lean source · Extracting a matrix column via the orbit-coordinate comparison](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=199#L194)

### L203 Gauge.exists_hasMatSize_of_isNear

Factor the near-point witness for $g$ as $s=\sigma\nu$, with $\sigma\in H_j$ and $\nu$ in the unipotent subgroup below level $j$. Put $s'=\sigma\nu\sigma^{-1}$ in that same subgroup. Then $s'(\sigma g)=sg$ is in the box. The Weyl element $w_p$ of length $j$ commutes with $\sigma$. Since $\sigma\in Q_j$, the point $w_p^{-1}(\sigma g)$ inherits the nearness of $w_p^{-1}g$ at level $j$. Apply the head size lemma to $\sigma g$ to obtain sizes $60n^2,99n^2$ for $\sigma g$ and $\sigma w_p^{-1}g$, respectively. [Head size bound](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l168-sizehasmatsize_of_ishead) · [Lean source · Factoring the witness and commuting the Weyl element](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=209#L201)

### L215 Gauge.hasMatSize_sub_one_of_floorValues

Let $j\le\varrho$, let $p,q$ be heads of length $j$ at the initial scale, and suppose $w_p^{-1}x$ and $w_q^{-1}xy$ are near at level $j$. When $j>0$ assume that a scalar of size $10n$ at the initial scale has size $1$ at the target scale after division by $g_0$. At each $a\ge j$ assume $\mathfrak g_a(x,xy)$ contains a unit $c$ whose inverse $c^{-1}$ has size $1$ at the target scale. Take $u,v\in\mathcal U$ with $A=ux$ and $B=vxy$ in the box and with $D=(B-A)/g_0$ of size $2$ at the target scale. Put $s=vu^{-1}$, in the full unipotent group. Since $s^{-1}B=Ay$,

$$
\frac{y-I}{g_0}=A^{-1}\left(D-\frac{I-s^{-1}}{g_0}B\right).
$$

To bound $(I-s^{-1})/g_0$, construct for each dual level $a$ a vector $w$ with earlier coordinates zero and current coordinate $1$, such that $w$ and $(w-sw)/g_0$ both have size at most $6$. [Lean source · Matrix identity and the conditions for back-substitution](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=223#L211)

For $a<j$, take $w=u e_a^*$, so $sw=v e_a^*$. Apply the head size bound on the dual columns to $x,xy$ respectively. By the comparison of scales, each column divided by $g_0$ has size $1$ at the target scale. Thus $w$ and $(w-sw)/g_0$ have size at most $2$. [Size of the dual columns from the head condition](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l158-sizehead_entries_mem_ofsize) · [Lean source · Using the head estimate on the earlier levels](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=229#L223)

For $a\ge j$, take the supplied unit value $c$ and its witness $w_0$. Put $r=x^{-1}w_0$ and $t=(xy)^{-1}w_0$. Both $r$ and $(r-t)/g_0$ are in the vector ball. Choose $w=c^{-1}u w_0=c^{-1}Ar$. The triangular matrix $u$ preserves the earlier zeros and the current value $c$. Multiplication by $c^{-1}$ normalizes the current coordinate to $1$. The vector $w$ has size at most $4$, and the difference is

$$
\frac{w-sw}{g_0}=c^{-1}\left(B\frac{r-t}{g_0}-Dr\right)
$$

of size at most $6$. Back-substitution across all levels therefore bounds the size of $(I-s^{-1})/g_0$ by $10+20\varrho$. Multiply by $B$ on the right, subtract from $D$, and multiply by $A^{-1}$ on the left to get $19+20\varrho\le99(\varrho+1)$. [Back-substitution bound for the inverse difference](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l115-sizehasmatsize_one_sub_inv) · [Lean source · Using the attainable values for witnesses on the later levels](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=233#L229)

[Lean source](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=233#L215)
