# Measure disintegration on Hermitian quadrics

Let $A$ be a local ring with involution $\bar x$ and Haar measure. Let $\nu$ be Haar measure on the skew elements, $\delta$ a skew unit, and choose $\tau+\bar\tau=1$. The following construction gives flat coordinates on a hyperbolic plane and proves that the fiber measures depend continuously on the level and disintegrate the ambient volume. [Mathematical proof · Applying disintegration to volume bounds on the zero quadric at finite places](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l234-integralplacequadricmeasure_cone_le)

## Normalization and basic changes of variables

### L11 TraceOne

In the ring with involution choose $\tau$ with $\tau+\bar\tau=1$. The coordinate formulas use it to choose a preimage under the trace of each self-adjoint element. [Lean source · The trace-one element and its defining equation](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=11#L10)

### L13 A trace-one element in characteristic zero

In a field of characteristic zero take $\tau=1/2$. The involution fixes rational scalars, so $\tau+\bar\tau=1$. [Lean source · Taking the rational scalar $1/2$ fixed by the involution](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L13)

### L21 Place

The local data require $A$ to be a locally compact Polish topological ring with continuous involution and additive Borel Haar measure. In addition to the trace-one element $\tau$, choose a skew unit $\delta$, a measure $\nu$ on the skew group, a continuous unit-modulus additive character $\psi$, and a measurable multiplicative modulus $\operatorname{md}$. Require that the skew-coordinate map

$$
(b,a)\longmapsto \tau\delta^{-1}b+a
$$

push $\nu\times\nu$ to ambient volume on $A$. When the determinant of a matrix $M$ is a unit, its action on vectors pushes Haar measure forward by $\operatorname{md}(\det M)^{-1}$. The modulus is invariant under negation and conjugation. Almost every scalar must be a unit, and a locally integrable $g$ must satisfy $\operatorname{md}(t)^{-1}\le|g(t)|^2$ on units $t$. Finally the Plancherel condition requires a continuous integrable nonnegative weight with value one at zero and with the integral of the absolute value of its Fourier transform bounded by $c$. [Lean source · Local topology, measure, modulus, and character conditions](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=36#L18)

### L43 skewPart

Set $\operatorname{skewPart}(x)=x-\bar x$. Its conjugate is $\bar x-x$, the additive inverse of its value, so it belongs to the skew group. [Lean source · Producing a skew element by $x-\bar x$](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=43#L42)

### L45 isClosed_skewAdjoint

The skew group is the equalizer of the continuous maps $x\mapsto\bar x$ and $x\mapsto-x$. It is closed because the ambient space is Hausdorff. [Lean source · Closedness of the equalizer](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=46#L45)

### L48 Polish structure of the skew group

The skew group is a closed subspace of a Polish space and hence is Polish in the induced topology. [Lean source · Polish structure inherited by a closed subspace](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L48)

### L50 Local compactness of the skew group

Intersect a compact neighborhood of a point in the ambient space with the closed skew group. This is a compact neighborhood in the subgroup, proving local compactness. [Lean source · Local compactness inherited by a closed subspace](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=51#L50)

### L58 measurableEmbedding_units_val

Give the unit group the topology on an element and its inverse. It is the closed subspace of $A\times A$ where their product is one. The projection to the underlying element in $A$ is continuous and injective. Both spaces are standard Borel, so the projection is a measurable embedding. [Lean source · Measurable embedding of units from a continuous injection](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=59#L58)

### L61 measurable_inverse

The set of units is the image of that measurable embedding. Inversion there is continuous in the unit-group topology. The total inverse takes the value zero on the complement, so it is measurable. [Lean source · Measurable extension of inversion from the units](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=62#L61)

### L64 lintegral_eq_mul_lintegral_map

If $f_*\zeta=c^{-1}\zeta$ and $c$ is finite and positive, then for any nonnegative $g$, $\int g\,d(f_*\zeta)=c^{-1}\int g\,d\zeta$. Multiply back by $c$ to obtain the change-of-variables identity. [Lean source · Restoring the finite positive measure factor](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=65#L64)

### L67 lintegral_congr_of_ae_imp

If $P$ holds almost everywhere and $P$ implies $f=g$, the two functions agree almost everywhere. The nonnegative integral depends only on the almost-everywhere class, so their integrals agree. [Lean source · Using almost-everywhere equality in a nonnegative integral](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=68#L67)

### L70 lintegral_le_of_ae_imp

If $P$ holds almost everywhere and implies $f\le g$, almost-everywhere monotonicity of the nonnegative integral gives $\int^- f\le\int^-g$. [Lean source · Monotonicity of the nonnegative integral](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=71#L70)

### L77 continuous_lintegral_and_lt_top

Let $F(x,y)$ be jointly continuous, finite and nonnegative, and zero when $y$ is outside the fixed compact set $K$. For fixed $x$, $F(x,\cdot)$ is bounded on $K$, and $K$ has finite measure. Its integral is therefore finite. At a base point $x_0$, joint continuity and compactness of $K$ make $F(x,y)$ converge uniformly in $y\in K$ to $F(x_0,y)$ as $x$ tends to $x_0$. Multiplying the uniform difference by the finite $\zeta(K)$ controls the integral difference, giving continuity. [Lean source · Continuity of integrals with fixed compact support](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=82#L74)

### L86 measurePreserving_sumElim

Concatenating the two finite vectors on the disjoint union of their indices permutes independent coordinates. Each coordinate retains the same Haar measure in the finite product, so concatenation preserves measure. [Lean source · Product measure equivalence on disjoint index sets](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=87#L84)

### L89 measurable_sumElim_pair

The preceding concatenation preserves measure, and in particular is measurable. [Lean source · Measurability from preservation of measure](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=90#L89)

### L92 measurePreserving_pair_sumElim

Identify the two scalars with a two-coordinate vector and prepend it to the remaining vector. This composes reassociation of products, the two-coordinate identification, and concatenation. Each preserves the product measure. [Lean source · Composing the three measure-preserving coordinate maps](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=94#L92)

### L98 planeSumGram

Adjoin a hyperbolic plane before the given form $T$. The new Gram matrix is $\operatorname{diag}(\begin{pmatrix}0&1\\1&0\end{pmatrix},T)$. [Lean source · Adding the hyperbolic block to the form](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=98#L96)

### L100 Borel structure of the unitary group

The unitary group embeds into the matrix unit group by its matrix condition. Use the corresponding subspace topology and Borel measurable structure, giving the Borel instance. [Lean source · The induced Borel structure on the unitary group](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L100)

### L106 σ-finiteness of Haar measure on the skew group

The skew group is locally compact and second countable, so it is a countable union of compact sets. Haar measure is finite on compact sets, hence $\sigma$-finite. [Lean source · σ-finiteness of Haar measure on the skew group](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L106)

## Flat coordinates and scaling of skew Haar measure

### L118 Place.flatChart

For a skew element $b$ set $\Gamma=\delta^{-1}b$, which is self-adjoint. For scalar $t$, vector $w$, and skew element $a$ define $q_T(w)=w^*Tw$. The coordinates on the added hyperbolic plane and the remaining space are

$$
\Phi_b(t,w,a)=
\bigl(\bar t^{-1}\tau(\Gamma-q_T(w))+ta,\ t,\ w\bigr).
$$

These are the flat coordinates for invertible $t$. The source uses the total scalar inverse to define this map on the entire parameter space. [Lean source · Solving the quadratic level condition for the first coordinate](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=119#L116)

### L123 Place.quadricMeasure

Multiply the ambient product Haar measure of $(t,w)$ by the skew Haar measure of $a$, then push forward along $\Phi_b$. This gives the measure on the fiber for skew parameter $b$. [Lean source · Pushing the free-coordinate measure onto the flat quadric](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=123#L121)

### L127 Place.IsDisintegration

A family $\lambda_b$ disintegrates measure along $q(v)=v^*Jv$ when, for each continuous compactly supported nonnegative $f$, $b\mapsto\int f\,d\lambda_b$ is finite and continuous, and for every nonnegative measurable $F$,

$$
\int F(q(v),v)\,d\mu(v)
=\int\!\int F(\delta^{-1}b,v)\,d\lambda_b(v)\,d\nu(b).
$$

[Lean source · Continuity on test functions and the disintegration identity](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=131#L125)

### L133 Place.measurePreserving_mulVec

If $\overline{\det T}\det T=1$, then $\det T$ is a unit. Multiplicativity and conjugation invariance of the modulus give $\operatorname{md}(\det T)^2=1$, so $\operatorname{md}(\det T)=1$. The matrix Haar formula makes multiplication by $T$ measure preserving. [Lean source · Eliminating the Haar factor by the unit-norm determinant](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=135#L133)

### L139 Place.md_inv

For a unit $u$, multiplicativity gives $\operatorname{md}(u)\operatorname{md}(u^{-1})=1$, so the two moduli are reciprocals. [Lean source · The modulus of the inverse of a unit](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L139)

### L141 Place.md_ne_zero_and_ne_top

The value $\operatorname{md}(u)$ is a multiplicative unit of the extended nonnegative reals, so it is finite and strictly positive. [Lean source · Bounds from invertibility of the extended nonnegative real modulus](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L141)

### L143 Place.map_mul_volume

Regard a scalar as a one-dimensional vector. Multiplication by $u$ corresponds to the matrix $[u]$ of determinant $u$, so the Haar pushforward factor is $\operatorname{md}(u)^{-1}$. [Lean source · The matrix Haar formula in one dimension](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=146#L143)

### L148 Place.star_skewUnit_inv

Inverting $\bar\delta=-\delta$ gives $\overline{\delta^{-1}}=(-\delta)^{-1}=-\delta^{-1}$. [Lean source · Inverting the conjugation equation for a skew unit](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=149#L148)

### L153 Place.map_skewMeasure_mul_unit

Let $u$ be a self-adjoint unit. Multiplication by $u$ preserves the skew group and sends $\nu$ to a positive multiple $c_u\nu$. The skew decomposition $(b,a)\mapsto\tau\delta^{-1}b+a$ commutes with simultaneous multiplication by $u$ and sends $\nu\times\nu$ to Haar measure on $A$. Thus ambient multiplication by $u$ has factor both $c_u^2$ and $\operatorname{md}(u)^{-1}$. Take the positive square root to obtain $c_u=\operatorname{md}(u)^{-1/2}$. The skew projection used here is multiplication by $u$ because for a skew element $b$, $\tau ub-\overline{\tau ub}=(\tau+\bar\tau)ub=ub$. [Lean source · Recovering a skew factor from the product of two equal scaling factors](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=160#L151)

### L162 Place.measurable_flatChart

The coordinates are compositions of projections, conjugation, total inversion, addition, and multiplication. Inversion is measurable by L61. The other operations are continuous, so the flat-coordinate map is measurable. [Lean source · Measurability of the flat-coordinate map](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=163#L162)

### L166 Place.skewUnitMul

If $\Gamma=\bar\Gamma$, then $\overline{\delta\Gamma}=-\delta\Gamma$, so $\delta\Gamma$ supplies the corresponding skew parameter. [Lean source · The skew unit sends self-adjoint elements to skew elements](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=168#L165)

### L170 Place.form_flatChart

Suppose $T=T^*$ and $t$ is a unit. Write $\xi$ for the first flat coordinate. Then

$$
\bar t\,\xi=\tau(\Gamma-q_T(w))+\bar t t a.
$$

When this is added to its conjugate, the skew term $a$ cancels and $\tau+\bar\tau=1$ makes the result $\Gamma-q_T(w)$. Adding the remaining form $q_T(w)$ makes the full quadratic value $\Gamma=\delta^{-1}b$. [Lean source · Substitution of the flat coordinates in the hyperbolic quadratic form](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=172#L170)

### L176 Place.skewMeasure_le_of_sub_mem

Let $S$ be a set of skew elements. Assume that all differences in $S\times S$ belong to $C$ after skew decomposition followed by multiplication by $u$. If $S$ is nonempty, fix a point of $S\times S$ and translate. This puts $S\times S$ in a translate of the inverse image of $C$ under the composite map. Hence

$$
\nu(S)^2\le \operatorname{md}(u)^{-1}\operatorname{vol}(C)\le x^2.
$$

The first step uses the measure-preserving skew decomposition and the Haar scaling for multiplication by $u$. Taking the nonnegative square root gives $\nu(S)\le x$. The empty set also satisfies the bound. [Lean source · Bounding skew measure by containment of the difference set](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=180#L174)

## Uniqueness and existence of disintegration

### L182 Place.IsDisintegration.finite_on_compacts

For a compact set $K$, take a nonnegative continuous compactly supported $f$ with value at least one on $K$. The continuity condition on test integrals gives finiteness of $\int f\,d\lambda_b$, so $\lambda_b(K)$ is finite. [Lean source · Bounding compact-set measure by a test function](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=185#L182)

### L189 Place.IsDisintegration.unique

Suppose $\lambda_b,\lambda'_b$ disintegrate the same measure. Fix a continuous compactly supported nonnegative $f$ and write $I(b)=\int f\,d\lambda_b$ and $I'(b)=\int f\,d\lambda'_b$. For a measurable parameter set $C$, use its measurable image from the skew group into $A$. Applying the disintegration identity to $F(q,v)=1_C(\delta q)f(v)$ gives $\int_C I\,d\nu=\int_C I'\,d\nu$. Since $\nu$ is $\sigma$-finite Haar measure, $I=I'$ almost everywhere. Both sides are continuous, and $\nu$ is positive on nonempty open sets, so the equality holds everywhere. The measures $\lambda_b,\lambda'_b$ are finite on compact sets and are determined by integrals of nonnegative continuous compactly supported functions. Thus $\lambda_b=\lambda'_b$ for every $b$. [Lean source · Uniqueness from equality almost everywhere, then continuity and test integrals](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=197#L187)

### L199 Place.IsDisintegration.map

Suppose $M$ has a left inverse $L$ and $M^*JM=T$. Then $v\mapsto Mv$ is a closed embedding with inverse $L$ on its image and satisfies $(Mv)^*J(Mv)=v^*Tv$. Pullback of a continuous compactly supported test function along a closed embedding is still continuous and compactly supported. The pushed-forward measures therefore retain finiteness and parameter continuity of test integrals. Substitute $Mv$ in the original disintegration formula and use equality of quadratic values to obtain the pushed-forward identity. [Lean source · Pushing the two disintegration conditions along the closed matrix embedding](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=206#L199)

### L210 Place.isDisintegration_quadricMeasure

Let $T$ be Hermitian. Set $q_T(w)=w^*Tw$ and $\lambda_b=(\Phi_b)_*(dt\,dw\,d\nu(a))$. It remains to check continuity of the fiber test integrals and the disintegration identity. [Lean source · The two conditions for the family of flat fiber measures](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=214#L208)

**Compact support for fixed $t,w$.** Given continuous compactly supported nonnegative $f$, let $K$ be its support. Fix a unit $t$ and vector $w$. When $\Phi_b(t,w,a)=(\xi,t,w)\in K$,

$$
a=\operatorname{skewPart}(\bar\tau\,t^{-1}\xi).
$$

This follows because $t^{-1}\xi=\tau(t\bar t)^{-1}(\Gamma-q_T(w))+a$. Multiplication by $\bar\tau$ makes the first term self-adjoint, and the second term has skew part $a$ because the trace of the trace-one element is one. Thus $a$ lies in a fixed compact continuous image of the first-coordinate projection of $K$, independent of $b$. The integral $\int f(\Phi_b(t,w,a))\,d\nu(a)$ is therefore continuous in $b$. [Lean source · Recovering $a$ from the skew part of the first coordinate](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=227#L222)

**An integrable bound for the outer integral.** Let $K_0$ be the first-coordinate projection of $K$. For two skew coordinates giving points in $K$, the difference of those coordinates after multiplying by $t$ belongs to $K_0-K_0$. Apply L176 to the skew set with compact $C=\tau\delta^{-1}(K_0-K_0)+(K_0-K_0)$ to bound its skew measure by $\sqrt{\operatorname{vol}(C)/\operatorname{md}(t)}$. The local hypothesis bounds this by $\sqrt{\operatorname{vol}(C)}|g(t)|$ with $g$ locally integrable. Also $t,w$ must lie in the respective compact projections of $K$. The inner integral therefore has an integrable bound independent of $b$. Almost every $t$ is a unit, so dominated convergence gives finiteness and continuity of $\int f\,d\lambda_b$. [Lean source · Domination by the compact difference-set bound and the local modulus bound](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=232#L215)

**Disintegration of the full integral.** For fixed invertible $t$ and vector $w$ put $b'=(t\bar t)^{-1}b$. The first flat coordinate is

$$
\xi=t(\tau\delta^{-1}b'+a)-\bar t^{-1}\tau q_T(w).
$$

The map $b\mapsto b'$ has skew Haar pushforward factor $\operatorname{md}(t)$. Skew decomposition of $(b',a)$ produces Haar measure on $A$. Multiplication by $t$ then has pushforward factor $\operatorname{md}(t)^{-1}$. The two factors cancel, and the final translation preserves measure. Thus $(b,a)\mapsto\xi$ sends the product of skew measures to ambient Haar measure in $\xi$. By L170 the quadratic value is $\delta^{-1}b$. Integrating over $t,w$ and omitting the null set of nonunit $t$ gives the disintegration identity. [Lean source · Disintegration by skew coordinates and cancellation of the Haar factors](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=242#L233)

[Lean source](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=242#L210)
