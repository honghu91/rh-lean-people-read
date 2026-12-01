# Homogeneous coordinates and their algebraic relations

### L18 CutsOutLocus.IsHomogSolution

Given coordinate families $g$ and $v$ in two $k$-algebras, consider every homogeneous polynomial $F$ over $k$ in every degree. If vanishing of $F$ on $g$ always implies vanishing on $v$, then $v$ satisfies the homogeneous relations of $g$. This is `IsHomogSolution k g v`. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=19#L18)

### L23 CutsOutLocus.evalForms

For each $j$, evaluate the homogeneous linear polynomial $\Lambda_j$ on the coordinate family $v$ and collect these values in a vector. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source#L23)

### L25 CutsOutLocus.aeval_smul_of_isHomogeneous

A monomial of homogeneous degree $n$ has exactly $n$ variable factors, counted with multiplicity. Multiplying every coordinate by $u$ introduces a factor $u^n$ in every monomial. Factor it out of the sum, as in eval₂_mul_of_isHomogeneous. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=26#L25)

### L28 CutsOutLocus.IsHomogSolution.of_ker

Suppose a homogeneous polynomial $F$ vanishes at $g$. Evaluation commutes with algebra homomorphisms, so $F(\phi\circ v)=0$ means $\phi(F(v))=0$. Kernel containment gives $\psi(F(v))=0$, or $F(\psi\circ v)=0$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=30#L28)

### L32 CutsOutLocus.IsHomogSolution.map

In of_ker take the first map to be the identity homomorphism. Every homomorphism sends zero to zero, giving the required kernel containment. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=33#L32)

### L35 CutsOutLocus.IsHomogSolution.smul

The lemma IsHomogSolution.map first shows that $\phi\circ v$ satisfies the homogeneous equations. Scaling a degree-$n$ equation multiplies its value by $u^n$, preserving zero. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=36#L35)

### L38 CutsOutLocus.evalForms_map

Apply comp_aeval_apply to each $\Lambda_j$. This moves the algebra homomorphism past evaluation and gives the vector identity. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=39#L38)

### L41 CutsOutLocus.evalForms_smul

Each $\Lambda_j$ is homogeneous of degree one, so aeval_smul_of_isHomogeneous gives scaling factor $u^1=u$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=42#L41)

### L44 CutsOutLocus.IsHomogSolution.aeval_eq_zero_of_transcendental

Decompose $F$ as the finite sum of homogeneous components $\sum_n F_n$. By homogeneous scaling, $F(tg)$ is the value at $t$ of the polynomial with $n$th coefficient $F_n(g)$. Since $t$ is transcendental over $B$, vanishing at $t$ forces each coefficient to be zero. By h each $F_n$ then also vanishes on $v$. Summing gives $F(v)=0$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=51#L44)

### L53 CutsOutLocus.IsHomogSolution.refl

For a coordinate family compared with itself, every homogeneous implication has the form “if $F(v)=0$, then $F(v)=0$.” [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source#L53)

### L55 CutsOutLocus.isIntegralElem_of_valuationSubring

Use $f$ to give $L$ its $A$-algebra structure. The integral closure of $A$ in $L$ is the intersection of the valuation subrings containing the image of $A$, by eq_iInf_of_isIntegrallyClosedIn. The hypothesis puts $x$ in every such subring and hence in the integral closure. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=58#L55)

### L63 CutsOutLocus.IsNoetherNormalization

The first condition says the formal variables satisfy every homogeneous relation of $\Lambda(g)$. Thus those relations can only be zero polynomials. For the second condition, take a map $\phi$ from a $k$-algebra to a field. If all values $\Lambda_j(v)$ of a homogeneous solution $v$ have given preimages $p_j$, then every coordinate $v_i$ is integral over the image of $\phi$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=65#L63)

### L69 CutsOutLocus.exists_algHom_comp_eq_of_integral

The kernel $\ker\psi$ is prime. Since $\phi$ is integral and $\ker\phi\subseteq\ker\psi$, lying over gives a prime $\mathfrak q$ of $C$ above $\ker\psi$. The domain $C/\mathfrak q$ is integral over $A/\ker\psi$, and $\psi$ embeds the latter into $L$. Because $L$ is algebraically closed, IsAlgClosed.lift extends this embedding to $C/\mathfrak q$. Compose with the quotient map to obtain $\chi$, whose restriction to $A$ is $\psi$ by construction. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=76#L69)

### L84 CutsOutLocus.exists_galois_hull

Put $K=\operatorname{Frac}A$. The elements $g_i$ are integral over $A$, hence algebraic over $K$. The family of $g_i$ is finite and the characteristic is zero, so choose a finite Galois extension $N/K$ inside $L$ containing them. Let $B$ be the integral closure of $A$ in $N$. Finiteness of integral closure in this finite extension of the fraction field of a normal Noetherian domain makes $B$ a finite $A$-module. The fraction field of $B$ is $N$. Restriction identifies $\operatorname{Gal}(N/K)$ with $\operatorname{Gal}(B/A)$. Any element of $B$ fixed by all these automorphisms is in $K$ and integral over $A$, hence in $A$ by integral closedness. Conversely, the automorphisms fix $A$. Take the inclusions $B\subset N\subset L$ and the lifts of the $g_i$ in $B$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=93#L84)

### L98 CutsOutLocus.exists_isNoetherNormalization

**Choosing the linear forms.** Start with all coordinate variables. Their only common zero among the homogeneous solutions is zero. Induct on the number of forms with this property. Having zero forms contradicts the nonzero solution $g$. If the values of the forms on $g$ satisfy a nonzero homogeneous relation $f$, then because $k$ has characteristic zero and is infinite, choose a vector $a$ with $a_0f(a)\ne0$. Replace the other forms by $\Lambda_i-a_i a_0^{-1}\Lambda_0$. If a homogeneous solution annihilates the new forms, its vector of values on the original forms is $\lambda a$. Composition of $f$ with the original forms is a homogeneous relation of $g$, hence the solution gives $0=f(\lambda a)=\lambda^{\deg f}f(a)$. The original vector of values is therefore zero, as is the solution. The induction hypothesis applies. If there is no nonzero homogeneous relation, the current forms satisfy the first condition, with $\Lambda_0(g)\ne0$ by testing the first variable. Scaling $g$ by a unit multiplies each homogeneous evaluation by a unit power, preserving the equations.
 
**Integrality.** Let $v$ be a field-valued solution with each $\Lambda_j(v)$ in the image of $\phi$. Take any valuation subring $V$ containing that image. If a coordinate has value greater than $1$, choose a coordinate $v_i$ of largest value. Divide the vector by $v_i$. All its coordinates are then in $V$ and the $i$th is $1$. Homogeneous scaling and compatibility of evaluation with maps show that reduction to the residue field still satisfies the homogeneous equations of $g$. Each linear form value belongs to the maximal ideal after division by $v_i$, so every form vanishes on the reduction. The common-zero property forces the reduced vector to be zero, contradicting the $i$th entry $1$. Thus each $v_i$ belongs to every such $V$. The valuation-subring criterion gives integrality. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=125#L98)

### L130 CutsOutLocus.IsNoetherNormalization.exists_galois_closure

**Construction.** In the algebraic closure $\Omega$ of $L(t)$ use the transcendental element $t$. Send $X_j\mapsto\Lambda_j(tg)$ to map $A=k[X_0,\dots,X_d]$ into $\Omega$. Any relation separates by degree, by transcendence, into homogeneous relations on $\Lambda(g)$. The first normalization condition forces all components to be zero, proving injectivity. By the second condition the coordinates of $tg$ are integral over $A$. Apply exists_galois_hull to get a finite $A$-algebra $B\subset\Omega$ and coordinates $x$ in it with image $tg$. Put $G=\operatorname{Gal}(B/A)$ and $b_\sigma=\sigma(x)$. The automorphisms fix $A$, so every $b_\sigma$ has linear form values $X_j$ and satisfies the homogeneous equations of $g$.
 
**Geometric points.** In $\Omega$ first divide the coordinates of each $b_\sigma$ by $t$. The vectors remain homogeneous solutions and their linear form values equal $\Lambda(g)$, so by normalization they are integral over $L$. The element $t$ is still transcendental over the algebraic closure of $L$ inside the larger field. Substitute the normalized coordinates times $t$ into any polynomial relation among all coordinates of the $b_\sigma$. Separating by degree shows that its homogeneous components are relations individually. Thus $u\phi(b_\sigma)$ satisfies every relation, including when $u=0$. Since $X_j=\Lambda_j(b_1)$ and $B$ is integral over $A$, $B$ is integral over the coordinate algebra as well. Apply exists_algHom_comp_eq_of_integral to extend the coordinate map to $\chi:B\to K$, with $\chi(b_\sigma)=u\phi(b_\sigma)$. The assumed relation of the linear form values makes $\psi$ and $\chi$ agree on $A$.
 
For $a\in B$, the invariant ring is $A$. Hence the coefficients of $\prod_{\tau\in G}(T-\tau(a))$ lie in $A$. Substituting $\psi(a)$ gives zero under the common map on $A$. Thus for every $a$ there is a $\tau$ with $\psi(a)=\chi(\tau a)$. The equalizers are finitely many $k$-linear subspaces whose union covers $B$. Since $k$ is infinite, Subspace.exists_eq_top_of_iUnion_eq_univ makes one equalizer the whole space. Use its $\tau$ for all $b_\sigma$ to get $\psi(b_\sigma)=u\phi(b_{\tau\sigma})$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=169#L130)

### L180 IsUnimodCoords

Require that $v$ be homogeneous coordinates for the specified line bundle and that at least one $v_i$ be a unit. The unit coordinate gives a chart on which to normalize. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source#L180)

### L183 IsUnimodCoords.exists_chart_coords

The coordinate open cover for the line bundle puts $x$ in one of these charts. By exists_chart_le, choose an étale chart contained in that open subfunctor and mapping its point to $x$ by some $\kappa$. The transition coordinates at the chart point normalized by the chosen index are the required homogeneous coordinates. The normalized entry is a unit. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=188#L183)

### L193 IsUnimodCoords.exists_unit_smul_eq

Choose an index where $v_i$ is a unit. The homogeneous coordinate condition for $v$ puts the point in chart $i$. For coordinates $w$ of the same point, $w_i$ is also a unit on that chart. For each $j$ the identity $w_j/w_i=v_j/v_i$ expresses the same transition function. Thus the unit $u=w_iv_i^{-1}$ gives $uv=w$ coordinatewise. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=195#L193)

### L201 IsUnimodCoords.map_unit_smul

Choose the chart of a unit coordinate of $v$. Base change along $\phi$ preserves the homogeneous coordinate transition relations and the unit coordinate. Scaling by the unit $u$ preserves the chart and ratios, giving the stated coordinates. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=203#L201)

### L205 IsUnimodCoords.comp

Use map_unit_smul with target unit $1$, so the scaling is the identity. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=206#L205)

### L208 IsUnimodCoords.ext

Choose a unit index of $v$. Both points lie on that projective chart with equal coordinate ratios. For the projective embedding, eq_of_isHomogCoords gives equality of the underlying morphisms. Apply OverMorphism.ext to conclude equality of points. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=210#L208)

### L216 IsUnimodCoords.exists_descend_of_injective

From $g=g_i\phi(v)$ and the presence of a unit coordinate of $g$, the factor $g_i$ is a unit. Comparing coordinate $i$ gives $\phi(v_i)=1$, so injectivity gives $v_i=1$. Thus $v$ defines a projective point over $A$. After base change along $\phi$, its coordinates are proportional to those of the projective image of $\xi$, so these points are equal. It therefore factors through the closed embedding after base change. The factorization criterion is vanishing of evaluation on the defining ideal. This holds after applying $\phi$, so injectivity of $\phi$ makes it hold over $A$. Thus the projective point with coordinates $v$ comes from an $x$ on $Y$. By the coordinate equality criterion, the image of $x$ along $\phi$ is $\xi$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=226#L216)

### L228 IsUnimodCoords.exists_universal_chart

If $g_i=0$, the homogeneous equation $X_i$ would force $v_i=0$, so $g_i\ne0$. Let $D$ be the quotient of the polynomial ring by the kernel of evaluation at $g/g_i$. Write $j:D\hookrightarrow F$ for the induced embedding. The normalized coordinates $[X_j]$ give $g$ upon multiplication by $g_i$. By exists_descend_of_injective, descend $\xi$ to a point $y$ over $D$ with these coordinates. For each $d\in D$, choose a polynomial representative and homogenize it with $X_i$ to obtain $G(d)$. On coordinate $i$ equal to $1$ it has the same value as the representative.
 
Now take a homogeneous solution $w$ with unit coordinate $w_i$ and evaluate after normalization. A polynomial vanishing at $g/g_i$ homogenizes to a polynomial vanishing at $g$, hence also at $w$. Undoing the normalization only multiplies by a unit power. Evaluation descends to $\phi:D\to C$, with $\phi(d)$ associated to $G(d)(w)$. The coordinates of $y$ after $\phi$ are $w/w_i$. Multiply by the unit $w_i$ to obtain the required $w$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=242#L228)

### L244 IsUnimodCoords.exists_function_const

For any valuation subring of $F$ containing the image of $k$, take a coordinate of $g$ of maximal valuation. Divide $g$ by that nonzero coordinate. All rescaled coordinates lie in the valuation subring, and exists_descend_of_injective descends $\xi$ to it. By naturality of $f$, the value $f(\xi)$ lies in the same subring. The valuation criterion and algebraic closedness of $k$ give some $c\in k$ whose image is this value. Now use exists_universal_chart at any unit coordinate. Its ring injects into $F$, so the value of $f$ on the universal point is already the image of $c$. For any other homogeneous solution with its associated point, use the map supplied by the universal chart and uniqueness of the point with those coordinates. Base change gives $f(x)=c$, interpreting the right side in the coefficient ring of the point. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=255#L244)

### L257 IsUnimodCoords.exists_mem_open_of_isUnit

Choose a unit coordinate $i$ of $g$ and use exists_universal_chart. The basic-open neighborhood lemma gives an element $d$ on the universal chart whose image at $\xi$ is a unit and for which invertibility of $d$ at a chart point guarantees membership in $V$. Put $b=G(d)X_i$. Since associated elements have the same unit condition and $g_i\ne0$, we have $b(g)\ne0$. For a homogeneous solution $w$, if $b(w)$ is a unit then both $w_i$ and $G(d)(w)$ are units. The universal chart applies and $d$ specializes to a unit. Hence the point with coordinates $w$ belongs to $V$. [Lean source](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=262#L257)
