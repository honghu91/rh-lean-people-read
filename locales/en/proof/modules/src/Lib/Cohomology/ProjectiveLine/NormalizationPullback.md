# The projective-line formula, standard étale charts, and finite pullback

### L46 TotalH.bijective_of_two_triangles

Bijectivity of $db$ makes $b$ injective and $d$ surjective. If $cf(x)=0$, exactness of the first triangle gives $f(x)=b(w)$. Apply $d$ to get $db(w)=0$, so $w=0$. The second triangle gives $x\in\operatorname{im} e$. Since $d$ is surjective and $ed=0$, we have $e=0$ and thus $x=0$.
 
For $v\in B$, $ba(v)=0$ and injectivity of $b$ give $a(v)=0$. Choose $r\in I$ with $c(r)=v$. Take $w$ with $db(w)=d(r)$. Then $r-b(w)$ lies in $\ker d=\operatorname{im} f$ and still maps under $c$ to $v$ by $cb=0$. Thus $cf$ is surjective. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=52#L46)

### L61 toda_squares

Form the pushout $P$ of $\delta'\colon W'\to W'$ along $i\colon W'\to W$. The commuting equation $w$ gives $D\colon P\to W$ by $i,\delta$ on its two branches. Set $K=\ker D$ and $J=\operatorname{coim}D$, and let $B$ be the cokernel of the inclusion $J\to W$. These give the short exact sequences $S_0=(J\to W\to B)$ and $T_0=(K\to P\to J)$. Take $\omega$ as the Yoneda composition of their extension classes. Take $y$ as the factorization of $z$ into $K$ through $W\to P$, since composing $z$ with $\delta$ gives zero.
 
The pair $(\alpha_1,0)$ gives $P\to S_1$ by the pushout. Compatibility follows from injectivity of $S.f$ and the equations $e_1,e_2,w$. After composing with $S.f$ the map is $P\to J\to W\xrightarrow f S_2$, so it factors uniquely through the coimage as $J\to S_1$. The map $f$ now gives the short exact sequence morphism $S_0\to S$ with cokernel component $j$. By $e_3$ the pair $(\alpha,\kappa\mathbin{\gg}T.f)$ gives $P\to T_2$. Following it by $T.g$ agrees with passing through $J$ and the map $J\to S_1$ just constructed followed by $n$. On the two pushout branches this follows from $n_1$ and $T.f\mathbin{\gg}T.g=0$. Hence restriction to $K$ factors through $T_1\to T_2$ as $u\colon K\to T_1$, giving $T_0\to T$. Injectivity of $T.f$ gives $u\circ y=\kappa\circ z$.
 
If $g$ kills $i$ and $\delta$ it kills $D$ and descends to $B\to Q$. After composing with $r$ this agrees on $W$ with the composite through $B\xrightarrow j S_3\xrightarrow s R$ by hypothesis. Surjectivity of the cokernel map gives agreement on $B$.
 
Apply the exact functor $\Phi$. If Ext from $\Phi(\operatorname{coker}i)$ vanishes in each degree, pullback along $i$ is bijective on total Ext. The pushout arrow $W'\to P$ is injective with cokernel isomorphic to that of $i$, so its pullback is bijective as well. Following it by $D$ gives $i$, so pullback along $D$ is also bijective. Apply L46 to the two exact Ext triangles for $S_0,T_0$. The composite of the middle arrows is pullback along $D$. The opposite composite is composition with $\omega$, so that composite is bijective. Naturality for the two short exact sequence morphisms gives $j^*(\eta m)=\omega^*(u^*m)$ with all arrows and classes taken after $\Phi$. If the left side is also $\omega^*s$, injectivity gives $u^*m=s$. Pull back along $\tau$ followed by $\Phi(y)$ and use $u\circ y=\kappa\circ z$ to conclude. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=90#L61)

### L95 TorsionCoeff.sliceEquiv_mulClass

The map sliceEquiv restricts to the category of elements of the points and then precomposes along the tautological section. Multiplication by a class commutes with restriction, and map_restrictAlong_etaClass gives the restriction of $\eta$. By mulClass_eq_comp_etaAt, pullback along the tautological section is composition of the restriction of $v$ with cupClass. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=98#L95)

### L103 etaAt_swap

Write $o(q,r)=q^*x\cdot\eta_r$. By exists_etaClass_supported_diagonal there is a compatible ideal family whose zero locus satisfies $q=r$ and a class supported on it lifting $\eta_q+\eta_r$. The two tensor-point maps agree on the zero locus. By mulClass_congr_of_eq_on_zeros they give the same product with the supported class. Expanding by mulClass_eq_comp_etaAt gives
$o(q,q)+o(q,r)=o(r,q)+o(r,r)$。
 
Take $r$ as the base point. The pullback of $x$ there vanishes by hypothesis, and multiplication by $\eta$ for the base point is zero by comp_etaAt_basePt. Thus $o(q,q)=0$. For arbitrary $q,r$ cancel the diagonal terms to obtain the exchange identity. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=110#L103)

### L115 line_formula_of_mulClass_injective

Let $L$ be multiplication by $\eta$ for flat $S$, and $r$ the pullback at the base point. By comp_etaAt_basePt and mulClass_eq_comp_etaAt, $rL=0$. A section of $r$ is pullback along $S\otimes\mathbb Z[\mathbb P^1]\to S$. In terms of sliceEquiv this restricts to the category of elements and applies the inverse of sliceEquiv. The base-point lift followed by the projection is the identity, giving the section law.
 
Suppose $r(x)=0$. The tautological sections in the two successive categories of elements of projective-line points give two projective points. Apply L103 to exchange them for the restriction of $x$, whose pullback at the base point is still zero. Rewrite the identity through sliceEquiv using L95, naturality of restriction, and associativity. This is the premise for $s$, giving $x\in\operatorname{im} L$. With injectivity of $L$ this gives a split short exact sequence with arrows $L,r$. By splitSurjectiveEquiv, the degree-zero contribution along the section plus the degree-two contribution along $L$ is a bijection. Identify a finitely supported family on two indices with a pair of coefficients and apply sliceEquiv. By L95, the degree-two term becomes multiplication by cupClass and the degree-zero term is the restricted identity class. This is the Leray–Hirsch map for $\Theta$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=135#L115)

### L143 hasLineFormula_tiltTheory

Let $\Theta$ be tiltTheory. By exists_tilt_lift_of_character lift the chosen cyclotomic root system to a character $\chi$ on the tilt. For a projective point represented by $(u,v)$, take the unit $\varepsilon$ for which $(1+uv,v)$ is $\varepsilon$ times the chosen representative row. Let $F_c(u,v)$ be the element of the row cocycle extension with $\varepsilon$ and that point generator as coordinates. By add_rowUnit_eq these elements are natural on arrows. Let $\rho_c$ take the untilt and then include into the generic fiber ring. The lemma untilt_tiltMap gives its naturality and its values on the base.
 
In L61, take $i$ to be gluing of the two perfect disks and $\delta',\delta$ to be $1-\mathrm{twist}$ for the twist by $\chi$ on the torus and disks. The compatibility is oneSub_comp_gluing. Take $z$ as the origin in the true disk. Twisting fixes it, so $\delta z=0$. Use the projective row cocycle extension and the Kummer sequence for the short exact sequences, with $n$ the identity. On a disk generator, $f$ is $F_c(0,0)$ minus the disk point's $F_c$. The two chart rows are $(\rho_c(T),1)$ and $(1,\rho_c(T))$. On the torus branch $\alpha$ sends $t$ to the Kummer middle term character $r\mapsto\rho_c(t(T^r))$ and on the point branch it is zero. The map $\alpha_1$ is its evaluation at $1$. Take $\kappa$ to be the Tate generator on the true disk and zero on the other.
 
Check the identities of L61 on generators. On the torus the rows $(a,1)$ and $(1,a^{-1})$ differ by the unit $a$, so the difference of $F_c$ after gluing is the Kummer evaluation included in the row extension. The point branch gives zero at the disk origin. At a disk coordinate the twist multiplies by the untilt of $\chi(\pm1)$, which is $1$, so $\delta$ followed by $f$ is zero. On the torus the change in the character is the base cyclotomic character. With the sign of the gluing difference this gives the image of $i$ followed by $\kappa$ in the Kummer middle term. Thus the degree-two class in L61 is $\eta$, and $\kappa z$ is the Tate generator.
 
By lerayHirsch_bijective_of_repr it suffices to check L115 for the free abelianization $S$ of a representable. By isCohomEquiv_gluing_tilt and subsingleton_coker_gluing, the cokernel of gluing tensored with $S$ is acyclic for $\Theta$, so apply the exact tensor functor with $S$ in L61. If $v\cdot\eta=0$, take $m$ by tensoring $v$ with the Tate module and composing with the Tate action. In L61 use zero for the right-hand witness. It gives zero pullback of $m$ along $\kappa z$. The lemma tateGen_comp_tateAction identifies this pullback with $v$, proving injectivity.
 
If $x$ satisfies the product identity in L115, use surjectivity of composition with $\omega$ from L61 to write $j^*x$ as $\omega^*w$ and take $y^*w$ as a candidate preimage. Restrict along the category-of-elements projection and apply L61 again. Interchanging the tensor factors and sliceEquiv identify the needed acyclicity with that of the gluing cokernel. The product identity in L115, L95, and compatibility of restriction with $\eta$ turn $j^*x=\omega^*w$ into the compatibility premise of this application of L61. Its conclusion and tateGen_comp_tateAction show that the candidate times $\eta$ has the same sliceEquiv image as $x$. Injectivity of sliceEquiv verifies the candidate. L115 and dévissage from representables give the full formula. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=187#L143)

### L207 line_formula_of_basis

Let $S$ be the free abelian singleton functor. By L95 and lerayHirsch_single, multiplication by $\eta$ followed by sliceEquiv puts the coefficient in coordinate $i$ and applies the basis map. Both $h$ and the single-support inclusion are injective, so multiplication by $\eta$ is injective.
 
For $x$ satisfying the product identity of L115, surjectivity of $h$ expresses its sliceEquiv image as the basis map for $\theta$ applied to $w$. Multiply each term by $\eta$. By mulClass_naturality, the hypothesis and $\theta_i=\mathrm{cupClass}$ identify the resulting basis image with the basis image of $x$ supported only at $i$. Since $S\otimes\mathbb Z[\mathbb P^1]$ and $\mathbb Z[\mathbb P^1]$ are isomorphic, $h'$ gives injectivity of the basis map in question. Comparing coordinate $i$ gives $x=w_i\cdot\eta$. Now apply L115 with both conditions verified. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=215#L207)

### L219 etaOneClass

In the category of elements of projective-line points, take the degree-two cupClass of the locally constant theory. Pull back along oneLocConst in the first variable to use the free singleton functor as input. Then pull back along the map from $h_c$ to the singleton. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=220#L219)

### L222 pull_etaOneClass

Unfold etaOneClass and the comparison pullback. Associativity separates the degree-zero free abelianization map from the $\eta$-class. By etaAt_naturality, the specified $T$ commutes with cupClass for the restricted locally constant coefficients and those of $M$. The remaining precomposition in the first variable sends $u$ to the singleton and then through oneLocConst. It takes the value $1$ on free generators, so it is pullback along oneLocConst in the new coefficient category. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=229#L222)

### L235 TestOver.resScalars

Include test $k$-algebras into all $k$-algebras and restrict scalars along $A\to k$. The underlying ring still satisfies the test conditions, so the result is a functor to TestOver $A$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=236#L235)

### L240 TestOver.structurePt

The algebraically closed field $k$ is a test over $A$. Choose the structure map $k\to B$ for every test $k$-algebra. All $k$-algebra arrows commute with structure maps, so these points form the section. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=242#L240)

### L244 hasUnivPoints_structurePt

Given a test $A$-algebra $B$ and an $A$-algebra arrow $y\colon k\to B$, use $y$ to give the same ring $B$ a test $k$-algebra structure. Its singleton point and the underlying identity give the universal point. A compatible arrow is uniquely determined by its underlying ring map, and compatibility makes it respect the new $k$-structure, giving exactly one lift. The coefficient map is the locally constant functor on the identity ring map and is an isomorphism. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=248#L244)

### L251 TestOver.ofSelf

Regard $A$ as its own algebra via the identity. Its absolutely integrally closed local domain and pre-valuation conditions give the test property by isTest_of_preValuationRing. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=252#L251)

### L254 pointMap_ofSelf_bijective

From $A$ to any test $A$-algebra there is exactly the structure map. The representable has one point on every object, so its map to the singleton functor is objectwise bijective. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=256#L254)

### L263 hasLineFormula_of_cupClass_ne_zero

Use lerayHirsch_bijective_of_repr to reduce to free abelianizations of representables. Then isDetectedAtPoints_projLine and lerayHirsch_bijective_of_fields reduce to a test field $k$. It is algebraically closed with zero maximal ideal and $\ell$ remains invertible. Use the locally constant theory on test $k$-algebras by L235. Apply exists_lerayHirsch_basis in the category of projective-line points with the degree-two cupClass as the designated basis class.
 
Show that the class remains nonzero after pullback along oneLocConst. If it vanishes, L222 for the identity class and the bijective comparison of L244 on the category of elements give $\mathrm{etaOneClass}(k)=0$. Let $Q=\ker(A\to k)$. The structure arrow factors through the residue field $\kappa(Q)$. For the restriction of $\mathrm{etaOneClass}(A)$ on $A$, pullback along $A\to\kappa(Q)\to k$ is $\mathrm{etaOneClass}(k)$. The field extension comparison is injective by isDetectedAtPoints_projLine, so $Q$ belongs to the vanishing locus of this class. That locus is open, hence contains the generalization $(0)$ of $Q$, giving $\mathrm{etaOneClass}(\kappa(0))=0$. The hypothesis $hg$ makes every structure arrow to $g(d)$ factor uniquely through $\kappa(0)$, giving a natural section. Any cohomology class with coefficients $M$ at a point lifts along oneLocConst by comp_oneLocConst_surjective. By L222 and $\mathrm{etaOneClass}(\kappa(0))=0$ it gives zero after multiplication by $\eta$, contradicting $ne$.
 
The selected basis therefore contains cupClass and gives Leray–Hirsch bijections on all representable tests. By L254 the functor represented by $k$ is the singleton, giving the singleton basis condition. For the projective line, use the objectwise identification with its one-index power and dévissage via isAffinelyCovered_projLinePow. These give the basis condition for the line. Apply L207 for the line formula on test $k$-algebras. By L244 and HasLineFormula.bijective_iff_of_hasUnivPoints the bijection passes back to the object represented by $k$. The two reductions give the formula for the locally constant theory. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=290#L263)

### L293 hasLineFormula_locallyConstant

Faithful scalar action makes $A\to\mathbb C_\ell$ injective, so every nonzero $a\in A$ becomes a unit in $\mathbb C_\ell$ and in the test generic fibers along its structure map. Set $\pi=p^\flat$ and $N=O^\flat/(\pi)$. Since $\pi N=0$, isAcyclicAt_almostCoeff gives the acyclicity needed for the tilt theory of L143.
 
If all the degree-two basis images on points vanish, injectivity of the basis map of L143 and of the single-support inclusion makes total Ext at a point zero. The singleton is objectwise the restriction of the functor represented by $O^\flat$ to the tilt, since $O^\flat$ is the initial $O^\flat$-algebra. Acyclic comparison and the degree-zero section equivalence make $O^\flat\otimes_{O^\flat}N\otimes_{O^\flat}\mathfrak m$ zero. Cancel the first tensor factor. In particular $\overline1\otimes\pi=0$, with $\pi$ a nonunit and hence in $\mathfrak m$. By the quotient tensor kernel formula LinearMap.ker_tensorProductMk this requires $\pi\in\pi\mathfrak m$. Since $\pi\ne0$ and $O^\flat$ is a domain, cancel $\pi$ to obtain $1\in\mathfrak m$, a contradiction. Hence there is a nonzero degree-two basis image and L263 applies. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=303#L293)

### L308 IsProperOver.isCohomDense_of_coincidences

For each family $\varepsilon$ of equality requirements on the finite index set, take the subfunctor defined by all equations $P_i(y)=P_j(y)$ for $j\in\varepsilon(i)$. Naturality gives stability. At a fixed base point, the closed diagonal supplies an ideal cutting out each required coincidence. Sum the ideals to express all requirements by a zero locus. Thus the subfunctors are relatively affine and there are finitely many patterns.
 
For $y$ over a valuation subring $O$ of an algebraically closed field, let $z$ be its image in that field and let $\varepsilon$ consist of the index pairs agreeing at $z$. By injective_map_valuationSubring in ValuativeDensity, $y$ satisfies those coincidences. At any test point $x$ satisfying the same requirements, the family $P_i(x)$ factors through the family $P_i(z)$ and belongs to $U$ by $H$. By IsCohomDense.of_affine_cover, $U$ is cohomologically dense. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=315#L308)

### L331 multihomIdeal

For each monomial index $m$ of $\Phi$ use the two coordinates $r_i=(a_i,b_i)$ to form $\prod_i a_i^{m_i}b_i^{\deg_i\Phi-m_i}$, with coefficients mapped along $\phi$ to $B$. Sum the terms and multiply by $\prod_i b_i$. Add the ideal generated by the result to the extension of $J$ along $\phi$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=333#L331)

### L335 map_multihomIdeal

Extension of ideals preserves sums and composition, reducing the comparison to the single generator. After $f$, coordinate row $i$ changes by a unit factor $l_i$. Each nonzero monomial has $m_i\le\deg_i\Phi$, so each summand contributes a factor $l_i^{\deg_i\Phi}$. The external $b_i$ contributes another $l_i$. Thus the two generators differ by the unit $\prod_i l_i^{\deg_i\Phi+1}$ and generate the same ideal. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=340#L335)

### L344 testSpec

Include test $A$-algebras into commutative $A$-algebras and take the corepresentable at $T$. Its value on $c$ consists of $A$-algebra arrows $T\to c$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source#L344)

### L348 testSpec.asAlgHom

Take the underlying $A$-algebra homomorphism of the test point's morphism. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source#L348)

### L352 testUnitLocus

At $c$ keep points sending $a$ to a unit. Postcomposition with a test ring map preserves invertibility, giving a subfunctor. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=353#L352)

### L356 testUnitLocus.nonempty_iso_away

Restrict a point of $L$ along $T\to L$. The image of $a$ is invertible, so this is a point of the unit locus. Conversely the localization universal property extends each $T$-point sending $a$ to a unit uniquely to $L$. The two constructions are inverse by IsLocalization.lift_eq and extensionality for localizations. The uniqueness also gives compatibility with postcomposition. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=361#L356)

### L365 affineToLines

On projective line $i$ take $(\psi(e(X_i)):1)$. Ring maps preserve this affine parameter by map_affinePt, so the coordinates form a natural transformation. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=369#L365)

### L370 Typeclass instance L370

If the projective images of two points agree, affinePt_injective gives equality on $e(X_i)$ for every coordinate. After composing with $e$ the maps therefore agree on all polynomial variables and coefficients from $A$. The algebra maps agree, giving a monomorphism by objectwise injectivity. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=371#L370)

### L373 multihomIdeal_eq_top_iff

If $q$ is in the affine chart, write its unique parameter $\psi$. Map the standard rows $(X_i,1)$ along $\psi\circ e$. They differ from the chosen rows of $q$ by units. By L335 the ideal is generated by $\psi(a)$, since $J=0$ and all second coordinates of the standard rows are $1$. This is a unit ideal exactly when $\psi(a)$ is invertible. By L370 that is precisely membership of $q$ in the image of the corresponding unit locus.
 
Suppose $q$ is outside the affine chart but the ideal is the unit ideal. Its generator is a unit, so each second coordinate, being a factor, is a unit. Divide the rows by these coordinates to obtain parameters $x_i$. Compose $e^{-1}$ with evaluation at $x_i$ to construct $\psi$. By affinePt_eq_map its image is $q$, a contradiction. Outside the affine chart it cannot be in the image of the unit locus either, giving the equivalence. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=383#L373)

### L389 offClosedFibre

Along the map from $Y$ to the singleton, pull back the unit-ideal locus of the ideal family extended from $\mathfrak m_A$. This retains the $Y$-points whose underlying ring has unit ideal generated by $\mathfrak m_A$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source#L389)

### L396 ComparedTheory.isGood_iff_of_locally_bijective

Use $u$ to map the relative free abelianizations. Apply LocalIso.isCohomEquiv with any restricted Zariski descent coefficients. For two generators with the same image, condition $i$ and descent make their difference vanish locally. A generator in $u^{-1}U$ already vanishes in the relative quotient. By mem_of_map_eq_zero these relations account for the whole kernel, so every kernel section vanishes locally.
 
For the cokernel check target generators and extend by mem_of_mk_mem. By $s$ and descent the point locally has a preimage under $u$ or already belongs to $U$. In the first case take the relative class of the preimage, and in the second take zero. Thus the cokernel vanishes locally. This proves the required cohomology equivalence for every coefficient, and isGood_iff_of_isCohomEquiv transfers IsGood. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=406#L396)

### L410 ComparedTheory.mulClassOp

In each theory first pull back along $\pi$, multiply by the restriction of $\xi$, and finally pull back along $p$. Objectwise flatness of $N$ justifies the tensor product for multiplication by a class. By mulClass_naturality and compatibility of pullback with composition, the operations commute with comparison of theories. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=415#L410)

### L419 ComparedTheory.isGood_of_prod_projLine

Let $U_1$ be the chart on the projective line where the first coordinate is a unit. By comp_etaClass_eq_zero_of_isUnit, $\eta$ pulls back to zero along $U_1$. The relative free abelian exact triangle therefore gives $\eta$ from a relative class $\xi$. On the smaller relative free abelianization first pull back along reduction modulo $\ell$, then multiply by $\xi$. Use relFreeAb.prod to map the result to the product pair in the statement. The reverse operation takes the line coordinate as the new projective parameter and integrates in that parameter. Pullback along the chosen section commutes with comparison, giving a natural operation.
 
Compute the composite. The relFreeAb.prod square on generators, the identity that $\xi$ lifts $\eta$, and L95 show that before integration the class is the input pulled back modulo $\ell$ and multiplied by the tautological cupClass. By integrate_mul_cupClass integration gives just that input, so the composite is pullback along the projection modulo $\ell$. Apply isGood_of_retract to this pair of operations to obtain IsGood for $Y,V$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=430#L419)

### L439 ComparedTheory.rootPairs

In the product of the two unit loci keep pairs where $\psi(f)$ and $\psi(X)-w(\mathrm{root})$ are associates and $w,\psi$ have the same restriction to $R$. The root equation for $w$ holds by its domain. Ring maps preserve units and equality on the base, giving a subfunctor. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=442#L439)

### L444 ComparedTheory.exists_notMem_of_rootPairs

Since the maps agree on $R$ and $\psi(X)=w(\mathrm{root})+t$, Horner induction on $p$ gives $\psi(p)-w(\overline p)=r_p t$ with $r_p\equiv\psi(p')\pmod m$. For a constant take $r_p=0$. Multiplication by $X$ makes the difference quotient $\psi(p)+w(\mathrm{root})r_p$, which modulo $m$ is the derivative of the product because $t\in m$.
 
For $f$ the value at the root is zero, giving $\psi(f)=r_f t$. The two values of $g$ agree modulo $m$. Since at least one is a unit, both lie outside $m$. The standard étale relation kills the $f$ term modulo $m$, and the image of $g$ is nonzero, forcing $\psi(f')$ to have nonzero image. Hence $r_f\notin m$. Take $a=w(\overline g)\psi(g)\varepsilon r_f$. By primality $a\notin m$. Along an arrow making $a$ a unit, all four factors are units, $\psi(f)$ is associated to the difference $t$, and base values still agree. This gives rootPairs. Apply $s$ to obtain $S(d,f)$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=455#L444)

### L462 ComparedTheory.isGood_principal_open

Write $X=(\mathbb P^1)^d$, take $Q$ as the extended family of base maximal ideals, and $V$ as the affine image where $a$ is a unit. For any $J\subseteq A$ define the compatible family $I_J$ from projective rows by L331 and L335. In the category of elements of the projective points, let $F$ be the coefficients on the zero locus of $I_{\mathfrak m_A}$. By Theory.isCohomDense_botLocus the locus $I_{\mathfrak m_A}=0$ is dense for $F$, so the larger locus $Q=0$ is dense. The proper base change comparison isDetectedAtPoints_of_proper applies to $X$ because the coefficient quotient is objectwise bijective at $I_{\mathfrak m_A}=0$. By exists_lerayHirsch_basis choose basis classes for $F$ giving bijections on representable tests killing $Q$. The locus $Q=0$ is dense, and the quotient from locally constant coefficients to coefficients on the zero locus of $Q$ is objectwise bijective there. By L363 the basis classes lift to classes $\theta_i$ with this quotient in the first variable.
 
If a map of point functors is objectwise bijective on the tests with $Q=0$, apply L363 to the source and target coefficients and use the square in lerayHirsch_mapRange_comp. The basis property for $\theta$ transfers along the map. For a general representable test $c$, quotient by $\sqrt{Q_c}$ to obtain a test. The universal factorization of L368 gives the objectwise bijection of representables on $Q=0$. On the quotient test, the old basis map is the coefficient quotient followed by the new basis map because $\theta_i$ lift the old classes. On the source representable use degree-zero sections, where the coefficient quotient is surjective. Bijectivity of the old basis map then gives bijectivity of the new one, which transfers back to $c$. Apply IsAffinelyCovered.devissage_bijective to extend to point functors with affine covers.
 
Let $W$ be the locus where $I_{\mathfrak m_A}$ is the unit ideal. By L373 and the ideal sum formula, $V\cup\mathrm{offClosedFibre}\subseteq W$. On tests with $Q=0$ the map $V\to W$ is objectwise bijective. By the monomorphism from the affine embedding and L356, $V$ is isomorphic to the functor represented by the localization. The basis property therefore applies to $V$ and by comparison to $W$, and also to $X$ by its affine cover. The relative free abelian short exact sequence and isClosedClass_lerayHirsch give bijectivity of $\theta$ on $\mathbb Z[X]/\mathbb Z[W]$. Starting from the relative base free abelianization in $L$, the short exact sequence for multiplication by $\ell$ transfers IsGood to its cokernel modulo $\ell$. By isCohomEquiv_constToZeros and invariance of IsGood this transfers to the zero-locus coefficient quotient for $Q$. Apply isGood_topPoints_of_surjective with the Leray–Hirsch surjection just obtained to get IsGood for $\mathbb Z[X]/\mathbb Z[W]$.
 
Finally compare $W$ with $V\cup\mathrm{offClosedFibre}$ by Zariski descent. At a point of $W$ and maximal ideal $m$, if $Q\subseteq m$ then $I_0$ cannot be contained in $m$ since $I_0+Q=(1)$. By L347 take an element outside $m$ whose inversion gives $I_0=(1)$. By L373 this lands in $V$. If $Q\not\subseteq m$, apply L347 to $Q$ and invert the resulting element to land in offClosedFibre. This proves the local density. Apply isCohomEquiv_of_le and invariance of IsGood to obtain the stated relative result. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=503#L462)

### L510 ComparedTheory.isGood_standard_etale

Let $Y$ be the $g$-unit locus of the root quotient and $E$ the $g$-unit locus of the polynomial ring. Map $(w,\psi)$ in rootPairs to $(w,(\psi(X)-w(\mathrm{root}):1))$ in $Y\times\mathbb P^1$. Ring maps preserve the formula. The map is objectwise injective because $w$ and the difference recover $\psi(X)$, and equality on $R$ then recovers every coefficient value of $\psi$.
 
Use L396 with this injection. At target $(w,q)$ and maximal ideal $m$, write $(a,b)$ for the chosen row of $q$. If $a\notin m$, inverting $a$ puts the point in the first-coordinate unit chart. If $a\in m$, then $b\notin m$ since the row is unimodular. By exists_idempotent_dvd_of_notMem take an idempotent $\varepsilon=bz$ outside $m$. Define $\psi$ by $w$ on $R$ and $w(\mathrm{root})+za$ on $X$. The difference $za$ lies in $m$ and $w(\overline g)$ is already a unit. Thus L444 gives the root pair after localization, where we can also make $\varepsilon$ a unit. Then $\varepsilon=1$, so $b\cdot za=a$, and the affine point of the root pair is the image of $q$. Thus the root-pair image and the excised locus of the product pair locally cover the target.
 
Apply L396 to the second projection from rootPairs to $E$, excising the union of offClosedFibre and the $f$-unit locus on the target. Given $\psi$ and $m$, if $\psi(f)\notin m$, inverting it enters the excised locus. If $\psi(f)\in m$, monicity of $f$ and absolute integral closedness of the test ring supply a root $y$ whose residue at $m$ is $\psi(X)$ by exists_root_map_eq. It defines $w$. With $\psi(g)$ already a unit, L444 gives a local lift. For two root pairs over the same $\psi$ under $\psi(f)\in m$, the roots differ by an element of $m$ because both differences from the common parameter are divisible by $\psi(f)$. Use one root as the polynomial coordinate in L444. Locally the difference between the roots is associated to zero, so the roots and the quotient maps agree. If $\psi(f)\notin m$, inverting it kills both relative generators. In a root pair the association makes invertibility of $f$ equivalent to its product image lying in the first-coordinate unit chart, so the two excisions use the same relative locus.
 
Apply L462 in $(\mathbb P^1)^d$ for $g$ and $gf$ to obtain IsGood. The affine embedding is a monomorphism, and $gf$ is a unit exactly when both $g$ and $f$ are units. Hence shortExact_triple makes these relative free abelianizations the middle and quotient, with kernel the relative free abelianization of $E$. By isGood_of_shortExact the kernel is IsGood. Apply the two excisions above and then the retraction along the extra projective line in L419 to obtain the relative result for $Y$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=541#L510)

### L553 CutsOutLocus.IsNoetherNormalization.pullback_injective

By exists_galois_closure take a finite group $G$, a finite injective algebra map $f\colon k[X]\to B$, and homogeneous solutions $b_\sigma$ with $\Lambda$ values all equal to $f(X)$. Define an auxiliary functor $W$ on test generic fibers. A point is $v\colon B\to C$ together with a family $x_\sigma$. Require $x_\sigma$ to have homogeneous coordinates $v\circ b_\sigma$ and require $v(f(X))$ to generate the unit ideal. By $E$, each $\sigma$ gives $W\to O$ and these maps compose to $\mathbb P^d$ by the common projection defined by $v(f(X))$. By exists_transfer_map there are $l,\nu$ satisfying $\mathbb Z[\pi]\circ\nu=|G|\,l$, where $\pi$ maps $O$ to $\mathbb P^d$. If the common projection has cohomologically dense image and the subfunctor of pairs in its fibers matching the $O$ images by a permutation is also dense, $l$ induces cohomology bijections. Then the composite in $\nu^*\pi^*=|G|\,l^*$ is injective because generic fiber cohomology is a module over the characteristic-zero field $k$, on which multiplication by the nonzero integer $|G|$ is injective. It remains to verify the two density conditions.
 
For both conditions use hasZariskiDescent_genericOver. Fix a maximal ideal $m$ in a test generic fiber ring $C$. Identify $C_m$ with a valuation subring of an algebraically closed field $K$ and denote $C\to K$ by $\kappa$. A finite family of equations holding after $\kappa$ holds after inverting a common $g\notin m$, by the equality criterion for localization. Thus all hold after inverting $g$.
 
First check the image. If $w$ are the generating coordinates of the projective point, evaluation $k[X]\to K$ after $\kappa$ extends along $f$ to $\varphi\colon B\to K$ because $f$ is finite integral and injective and the target field is algebraically closed. Choose a finite presentation of $B$ over $k[X]$. The $\varphi$ values of the generators are integral relative to $C\to K$, so absolute integral closedness of the test ring and mem_range_of_isIntegralElem give representatives in $C$. The finitely many relations hold in $K$. Choose common $g\notin m$ to clear their localization errors. Along arrows inverting $g$ the representatives define a map $v$ from $B$, and $v(f(X))$ is the image of the corresponding $w$. First use this construction in the residue field at $m$. For every $\sigma$, at least one coordinate of $v(b_\sigma)$ there is nonzero. Otherwise all $\Lambda$ values would vanish, contradicting that $w$ generate the unit ideal. Pick representatives of these coordinates and multiply them into $g$, still outside $m$. After inverting it, apply exists_universal_chart for each $\sigma$, using the chosen invertible coordinate to obtain a point $x_\sigma$ with those coordinates. These data lift to $W$ and project back to the given projective point.
 
Next check the matching subfunctor. Take two points of $W$ with equal projection. By projSpace.mk_eq_mk_iff_exists_unit their projection coordinates differ by a unit $u$. After $\kappa$, the Galois closure gives $\tau\in G$ so for each $\sigma$ the second point's $b_\sigma$ coordinates equal the first point's $b_{\tau\sigma}$ coordinates scaled by $u$. Finiteness of $G$ and of the coordinate set gives common $g\notin m$ so these equalities hold along every arrow inverting $g$. Unit-scaled coordinates describe the same point of the projective embedding. By IsUnimodCoords.ext the corresponding two images in $O$ agree. Left multiplication by $\tau$ gives the required matching permutation. Zariski descent for both local conditions and the transfer identity give injectivity of $\pi^*$. [Lean source](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=608#L553)
