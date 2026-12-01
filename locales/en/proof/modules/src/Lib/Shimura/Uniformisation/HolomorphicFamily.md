# Holomorphic families of complex points, jets, and uniformization

### L17 ValuativeArc

A valuative arc has an algebra structure $O\to\mathbb C$. The ring $O$ is a valuation domain with fraction field $\mathbb C$. Its generic point $\operatorname{Spec}\mathbb C\to\operatorname{Spec}O$ is induced by the structure map on rings, with the default equality holding by reflexivity. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=20#L17)

### L24 Typeclass instance L24

When $O=\mathbb C$, the structure map on rings is the identity. Its spectrum map is also the identity by the identity law for specMap, giving the equality required of the generic point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L24)

### L26 Typeclass instance L26

A valuation subring $V\subseteq\mathbb C$ already has the valuation-domain and fraction-field structures. Take the generic point induced by the inclusion. The required equality holds by reflexivity. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L26)

### L29 ComplexPoint

A complex point is a morphism from the unit object $\operatorname{Spec}\mathbb C$ to $A$ in schemes over $\mathbb C$. Equivalently, it is a section of the structure morphism of $A$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L29)

### L34 Typeclass instance L34

The map $O\to\mathbb C$ is injective and $O$ is a domain, so its kernel is contained in the zero nilradical. The lemma denseRange_comap_iff_ker_le_nilRadical gives density of the generic point. The spectrum is reduced, so IsSchemeTheoreticallyDominant.of_isDominant gives scheme-theoretic dominance. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=35#L34)

### L40 bijective_restrict_genericPt

Injectivity uses separatedness. If two sections agree after restriction along the dominant generic point of L34, ext_of_isDominant_of_isSeparated makes them equal. For surjectivity, apply the valuative criterion of properness to the given point over the generic point and the square over $\operatorname{Spec}O$. The lift is a section over the base whose restriction is the given point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=44#L40)

### L48 atGeneric

Precompose the section $s(z)$ with the generic-point map and take its underlying morphism. This is the value of the family at the generic point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=49#L48)

### L51 atGeneric_eq

Over $\mathbb C$, the generic point of L24 is the identity. By definition the value in L48 is the underlying morphism of the complex point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L51)

### L59 HasGermAt

For every open $U$ containing $\phi(w_0)$ and every regular function $f$ on $U$, require that $\phi(w)$ eventually land in $U$. Also require the complex-valued function obtained by evaluating $f$ at those points to have property $Q$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=60#L59)

### L64 HolomorphicAt

In L59 take $Q$ to be complex analyticity at $w_0$. This defines holomorphicity of the family of complex points at $w_0$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L64)

### L68 IsJet

Let $\ell$ be a linear map from the complex dual of the parameter space to $M$. The jet $\tau$ must land in every open containing $\phi(w_0)$, and for each regular section $s$ it satisfies the following evaluation formula.
$$
s(\tau)=\operatorname{inl}(s(\phi(w_0)))+
\operatorname{inr}\bigl(\ell(d(s\circ\phi)_{w_0})\bigr)
$$
The equality is in the square-zero extension $\mathbb C\oplus M$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=70#L68)

### L74 IsFirstOrderConst

In L68 let $\ell$ be evaluation in direction $v$, and take $\tau$ to be the point obtained from $\phi(w_0)$ by extension along the inclusion of the constants. This defines constancy to first order in direction $v$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L74)

### L78 IsHolImmersionAt

Require $\phi$ to be holomorphic at $w_0$ and each direction $v$ satisfying L74 to be zero. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L78)

### L83 Uniformisation

A uniformization consists of an additive exponential map and a full-rank lattice $L$. The map is surjective with kernel $L$, and its family over the generic point is holomorphic and immersive at every point. The universal property requires every additive map holomorphic at zero to factor through the exponential map by a continuous complex-linear map. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=91#L83)

### L99 HasThetaCoords

Given a line bundle with sections $N$ and a coordinate family $\theta$, require that $N$ is a linear system and that $(B,\chi)$ is Appell–Humbert data on the specified lattice. Each $\theta_i$ must belong to the corresponding theta space, and $\theta(z)$ must give homogeneous coordinates for $\phi(z)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=103#L99)

### L115 GermClass

For any finite family of functions satisfying $Q$ at $w_0$, require that the resulting vector-valued function be continuous at $w_0$. Also require $Q$ for a function agreeing near that point with an analytic composition of the family. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=117#L115)

### L119 Typeclass instance L119

A finite tuple of coordinates continuous at $w_0$ is continuous there. An analytic function is continuous at its image point, so the composition is continuous. ContinuousAt.congr transfers this to a function equal to the composite near the point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L119)

### L123 HasGermAt.comp_hom

A regular function on an open containing $(f\circ\phi)(w_0)$ pulls back along $f$ to a regular function on the inverse-image open, which contains $\phi(w_0)$. Apply L59 to that pullback to get eventual containment and property $Q$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=124#L123)

### L126 HasGermAt.exists_isHomogCoords

By exists_landsIn, choose a standard open at $\phi(w_0)$ where one coordinate is nonzero. Define $p_j$ by evaluating along $\phi$ the regular ratio of section $j$ to that nonzero section. L59 gives property $Q$ for each $p_j$ and ensures nearby points lie in the chart. The linear system axioms say that these ratios form the required homogeneous coordinates on the chart. [A complex point lies in a line-bundle chart](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean#l20-linebundleexists_landsin) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=128#L126)

### L134 HasGermAt.of_affine

Let $f$ be regular on $V$ and assume $\phi(w_0)$ lies in $V$. Inside the affine open $U$, choose a basic open $D(H)$ containing $\phi(w_0)$ and contained in $V$. By exists_eq_pow_mul_of_isAffineOpen, write $f=G/H^n$ on $D(H)$, with $G,H$ sections on $U$. Since $H(\phi(w_0))\ne0$ and $G\circ\phi,H\circ\phi$ are continuous at the base point, we have $H\circ\phi\ne0$ nearby. Together with eventual containment of $\phi$ in $U$, this gives eventual containment in $D(H)\subseteq V$. In this neighborhood, $f\circ\phi$ is the analytic function $(x,y)\mapsto x/y^n$ of $(G\circ\phi,H\circ\phi)$. Apply GermClass to get property $Q$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=145#L134)

### L150 HasGermAt.of_isHomogCoords

Choose a homogeneous coordinate $p_i$ nonzero at $w_0$. The continuity condition of GermClass keeps it nonzero nearby. The homogeneous coordinate hypothesis then puts $\phi(w)$ eventually in affine chart $i$ of the projective embedding. Its coordinate ring is generated over the base ring by $X_j/X_i$. The base coefficients specialize to complex numbers at the fixed base point $b$. Thus pullback of any section on the chart is locally a polynomial in the $p_j/p_i$ and has property $Q$. Apply L134. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=156#L150)

### L161 HasGermAt.of_jointly_mono

Choose a projective embedding for each target and use L126 to get local homogeneous coordinates of the component point families. Properness and joint monicity give a product projective embedding for the source by isProjEmbedding_pi. Its Segre coordinates are finite products of the target coordinates. Closure of GermClass under finite analytic composition gives property $Q$ coordinatewise. Intersect the neighborhoods where the local coordinate formulas hold. There the product coordinates satisfy the source homogeneous-coordinate conditions. Apply L150. [The product projective embedding from jointly monic maps](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l91-linebundleisprojembedding_pi) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=169#L161)

### L171 HasGermAt.lift

The two product projections are jointly monic. The given projective embedding makes the targets and their product proper. Use L161 with the L59 hypotheses for the two projected families to get L59 for the pair. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=174#L171)

### L181 Typeclass instance L181

AnalyticAt.pi combines finitely many analytic coordinates into an analytic vector, which is continuous. Composing with a function analytic at its image preserves analyticity. AnalyticAt.congr transfers this to a function equal to the composition in a neighborhood. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=182#L181)

### L189 IsJet.unique

Choose an affine open $U$ containing $\phi(w_0)$. Both jets land in $U$, and by L68 they evaluate every section over $U$ in the same way. The lemma point_eq_of_ofSection_eq says that these values determine a point in the affine open, so the jets agree. [Section evaluations determine points in an affine open](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean#l73-pointfnpoint_eq_of_ofsection_eq) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=190#L189)

### L192 IsJet.comp_hom

Pull a target section back along $p$ to the inverse-image open. This open contains the base point. Evaluation commutes with composition, and the derivative is taken of the same pulled-back function. Apply the jet formula to that section. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source#L192)

### L194 IsJet.congr

Families that agree in a neighborhood agree at the base point. Composing with any regular section preserves their eventual equality and hence equality of their total derivatives at the point. Every identity in L68 therefore transfers to $\psi$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=195#L194)

### L197 IsJet.fst_comp

Reduce $\tau$ along $\operatorname{Spec}\mathbb C\to\operatorname{Spec}(\mathbb C\oplus M)$. The formula of L68 retains only the constant term. In an affine open containing the base point, point_eq_of_ofSection_eq identifies the reduced point with $\phi(w_0)$ by those constant-term evaluations. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=199#L197)

### L201 IsJet.comp_base_eq

By L192, push the jet to the base. The family there is constant at $b$, with zero derivative. The point obtained from $b$ by extension along the inclusion of the constants satisfies the same jet identities. Uniqueness from L189 makes the two points equal. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=202#L201)

### L206 HolomorphicAt.comp

Continuity of $g$ pulls back the eventual-containment condition for $\phi$. Composing each pullback of a regular function with the analytic map $g$ gives analyticity at the new point. These two conditions give the claim. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=207#L206)

### L211 HolomorphicAt.exists_isJet

For each open $U$ containing $\phi(w_0)$, send a section $s$ to the right-hand side of L68. Near the base point the family lies in $U$, so evaluation along the family there respects addition and multiplication of sections. Holomorphicity gives differentiability. The sum and product rules, linearity of $\ell$, and $M^2=0$ show that this map preserves addition and multiplication. It sends $1$ to $1$. Restricting a section preserves the evaluation function in a neighborhood, hence its value and derivative at the point. Thus the ring homomorphisms are compatible, and the stalk colimit gives $\mathcal O_{X,\phi(w_0)}\to\mathbb C\oplus M$. Compose its spectrum map with the canonical map from the spectrum of the stalk to $X$, giving $\tau$. This canonical map lands in every open containing the base point. Evaluation at $\tau$ uses the corresponding colimit map, so it gives precisely the jet formula. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=221#L211)

### L223 isJet_comp_iff

For each regular section, holomorphicity makes its evaluation along $\phi$ differentiable. By the chain rule the directional derivative of the composite at $v$ is the derivative of the original evaluation on $g'v$. The base point and containment conditions are the same on both sides, so the jet conditions are equivalent. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=225#L223)

### L227 isFirstOrderConst_iff

Use the constant lift of L74 in L68. It lands in every open containing $\phi(w_0)$ and its evaluation on each section has only the constant term. Vanishing of the square-zero component is exactly vanishing of each directional derivative of the pulled-back sections. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=228#L227)

### L232 Uniformisation.immersive_of_isPullback

Composition with $p$ is holomorphic by L123. Suppose the composite family is constant to first order along $v$. By L211 take a jet of the original family in that direction. Its pushforward along $p$ is the constant lift of the composite, by L192 and uniqueness in L189. Its structural image in the base also agrees with that of the original constant lift by L201. The pullback square's hom_ext therefore makes the original jet the constant lift. Immersivity of the original family gives $v=0$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=235#L232)

### L240 HolomorphicAt.isFirstOrderConst_of_nsmul

By L211 take the jet $\tau$ of $\phi$ in direction $v$. Multiplication by $n$ is over the base. Pushing the first-order constancy hypothesis for the multiple to the base by L192, and using L189, shows that $\tau$ and the constant lift of $\phi(w_0)$ have the same structural image. Their difference is therefore defined over the base and is infinitesimal by L197. By L192 the image of the jet under multiplication by $n$ is a jet for the multiple. Uniqueness in L189 makes it the constant lift, so the two points have equal $n$th multiples and their difference is killed by $n$. Since $n\ne0$, its image in $\mathbb C\oplus M$ is a unit. Apply IsInfinitesimal.nsmul_injective_and_eq_zero on the smooth group scheme to see that the difference is zero. Thus $\tau$ is the constant lift. [Injectivity of multiplication by a unit on infinitesimal points](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean#l178-isinfinitesimalnsmul_injective_and_eq_zero) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=248#L240)

### L253 Uniformisation.hasSignature_iff

For each $v\in V$, take the jet $\tau_v$ of the exponential map at zero in direction $v$. Its base is fixed by L201 and it reduces to the identity section by L197. Thus the group base-change equivalence regards it as an infinitesimal point. For the sections $z_j$ of the Lie chart, L192 and the jet formula give the square-zero coordinates shown below.
$$
D(v)_j=d(z_j\circ p\circ\exp)_{0}(v).
$$
This is the complex-linear map $D:V\to\mathbb C^g$. If $Dv=0$, the chart's eq_zero_of_tangentCoords makes the infinitesimal point zero. The base-change immersivity of L232 then gives $v=0$. Since $V$ has dimension $g$, the map $D$ is a linear isomorphism.

Compatibility of $F_a$ with the exponential map, the chain rule in L223, and uniqueness in L189 give $\tau_{F_a v}=a\cdot\tau_v$. The matrix action in the Lie chart then gives $D(F_a v)=m(a)D(v)$. Thus $D$ identifies nonzero $\rho$-eigenvectors for $F$ with nonzero $\rho$-eigenvectors for $m$. A complex vector is nonzero exactly when some coordinate is a unit. Writing $F_b-\rho(c)$ as $w\mapsto\xi(w)Y$ and conjugating by $D$ yields the outer-product expression of HasSignature for $m(b)-\rho(c)I$. For the reverse direction make the same calculation along $D^{-1}$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean&view=source&end=276#L253)
