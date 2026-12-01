# The finite part of the Weil representation and lattice invariants

Let $K=\widehat{\mathcal O}_E^n$ be the standard integral finite adelic lattice and $e$ the adelic vacuum. Write $R_f(z)=\operatorname{semichar}(z)\varrho(\operatorname{finVec} z)$ for the finite translation with its phase factor, $P^\infty$ for the archimedean vacuum projector, and $P^S$ for averaging at the selected finite places. [Translations, finite projectors, and the rank-one vacuum projector](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean)

### L18 Space.finitePart

The finite part $\mathcal W_f$ is the complex span of the vectors $R_f(z)e$ as $z$ ranges over all finite adelic vectors. Every element is a finite linear combination of these generators. [Lean source · Definition by finite vacuum translates](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=18#L16)

### L20 Space.vacElem_mem_finitePart

The zero translation $R_f(0)$ is the identity, so $e=R_f(0)e$ is one of the generators. [Lean source · Taking the zero translation](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=20#L20)

### L22 Space.finHeisOp_mem_finitePart

The product law for finite translations gives $R_f(x)R_f(z)e=\lambda(x,z)R_f(x+z)e$ for a complex scalar $\lambda$. This sends every generator into $\mathcal W_f$. By linearity $R_f(x)\mathcal W_f\subset\mathcal W_f$. [Product law for finite translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l32-spacefinheisop_finheisop) · [Lean source · Extending to the span](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=23#L22)

### L28 Space.rho_finVec_mem_finitePart

The semicharacter has modulus one, so $\varrho(\operatorname{finVec} x)f=\operatorname{semichar}(x)^{-1}R_f(x)f$. The stability under finite translations in L22 and closure under scalar multiplication put the right-hand side in $\mathcal W_f$. [Lean source · Removing the nonzero phase](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=29#L28)

### L31 Space.projReal_of_mem_finitePart

The archimedean projector satisfies $P^\infty e=e$ and commutes with every finite translation $R_f(z)$. Thus $P^\infty$ fixes each $R_f(z)e$ and hence the entire span by linearity. [Commutation with the archimedean projector](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l106-spaceintegrated_finheisop) · [Lean source · Extending the vacuum identity to the span](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=32#L31)

### L36 Space.isLocallyConstant_rho_finVec

It suffices to work with a generator $f=R_f(z)e$ because for any finite linear combination one can intersect the corresponding neighborhoods. Write $U(x)=\varrho(\operatorname{finVec}x)$ and $\sigma(x)=\operatorname{semichar}(x)$, and let $\beta_f$ be the Heisenberg bicharacter in the normalized finite coordinates. Fix $x$, and set $k=x-d$ for $d$ near $x$. Since $K$ is open, require $k\in K$. The integral lattice fixes the vacuum under the phase-corrected translation, so $\sigma(k)U(k)e=e$. The composition law then gives

$$
U(d+z)e=\sigma(k)\beta_f(d+z,k)\,U(x+z)e.
$$

Expanding $U(x)R_f(z)e$ and $U(d)R_f(z)e$ with the product law shows that the first is the second multiplied by

$$
\frac{\beta_f(x,z)}
{\beta_f(d,z)\sigma(k)\beta_f(d+z,k)}.
$$

All factors are evaluations of the locally constant finite additive character $\psi_0$ at continuous polynomial expressions. Thus in a sufficiently small neighborhood of $x$ the ratio equals its value $1$ at $d=x$. It follows that $U(d)f=U(x)f$ throughout that neighborhood. [Local constancy of $\psi_0$](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l107-islocallyconstant_psi₀) · [Invariance of the vacuum under the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l131-spacefinheisop_vacelem) · [Lean source · The neighborhood on which the lattice and phase conditions hold](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=45#L34)

### L47 Space.projOn_mem_finitePart

We have $P^S e=e$. The finite projection formula sends $P^S R_f(z)e$ to the same generator times an indicator of an integral box, so it stays in $\mathcal W_f$. Linearity gives preservation of the finite part. [The integral-box indicator in the finite projection formula](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l149-spaceprojon_finheisop) · [Lean source · Checking the projector on generators](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=48#L47)

### L52 Space.omega_mem_finitePart

For a finite unitary element $g$, the vacuum formula writes $\omega(1,g)e$ as a finite linear combination of $R_f(gy)e$, placing it in $\mathcal W_f$. Covariance gives $\omega(1,g)R_f(z)e=R_f(gz)\omega(1,g)e$. By L22 this belongs to the finite part, and linearity yields $\omega(1,g)\mathcal W_f\subset\mathcal W_f$. [Vacuum as a sum over finite lattice cosets](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l215-spaceomega_vacelem_sum) · [Lean source · Extending Weil stability to the generating set](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=53#L50)

### L57 Space.exists_eq_smul_omega_vacElem

Assume $f\in\mathcal W_f$ and $R_f(gy)$ fixes $f$ for every $y\in K$. Set $u=\omega(1,g^{-1})f$. By L52 we have $u\in\mathcal W_f$, and covariance gives $R_f(y)u=u$. Averaging over $K$ yields $P^{\rm all}u=u$ and L31 gives $P^\infty u=u$. The combined projector has value $\langle e,u\rangle e$, hence $u=\langle e,u\rangle e$. Applying $\omega(1,g)$ gives

$$
f=\langle e,\omega(1,g^{-1})f\rangle\,\omega(1,g)e.
$$

[Rank-one formula for the combined projector](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l100-spacedatainner_vacelem_smul_vacelem) · [Lean source · Transporting the invariance condition and projecting onto the vacuum](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=61#L55)

### L65 Space.eventually_omega_eq_self

First take $f=R_f(z)e$. The standard compact open stabilizer $K_f$ of the finite integral lattice contains the identity. The equations $P^{\rm all}e=e$ and the formula for the action of the integral stabilizer imply that it fixes $e$. For $k\in K_f$, covariance gives $\omega(1,k)f=R_f(kz)e$. By L36 and continuity of the action on finite adelic coordinates, $U(kz)e$ agrees with $U(z)e$ near $k=1$. The finite unitary action preserves the quadratic argument in $\operatorname{semichar}$, so the phase is unchanged as well. Thus $\omega(1,k)f=f$ near the identity. A finite linear combination is fixed on the intersection of the finitely many neighborhoods for its generators. [Action of the integral stabilizer on projected vectors](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l205-spaceω_of_mem_kf) · [Lean source · Open stabilizer neighborhoods for the generators](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=69#L63)
