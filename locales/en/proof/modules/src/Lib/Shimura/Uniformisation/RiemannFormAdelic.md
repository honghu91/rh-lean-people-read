# Period maps, integral models, and the adelic Riemann form

### L20 BallBase

The space `BallBase n` has coordinates indexed by $\mathrm{Fin}(\#n-1)$, each in $\mathbb C$, giving the complex vector space $\mathbb C^{\#n-1}$. The index size uses truncated natural-number subtraction. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source#L20)

### L24 BallFibre

The first part of `BallFibre` is the product of a complex coordinate and `BallBase n`. The second is the product, over $v\ne v_0$, of complex vectors with $n$ coordinates. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source#L24)

### L29 smul_re_im

In $\mathbb C$ we have $a=\operatorname{Re}a+(\operatorname{Im}a)i$. Applying this equality to the scalar action gives $az=(\operatorname{Re}a)z+(\operatorname{Im}a)(iz)$ by additivity and associativity of scalar multiplication. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source#L29)

### L34 IsPeriodMap.finrank_eq_abelianDim

The real-linear isomorphism $Q$ makes the real dimension of $V$ equal to that of $(E\otimes_{\mathbb Q}\mathbb R)^n$. The latter is $2\#n$ times the number of infinite places of $E$, and the former is $2\dim_{\mathbb C}V$. Dividing by $2$ gives `abelianDim`. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=35#L34)

### L37 IsPeriodMap.ratConj_eq

Let $Z$ be the complex matrix of $z$ at $v_0$. For any column vector $u$, view it as a real vector with component $u$ at every infinite place. Apply $R^{-1}F$ to the period identity of $Q$ and take the $v_0$ component. By $FQ=R\,\mathrm{realVecAction}(z)$, acting by $i\ell$ first gives $iZ\ell u$. Because $F$ is complex-linear, applying $F$ before multiplying by $i$ gives the same value. The period identity for $R$ then gives $iJZu$. Cancel $i$ and compare for every $u$ to get $Z\ell=JZ$. Right multiplication by $Z^{-1}$ gives the `ratConj` equality. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=40#L37)

### L44 IsPeriodMap.complexMul

For $c=(c_v)_v$, multiply each infinite-place component of the real vector space by $c_v$ and transport the map through $Q$ to a continuous real-linear map $M_c$ on $V$. Componentwise multiplication commutes with the operator in the period identity, which is $i\ell$ at $v_0$ and $i$ elsewhere. Thus $M_c$ commutes with multiplication by $i$ on $V$. Real linearity and `smul_re_im` make it commute with all complex scalars, hence it is continuously complex-linear. Componentwise multiplication respects zero, addition, one and multiplication, and conjugation preserves these identities. Thus $c\mapsto M_c$ is the claimed ring homomorphism. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=47#L44)

### L54 Model

A `Model` gives a base object $Z$ over $\operatorname{Spec}R$ and covers $W_i$ indexed by finite sets $i$ of pairs of nonzero divisors and positive unitary similitudes. The model specifies allowed finite adelic elements $s_i$ with $1\in s_i$ and a leg $W_i\to Z$ for every level coset $q$. For fixed $j$ and positive similitude $g$, all sufficiently large $i$ satisfy $g\in s_i$ and admit a map $W_i\to W_j$ whose composite with the leg for $q\in s_j$ is the leg for $gq$. For each $i$, a finite deck group acts on $W_i$. Every deck transformation left-translates the legs for $s_i$ by some element of the level group. The leg for the identity coset is a Galois cover for this action.

The structure also gives multiplication maps $m_\alpha:Z\to Z$. Marked moduli points surject onto the complex points of each $W_i$. Two such points have the same image by the identity leg exactly when some $z$ gives a level isomorphism. For an allowed $g$, the leg of $g$ followed by $m_\alpha$ equals acting on the moduli point by $(g,\alpha)$ and then taking the identity leg. The scheme $Z$ is smooth of relative dimension $d$ and proper. Each $W_i$ is relatively projective and reduced.

Suppose $g$ is allowed, the characteristic polynomial of $z$ is separable, the moduli point's reflection is the specified eigen-reflection, and $z$ gives a level isomorphism from the acted-on point to the original one. The two legs then have the tangent-space relation given by the tangent polynomial `localTerm`. For a safe place $w$, if $\mathfrak p$ contains the image of the prime ideal at $w$ and the relevant Hecke isogenies are all allowed, put $q_w=p^f$ and let $r(A)$ be the dimension of the subspace $A$ over the residue field. The Hecke legs must satisfy `CongruenceRelation`, with coefficient $(-1)^{r(A)}q_w^{\binom{r(A)}2}$ and Frobenius exponent $(\#n-r(A))f$ for $A$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=83#L54)

### L89 polarisationForm

Use $y_v,z_v$ for the components of $y,z$ at $v$. Define the form by
$$
\sum_v 2\,\operatorname{Re}\bigl(\Phi_v(\xi) z_v^{\mathrm H}\Phi_v(\beta)y_v\bigr).
$$
Expanding the matrix product and finite sum gives additivity and real homogeneity in $y$. The same holds in $z$ because conjugation, real part, and finite summation are real-linear. Thus `LinearMap.mk₂` makes the expression a real bilinear form. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=91#L89)

### L95 PeriodMap

The data are the matrix $\beta$, a continuous real-linear isomorphism $Q$ and a `LatticeForm` $B$ on `classLattice`. Require $\beta,g$ to satisfy `IsFrameFor` and $Q$ to satisfy `IsPeriodMap` for $\ell$. The real part of $B$ is symmetric, and the Riemann form of $B$ pulls back through $Q$ to $\operatorname{polarisationForm}(\beta)$ and satisfies `IsPosRiemann`. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=101#L95)

### L105 ψf_unit_eq_one

Fix $a$ with $\psi_f(a)=1$. The continuous function $u\mapsto\psi_f(ua)$ on $\widehat{\mathbb Z}$ has value $1$ at all integers by $\psi_f(ma)=\psi_f(a)^m$. Density by `dense_Ô` makes the function identically $1$, so $\psi_f(\nu a)=1$. Conversely apply the same implication to $\nu a$ and $\nu^{-1}$ to get $\psi_f(a)=1$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=108#L105)

### L110 polarisationForm_toRealVectors

On the rational $E$-coordinates of $y,z$, the map `toRealVectors` applies $\Phi_v$ at each $v$. Thus the term at $v$ is $2\operatorname{Re}\Phi_v(\xi z^{\mathrm H}\beta' y)$. By `trace_eq_sum_Φ`, each conjugate pair of embeddings of the CM field contributes twice its real part. The sum is therefore $\operatorname{Tr}_{E/\mathbb Q}(\xi z^{\mathrm H}\beta'y)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=112#L110)

### L116 fourierChar_polarisationForm

By `polarisationForm_toRealVectors` and `ψf_eq`, the left side equals the value of $\psi_f$ on the finite adelic image of $\xi z^{\mathrm H}\beta' y$. Map $y,z,\beta'$ into the finite adeles. From $g^{\mathrm H}\beta'g=aI$ we get $\beta'=a(g^{-1})^{\mathrm H}g^{-1}$. Substitution absorbs the conjugate transpose into $g^{-1}z$, so the character input is $a\xi(g^{-1}z)^{\mathrm H}(g^{-1}y)$. These column vectors are the `frameCoords`, giving equality. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=121#L116)
