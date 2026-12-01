# Norm invariance of Bessel integrals under left translation

Let $W:G_1\to\mathbb C^I$ be a Bessel vector. Unipotent translation multiplies it by a complex scalar of modulus one. Translation by the compact unitary subgroup acts through a unitary representation. The following argument combines the two laws for left translation by any fixed element of the Bessel subgroup. [The two transformation laws for Bessel vectors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean#l22-isbesselfunction "Starts at the first subsection for these definitions or lemmas")

### L15 IsBesselFunction.enorm_integral_besselS_mul

Take $s\in\mathcal S$. The Bessel subgroup decomposition gives $s=u\iota(h)$ with $u\in\mathcal U$ and $h\in U(\kappa)$. Put $\lambda=\exp(\sigma(u)-\overline{\sigma(u)})$, so $|\lambda|=1$. If $T_h$ is the unitary operator on $\mathbb C^I$ coming from the representation, the two transformation laws give

$$
W(sgy)=\lambda T_hW(gy).
$$

Given any complex weight $\beta(y)$, the operator $\lambda T_h$ commutes with multiplication by $\beta(y)$. It is independent of $y$ and is an invertible continuous complex-linear isometry, so it can be pulled outside the vector integral. The two integrands are integrable simultaneously, because the inverse is continuous as well. When they are not integrable, both Lean Bochner integrals take the default value zero. In the integrable case, taking norms gives

$$
\left\|\int\beta(y)W(sgy)\,d\mu(y)\right\|
=\left\|\lambda T_h\int\beta(y)W(gy)\,d\mu(y)\right\|
=\left\|\int\beta(y)W(gy)\,d\mu(y)\right\|.
$$

Equality of the ordinary norms gives equality of their extended nonnegative versions. [Decomposition of a Bessel element into a unipotent factor and an embedded unitary factor](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean#l32-exists_besselu_mul_tobesselh) · [Lean source · Commuting the fixed isometry with the integral](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean&view=source&end=20#L15)

### L22 IsBesselFunction.enorm_besselS_mul

In the norm formula for the integral, take $\beta\equiv1$, $\mu=\delta_1$ and $g=y$. The Dirac integrals give $W(sy)$ and $W(y)$ respectively, so $\|W(sy)\|=\|W(y)\|$. [Lean source · Evaluation using the Dirac measure at the identity](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean&view=source&end=23#L22)
