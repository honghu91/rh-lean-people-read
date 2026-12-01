# Total mass and right invariance of unitary group measures

The measure is defined by a density in Cayley coordinates. The normalizing constant is the product of the areas of the unit spheres in successive complex dimensions. [Cayley density and Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean)

After separating a row and column, the Schur complement calculation gives the sphere area contributed by each integration. [Integrating the Cayley density over a row and column](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean#l13-lintegral_cayleydensity_skewcolumnequiv)

### L18 isProbabilityMeasure_haarU

Write $I_N$ for the unnormalized Cayley density integral when $J=I$, and $V_N=\prod_{k=1}^N 2\pi^k/(k-1)!$. The Cayley denominator for the compact unitary group is invertible throughout the real coordinate space, so the total mass is $I_N/V_N$. For $N=0$ the matrix space is a single point and $I_0=V_0=1$. [Lean source · Expressing the total mass as a density integral and treating dimension zero](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=21#L14)

For $N>0$, choose an index and split the real coordinates into those of its row and column, denoted $\theta$, and those of the remaining square block, denoted $\eta$. This coordinate rearrangement preserves measure. For fixed $\eta$, integrating over $\theta$ gives $\frac{2\pi^N}{(N-1)!}$ times the Cayley density in dimension $N-1$. Integrating over $\eta$ then gives

$$
I_N=\frac{2\pi^N}{(N-1)!}I_{N-1}=V_N .
$$

The last equality follows by induction and the definition of $V_N$, so $\operatorname{vol}(U(N))=1$. [A row and column integral contributes the sphere area](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean#l13-lintegral_cayleydensity_skewcolumnequiv) · [Lean source · Splitting the coordinates and inducting on dimension](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=24#L22)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=24#L18)

### L26 Probability measure for the all-positive signature

The diagonal matrix of the all-positive signature is the identity. Identifying the form with $I$ gives total mass one by the preceding result. [Lean source · The all-positive signature matrix is the identity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=27#L26)

### L29 Right invariance of the unitary group measure

Let $J$ be a Hermitian involution and let $h\in U(J)$. Apply the two-sided invariance theorem for Cayley measure with left factor the identity and right factor $h$. Right translation $g\mapsto gh$ therefore preserves measure. [Two-sided invariance of Cayley measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l173-measurepreserving_haaru) · [Lean source · Specializing the measure preservation theorem to right translation](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=30#L29)
