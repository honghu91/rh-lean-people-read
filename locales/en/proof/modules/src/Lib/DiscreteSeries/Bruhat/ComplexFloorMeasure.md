# Heisenberg convolution and unipotent Haar measure at a complex place

### L17 freeGaussian

For every $b<l$ read, in the column indexed by $e_b^*$, the entries of floor greater than $b$ and the imaginary part at index $e_b$. Add the squared moduli of these complex entries and the square of that imaginary part, and sum over $b$ to get $Q_l(g)$. Define $G_l(g)=\exp(-\pi Q_l(g))$. [Lean source · reading the free coordinates from the dual columns](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=19#L15)

### L21 lintegral_freeGaussian_ascConv

Induct on $l\le\varrho$ to prove that the integral of $G_l$ against $\eta_{<l}=\eta_0*\cdots*\eta_{l-1}$ is $1$. For $l=0$ the function is $1$ and the measure is the point mass at the identity. In the inductive step write a group element as $\nu h$, with $\nu$ almost everywhere in $\mathcal N_{<a}$ and $h=\nu_a(v,\mathrm i r)$ parametrized by the Heisenberg measure of floor $a$. The element $h$ fixes the earlier dual columns, so the earlier Gaussian factor is unchanged. The free vector entries of column $a$ are $v$ and the new imaginary part is $r$. The Hermitian quadratic term is real, and the earlier unipotent factor leaves these coordinates unchanged. Thus

$$
G_{a+1}(\nu h)=G_a(\nu)\exp\bigl(-\pi(\|v\|^2+r^2)\bigr).
$$

The latter Gaussian integrates to $1$ against the product of standard complex and real Lebesgue measures. The earlier integral is $1$ by induction. [Integral of the standard Gaussian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l74-lintegral_gaussian_eq_one) · [Lean source · extracting the new Gaussian factor and integrating the convolution](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=32#L21)

### L39 ascConv_heisenbergMeasure_eq_besselHaar

Set $\alpha=\eta_{<\varrho}$ and let $\mu$ be the Bessel unipotent Haar measure normalized using the free coordinates. The measure $\alpha$ is supported on $\mathcal U$ and is invariant under both its left and its right translations. The preceding lemma gives $\int G_\varrho\,d\alpha=1$. In the free coordinates $\mu$ is Lebesgue measure. Using $g^{-1}=J_1^{-1}g^*J_1$ for the unitary matrices, the sum of squares for $G_\varrho(g^{-1})$ is the standard sum of squares in these coordinates. Hence $\int G_\varrho(g^{-1})\,d\mu(g)=1$ as well. [Invariance of the convolution under both unipotent translations](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l455-ascconv_heisenbergmeasure_invariant) · [The free-coordinate map preserves Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l197-measurepreserving_freeentries_besselhaar) · [Lean source · comparing the free coordinate sum of squares for the inverse matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=52#L45)

For a nonnegative measurable test function $f$, consider $\iint G_\varrho(y^{-1}x)f(y)\,d\alpha(x)d\mu(y)$. Integrating first in $x$ gives $\int f\,d\mu$ by left invariance and normalization of $\alpha$. Swap the integrals and use the left translation $y=xz$ for $\mu$. Right invariance of $\alpha$ then gives $\int f\,d\alpha$ times $\int G_\varrho(z^{-1})\,d\mu(z)=1$. Hence the measures agree. [Lean source · identifying the two integrals](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=49#L34)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=52#L39)

### L54 exists_chart_ascConv_cellLaw

Start with $g_0=1$. For $j+1$ coordinates, define $g_{j+1}(c)=\operatorname{cellChart}_j(c_j)g_j(c_0,\ldots,c_{j-1})$ by multiplying the group element for the previous $j$ coordinates on the left by the single-floor element for the new coordinate. The cell maps and multiplication are measurable. By the order of convolution and inversion, $\operatorname{cellLaw}_0*\cdots*\operatorname{cellLaw}_{j-1}$ is the pushforward of the product density $\prod_{a<j}\operatorname{cellDensity}_a(c_a)$ along $c\mapsto g_j(c)^{-1}$. Each induction step follows by Fubini and separation of the last coordinate. [Definition of the cell-coordinate measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l97-celllaw) · [Lean source · recursive construction and expansion of the product measure](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=62#L54)

Assume every $c_a$ is a unit and $j\le\varrho+1$. If $j\le\varrho$, each cell element is the single-floor Weyl element, and the product gives the element $w_p$ of length $j$. If $j=\varrho+1$, the final cell element commutes with the preceding Weyl elements, so it can be placed to the right of $w_{p,\varrho}$. [Lean source · evaluating at unit coordinates to obtain the Weyl element and the last-floor representative](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=62#L57)
