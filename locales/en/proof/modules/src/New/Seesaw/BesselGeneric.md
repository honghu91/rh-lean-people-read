# Support and transformation law of Bessel Poincaré series

### L14 Data.filling_fits

The data for the space at grade zero satisfy the five conditions of the filling model. At each infinite place use the Bessel system supplied by the existence lemma, index it by the standard Bessel frame, and take the chosen idempotent cuspidal kernel. The lattice basis formula expresses the finite frame as a product of a scalar, a central element on the column side, the filling lattice basis, and an integral invertible matrix. That matrix reduces to the identity at the chosen place. Finally $\eta$ in the finite frame formula is the inverse scalar matrix of $\mathrm{latticeScale}(0)$, so it commutes with every element of the column group. [The five conditions of the filling model](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l26-fillingfits) · [Lean source · Checking the conditions from the lattice basis](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=22#L13)

### L27 Data.columnCoords

Translate the column form on $X_0$ on the right by the central scalar $\mathrm{latticeScale}(0)$. Translation by the inverse scalar inverts this map. Evaluate at the double-coset representatives in Weyl coordinates, then use the Weyl–Bessel coordinate isomorphism supplied by the filling model to obtain Bessel coordinates in each class. [Lean source · Composing central translation with the filling coordinate map](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=28#L24)

### L32 Data.goodProjTranslate

For $s\in\mathcal G$, first right-translate the principal-level form at grade zero by $s$. Apply the idempotent $e_0$ of the good forms and multiply by $|\mathcal G|$. Taking the image of $e_0$ as the target gives the linear map $y\mapsto|\mathcal G|e_0(sy)$. [Lean source · Right translation, idempotent projection, and normalization](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=33#L30)

### L40 Filling.Fits.poincare_rat_mul

For $\gamma\in\Delta$, expand the Poincaré series at $\gamma g$. The group element in each summand of the inner sum is $\gamma'\gamma$. Right multiplication by $\gamma$ permutes $\Delta$ bijectively, so the inner sum is unchanged. Summing over classes and coordinates gives left $\Delta$-invariance. [Lean source · Reindexing the series by right multiplication](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=41#L38)

### L46 Filling.Fits.exists_besselFin_mul_mem_of_ne_zero

If the Poincaré series over the Bessel subgroup is nonzero at $g$, some rational Bessel translate contributes a nonzero cutoff term for one class and coordinate. By the definition of the cutoff, the finite component of that translation followed by the degree-zero block matrix from its class representative and $\eta$ takes $g_f$ into the standard principal level. Both left multipliers lie in the finite Bessel subgroup, so their product is the required element. [Finite level condition for the cutoff](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l96-cutbessel) · [Lean source · Without such a finite translation every cutoff term vanishes](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=50#L43)

### L58 Filling.Fits.poincare_bessel_normal_form

Let $P_\psi$ be the Bessel Poincaré function of the column $\psi$. Given a unipotent $n$, a degree-zero block point $a$ and a point $x$ with $x_f$ in the standard principal level, evaluate $P_\psi(n\,\iota_X(a)x)$. Factor $a_f\eta$ as a rational point times a column-class representative $d$ times a column-level element. By strong approximation in the unipotent group, choose a rational unipotent $u$ so that $u_f^{-1}n_f$ lies in the principal level after conjugation by the corresponding column point. Left invariance under the rational Bessel group removes $u$ and the rational point in the column factorization. This reduces the evaluation to the finite principal-level condition for $d$. [Strong approximation for the unipotent group at principal level](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l125-fillingexists_besselu_approx) · [Lean source · Column-class factorization and rational approximation](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=71#L63)

At the reduced point, the finite coordinates of any nonzero cutoff term give a Bessel-group congruence relative to $d$. Class uniqueness forces that term to have index $d$ and its rational element to lie in the lattice unipotent subgroup for $d$. Thus only the unipotent sum for this class remains. The sum of the cutoffs over this subgroup is $1$, and the Bessel function contributes the same factor at all its points. This leaves the dot product of $A(\psi(d))$ with the infinite-place Bessel function. [The finite Bessel congruence identifies the class](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l145-fillingeq_and_mem_classunip_of_bessels) · [Summing the cutoff over the class unipotents](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l116-tsum_cutbessel_classunip) · [Lean source · Reducing the full series to the representative $d$](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=83#L69)

Return to the original point. Rational covariance on the degree-zero block recovers $\psi(a_f\eta)$ from $\psi(d)$. Equivariance of the infinite-place Bessel coordinates moves $a_\infty$ onto the Weyl coefficient as the action of $a_\infty^{-1}$. The unipotent direction contributes an additive character. The finite approximation makes the finite character trivial after removing the rational $u$, and the global additive character is trivial on that rational $u$. The remaining character is therefore $\chi(n)=\psi_E(-(g\varpi)^{-1}\operatorname{simpleRootSum}(n))$, where $g,\varpi$ are the filling data. We obtain

$$
P_\psi(n\,\iota_X(a)x)
=\chi(n)\,A\bigl(a_\infty^{-1}\cdot\psi(a_f\eta)\bigr)\cdot W(x_\infty).
$$

[Lean source · Recovering the Weyl coefficient, the Bessel function, and the global character](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=95#L84)

[Lean source](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=95#L58)

### L101 Filling.Fits.isGeneric_poincare

On each open coset of the finite principal level consider the function and its unipotent translates. If all translated values vanish, use the zero function on this coset. Otherwise the support lemma gives a finite Bessel element that moves a nonzero translated point into the principal level. Factor the corresponding inverse translation into a unipotent element and a degree-zero block. The same factorization works throughout the open coset because its points differ by right multiplication in the principal level. Apply the preceding normal form to factor out the common character $\chi(n)$ of the variable unipotent element. The remaining expression is continuous. Taking $n=1$ identifies it with the original function there. The open cover gives global continuity and the unipotent transformation law. Left invariance under the rational Bessel group follows by reindexing the series. [Lean source · Local continuity from the support and Bessel factorization](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=116#L101)

Write the grading shift matrix as $c$ times the Bessel character matrix. For $\sigma=\operatorname{simpleRootSum}(n)$, its unscaled Bessel matrix has trace pairing with $n$ equal to $\sigma+\overline{\operatorname{simpleRootSum}(n^{-1})}=\sigma-\bar\sigma$. Since $\bar c=c$ and $\bar j=-j$, the input of the trace character is the average of $jc\sigma$ and its conjugate. The standard additive character has the same value on this average as on $jc\sigma$. Substituting $jc=-(g\varpi)^{-1}$ gives the character $\chi(n)$ from the normal form. This verifies all three genericity conditions. [Trace and inverse formulas for the Bessel character matrix](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l88-fillingbesselcharmatrix "Starts at the first subsection for these definitions or lemmas") · [Lean source · Identifying the unfolding character using the grading scale](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=123#L117)

[Lean source](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=123#L101)
