# A moved Weil vacuum is an admissible finite average

## Averaging coefficients from the lattice index

### L12 isAdmissibleComb_weil_vacElem

Write $\Lambda=\widehat{\mathcal O}_E^n$. Let $g$ be a finite adelic unitary matrix, put $\Delta=\Delta_f(g)$, and suppose $cC=\Delta$. Use the index

$$
I=[\Lambda:\Lambda\cap g^{-1}\Lambda]=|\Delta|^2 .
$$

The index $I$ is a positive integer. The Weil vacuum formula writes $\omega(g)\mathrm{vac}$ as $\Delta/I$ times the sum of $\rho_f(gy)\mathrm{vac}$ over representatives $y$ for the cosets of the lattice intersection in $\Lambda$. [Proof · The lattice index is the squared modulus of the multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l181-norm_finmultiplier_sq) · [Lemma · The coset-sum formula for the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l215-spaceomega_vacelem_sum) · [Lean source · Use the nonzero index to obtain a finite set of cosets](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=18#L12)

For $\omega(g)\rho_f(x)\mathrm{vac}$, equivariance moves the translation outside the Weil operator, so $\rho_f(gx)$ acts on $\omega(g)\mathrm{vac}$. Composing it with each $\rho_f(gy)$ gives a finite-order phase $\zeta_y$ times $\rho_f(g(x+y))$. By hypothesis all $g(x+y)$ belong to the allowed set $A$. Since $\Delta/I=cC/I$, each term is the coefficient $c/I$ times the generator $C\rho_f(g(x+y))\mathrm{vac}$ with its phase. [Lemma · Equivariance of the Weil action with Heisenberg translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l61-spaceomega_finheisop) · [Lemma · Composing translations introduces a finite-order phase](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l29-spacerho_finvec "Starts at the first subsection for these definitions or lemmas") · [Lean source · Expand the translated vacuum and identify the index of each term](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=22#L19)

By hypothesis $d c/I$ is integral away from $q$, giving the denominator parameter $d$. If the condition $p$ holds, every field automorphism $\sigma$ of the complex numbers satisfies $|\sigma(c)|\le1$. The integer $I$ is fixed by $\sigma$, and each $\sigma(\zeta_y)$ has absolute value $1$. Summing over the $I$ cosets, the sum of the absolute values of the coefficients is at most $I|\sigma(c)|/I\le1$. When distinct cosets have the same index, collecting their terms cannot increase this sum, and integrality is preserved by addition. This proves admissibility with size parameter $1$. [Proof · Collect repeated indices and replace finite-order phases](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l52-isadmissiblecombof_eq_isoffinorder_smul) · [Lean source · Verify the denominator, size, and replacement of phases](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=22#L19)

[Lean source](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=22#L12)
