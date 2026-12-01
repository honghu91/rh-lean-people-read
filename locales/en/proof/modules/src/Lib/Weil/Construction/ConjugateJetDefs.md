# Finite coordinates, tight frames, and conjugate theta jets

### L17 finiteImage

Embed $\gamma\in E^I$ diagonally in the finite adeles coordinatewise, then multiply by the idele $\alpha^{-1}$ from the Weil data. The resulting coordinates are $\operatorname{finiteImage}(\gamma)_i=\alpha^{-1}\gamma_i$. Thus the condition of lying in the standard integral lattice is equivalent to the original coordinates lying in $\alpha\widehat{\mathcal O}_E$. [Lean source · diagonal embedding followed by division by the scale](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=17#L15)

### L21 IsTightFrame

Fix a finite family $(w_i)$, multiplicities $m_i$, and a natural number $M$. Require first that all $\alpha^{-1}w_i$ be integral at the finite places. For the matrix condition, take the embedding vectors of $w_i$ in the CM type as columns and require their weighted outer products to satisfy

$$
\sum_i m_i\,\Phi_\sigma(w_i)\overline{\Phi_\tau(w_i)}=M\delta_{\sigma,\tau}.
$$

This is the tight-frame condition with multiplicities. [Lean source · finite integrality and the complex matrix identity](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=22#L19)

### L24 IsTightFrame.repeat_vectors

Replace the index $i$ by $(i,j)$, where $j$ runs through $\{0,\ldots,m_i-1\}$, and give each new index weight $1$. Every copy satisfies the same integrality condition. The sum over the new indices for an original $i$ contributes $m_i$ times that term, so the tight-frame identity has the same $M$. [Lean source · recombining the sum over copies](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=25#L24)

### L30 Space.VacuumExpansion

For given $F$, a natural number $N$, and $\delta\in E$, this data consists of a nonempty finite index set $J$, finite shifts $x_j$, and a common natural number multiplier $m$. Each $\delta x_j$ is integral, and $|J|=N^{2fn}$, where $f$ is the number of infinite places and $n$ the rank. Write $v_0$ for the vacuum and $T_x$ for the finite Heisenberg translation by the adelic vector with finite part scaled by $\alpha$. For every complex-linear functional $\ell$, require

$$
\sum_{j\in J}m\,\ell(T_{x_j}v_0)\,T_{-x_j}F
=|J|\ell(F)\,v_0.
$$

This identity reconstructs a vacuum multiple from the finite translates and is required for every functional. [The vector for finite Heisenberg translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l40-finvec) · [Lean source · indices, integrality, cardinality, and orthogonality identity](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=36#L27)

### L40 Space.IsJetConjugate

Write $T_t(f)$ for the theta jet as a formal power series. Applying the coefficient map $\sigma$ to $T_t(f)$ must give the series obtained from $T_{t'}(f')$ by renaming the variables at the infinite places by $\pi^{-1}$. The coordinate indices within each place are unchanged. [Lean source · coefficient map and renaming by the inverse permutation](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=42#L38)

### L44 Space.constantCoeff_jetSeries

Take the all-zero multi-index of the jet. The scaling factor and order-zero factorial are both $1$, and the Fock vector for the monomial $1$ is the vacuum. Integrating against the real vacuum gives $\operatorname{projReal} f$, so the remaining theta functional is $\theta(\operatorname{projReal} f)$. [Definition of the jet series](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean#l32-spacejetseries) · [Lean source · evaluating the constant term](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=45#L44)
