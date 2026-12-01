# Algebraic automorphic forms, support, and the invariant pairing

### L19 sub_one_mem_span_iff_atPlace

Let $g\in K_f$ and let $y$ be an entry of $g-I$. Integrality of $g$ gives $y\in\widehat O_E$. The principal-ideal valuation criterion for finite adeles reduces $y\in a\widehat O_E$ to checking $v_u(y_u)\le v_u(a)$ at every finite place $u$ containing $a$. Projection to that place is a ring map, so $y_u$ is the corresponding entry of $g_u-I$. [Valuation criterion for a principal ideal of the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l49-mem_span_iff_valuation_le) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=21#L19)

### L23 inf_supportedOn_le_principalLevel

Let $g\in K_f$ and suppose $g$ is supported in $S\cup\bar S$. If $u$ contains $a$, the hypothesis excludes $u\in S$. It also excludes $\bar u\in S$, since applying the hypothesis at $\bar u$ would give $a\notin u$. Thus $g_u=I$. Every entry of $g_u-I$ has valuation zero and meets the inequality of L19. Hence all entries of $g-I$ lie in $a\widehat O_E$, precisely the principal congruence condition. [The principal congruence level](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l63-principallevel) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=26#L23)

### L28 block_embFin

The finite embedding of the standard space maps the coefficients in $E$ entrywise to finite adeles. Reindexing by $\varepsilon$ and forming $\operatorname{diag}(\gamma,1)$ commute with this map, which preserves $0$ and $1$ and commutes with submatrices. Comparing entries gives the identity. [The finite embedding for the standard space](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l190-stdspace_embfin) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=30#L28)

### L37 Space.forms

Among functions on the finite adelic group $G_f$ with values in the weight space, require an open right stabilizer and the covariance identity $f(\operatorname{embFin}(\gamma)g)=\rho_\kappa(\gamma)f(g)$ for each rational element $\gamma$. This is the intersection of smooth functions with the subspace satisfying covariance. [Definition of smooth forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l26-smoothform) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source#L37)

### L41 Space.formTranslation

Put $\pi(a)f(g)=f(ga)$. Rational left multiplication commutes with right translation, preserving covariance. The new right stabilizer is the conjugate of the old stabilizer by $a$, so it is open and smoothness is preserved. Right regular translation therefore restricts to a representation on the form space. [Right translation on smooth forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l29-smoothformrep) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=42#L41)

### L47 pairing_mem_smoothInvariants

Set $b(g)=B(\phi(g),\psi(g))$. Rational left multiplication acts by $\rho_\kappa(\gamma)$ on both arguments. Invariance of $B$ gives $b(\operatorname{embFin}(\gamma)g)=b(g)$. The intersection of the two right stabilizers is open and fixes $b$, so the right stabilizer of $b$ is open. Thus $b$ is a smooth left-$\Gamma_f$-invariant function. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=49#L47)

### L54 smoothPairing

Use the preceding function $b$ in the class integral normalized by $K_f$. Pointwise pairing is additive in the first argument, takes scaling by $c$ to scaling by $\sigma(c)$ there, and is complex-linear in the second argument. The class integral preserves addition and commutes with multiplication by a complex scalar as an additive map. The integrated pairing has the same semilinearity and linearity. [Additivity and compatibility with additive maps for the class integral](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l176-classintegral_add "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=56#L54)

### L58 smoothPairing_formTranslation

Simultaneous right translation by $a$ replaces the integrand $b(g)$ by $b(ga)$. Take the additive map in the class integral translation formula to be the identity. The integral, hence the pairing, is unchanged. [Right translation of the class integral](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l180-map_classintegral) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=59#L58)
