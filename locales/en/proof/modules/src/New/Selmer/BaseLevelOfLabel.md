# Constructing a common base level with label projections

### L23 exists_baseLevel

Assume the label family $c$ is apt for the auxiliary pair $O$ and the ramification set $Q$ of the twist $\vartheta$ meets the auxiliary conditions. We seek a base level $B$ containing the image of the label projection $e_c$, with $M_ke_c$ preserving integrality and the representations attached to $B$ having a common jump type and a specified local annihilating polynomial. Here $M_k=D.\mathrm{chosenGroupOrder}$. [Lean source · The three requirements on the base level](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=31#L18)

**Take the fixed space of the label idempotent.** Use translations by the local groups at the auxiliary places, restricted to the space for the given level group and character. After passing to the finite groups at the chosen places, denote the action of the central label idempotent by $\rho$. The original forms embed in this space via their smooth forms, with $\rho$ acting on the image as $e_c$. Take the underlying space of $B$ to be the image of the fixed space $\rho=1$ in the space of smooth forms. Operators commuting with the relevant local action preserve this space. Since $e_c^2=e_c$, its image is fixed by $\rho$ and satisfies the level constraints of the base level. [Lean source · Fixed space and level conditions](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=50#L32)

**Clear the denominator of the projection.** The central label idempotent is a linear combination of elements of the finite group, with common denominator coming from its order. Aptness ensures that order divides $M_k$. After multiplying by $M_k$, each term uses integral character values and a finite-order determinant character of norm $1$. The translations preserve integrality as well. Therefore the $M_k$ multiple of $e_c$ sends integral forms to integral forms. [Lean source · Check integrality term by term](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=56#L50)

**Identify the normalized representations at the base level.** For an eigensystem at a finite level outside the bad places, choose a nonzero eigenform. It is spherical off the specified level. At each chosen place the label fixed-space condition gives a nonzero parahoric-type component. Local–global compatibility gives the label $c_i$ with $\#n-\#r$ additional trivial roots. Multiplying by the normalizing character gives the label $\widetilde c_i(X)(X-1)^{\#n-\#r}$ and the same jump type $J$ determined by the weights of the auxiliary pair and the fixed normalization. At places in $Q$, the level character gives parahoric type $(1,\psi_w^{-1})$. The inertia lemma therefore gives

$$
(N(g)-\vartheta^{-1}_{\ell}(g)I)(N(g)-I)=0,
\qquad g\in I_{Q\cup\overline Q},
$$

Here $N$ is the normalized representation, $\vartheta^{-1}_{\ell}$ is the $\ell$-adic realization of the inverse character, and $I_{Q\cup\overline Q}$ is the union of the inertia groups at those places. These are the required labelled-column and inertia conditions. [Lean source · Sphericity, labels, and normalization](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=74#L57) · [Construction of the labelled column](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l187-islabelledcolumn_of_hasproductlabel) · [The quadratic annihilating identity at auxiliary places](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l130-normalisedrep_quadratic_on_inertia)

[Lean source](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=74#L23)
