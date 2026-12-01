# A common row representation for all twists

### L29 exists_row_for_all_twists

Assume the labels for the untwisted auxiliary pair are apt. Let $R$ be a labelled column of rank $\#r$ with no extra level, and write $J_\sigma$ for its jump multiset. Suppose the linear Hecke coefficients of the spherical system $b$ converge to $\operatorname{tr}R(g)$ along the Frobenius filter approaching each $g$. Twist $R$ by the algebraic avatar of $O.a^{-1}$ using the integer parameter $a=(\#r-t)/2$, where $t=O.\mathrm{rankDiff}$. Aptness gives the required parity. The twist normalizes the inertia labels and subtracts $a-\operatorname{cmSign}(\sigma)O.\mathrm{weight}(\sigma)$ from each jump at $\sigma$. By hypothesis the resulting jumps satisfy the row-type condition. The lemma converting labelled columns to rows now gives the row representation $T$, using only the original $R$ and the untwisted auxiliary pair. [Twisting a labelled column](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l167-islabelledcolumntwist_avatar) · [Obtaining a row from a labelled column](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l67-islabelledcolumnisrow) · [Frobenius filter](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l58-mostfrobeniiat) · [Lean source · Choosing the row representation](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=36#L24)

For any twist $\vartheta$, take a corresponding lift eigenform, whose attached representation normalizes to $N_\vartheta$. At the split places of the Frobenius filter, the spherical theta correspondence gives an identity of complete Hecke generating polynomials. The polynomial for the lift equals the source polynomial times the factors for the trivial summand, with the indicated normalizing scalars. Setting the variable to $0$ gives the constant normalization. Taking the negative derivative at $0$ gives the first coefficient, since this derivative of $\sum_i(-X)^i q^{\binom i2}T_i$ at $0$ is $T_1$. Evaluate the two algebraic avatars on Frobenius. The source term becomes the first coefficient corresponding to $\vartheta_\ell^{-1}\operatorname{tr}T$, and the contribution of the trivial factors to the normalized derivative is $1+q+\cdots+q^{t-1}$. [Lean source · Two evaluations of the Hecke generating polynomial at zero](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=55#L40)

Take limits along the Frobenius filter approaching any $g$. Attachment makes the first lift coefficient converge to the normalized trace. By hypothesis the first source coefficient converges to the trace of the original representation, and the preceding twist converts this to the row trace. The cyclotomic character and the algebraic avatars are continuous. Uniqueness of the limit gives

$$
\operatorname{tr}N_\vartheta(g)
=\vartheta_\ell^{-1}(g)\operatorname{tr}T(g)
 +\sum_{0\le e<t}\operatorname{cyc}_\ell(g)^{-e}.
$$

Thus the same $T$ satisfies the required trace identity for every twist. [Lean source · Limit giving the trace identity](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=54#L36) · [Full identity required of a row](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l108-hasrow)

[Lean source](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=55#L29)

### L61 exists_hasRow_auxPair

Given a Hecke eigensystem $p$ that occurs among the good forms, take a nonzero form $z$ in the intersection. The good projector is the sum of finitely many label projectors, so at least one good label projector is nonzero on $z$. Map $z$ to the standard automorphic form space with its infinite-type parameter and prescribed level. The realization map intertwines local translation and the Hecke action, so the image of $z$ still has system $p$ and a nonzero component for the chosen label. [Lean source · Choosing a nonzero form with the same eigensystem](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=74#L57)

For the $j$-th untwisted auxiliary pair, this good label is apt. The nonzero local label components give the product label. Spherical compatibility and the attached representation provide a labelled column of rank $\#r$. The characteristic polynomial coefficients of the attached representation converge along the Frobenius filter. Negating the coefficient just below the leading term gives trace convergence. Finally, use the decreasing order of the parameter entries to identify the jumps of the infinite type. The shifted multiset is exactly the one in the row-type lemma. The preceding result supplies the row for $p$ simultaneously for every twist. [Lean source · Checking the label, trace, and jumps](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=89#L74) · [Aptness of the good label for the auxiliary pair](/proof/notes?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean#l22-isapt_auxpair) · [Computing the row jumps](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l35-isrowtype_auxpair) · [A common row for all twists](#l29-exists_row_for_all_twists)

[Lean source](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=89#L61)
