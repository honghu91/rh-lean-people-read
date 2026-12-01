# Transferring Hecke traces, determinants, and dimensions between spaces of good forms

The row space comes from $Y_0$, while each individual lift starts from good forms on $W_j$. The comparison below lets us identify a Hecke operator on $W_j$ by the Rallis inner product formula and then use its determinant on the row space. [The good idempotent and the row space](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l115-datagoodforms) · [Volume estimates for the row space](/proof/grh#体积比与共体积下界)

### L27 Data.exists_common_hecke_rallis

Assume that $V,V'$ both satisfy the gap conditions at the infinite places, so the spaces of principal-level fixed forms are finite-dimensional. Suppose that the series of Rallis terms weighted by $a,a'$ converge on the two spaces for every pair of vectors, with limits $B,B'$. We seek a single $p$ with $B(z,y)=a\langle z,p_Vy\rangle$ and $B'(z,y)=a'\langle z,p_{V'}y\rangle$.

Fix a term and choose its finite adelic coset representative $r$. Let $K$ be the principal level subgroup and set $H=K\cap rKr^{-1}$. The group $K$ is compact and $H$ is open in it, so the coset space $K/H$ is finite. If $y$ is fixed by $K$, then $r y$ is fixed by $H$, so the projection of $r y$ onto the $K$-fixed vectors is the average over representatives $q$ of $K/H$. Since $q^{-1}y=y$, every summand equals $(qrq^{-1})y$. These conjugates are still the identity at the specified level places, so their group algebra sum lies in the common Hecke algebra. Scaling by the vacuum coefficient of the Rallis term and the reciprocal of the number of residue matrices gives the same Hecke element realizing the corresponding matrix coefficient on each space. [Lean source · Average over cosets to construct a common Hecke element](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=47#L35)

Map the common Hecke algebra into the pair of endomorphism spaces at principal level, then take pairs of matrix coefficients scaled by $a,a'$. The image is a finite-dimensional linear space, hence closed in the topology of pointwise convergence on functions. The paired Rallis terms and their finite sums lie in this image. The limit $(B,B')$ belongs to the image as well, so a preimage gives $p$. [Lean source · Take limits in the closed finite-dimensional image](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=35#L22)

[Lean source](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=47#L27)

### L56 Data.trace_heckeOnGood_eq

Suppose that the types of $V,V'$ satisfy the rigidity condition. At a specified Hecke eigensystem $q$ and level place $w$, at most one primitive label occurs in either space individually. Each principal-level space is finite-dimensional and has only finitely many nonzero simultaneous eigenspaces. Let $F$ be the union of their eigensystems, and choose Hecke elements $\pi_q$ that project onto each $q$-component in both spaces. The trace of $p$ on good forms is the trace on all principal-level forms of $p$ composed with the good idempotent projection, expanded as a sum over $p\pi_q$. [Rigidity of primitive types](/proof/notes?file=src%2FNew%2FTrace%2FLabelRigidity.lean) · [Lean source · Projection, restriction, and trace](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=74#L56)

For each good label family $c$ and each place $w$, use the cubic twist lemma to choose $Q_{q,w}(c_w)$. Its local idempotent and the original idempotent have equal coefficients on matrices with reducible characteristic polynomial. If $c_w$ is primitive, then $Q_{q,w}(c_w)$ is primitive and avoids the two labels that can occur for $V,V'$ at this $(q,w)$. A good label family has a primitive component, so its modified tensor idempotent vanishes on the $q$-component of both spaces. In both trace computations we may therefore replace the original good idempotent $e_0$ by

$$
e_0-\sum_{c\ {\rm good}}\bigotimes_w e_{Q_{q,w}(c_w)}.
$$

The coefficient of the difference is zero when all local characteristic polynomials are reducible, since the coefficient of every local factor is preserved. Thus a family $g$ having nonzero coefficient has irreducible residual characteristic polynomial at some place. [Cubic twist lemma](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l64-exists_labelidem_eq_off_irreducible) · [Lean source · Vanishing of the modified terms and the support of the difference](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=78#L59)

Expand $p\pi_q$ in the Hecke group algebra, so each trace term comes from a level coset. At the place just identified, the finite-field matrix $g_w$ is the integral local reduction of the elements in the coset. Taking the characteristic polynomial commutes with reduction. Their monic characteristic polynomials are therefore irreducible over the residue field and hence over the local field. This gives the support condition in the simple trace formula. The degree of the field, the gaps, and the cuspidal kernel order meet its size hypotheses. The traces of this term agree on $V,V'$. Summing over the group algebra coefficients and over $q$ gives equality of traces for the same $p$. [Comparison theorem for the simple trace formula](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l195-spaceexists_trace_eq) · [Lean source · Local irreducibility and the size hypotheses](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=91#L75)

[Lean source](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=89#L56)

### L94 Data.det_heckeOnGood_eq

Apply L56 to the Hecke identity to see that the two spaces of good forms have equal dimension. Write $A,A'$ for the two operators associated with $p$. The Hecke action preserves multiplication, so L56 applied to $p^j$ gives $\operatorname{tr}(A^j)=\operatorname{tr}((A')^j)$ for each positive integer $j$. The common dimension and the traces of the powers determine the characteristic polynomial, with successive coefficients given by Newton's identities. The constant terms then give $\det A=\det A'$. [Lean source · Compare characteristic polynomials via traces of powers](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=98#L93)

### L103 Data.goodForms_inf_eigenPart_eq_bot

Suppose that the good forms on $V'$ intersect the $q$-eigenspace trivially. Choose a common Hecke element $\pi$ that projects onto the $q$-component and is zero on the other nonzero eigenspaces on $V'$. This operator preserves good forms and has image in their intersection with the $q$-component, so it is zero on the good forms of $V'$. The operator $1-\pi$ acts there as the identity and has determinant $1$. By L94, $1-\pi$ has determinant $1$ on the good forms on $V$ as well, so it has zero kernel. The operator $1-\pi$ kills every vector in the intersection of the good forms on $V$ with the $q$-component. Hence that intersection is zero. [Lean source · Use the determinant to prove the intersection is zero](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=110#L100)

### L116 Data.finrank_rows_eq_finrank_goodForms

Apply L56 to the Hecke identity. The spaces $Y_0$ and $W_j$ have the required label rigidity and parameter gaps, so the identity operators have the same trace. The traces are the respective complex dimensions of the good forms. The definition of the row space gives $\dim_{\mathbb C}\mathrm{rows}=\dim_{\mathbb C}\mathrm{goodForms}(W_j)$. [Lean source · Take the trace of the identity](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=118#L113)
