# Weyl's character formula at regular semisimple elements

### L13 det_zpow_add

Each $r_i$ is an eigenvalue of an invertible matrix and is therefore nonzero. For the integer exponents use $r_i^{d+k_j}=r_i^d r_i^{k_j}$ to factor $r_i^d$ from its row. The product of the factors is $\prod_i r_i^d=(\prod_i r_i)^d$ and the remaining determinant has entries $r_i^{k_j}$. [Lean source · Factoring the common power from each row](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FWeylTrace.lean&view=source&end=16#L13)

### L23 trace_weylRep

At each place $v$, the eigenvalues of $g_v$ are pairwise distinct and nonzero, so the matrix is diagonalizable. The representation respects multiplication and trace is invariant under conjugation, so it suffices to take the trace at the diagonal matrix. Apply the diagonal character formula for the Weyl module. Its denominator is the Vandermonde determinant and its numerator is the alternant with exponents $\lambda_{v,a-1-j}+j$. By the preceding lemma the determinant twist $(\det g_v)^{e_v}$ adds $e_v$ to every exponent. Multiplying over the places yields

$$
\operatorname{tr}(\operatorname{weylRep}_{\kappa,e}(g))
\prod_v\det(x_{v,i}^{\,j})
=\prod_v\det(x_{v,i}^{\,e_v+\lambda_{v,a-1-j}+j}).
$$

[Diagonal character formula for the Weyl module](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l124-weyl_character) · [Lean source · Diagonalization and the determinant twist](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FWeylTrace.lean&view=source&end=30#L18)
