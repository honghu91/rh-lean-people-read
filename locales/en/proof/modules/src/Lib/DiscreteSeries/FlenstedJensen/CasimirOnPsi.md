# The Casimir eigenvalue of the discrete-series coefficient

### L13 exists_equiv_fin_lt_iff

If $l$ is injective on the finite index set, order the indices by the values of $l$. This gives a bijection from $\operatorname{Fin}(N)$ to the original set, with $a<b$ exactly when $l(e(a))<l(e(b))$. [Lean source · order isomorphism for a finite linear order](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=15#L13)

### L21 casimir_dsCoeffSmooth

Let $\lambda$ satisfy the gap hypothesis. Fix a unitary element $g$ and let $a$ be its sign-block diagonal part. For nearby unitary elements $y$, the matrix $a^{-1}y$ remains strictly accretive. This allows the same $a$ in the Flensted–Jensen integral formula for the coefficient. Set $\mu=\lambda+\rho$ and $\Lambda=\mu-2\rho_c$. Regard the integrand as a locally analytic function $F$ with values in $C(K,\mathbb C)$ and with value at $k$ given by

$$
F_k(y)=\frac{m_\Lambda(ak)\overline{m_\Lambda(k)}}{m_{-\mu}(k^{-1}a^{-1}yk)} .
$$

Choose a globally smooth extension of the analytic family that agrees with it on a neighborhood. Near $g$, the coefficient $\psi_\lambda$ is therefore obtained by applying the continuous linear functional $c_\Lambda^{-1}\int_K$ to $F$. Right derivatives commute with this functional. It suffices to verify the Casimir equation for $F_k$ at each $k$. [Independence of the decomposition](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l121-dscoeff_eq_flenstedjensen) · [Right derivatives commute with continuous linear maps](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l104-rightderiv_comp_clm) · [Lean source · fixing the decomposition locally and applying the compact group integral](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=36#L21)

Use right derivatives for the Lie algebra action on germs at $g$. Fix $k$ and use the conjugated directions $X\mapsto kXk^{-1}$. If $B$ is an invertible triangular matrix in the order $l$, right multiplication by $kBk^{-1}$ multiplies the matrix in the denominator on the right by $B$. The weight $-\mu$ is dominant for this order, so the denominator is multiplied by $\operatorname{diagChar}_{-\mu}(B)$ and $F_k$ by $\operatorname{diagChar}_{\mu}(B)$. Differentiation along the matrix units gives diagonal eigenvalues $\mu_i$ and annihilation by all off-diagonal raising directions with $l_i<l_j$. These are the highest-weight vector conditions for parameter $-l$ with the compact sign. [Derivative of the triangular transformation law](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l21-fderiv_eq_of_borel_equivariant) · [Lean source · highest-weight conditions on the germ](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=47#L37)

The full Casimir is invariant under conjugation, so the highest-weight eigenvalue formula applies in these directions. The positive-root order is reversed, giving the eigenvalue

$$
\sum_i\mu_i(\mu_i-2\rho_i)=\|\lambda\|^2-\|\rho\|^2 .
$$

This value is independent of $k$. Apply the same identity at each $k$ and then use the integral functional to get $\Omega\psi_\lambda=(\|\lambda\|^2-\|\rho\|^2)\psi_\lambda$. [Conjugation invariance of the full Casimir](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l68-glmodulecasimirk_one_adtwist) · [The highest-weight eigenvalue formula](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l163-hcparamiskhighestcasimirk_eq_smul) · [Lean source · identifying the eigenvalue and integrating](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=42#L33)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=47#L21)
