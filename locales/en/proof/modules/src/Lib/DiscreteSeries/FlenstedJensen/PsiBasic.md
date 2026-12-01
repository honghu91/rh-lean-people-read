# Polar decomposition, inversion, and conjugation of the discrete-series coefficient

Write $\mu=\lambda+\rho$, $\Lambda=\mu-2\rho_c$, and let $m_w$ denote the weight-minor product. Let $c_\Lambda=\int_K|m_\Lambda|^2$ for Haar probability on the compact subgroup. [Definition of the coefficient integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen)

### L16 weightMinors_unitary_inv

A signed unitary matrix satisfies $g^{-1}=Jg^*J$ with $J=\operatorname{diag}(\varepsilon)$ and $J^{-1}=J$. On each principal block the determinants of the two sign matrices cancel. Thus the principal minor of $g^{-1}$ is the conjugate of the corresponding minor of $g$, including the full determinant. The finite product gives $m_w(g^{-1})=\overline{m_w(g)}$. [Lean source · using the inverse formula to compare principal minors](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=17#L16)

### L19 Sigma compactness of the unitary group

Exhaust the general linear group by compact sets given by an upper bound on the matrix norm and a positive lower bound on the determinant norm. The unitary condition is closed in this group, so intersecting with these sets gives a countable compact cover of the unitary group. Lean uses the existing instance. [Lean source · the sigma-compactness instance for the unitary group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source#L19)

### L22 dsCoeff_one

At the identity both the block-diagonal part and the other factor are $I$, so the weight-minor denominator is $1$. The numerator becomes $|m_\Lambda(k)|^2$, whose integral is the positive constant $c_\Lambda$. Hence $\psi_\lambda(I)=1$. [Positivity of the normalization constant](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l62-ktypenormsq_pos) · [Lean source · evaluating the integral at the identity](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=22#L21)

### L28 dsCoeff_polar

Let $p,q\in K$ and let $z$ be positive definite and in the signed unitary group. In the decomposition of $g=pzq^{-1}$ take $pq^{-1}$ as the block-diagonal factor. The remaining factor $qzq^{-1}$ is still positive definite, so the integral formula is independent of this choice of decomposition. Change variables by $k=qu$ in the compact-group integral to get

$$
\psi_\lambda(pzq^{-1})=
\frac1{c_\Lambda}\int_K
\frac{m_\Lambda(pu)\,\overline{m_\Lambda(qu)}}{m_{-\mu}(u^*zu)}\,du .
$$

[Independence of the decomposition](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l67-flenstedjensen_eq_of_accretive) · [Lean source · choosing the compact factor and changing Haar variables](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=35#L26)

### L38 dsCoeff_inv

Use polar decomposition $g=kz$ with $k\in K$ and $z$ positive definite. Then $g^{-1}=z^{-1}k^{-1}$ and $z^{-1}$ is positive definite. Apply the integral formula for each decomposition. The numerator for $g^{-1}$ is the conjugate of that for $g$. Since $u^*z^{-1}u=(u^*zu)^{-1}$, the inverse-minor formula gives conjugation of the denominator too. The normalizing constant is real and the same, so $\psi_\lambda(g^{-1})=\overline{\psi_\lambda(g)}$. [The polar decomposition integral formula](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l28-dscoeff_polar) · [Conjugation of weight minors under inversion](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l16-weightminors_unitary_inv) · [Lean source · taking conjugates in the two polar formulas](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=42#L37)

### L45 dsCoeff_neg

Negating $l$ reverses the sums of positive roots. By the parameter parity condition, $\mu$ and $\Lambda$ also change sign entrywise. The opposite-weight minor product satisfies $m_{-w}(x)=m_w(x^{-1})$. For the unitary matrices in the polar formula this equals $\overline{m_w(x)}$. Thus both numerator and denominator are conjugated and the squared-norm normalization is unchanged, giving $\psi_{-\lambda}(g)=\overline{\psi_\lambda(g)}$. [The opposite-weight minor formula](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l30-weightminors_neg) · [Lean source · replacing the weight after polar decomposition](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=50#L44)

### L54 dsCoeff_of_mem_maxCompactU

If $k\in K$, its block-diagonal part is $k$ itself, so the denominator is $m_{-\mu}(I)=1$. The lowest $K$-type weight $\Lambda$ is dominant, and $u\mapsto m_\Lambda(ku)$ has the corresponding holomorphic right triangular transformation law. The compact weight projection integral gives $\int_K m_\Lambda(ku)\overline{m_\Lambda(u)}\,du=c_\Lambda m_\Lambda(k)$. Divide by $c_\Lambda$ to get $\psi_\lambda(k)=m_\Lambda(k)$. [The weight-projection integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l191-isholofweightintegral_mul_conj_weightminors) · [Lean source · applying the holomorphic-weight integral on the compact group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=57#L52)
