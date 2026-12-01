# Weyl characters of compact groups and discrete-series K-type multiplicities

Write $K=U(\operatorname{diag}\varepsilon)\cap U(N)$, let $m_\nu$ be the product of weighted principal minors and put $c_\nu=\int_K|m_\nu|^2$. The compact Haar measure is normalized to total mass one.

### L21 HCParam.kTypeChar

Define $\chi_\nu(g)=c_\nu^{-1}\int_K m_\nu(y^{-1}gy)\,dy$. The integrand is jointly continuous and the averaging domain is compact, so the integral depends continuously on $g$. A left Haar translation of $y$ shows conjugation invariance of $\chi_\nu$. [Lean source · Average over conjugates and verify continuity](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=24#L19)

### L30 Orbital.exists_maxCompactU_of_blocks

Combine the ordinary unitary matrices on the signature fibers into a block diagonal matrix on their disjoint union, then reindex to the original coordinates. This matrix preserves the usual inner product and commutes with the signature matrix, so it preserves the signed form and gives an element of $K$. Taking its signature blocks recovers the given matrices. [Lean source · Assemble and reindex the unitary blocks](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=36#L30)

### L43 Orbital.weyl_character_kTypeChar

Suppose $l$ is injective and $\nu$ is $K$-dominant for the order $-l$. Order each signature block by $l$. In reverse order $\nu$ is a nonincreasing sequence of integers. Form the Young diagram weight from adjacent differences and add one determinant twist on each block to recover $\nu$ on all its coordinates. Let $R$ be the tensor product representation of the Weyl modules of the blocks. The highest coefficient formula yields a vector $v$ and a linear functional $w$ with $wR(k)v=m_\nu(k)$ and $w(v)=m_\nu(1)=1$. [Lean source · Build the shapes and determinant twists from ordered weights](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=63#L38)

Take $B=\int_K R(y)(vw)R(y)^{-1}\,dy$, with $vw$ the rank-one operator. Haar invariance makes $B$ commute with $R(K)$. Because the unitary blocks can be chosen independently, Schur's lemma for the product of these representations gives $B=zI$. Also

$$
w Bv=\int_K m_\nu(y)m_\nu(y^{-1})\,dy
=c_\nu ,
$$

Hence $z=c_\nu$. Taking $\operatorname{tr}(R(g)B)$ and cycling the factors under the trace gives $\int_K m_\nu(y^{-1}gy)\,dy$. Thus the average defining $\chi_\nu$ equals $\operatorname{tr}R$. [Conjugation averaging gives an intertwining operator](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l63-exists_intertwining_mean) · [Schur's lemma on the compact blocks](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l40-scalar_of_commute_schur) · [Lean source · Compute the trace and normalization using the same average](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=76#L64)

On the diagonal torus, the trace is a sum of the weight monomials of the tableaux and is therefore a Laurent polynomial. Apply Weyl's character formula in each signature block. The denominator is the Vandermonde product in increasing order of $l$. The numerator exponents are $\nu+\delta$, where $\delta_i$ counts the indices preceding $i$ in its block. Multiplying over the blocks and assembling their determinants into the alternant on all indices yields

$$
\left(\prod_{\varepsilon_a=\varepsilon_b,\ l_b<l_a}(x_a-x_b)\right)\chi_\nu(x)
=\sum_{w\in W_K}\operatorname{sgn}(w)x^{(\nu+\delta)\circ w}.
$$

The product form also holds when diagonal coordinates coincide. [Determinant expression for the alternant](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l72-orbitaltoruseval_alternant) · [Lean source · Multiply the block Vandermonde factors and numerator determinants](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=85#L73)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=85#L43)

### L90 Orbital.weyl_denominator

For weight $\nu=0$ we have $m_0=1$, $c_0=1$ and hence $\chi_0=1$. The preceding result gives equal evaluations on the torus of the root product and the alternant of weight $\delta$. Evaluation on the torus determines a Laurent polynomial, so they are equal. [Injectivity of torus evaluation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l77-orbitaleq_of_toruseval_eq) · [Lean source · Take zero weight in the character formula](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=92#L87)

### L94 Orbital.exists_conj_diagTorusK

For $k\in K$ choose a unitary logarithm $X$ within the signature blocks with $k=\exp X$. On each block $-\mathrm iX$ is Hermitian. The spectral theorem gives a unitary eigenbasis for it. Assemble these eigenbases into $y\in K$ and exponentiate to obtain $k=y\operatorname{diag}(x)y^{-1}$, where the $x_i$ are the unit-modulus exponentials of the real eigenvalues. [Lean source · Apply the spectral theorem to the Hermitian logarithm on each block](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=103#L94)

### L111 Orbital.integral_mul_conj_kTypeChar

Expand $\overline{\chi_\nu(k)}$ as the conjugate of the average of the weighted minors. With continuous test function, Fubini applies on the compact product group. Fix the averaging variable $y$ and use the Haar-preserving conjugation $k\mapsto y k y^{-1}$ in the $k$ integral. This gives

$$
\int_K f(k)\overline{\chi_\nu(k)}\,dk
=\frac1{c_\nu}\iint_{K^2}\overline{m_\nu(k)}\,f(yky^{-1})\,dk\,dy .
$$

[Lean source · Expand the average and change variables by conjugation for each $y$](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=116#L111)

### L118 Orbital.integral_conj_kTypeChar

For $\nu=0$ the integrand is $1$. For $\nu\ne0$, the previous identity reduces the assertion to $\int_K m_\nu(k)\,dk=0$. Left translation by a diagonal torus element multiplies $m_\nu(k)$ by the character $x^\nu$ and preserves the integral. A nonzero integral would force $x^\nu$ to equal $1$ for every $x$. Independence of Laurent monomials would then give $\nu=0$, a contradiction. Hence the average for nonzero weight vanishes. [Lean source · Eliminate nonzero weights by diagonal left translation](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=123#L118)

### L128 Orbital.exists_kType_multiplicity

Assume $l$ satisfies the large-gap condition in positive rank and $\nu$ is $K$-dominant for $-l$. Write $\psi=\psi_\lambda$ and let $\Lambda$ be the lowest $K$-type weight. Write $\iota$ for the $L^2$ embedding normalized by formal degree. Fix $x\in G$ and define a continuous linear functional on $L^2$ by

$$
\phi_x(w)=\int_K \overline{m_\nu(k)}
\langle\iota\psi,R(xk)w\rangle\,dk .
$$

The reproducing formula gives $\phi_x(\iota y)=\int_K\overline{m_\nu(k)}y(xk)\,dk$. On each finite-dimensional piece $W_t$ of the cyclic module filtration, take the Riesz representative $z_t$ satisfying $\langle z_t,y\rangle=\phi_x(\iota y)$. Finiteness of each piece comes from the highest vector condition on the generator and the Casimir bound. [Reproducing formula](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l133-hcparamhaslargegaptol2_spec) · [Lean source · Construct the Riesz representative on each filtered piece](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=147#L125)

For right translation by $R(j)$ with $j\in K$, absorb the translation into the $k$ integration variable to get

$$
\phi_x(R(j)\iota y)=\int_K m_\nu(j k^{-1})\,y(xk)\,dk .
$$

The right side is analytic in $j$ near the identity. The left triangular transformation law gives diagonal weight $\nu$ for its derivative and gives vanishing in the opposite triangular directions. Transport the derivatives through $\iota$ to the derived action on $W_t$. Since the matrix units in a fixed signature block are adjoint under transposition, the vector $z_t$ satisfies the highest weight condition of weight $\nu$. [Directional derivatives of functions of triangular weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l21-fderiv_eq_of_borel_equivariant) · [Lean source · Identify the highest weight of the Riesz representative from the functional](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=162#L148)

Take $s$ at least the difference between the compact Casimir eigenvalues of weight $\nu$ and the lowest weight. The vector $z_{\max(s,t)}-z_s$ is orthogonal to $W_s$ and lies in the compact Casimir eigenspace for $\nu$. By the orthogonality of the Casimir filtration it is orthogonal to all filtered pieces. Hence the same $z_s$ represents $\phi_x$ on the entire cyclic module. Take an orthonormal basis $(b_i)$ of the subspace $V$ of highest weight vectors of weight $\nu$ in $W_s$. The highest weight projection identity gives $\langle z_s,b_i\rangle=c_\nu b_i(x)$, so $z_s=\sum_i c_\nu\overline{b_i(x)}b_i$. [Orthogonality in the Casimir filtration](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l94-mem_orthogonal_filtration_of_casimirk) · [Compact weight projection for highest weight vectors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l44-hcparamiskhighestintegral_conj_weightminors_smul) · [Lean source · Use filtered orthogonality to obtain one Riesz representative](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=172#L163)

The functionals $\phi_x$ and $\langle\iota z_s,\cdot\rangle$ agree on the cyclic module. Coefficient-map uniqueness for their difference extends the equality to $R(x^{-1})\iota\psi$. By unitarity of right translation and the reproducing formula, the values there are $\int_K\overline{m_\nu(k)}\psi(xkx^{-1})\,dk$ and $\overline{z_s(x)}$. Hence

$$
\frac1{c_\nu}\int_K\overline{m_\nu(k)}\psi(xkx^{-1})\,dk
=\sum_i|b_i(x)|^2 .
$$

[Uniqueness of the coefficient map](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean#l17-hcparamiskhighestcoeffmap_eq_zero) · [Lean source · Apply the finite orthonormal expansion to the translated generator](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=172#L163)

Expanding the conjugate average defining $\chi_\nu$ makes the integrand in $g$ the average of the right side over $K$, with $x=g^{-1}y,\ y\in K$. The $b_i$ are all square-integrable, and Haar change of variables preserves the integral, so the averaged function is integrable. Multiplying its integral by formal degree gives $\sum_i\|\iota b_i\|_2^2=\dim V$, a nonnegative integer. For $\nu=\Lambda$ the lowest-type projection turns the left-hand side above into $|\psi(x)|^2$, with normalized integral $1$. If $\nu-\Lambda$ lies outside the root cone, the projection vanishes and the multiplicity is zero. [Projection onto the lowest weight and vanishing outside the root cone](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean#l21-integral_conj_weightminors_mul_dscoeff) · [Lean source · Integrate to obtain dimension and apply the projection formula](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=183#L173)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=183#L128)
