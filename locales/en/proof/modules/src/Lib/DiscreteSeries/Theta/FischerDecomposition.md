# The Fischer inner product, oscillator adjoints, and harmonicity

Let $\eta_{a,c}$ be the sign of the variable $X_{a,c}$. The Fischer inner product is defined by polynomial coefficients and is conjugate linear in the first argument. The adjoint of multiplication by a variable is differentiation in that variable. This relation yields the harmonicity conditions from orthogonality or highest-weight hypotheses. [The Fischer inner product in the Fock model](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l64-realinner_polyvector)

### L23 IsMatch.swap

Under the swap the central parameters are exchanged and the signs of the variables are negated. The original matching relation $\xi_r=-\xi'_c$ makes the comparison against the positive threshold identical after the sign and parameter changes. The gap conditions and the unmatched intervals and rank differences exchange sides. The swapped parameters are therefore matched. [Lean source · Checking the swapped central parameters and sign thresholds](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=24#L21)

### L28 IsJointHarmonic.swap

L23 gives matching for the swapped parameters. The original joint highest-weight and harmonicity conditions include both rows and columns. Since swapping twice restores the data, the original column conditions become the row conditions and the original row conditions become the column conditions. [Lean source · Reordering the joint conditions using the double-swap identity](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=29#L26)

### L39 Fischer.oscRows_E_eq_polarisation_sub

If $\varepsilon_a=\varepsilon_b$, the two variables $(a,c),(b,c)$ in a column have the same sign. For positive variables, $A_{a,c}B_{b,c}=X_{a,c}\partial_{b,c}$. For negative variables the product rule gives

$$
A_{a,c}B_{b,c}=-\partial_{a,c}X_{b,c}
=-X_{b,c}\partial_{a,c}-\delta_{ab}I.
$$

Sum over columns to obtain the positive-sign polarization minus the negative-sign polarization with exchanged row indices. On a diagonal row entry the constant term is $\gamma$ minus the number of negative variables, giving $\delta_{ab}$ times the row vacuum weight. [Definition of the quadratic row oscillator action](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l64-fockdualpairoscrows) · [Lean source · Expanding the row operator by the signs of the two variables](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=42#L37)

### L44 Normed group structure on Fischer polynomials

For $P=\sum_\nu p_\nu X^\nu$ and $Q=\sum_\nu q_\nu X^\nu$ set

$$
\langle P,Q\rangle_F=\sum_\nu \nu!\,\bar p_\nu q_\nu,
\qquad \nu!=\prod_j \nu_j!.
$$

The finite sum gives sesquilinearity and conjugate symmetry termwise. With $P=Q$ each term is a nonnegative real number, and for $P\ne0$ at least one is positive. Thus the definite form induces the norm $\|P\|_F=\sqrt{\langle P,P\rangle_F}$ and makes the polynomials a normed additive group. [Lean source · Building the norm from the positive Fischer pairing](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=47#L44)

### L49 Inner product space of Fischer polynomials

The Fischer form in L44 satisfies the inner product axioms and its self-pairing is the square of the norm. Using it on the same normed space gives a complex inner product space. [Lean source · Using the Fischer form as the inner product](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=49#L49)

### L51 Fischer.inner_X_mul

Multiplication of $P$ by $X_b$ shifts an exponent $\nu$ to $\nu+e_b$ and changes the factorial weight to $(\nu_b+1)\nu!$. This is exactly the coefficient factor from differentiating $Q$ by $\partial_b$ and pairing at exponent $\nu$. Hence $\langle X_bP,Q\rangle_F=\langle P,\partial_bQ\rangle_F$. Conjugate symmetry gives the adjoint identity in the other argument. [Lean source · Moving multiplication to differentiation in the Fischer pairing](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=53#L51)

### L57 Fischer.polyDegreeLE

Define $\mathcal P_{\le j}$ by allowing only monomials of total degree at most the integer $j$. If $j<0$, the only such polynomial is zero. [Lean source · Defining the allowed monomial support](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=57#L55)

### L59 Finite-dimensionality of a fixed degree bound

With finitely many variables, only finitely many monomials have total degree at most $\max(j,0)$. They span a finite-dimensional space containing $\mathcal P_{\le j}$, so the latter is finite-dimensional. [Lean source · Bounding the integer degree by a natural-number cutoff](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=60#L59)

### L62 Fischer.glOp_mem_polyDegreeLE

The operator $A_a$ changes degree by $\eta_a$ because it multiplies by a variable for positive sign and differentiates for negative sign. The operator $B_b$ changes degree by $-\eta_b$. Hence $A_aB_b$ sends the bound $j$ to $j+\eta_a-\eta_b$. If this is at most $i$, the output lies in $\mathcal P_{\le i}$. Terms killed by differentiation contribute zero and obey the same bound. [Lean source · Checking the degree shift in the four sign combinations](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=64#L62)

### L68 Fischer.perpInDegree

For a subspace $G$, work within degree $\le j$. Take the Fischer orthogonal complement of $G\cap\mathcal P_{\le j}$ and intersect again with $\mathcal P_{\le j}$. This is $\operatorname{perpInDegree}(j,G)$. [Lean source · Defining orthogonality within the degree bound](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=68#L66)

### L70 Fischer.eq_zero_of_mem_perpInDegree

If $P$ belongs to this orthogonal complement and to $G$, the degree of $P$ is at most $j$, so $P$ itself is a permissible test. Then $\langle P,P\rangle_F=0$, and positive definiteness gives $P=0$. [Lean source · Pairing the polynomial with itself](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=71#L70)

### L76 Fischer.fockLaplacian_eq_zero

Suppose $G$ contains all polynomials of degree strictly below $j$ and $P$ belongs to $\operatorname{perpInDegree}(j,G)$. For rows $a,b$ of opposite sign, put

$$
Q=\mathcal L_{ab}P=-\sum_{\eta_{a,c}=-1}\partial_{a,c}\partial_{b,c}P.
$$

It has degree at most $j-2$, so $Q\in G$. Assume also $E_{ba}Q\in G$. The terms of $E_{ba}Q$ with $\eta_{a,c}=-1$ multiply by $X_{a,c}X_{b,c}$ and the others differentiate twice. Both parts have a common sign factor $\sigma$. The twice differentiated part is of lower degree and already in $G$. Hence

$$
R=\sum_{\eta_{a,c}=-1}X_{a,c}X_{b,c}Q
$$

also belongs to $G$. Its degree is at most $j$, so $\langle R,P\rangle_F=0$. Move the two multiplications to the second argument as derivatives. This gives $\langle R,P\rangle_F=-\langle Q,\mathcal L_{ab}P\rangle_F=-\|Q\|_F^2$, so $Q=0$. [Lean source · Isolating the multiplication terms and using their adjoints to obtain the squared Laplacian norm](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=85#L73)

### L90 Fischer.fockLaplacian_eq_zero_of_isKHighest

Let $P$ be a compact highest-weight vector of weight $\nu$ and write $Q_{ab}=\mathcal L_{ab}P$. For same-sign $x,z$, expand the row and Laplace operators and use the commutation law for creation and annihilation operators to get [Commutation of creation and annihilation operators](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l15-canonical_commutation)

$$
[E_{xz},\mathcal L_{ab}]
=\delta_{za}\mathcal L_{xb}-\delta_{bx}\mathcal L_{az}.
$$

The diagonal directions give $Q_{ab}$ weight $\nu+e_a-e_b$. Induct on the finite set of opposite-sign pairs in increasing order of $l_b-l_a$. For a compact raising operator $E_{xz}$ we have $l_z<l_x$ and $E_{xz}P=0$. A term $Q_{xb}$ on the right of the commutator requires $z=a$ and has smaller index value $l_b-l_x$. A term $Q_{az}$ requires $x=b$ and has smaller index value $l_z-l_a$. Both vanish by induction, so all compact raising operators kill $Q_{ab}$.

Thus $Q_{ab}$ satisfies the shifted highest-weight condition in the hypothesis and must be zero. Completing the induction shows that every row Laplacian kills $P$. [Lean source · Computing shifted weights and inducting on the finite set of row pairs](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=98#L90)

### L100 Fischer.mapsTo_perpInDegree

For equal-sign rows, $E_{ab}$ preserves the degree bound. In the Fischer pairing the adjoint of $E_{ab}$ is $E_{ba}$ by L39 and L51. Suppose $E_{ba}$ sends $N$ into $G$. If $P\in\operatorname{perpInDegree}(j,G)$, then for every $Q\in N$ of degree at most $j$

$$
\langle Q,E_{ab}P\rangle_F=\langle E_{ba}Q,P\rangle_F=0.
$$

because $E_{ba}Q$ still has degree at most $j$ and belongs to $G$. Thus $E_{ab}P$ belongs to $\operatorname{perpInDegree}(j,N)$. [Lean source · Transferring orthogonality by the adjoint compact row operator](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=104#L100)
