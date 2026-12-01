# Weighted principal minors, polar decomposition, and exponentials in indefinite unitary groups

Write $\Delta_I(x)$ for the principal minor on the index subset $I$ and set the empty minor to $1$. The principal-minor function for an integer weight $w$ is $m_w(x)$. The second part uses the signature matrix $J=\operatorname{diag}(\varepsilon)$, the indefinite unitary group $U(J)$, and its maximal compact subgroup $K=U(J)\cap U(n)$. [Definitions of weighted principal minors and the compact group](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l27-expu "Starts at the first subsection for these definitions or lemmas")

### L20 neg_sum_abs_le_and_le_sum_abs

The nonnegative sum $\sum_j|w_j|$ contains $|w_i|$ as a summand, so $|w_i|\le\sum_j|w_j|$. Expanding the absolute value bound gives the two integer inequalities. [Lean source · Bounding each weight by the sum of absolute values](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=21#L20)

### L23 weightMinors_transpose

Taking a principal submatrix commutes with transpose, and transpose preserves each determinant, including the full determinant. Thus it fixes every factor defining $m_w$. [Lean source · Removing transpose in each principal minor](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=23#L23)

### L25 conj_weightMinors

Complex conjugation commutes with determinants, products, and quotients. Apply these identities to every principal block, then use L23 to account for the transpose. This gives $\overline{m_w(x)}=m_w(x^*)$. [Lean source · Conjugating each weight factor](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=26#L25)

### L30 weightMinors_neg

Let $x$ be invertible. At threshold $t$ in $m_w(x^{-1})$ the selected set is $I_t=\{i:w_i\ge t\}$. Jacobi's complementary principal-minor identity gives $\Delta_{I_t}(x^{-1})=\Delta_{I_t^c}(x)/\det x$. With the full-determinant normalization at this threshold, the factor becomes

$$
\frac{\Delta_{\{i:-w_i\ge 1-t\}}(x)}
{(\det x)^{\mathbf1_{1-t\le0}}}.
$$

This is the factor of $m_{-w}(x)$ at threshold $1-t$. The threshold change is a bijection of the integers, so the products agree. [Lean source · Complementary minors of the inverse and reindexing of thresholds](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=31#L30)

### L35 weightMinors_eq_det_zpow_mul_prod

Suppose $a\le w_i\le b$ and $\det x\ne0$. The definition selects every coordinate for $t\le a$ and none for $t>b$. The denominator is the full determinant for $t\le0$. Comparing the normalizations for $t\le a$ and $t\le0$ leaves exponent $a$ on the full determinant. Thus

$$
m_w(x)=(\det x)^a\prod_{a<t\le b}\Delta_{\{i:w_i\ge t\}}(x).
$$

[Lean source · Restricting the finitely supported threshold product to an interval](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=40#L33)

### L42 analyticAt_weightMinors

The determinant remains nonzero near an invertible matrix. By L35, $m_w$ is there a finite product of polynomial principal minors and an integer power of the determinant. The denominators of negative powers are nonzero, so all factors and their product are holomorphic. [Lean source · Analyticity near a nonzero determinant](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=47#L42)

### L49 weightMinors_const

For constant weight $c$, take $a=b=c$ in L35. The threshold interval is empty and $m_c(x)=(\det x)^c$. [Lean source · Constant weights and powers of the determinant](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=50#L49)

### L55 weightMinors_add_ite

Suppose all weights in $I$ are at least all weights outside it and $c\ge0$. If $I$ is empty, the claim is immediate. Otherwise set $a=\min_{i\in I}w_i$. Adding $c$ on $I$ leaves the selected sets unchanged for $t\le a$. Each new threshold $a<t\le a+c$ selects precisely $I$, giving $c$ copies of $\Delta_I(x)$. For a higher threshold $t>a+c$, the selected set is the old one at $t-c$. Use a common lower bound in the two finite products of L35 and cancel the matching factors to get

$$
m_{w+c1_I}(x)=m_w(x)\Delta_I(x)^c .
$$

[Lean source · Splitting thresholds at the minimum weight inside the block](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=62#L52)

### L64 weightMinors_ite_eq_zpow

In L55 set every initial weight to zero. The zero-weight principal-minor function is $1$, so $m_{c1_I}(x)=\Delta_I(x)^c$. [Lean source · Obtaining one principal-minor power from zero weights](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=65#L64)

### L67 weightMinors_diagonal_mul

Let $d=\operatorname{diag}(d_i)$ have nonzero diagonal entries. For any $I$, left multiplication by $d$ multiplies $\Delta_I(x)$ by $\prod_{i\in I}d_i$, with the same rule for the full determinant. In L35 coordinate $i$ contributes exponent $a$ from the full determinant and an additional $w_i-a$ from thresholds $a<t\le w_i$. The total is $w_i$, so $m_w(dx)=(\prod_i d_i^{w_i})m_w(x)$. [Lean source · Scaling rows and collecting their exponents](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=72#L67)

### L76 weightMinors_one

The identity has full determinant and principal minors all equal to $1$, so $m_w(I)=1$. [Lean source · Computing the weight factors at the identity](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=76#L76)

### L78 weightMinors_diagonal

In L67 take $x=I$ and use L76 to obtain $m_w(\operatorname{diag}(d_i))=\prod_i d_i^{w_i}$. [Lean source · Diagonal values from left multiplication by a diagonal matrix](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=79#L78)

### L82 det_eq_prod_diag_of_blockTriangular

Since $o$ is injective, permute rows and columns together according to $o$. The condition $o_j<o_i\Rightarrow b_{ij}=0$ makes the reordered matrix upper triangular. Its determinant is the product of its diagonal entries, and the simultaneous permutation preserves the determinant. [Lean source · Upper triangular form under the ordering $o$](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=84#L81)

### L88 IsBorelMatrix.mul

A product of upper triangular matrices is upper triangular and its determinant is the product of the two nonzero determinants. This gives closure of invertible upper triangular matrices under multiplication. [Lean source · Upper triangularity and nonvanishing of the determinant](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=89#L88)

### L91 IsBorelMatrix.inv

An invertible upper triangular matrix preserves the flag generated by the initial coordinate segments. It acts invertibly on each of these finite-dimensional subspaces, so its inverse is upper triangular. Its inverse determinant is nonzero as well. [Lean source · Upper triangularity and invertibility of the inverse](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=92#L91)

### L96 IsBorelMatrix.diag_ne_zero

With the injective ordering $o$, L82 writes the determinant as the product of the diagonal entries. Since the determinant is nonzero, every diagonal entry is nonzero. [Lean source · Nonzero diagonal entries from the determinant product](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=97#L96)

### L99 IsBorelMatrix.mul_apply_diag

In $(bb')_{ii}=\sum_j b_{ij}b'_{ji}$, if $j\ne i$, injectivity gives either $o_j<o_i$ or $o_i<o_j$. The former gives $b_{ij}=0$ and the latter gives $b'_{ji}=0$. Only $b_{ii}b'_{ii}$ remains. [Lean source · Eliminating off-diagonal indices in the product](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=100#L99)

### L102 IsBorelMatrix.inv_apply_diag

Apply L99 to $b^{-1}b=I$ to obtain $(b^{-1})_{ii} b_{ii}=1$. By L96 this determines $(b^{-1})_{ii}=b_{ii}^{-1}$. [Lean source · Reading the inverse diagonal entries from the product](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=103#L102)

### L111 fischer_det_inequality

Let $Z=\begin{pmatrix}A&B\\B^*&D\end{pmatrix}$ be positive semidefinite. Take $\Theta=\begin{pmatrix}A&2B\\0&D\end{pmatrix}$, so $\Theta+\Theta^*=2Z$. Apply the Ostrowski–Taussky inequality to $\Theta$ with Hermitian part $2Z$, using the unnormalized sum with its adjoint, to get $|\det(2Z)|\le 2^{m+n}|\det\Theta|$. Since $\Theta$ is block upper triangular, $\det\Theta=\det A\det D$. Cancel $2^{m+n}$ to obtain Fischer's inequality. [Mathematical proof · Ostrowski–Taussky determinant comparison](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean source · Using twice the original matrix as the Hermitian sum](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=114#L109)

### L116 fischer_inequality

For disjoint index sets $I,J$, the principal submatrix on $I\cup J$ is positive semidefinite. Reorder it into the two blocks $I,J$ and apply L111. The diagonal blocks are the original principal submatrices on $I,J$, giving $\big|\Delta_{I\cup J}(Z)\big|\le|\Delta_I(Z)||\Delta_J(Z)|$. [Lean source · Separating the principal submatrix on a disjoint union](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=121#L116)

### L125 hadamard_det_inequality

Induct on dimension. In dimension zero the empty product is $1$. Otherwise separate the last coordinate, and apply L111 to bound the determinant magnitude by the leading determinant magnitude times the magnitude of the final diagonal entry. The leading block is still positive semidefinite, so use the induction hypothesis. [Lean source · Hadamard's inequality by splitting off one coordinate at a time](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=128#L123)

### L132 mem_blockDiagAlg_iff_commute

The block diagonal algebra is the centralizer of $\{J\}$. Thus $x$ belongs to it exactly when $Jx=xJ$. [Lean source · Unfolding centralizer membership](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=132#L132)

### L134 diagonal_mem_blockDiagAlg

Any diagonal matrix commutes with $J$ because multiplication of complex diagonal entries is commutative. [Lean source · Commutation of diagonal matrices](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=135#L134)

### L137 blockDiagPart_eq

The $(i,j)$ entry of $JxJ$ is $\varepsilon_i\varepsilon_j x_{ij}$. Thus $\frac12(x+JxJ)$ keeps entries with matching signs and zeros the opposite-sign entries. This is the block diagonal part. [Lean source · Identifying the conjugation average entrywise](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=138#L137)

### L140 mem_blockDiagAlg

Entrywise, $Jx=xJ$ is equivalent to $(\varepsilon_i-\varepsilon_j)x_{ij}=0$. Equal signs impose no condition. Opposite signs give a nonzero coefficient, so their entries must vanish. [Lean source · Identifying the blocks from coordinate signs](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=141#L140)

### L143 mem_blockDiagAlg_one

A fully positive signature has no pair of opposite signs. By L140 every matrix belongs to its block diagonal algebra. [Lean source · The centralizer for an all-positive signature](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=143#L143)

### L145 blockDiagPart_mem

Taking the block diagonal part zeros all opposite-sign entries. By L140 the result belongs to the block diagonal algebra. [Lean source · Checking entries with opposite signs](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=145#L145)

### L147 U.inv_mat

The indefinite unitary condition is $g^*Jg=J$. Multiply on the left by $J$ and use $J^2=I$ to get $(Jg^*J)g=I$ and hence $g^{-1}=Jg^*J$. [Lean source · Computing the inverse from preservation of the form](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=148#L147)

### L150 maxCompactU.coe_inv

A matrix in $K$ also satisfies the ordinary unitary condition $k^*k=I$, so $k^{-1}=k^*$. [Lean source · The inverse in the maximal compact subgroup](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=151#L150)

### L153 mem_maxCompactU

For $g\in U(J)$, L147 identifies the ordinary unitary condition $g^{-1}=g^*$ with $Jg^*J=g^*$. Use $J^*=J$ and $J^2=I$ and take adjoints to obtain the equivalent condition $gJ=Jg$. Thus $g\in K$ exactly when the matrix is block diagonal by signature. [Lean source · Reducing the two unitary conditions to commutation with the signature matrix](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=155#L153)

### L157 fderiv_eq_on_blockDiagAlg

Let $\Phi$ have complex derivative $D$ at $I$, and let $\phi$ be complex-linear. Assume their derivatives agree along the exponential curves of the maximal compact subgroup. For any signature-block-diagonal $x$, write $x=A+iB$ with $A=(x-x^*)/2$ and $B=(x+x^*)/(2i)$ both skew-Hermitian and block diagonal of the same type.

Both matrices commute with $J$, so their real exponential curves lie in $K$. At $t=0$ the chain rule for $\Phi(\exp(tA))$ gives $D(A)=\phi(A)$. Likewise $D(B)=\phi(B)$. Complex linearity gives $D(x)=\phi(x)$. [Lean source · Splitting a block diagonal direction into a compact Lie algebra direction and an $i$ multiple](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=162#L157)

### L166 diagTorusK

The diagonal entries $t_i$ on the unit circle form an ordinary unitary matrix. It commutes with $J$ and preserves the signature form, so it lies in the maximal compact subgroup. [Lean source · Embedding the diagonal torus in the maximal compact subgroup](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=167#L164)

### L169 continuous_diagTorus

Each matrix entry of the diagonal torus map is a coordinate projection or zero, so it is continuous. The matrix-induced topology on the unitary group gives continuity of the group-valued map. [Lean source · Continuity of the torus map in matrix coordinates](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=170#L169)

### L172 Haar probability on the maximal compact subgroup

The measure $\operatorname{haarK}$ uses the whole compact group as normalization set. By `haarMeasure_self` the whole group has measure $1$, so this is a probability measure. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source#L172)

### L174 Derived instance L174

The measure $\operatorname{haarK}$ is left Haar measure normalized on the compact group. Its pushforward by a right translation is left invariant since the translations commute, and the total measure stays $1$. Uniqueness of normalized Haar measure gives right invariance. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source#L174)

### L178 blockDiagPart_of_mem

For signature-block-diagonal $x$ all opposite-sign entries already vanish, so the projection returns $x$. [Lean source · Projecting a block diagonal matrix](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=178#L178)

### L180 blockDiagPart_mul

Set $P(y)=\tfrac12(y+JyJ)$. If $xJ=Jx$, then $JxyJ=xJyJ$, giving $P(xy)=xP(y)$. Likewise $JyxJ=JyJx$ gives $P(yx)=P(y)x$. [Lean source · Factoring commuting matrices out of the projection](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=182#L180)

### L184 blockDiagAlg.inv_mem

If $xJ=Jx$ and $x$ is invertible, multiply on both sides by $x^{-1}$ to obtain $x^{-1}J=Jx^{-1}$. For a singular matrix the total inverse in Lean is zero, which belongs to the algebra. [Lean source · Commutation with the signature matrix under inversion](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=185#L184)

### L196 exists_polar

Let $g\in U(J)$ and take the positive definite matrix $H=g^*g$. By $Jg^*J=g^{-1}$ and $JgJ=(g^*)^{-1}$,

$$
JHJ=g^{-1}(g^*)^{-1}=H^{-1}.
$$

Apply positive definite functional calculus to $H$ and set $L=\log H$. Then $L=L^*$ and $JLJ=\log(H^{-1})=-L$. Thus $L^*J+JL=0$, giving an element of the indefinite unitary Lie algebra. Take $z=\exp(L/2)$. Then $z$ is positive definite with $z^2=H$, and $z$ is an exponential in $U(J)$.

Set $k=gz^{-1}$. It belongs to $U(J)$ and satisfies $k^*k=z^{-1}Hz^{-1}=I$, so $k\in K$. This gives $g=kz$, with the positive factor a single exponential. [Lean source · The positive logarithm and the compact polar factor](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=205#L194)

### L207 Matrix.IsAccretive.setOf_mem_nhds

If $z+z^*$ is positive definite, its smallest eigenvalue is positive, so small operator-norm perturbations keep the Hermitian part positive definite. Continuity of $z\mapsto z+z^*$ gives accretivity in a neighborhood of $z$. For the empty index set the condition is automatic. [Lean source · Openness by positivity of the spectrum](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=211#L207)

### L213 Matrix.IsAccretive.weightMinors_ne_zero

Every principal block of an accretive matrix $z$ is accretive because the corresponding principal block of $z+z^*$ is positive definite. Thus the principal minors and full determinant of $z$ are nonzero. All quotient factors of the weighted minor are nonzero, and so is their finite product. [Mathematical proof · Nonzero determinant of an accretive matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l23-matrixisaccretivedet_ne_zero) · [Lean source · Applying nonvanishing to principal submatrices](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=215#L213)

### L217 Matrix.IsAccretive.conjTranspose_mul_mul

For invertible $k$ the Hermitian sum of $k^*zk$ is $k^*(z+z^*)k$. For nonzero $v$ one has $kv\ne0$, so its quadratic form is positive. Thus congruence by an invertible matrix preserves accretivity. [Lean source · Preserving the positive Hermitian part under congruence](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=219#L217)

### L221 Matrix.IsAccretive.det_ne_zero_and_inv_mul

Suppose $A=k^{-1}z$ is accretive. Then $\det A\ne0$, so $k$ and $z$ are invertible and $A^{-1}=z^{-1}k$. The congruence identity is

$$
(A^{-1})^*(A+A^*)A^{-1}=(A^{-1})^*+A^{-1},
$$

Thus $A^{-1}$ is still accretive. [Lean source · Accretivity of the inverse by congruence](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=223#L221)

### L225 isAccretive_blockDiagPart_inv_mul

Let $B$ be the signature block diagonal part of $g$. By L137 and L147, $B=(g+JgJ)/2=(g+(g^{-1})^*)/2$, so $g^{-1}B=(I+g^{-1}(g^{-1})^*)/2$ is positive definite. Apply L221 to $g^{-1}B$ to obtain $\det B\ne0$ and that $B^{-1}g$ is accretive. [Lean source · Reducing the quotient by the block diagonal part to the inverse of a positive matrix](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=228#L225)

### L230 exists_expU_eq_maxCompactU

Let $k\in K$. It is an ordinary unitary matrix, block diagonal by signature. Diagonalize each block unitarily. Every eigenvalue lies on the unit circle. Replace $\lambda$ by $i\arg\lambda$ and use the same diagonalization to obtain a skew-Hermitian block diagonal matrix $X$. It commutes with $J$, so $X$ also lies in the indefinite unitary Lie algebra. By $e^{i\arg\lambda}=\lambda$, this gives $\exp_U X=k$. [Lean source · Building a compact unitary logarithm from the finite spectrum](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=237#L230)

### L239 exists_eq_expU_mul_expU

By L196 write $g=kz$ with $z$ already the exponential of a Lie algebra element. By L230, $k$ is an exponential as well. Thus every $g\in U(J)$ is a product of two such exponentials. [Lean source · Expressing both polar factors as exponentials](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=240#L239)
