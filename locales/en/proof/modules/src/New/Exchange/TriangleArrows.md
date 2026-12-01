# Theta lifts, descents, and adjoints in the triangle

Each row is a chain of theta lifts of increasing rank. Descents connect neighboring rows. The first square relation exchanges the order of a lift and a descent. The second adds an adjoint identity for the main grid. Together they give a factorization of the Gram determinant along the chain. [Grid parameters and edge matching](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l154-dataparamscorrespond_grid) · [Determinant factorization along the lift chain](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq)

[Exchange the two paths in one square](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square) · [Fourier coefficients for the adjoint square](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l202-squarelawsum_fourier_eq_nextdatum)

### L27 formNegEquiv

Negating a Hermitian form canonically identifies the rational and finite points of the unitary groups. The signs at infinity and the type kernel transform together. Pullback under the group identification takes forms of the specified type on the negative space to the corresponding forms on the original space. The quotient measure agrees under the identification, so pulling back both functions in the Petersson inner product leaves the integral unchanged. The inverse is a linear isometry from the space of forms for $S$ to that for $-S$. [Invariance of the type kernel and quotient integral](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l29-isform_neg_iff_and_integral_neg) · [Lean source · The linear isometry](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=30#L25)

### L35 IsEdgeFamily.exists_adjoint_first_arrow

Let the first edge run from $S$ to $T$, and the second from $-S$ to $T$. At rank $n$ the second edge uses the complementary character $a_n^{-1}\upsilon^n$, where $\upsilon$ is a fixed unitary character. For the finite datum $\Psi$ of the first edge, kernel conjugation under negation gives

$$
\overline{\theta^{S,T}_{a}[\Psi,P](g,h)}
=c\,\theta^{-S,T}_{a^{-1}\upsilon^{\mathrm{rk}}}
[\overline{\Psi(\eta^{-1}\cdot)},\overline P](g^-,h),
\qquad |c|=1 .
$$

Here $\eta$ is the residue-ring scaling from a unit of norm $-1$. The Petersson formula for the second edge identifies the integral with kernel polynomial $\overline P$ with a scalar multiple of its descent. Absorb the scalar into the finite datum. If the descent formula has factor $\kappa$, Lean uses $\Psi'=c\overline\kappa\,\overline{\Psi(\eta^{-1}\cdot)}$. Apply L27 to transfer the integral from $S$ to $-S$ to obtain

$$
\langle x,\operatorname{Lift}_{\Psi}y\rangle
=\langle\operatorname{Descent}_{\Psi'}x,\operatorname{Neg}y\rangle .
$$

[Kernel conjugation](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l105-exists_modkernel_neg_left) · [Petersson descent formula](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l433-isedgefamilypetersson_descent_eq) · [Lean source · Substitute the two identities](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=45#L32)

### L52 Data.TriForm

Fix the grid choice $z$. Write $F_{i,n}$ for the space of forms on the Hermitian space at offset $i$ and position $(0,n)$, with type kernel given by the doubled parameters $\mathrm{gridParam}(z,i,0,n)$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=52#L50)

### L57 Data.triLift

To lift from $F_{i,n}$ to $F_{i,n+1}$, use the grid character indexed by $n+i$ and the corresponding joint harmonic vector. For the finite datum over the residue ring of the triangle modulus, use the indicator of the standard inclusion matrix. The theta lift with these data defines the linear arrow $a_{i,n}$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=60#L55)

### L63 Data.triNegEquiv

Starting at $F_{0,0}$, apply the negation isometry from L27 a total of $i$ times to get $J_i:F_{0,0}\simeq F_{i,0}$. Start with $J_0$ equal to the identity. [Lean source · Recursive definition](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=64#L61)

### L68 Data.triBase

Let $V$ be the level-fixed subspace of $F_{0,0}$, common to the rows. If $z$ is false, use the chosen level $g$. Otherwise use the principal congruence level defined by $\mathrm{gridLevelGen}$. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=69#L66)

### L71 Data.triNegEquiv_formRep

The negation isometry is pullback along the canonical group identification and commutes with translation by the same finite adelic element. The identity does as well. Induction on $i$ shows that $J_i$ intertwines the finite actions. [Lean source · Induction](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=72#L71)

### L77 Data.hasSum_inner_triLift

Suppose $i<m$ and set $a=a_{i,0}\circ J_i$. The first lift has the source and target ranks $2\operatorname{rk}S<\operatorname{rk}T$ required for the Rallis formula. Parameter matching supplies the archimedean edge. The standard inclusion has a left inverse, giving the sharpness condition for the point datum. If $R$ is the residue ring of the triangle modulus and $n_0,n_1$ are the two ranks, its mass is

$$
\frac{1}{|R|^{n_0 n_1}|\mathrm{GL}_{n_0}(R)|}.
$$

For either $z$, the principal congruence kernel for this modulus fixes the common base space, and L71 transfers the fixedness to the source of the lift. Insert the mass in the Rallis formula and move its factor $|\mathrm{GL}_{n_0}(R)|$ to the left. This expresses $|\mathrm{GL}_{n_0}(R)|\langle ax,ay\rangle$ as a coset sum with summands given by a common constant $C$ times the vacuum coefficient and $\langle x,R(\gamma)y\rangle$, divided by $|R|^{n_0n_1}$. The same result gives $ay=0\Rightarrow y=0$ for $y\in V$. [Rallis inner-product formula and injectivity](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l250-rallis_inner_product_euler) · [Lean source · Verify the hypotheses and the coset sum](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=96#L74)

Suppose $v$ satisfies $\langle v,x\rangle=\langle ay,ax\rangle$ for every $x$. To show $v\in V$, take an element $u$ of the base level. Extend its reduction to the block matrix $\operatorname{diag}(\bar u,1)$ on the target, then take an integral local lift by surjectivity. Acting on the source and target preserves the standard inclusion datum up to a common scalar of modulus $1$. The target action is unitary, and the two scalar factors in the inner product cancel. Using $u y=y$ shows that the pairing is invariant under translating the test vector, so $u v=v$. If $v=0$, taking $x=y$ gives $\|ay\|^2=0$, and Rallis injectivity gives $y=0$. [Lean source · Lift the block reduction and cancel scalar factors](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=106#L93)

[Lean source](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=106#L77)

### L113 Data.exists_isTriangle

**Construct the descents and check the first arrow.** Set $j_i=J_i|_V$. For the first-arrow character $\alpha_{i,h}$ in row $i$, use the complementary character $\alpha_{i,h}^{-1}\upsilon^h$ at rank $h$ to build the descents in that row. Parameter matching supplies the harmonic vector for each diagonal edge. For the first arrow in each row, use L35 to choose finite data $p_0$ making $d_{i,0}$ adjoint to the first lift under the identifications with $j_i(V)$ and $j_{i+1}(V)$. Then set $p_{n+1}=\mathrm{nextDatum}(p_n)$ at each step. This extends $p$ to a block matrix whose bottom-left block is $0$ and bottom-right block is $1$. Its value is $p$ evaluated at the negative top-left block, divided by the number of possible top-right blocks. Adjointness and L77 give $d_{i,0}a_{i,0}j_i y=j_{i+1}v$, where $v\in V$ and $v=0\Rightarrow y=0$. [Parameter matching for the diagonal edges](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l167-dataparamscorrespond_first_arrow) · [Lean source · Recursion for the data and the first arrow](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=128#L110)

**Verify the weighted square relation.** In a square with $i+n+1<m$, one path descends and then lifts, while the other lifts and then descends. The single-square exchange theorem relates the kernel pairings for the two paths by a finite-ring identity with factor $\kappa/c_\vartheta$. Its scalar $|c_\vartheta|^2$ is a fixed constant times the corresponding product of $L$-values. The grid formulas verify the sign counts, rank differences, weight inequalities, and product condition on the four edge characters. Apply the summation identity for the block update of $p_n$ and set $w_j=|\mathrm{GL}_{\mathrm{rk}F_{i,j}}(R)|$ and $\beta_\vartheta=\overline{c_\vartheta/\kappa}$. This gives

$$
w_n\langle z,a_{i+1,n}d_{i,n}y\rangle
=\overline{\beta_\vartheta}^{-1}w_{n+2}
\langle z,d_{i,n+1}a_{i,n+1}y\rangle .
$$

Here $\overline{\beta_\vartheta}^{-1}=\kappa/c_\vartheta$, using Lean's convention $0^{-1}=0$. The identity holds for both grids. [Single-square exchange theorem](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square) · [Summation for block data](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l111-squarelawsum_eq_nextdatum) · [Lean source · Check the hypotheses and apply exchange](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=158#L129)

**The adjoint square and its cost on the main grid.** When $z$ is false, the multiplicative and additive characters on the residue ring are primitive. Let $x$ be the adjoint of $a_{i,n+1}$ applied to an arbitrary test vector $z_0$. Conjugating and reversing the kernel gives conjugate Fourier-transformed finite data and the signed conjugate transpose of the archimedean polynomial, with a unitary translation. Apply the single-square exchange theorem to the resulting square. The Fourier summation identity for block data relates $p_n$ and $p_{n+1}$ and introduces a Gauss sum factor whose squared absolute value is a fixed power of the residue-ring cardinality. Use the Petersson descent formula twice to express the transformed kernels through the original descents. Move the translations across the pairings by unitarity and cancel the resulting scalars to get

$$
\langle a_{i,n+1}y,z_0\rangle=\langle y,x\rangle,\qquad
\langle d_{i,n}x,y'\rangle
=\lambda_\vartheta\langle d_{i,n+1}z_0,a_{i+1,n}y'\rangle .
$$

The squared absolute value of $\beta$ differs from that of the exchange constant by a twist-independent factor, so the product of $L$-values bounds its cost by one square. The factors of $\lambda$ come from exchange at rank-difference parameter zero, kernel reversal, and Gauss sum normalization. The first has twist-independent squared absolute value, while the other two squared absolute values are fixed integer powers of the residue-ring cardinality. Each therefore has zero cost, as does their product. These identities, first-arrow adjointness, and injectivity verify the triangle conditions. [Cost of the exchange constant](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l54-dataexists_istamefor_costssquares_one) · [Fourier summation for a square](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l202-squarelawsum_fourier_eq_nextdatum) · [Lean source · Assemble the adjoint square](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=188#L159)

[Lean source](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=188#L113)
