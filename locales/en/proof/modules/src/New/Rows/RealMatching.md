# Matching stacked determinants at the archimedean places

One side uses stacked determinants. The other uses paired determinants on the positive block and powers of the determinant on the negative block. The transformation law on the compact unitary group, circle averaging, and Fock polarization relate the two polynomial families. [Two-sided substitution in stacked determinants](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l332-twosidedsubst_stackeddetprod)

### L20 blockSigns

Use $f:p\sqcup l\simeq b$ to split the coordinates into two blocks, with sign $+1$ on the first and $-1$ on the second. [Lean source · Definition](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=20#L18)

### L24 posBlockEmb

Adjoin the identity on the negative block to the positive-definite unitary matrix $k$ and reindex by $j$ into the mixed-sign space. This preserves multiplication at each place and defines the archimedean group embedding. [Lean source · Block-diagonal group homomorphism](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=25#L22)

### L28 posBlockEmb_spec

Before reindexing the matrix is $\operatorname{diag}(k,1)$ and its inverse is $\operatorname{diag}(k^{-1},1)$. It belongs to the sign block-diagonal algebra. Its principal minors for the positive and negative blocks are $\det k$ and $1$, respectively, and reindexing by $j$ preserves these properties. [Lean source · The inverse and the two principal minors](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=31#L27)

### L33 card_neg_blockSigns

The second block of $f$ is in bijection with the indices of sign $-1$, so the number of negative signs is $|l|$. [Lean source · Counting after reindexing](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=34#L33)

### L38 matchedPoly

Set $d_\tau=|\iota(\tau)|$. At place $\tau$ take the determinant of the negative-negative variable block to power $d_\tau+|n|-2|l|$, using natural-number subtraction. Also take the determinant of the product of each $\eta_{\tau k}$ with the positive-positive variable block $Y_\tau$. Multiply all these factors to obtain the matching polynomial. [Lean source · Product of the two types of determinant](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=39#L36)

### L43 posFockVector

Use $j$ to rename the polynomial's indicated variable indices into the positive block. Take its Fock vector in the model for the mixed-sign source and definite target. [Lean source · Renaming variables and forming the Fock vector](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=44#L41)

### L52 realPairWeil_stackedDetProd

Replace the upper block of each stacked determinant by $\eta_{\tau k}(k_\tau^{-1})^{\mathsf T}$ and apply $\Omega(\operatorname{diag}(k,1),u)$. The Weil action substitutes $u_\tau^{\mathsf T}X_\tau(k_\tau^{-1})^{\mathsf T}$ on the positive variables. The two-sided substitution law factors out $(\det u_\tau\det k_\tau^{-1})^{d_\tau}$ at each place. The weight $\gamma_\tau=|l|-d_\tau$ gives a Weil scalar factor $\det u_\tau^{-d_\tau}$. This leaves the original Fock vector multiplied by $\prod_\tau(\det k_\tau)^{-d_\tau}$. [Lean source · Substitution of the matrices and the weights](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=56#L52)

### L61 real_matching

Let $\ell_g$ be continuous linear functionals indexed by archimedean points $g$ and satisfying $\ell_g(\Omega(x,u)w)=\ell_{gx}(w)$. The other functional $\ell'$ is compatible with $\ell_x(v)$ in that $\ell_x(v)=\ell'(Q)$ whenever $\Omega(1,x)v_{Q_0}=v_Q$. We choose a single $Q_0$. For each $v$ we then choose $\kappa$, independent of the functionals, such that for all stacked data $\eta$ one has

$$
\kappa\,\ell_1(v_{P_\eta})=\ell'(Q_\eta).
$$

Here $P_\eta$ is the positive-block stacked polynomial and $Q_\eta$ is the polynomial in L38. [Lean source · Compatibility of the functionals](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=64#L58)

**Standard upper blocks.** Take each $\eta^0_{\tau k}$ to be the first block of rows of the identity and set $Q_0=Q_{\eta^0}$. Expansion by blocks reduces each stacked determinant to the square determinant in the complementary columns. Write $r$ for their index set. For $|z|=1$, act on the two parts of the positive block by diagonal entries $z^{-2}$ and $z^{-1}$, respectively, and act on the definite side by $z^{-1}$ throughout. Include the corresponding determinant character factor. On polynomial Fock vectors this normalized action multiplies columns outside $r$ by $z$ and fixes the columns in $r$. The circle average under $\ell_1$ evaluates the resulting polynomial at $z=0$. It therefore keeps exactly the polynomial obtained by setting the variables outside the complementary column set $r$ to zero. [Lean source · Diagonal action, block determinant, and circle average](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=87#L65)

**A single proportionality factor.** For every continuous functional invariant under the compact group on the definite side, apply Fock polarization to the normalized action. Pair the compact unitary substitution identity with the determinant power. One side is the value of the functional at the standard stacked vector times an explicit Fock coefficient. The other is the circle average times the positive squared Fock norm of the standard determinant power. Divide by that norm to see that the average is the value at the standard stacked vector times a scalar depending only on the vector being averaged. Polynomial vectors are dense, the averaging operation is continuous, and the span of evaluation at the standard vector has dimension at most one and is closed. Thus the formula extends to any $v$, with factor $\kappa$. [Fock polarization](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean#l111-fockpairing_polarisation) · [Lean source · Polynomial vectors and the closedness argument](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=92#L70)

**From the unitary orbit to arbitrary data.** First take $\eta=\eta^0 k^{\mathsf T}$, with $k$ in the compact unitary group on the positive block. Use L52 and the translation rule of $\ell_g$ on the left to reduce to the standard vector. On the right, compatibility of $\ell'$ expresses the value as $\ell_x(v)$ under the same diagonal action. The determinant factors cancel the circle-average normalization, proving the identity on that orbit. For general $\eta$, at each matrix evaluation point $z$ the column-elimination lemma rewrites a stacked determinant as the determinant of a product of $\eta$ and another matrix, times a scalar depending only on $z$. Thus the difference of the two sides is a linear functional in one paired determinant model. It vanishes at every $\eta^0 k^{\mathsf T}$. Apply Fock polarization again. The right-hand side of the polarization identity vanishes, and the self-pairing of the determinant power on the left is positive. The difference therefore vanishes for every $\eta$. [Column elimination for stacked determinants](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l304-exists_det_fromcols) · [Lean source · Evaluations, the unitary orbit, and polarization](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=114#L93)

[Lean source](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=113#L61)
