# Smith normal form, spherical Hecke operators, and column lattices

### L23 IsValuationPair.smith_normal_form

Induct on the cardinality of the matrix index set. The matrix identity is entrywise vacuous for the empty index set. Otherwise choose a pivot index $p$. For $c=(c_0,c_1)\in\mathrm{GL}_n(R)^2$ write $B(c)=c_0yc_1$. The principal submodules $R B(c)_{pp}$ form an upward-directed family. Indeed for $a=B(c)_{pp}$ and $b=B(d)_{pp}$, IsValuationPair gives an idempotent $e\in R$ with $Ra+Rb\subseteq R((1-e)a+eb)$. Use cutGL to patch the left and right change-of-basis matrices, using $c_i$ on $1-e$ and $d_i$ on $e$. The patched matrix is $c_i\operatorname{cut}_e(c_i^{-1}d_i)$. Since $e(1-e)=0$, the pivot of the resulting matrix is $(1-e)a+eb$. Its principal submodule therefore contains both original ones. [Patching invertible matrices with an idempotent](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l393-cutgl)

Take a common upper bound for the finitely many pairs of row and column permutations that move an entry to the pivot. The resulting pivot $a=B(c)_{pp}$ divides each entry of $y$ over the subring. It also divides every entry of $B(c)$, since the entries are $R$-linear combinations of entries of the original matrix. Write $B=B(c)$ and choose $w_{ij}\in R$ with $B_{ij}=w_{ij}a$. Split the indices into $p$ and its complement $I$. Apply the induction hypothesis to the lower-right block $B_{II}-(w_{ip})_{i\in I}B_{pI}$ to write it as $KDL$, with $K,L$ in $\mathrm{GL}_I(R)$ and $D$ diagonal. Block multiplication gives
\[
 B=\begin{pmatrix}1&0\\(w_{ip})&K\end{pmatrix}
 \begin{pmatrix}a&0\\0&D\end{pmatrix}
 \begin{pmatrix}1&(w_{pj})\\0&L\end{pmatrix}.
\]
Both outside matrices are in $\mathrm{GL}_n(R)$. Multiplying by $c_0^{-1}$ on the left and $c_1^{-1}$ on the right gives the desired factorization of $y$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=44#L23)

### L52 Membership.mem.isIntMatrix

By mem_intGL, membership means that the entries of the matrix and its inverse lie in $R$. Take the condition on the original matrix. [Membership criterion for integral invertible matrices](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l147-mem_intgl) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L52)

### L54 Membership.mem.isIntMatrix_inv

The set intGL is a subgroup, so $k^{-1}$ is also a member. Apply Membership.mem.isIntMatrix. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=55#L54)

### L57 mulVec_mem_intVectors_iff

If the entries of $w$ lie in $R$, the matrix $k$ is integral and the entries of $kw$ are finite sums of products in $R$. If the entries of $kw$ lie in $R$, apply the same argument with the integral matrix $k^{-1}$ to conclude that the entries of $w$ lie in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=58#L57)

### L62 IsIntMatrix.isInt_conjTranspose

The $(i,j)$ entry of the conjugate transpose is the involution of the original $(j,i)$ entry. Since $R$ is stable under the involution, all entries remain in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=63#L62)

### L66 unitaryLevel_one_le_normalizer

Since $y$ and $x$ are unitary, conjugating the latter by the former remains in the unitary group. Since $y,y^{-1}$ and $x$ lie in intGL, the conjugate $yxy^{-1}$ lies in intGL. Also,
$u^{-1}(yxy^{-1}-1)=y\bigl(u^{-1}(x-1)\bigr)y^{-1}$，
the right-hand side is a product of integral matrices, so it satisfies the same level congruence. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=68#L66)

### L70 mem_besselU

By definition of the carrier of T.besselU, the matrix entry at $i,j$ must agree with that of the identity whenever $\mathrm{level}(j)\le\mathrm{level}(i)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=71#L70)

### L76 IsIntMatrix.neg

Negating the entries of an integral matrix keeps them in $R$ because the subring is closed under negation. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L76)

### L79 splitGram_mul

The splitGram construction places the given Gram block and a fixed hyperbolic block on the block diagonal. The hyperbolic block squares to the identity, the off-diagonal blocks vanish, and the product of the original Gram blocks is the identity by hypothesis. Hence the full product is the identity. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L79)

### L81 unitaryLevel_one

For $u=1$, the conditions for unitaryLevel are that $x$ lies in intGL and $x-1$ is integral. For a member of intGL the latter follows from integrality of the matrix and the identity. Hence the two subgroups agree elementwise. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L81)

### L83 IsUnimodular.isIntMatrix

By IsUnimodular, $J$ is the underlying matrix of an element of intGL. Its integrality is the first condition of mem_intGL. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L83)

### L85 IsUnimodular.isUnit_det_and_isIntMatrix_inv

By IsUnimodular, take the element of intGL representing $J$. Invertibility over the ambient ring implies that its determinant is a unit. Its inverse in the group is its matrix inverse and is integral by mem_intGL, giving both conclusions. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=86#L85)

### L91 IsUnimodular.mem_unitaryLevel

Since $u$ has value in $R$, multiplying the given integral matrix by $u$ and adding the identity shows that the underlying matrix of $x$ is integral. The unitary identity U.form_mul_inv_eq gives $Jx^{-1}=x^\ast J$, so $x^{-1}=J^{-1}x^\ast J$. Both $J,J^{-1}$ are integral by IsUnimodular, and $x^\ast$ is integral because $R$ is stable under the involution. Thus the inverse is integral and $x$ belongs to intGL. The assumed congruence then puts it in unitaryLevel. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=95#L91)

### L99 IsUnimodular.splitGram

Since $T$ is unimodular, choose $U\in\mathrm{GL}(R)$ representing it. The inverse is also integral. The added hyperbolic block is Hermitian, so splitGram preserves the Hermitian condition. Apply splitGram_mul to $UU^{-1}=1$ and $U^{-1}U=1$. The two block matrices obtained by splitGram are inverse. Both are integral, so splitGram of $T$ comes from intGL and is unimodular. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=100#L99)

### L109 invTransposeGL

Set $\alpha(g)=(g^{-1})^{\mathsf T}$. Both inversion and transposition reverse the order of multiplication, so $\alpha$ preserves multiplication. They commute and are each involutions, so $\alpha$ is its own inverse and is a group automorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=110#L109)

### L112 invTransposeGL_mem_intGL

By mem_intGL, membership means that both $g$ and $g^{-1}$ are integral. Transposition preserves and reflects integrality. Since $\alpha$ transposes and exchanges these two matrices, membership is equivalent before and after applying it. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=113#L112)

### L117 exists_invTransposeGL_inv_eq

By Smith normal form write $g=k_0D\ell$ with $k_0,\ell\in\mathrm{GL}_n(O)$. Take $k=\ell^{-1}k_0^{\mathsf T}$ in the same subgroup. The product $gk=k_0Dk_0^{\mathsf T}$ is symmetric, so $k^{\mathsf T}g^{\mathsf T}=gk$. Rearranging gives $g^{\mathsf T}=\alpha(k)gk$, with $g^{\mathsf T}=\alpha(g^{-1})$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=120#L117)

### L131 IsBiInvariant.heckeFun_adjoint

Let $K=\mathrm{GL}_n(O)$ and $\alpha(g)=(g^{-1})^{\mathsf T}$. By exists_invTransposeGL_inv_eq, $g^{\mathsf T}$ and $g$ belong to the same $K$-double coset. In particular $f(g^{-1})=f(\alpha(g))$. The automorphism $\alpha$ preserves $K$ and gives a bijection on $G/K$, so $f^\ast(g)=\sigma(f(g^{-1}))$ is bi-invariant and supported on finitely many cosets.

Expand $B(T_fv,v')$ as a finite sum. By $\sigma$-semilinearity in the first variable and diagonal invariance of $B$, the term at $gK$ becomes $\sigma(f(g))B(v,\pi'(g^{-1})v')$. Reindex the sum for $B(v,T_{f^\ast}v')$ by $\alpha$. The inverse of $\alpha(g)$ is $g^{\mathsf T}$, so the new coefficient is $\sigma(f(g))$. Also $\alpha(g)\in Kg^{-1}K$. The left and right $K$ factors disappear by invariance of $v$ and $v'$ respectively, so the pairing value is $B(v,\pi'(g^{-1})v')$. The terms then agree. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=138#L131)

### L147 IsBiInvariant.heckeFun_comm

Set $\alpha(g)=(g^{-1})^{\mathsf T}$. By exists_invTransposeGL_inv_eq, for each $x$ choose $b(x)\in K$ with $x^{\mathsf T}=\alpha(b(x))x b(x)$. In particular, every $K$-bi-invariant function takes the same value at $g$ and $g^{\mathsf T}$. By heckeFun_heckeFun the convolution coefficient of the composite at the chosen element is the sum $\sum f(u)f'(u^{-1}x)$ over cosets $uK$. Use the finite sum or the equivalent finitely supported sum. [The convolution formula for composition of Hecke operators](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l87-heckefun_heckefun)

Fix $x$. Since $\alpha(K)=K$, the map $uK\mapsto xb(x)\alpha(u)K$ is a bijection of cosets. Set $u'=xb(x)\alpha(u)$. Then $\alpha(b(x))u'=(u^{-1}x)^{\mathsf T}$ and $(u')^{-1}x=u^{\mathsf T}b(x)^{-1}$. Bi-invariance and transposition invariance give $f(u')=f(u^{-1}x)$ and $f'((u')^{-1}x)=f'(u)$. The chosen coset representative differs from $u'$ by a right factor in $K$, and bi-invariance removes this factor as well. The reindexed term is $f'(u)f(u^{-1}x)$. The convolution coefficients agree, hence so do the composite operators on $K$-fixed vectors. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=156#L147)

### L164 liftIntegralFn

If all entries of $S$ lie in $R$, regard them as elements of $R$ and apply $\pi$ entrywise. The output is $f(\pi(S))$. The output at other $S$ is zero. The first branch is evaluation of the input function at a fixed matrix, and the second is the zero map. Both preserve addition and complex scalar multiplication in $f$, giving linearity. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=166#L164)

### L168 isOpen_intVectors

The integral vectors form the product over finitely many coordinates of the open set $R$. This product is open by isOpen_pi_iff'. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=169#L168)

### L171 colLattice_le

An element of the column lattice has the form $My$ with each $y_j\in R$. Expand it as $\sum_j y_j M_{\cdot j}$. By hypothesis each column belongs to $L$, and $L$ is closed under $R$-linear combinations, so the vector belongs to $L$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=172#L171)

### L176 liftIntegralFn_mul

If $M$ is integral, then $bMa$ is integral. Applying $\pi$ entrywise respects matrix multiplication and gives $\pi(bMa)=\pi(b)\pi(M)\pi(a)$. Both sides therefore evaluate $f$ at the same matrix. If $M$ is nonintegral, then so is $bMa$, since multiplication by the integral matrices $b^{-1}$ and $a^{-1}$ would otherwise recover an integral $M$. Both evaluations are then zero. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source&end=183#L176)

### L186 single_mem_intVectors

The $j$th standard vector has every entry equal to $0$ or $1$, which lie in the subring $R$. Hence it belongs to intVectors. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L186)

### L188 col_mem_colLattice

Take the $j$th standard vector as the integral input. Multiplication by the matrix gives its $j$th column, so that column belongs to the column lattice by definition. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean&view=source#L188)
