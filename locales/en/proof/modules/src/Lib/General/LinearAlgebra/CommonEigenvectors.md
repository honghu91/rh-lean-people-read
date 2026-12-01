# Auerbach bases, extension of embeddings, and common eigenvectors

## Choosing a basis from a family of linear functionals

### L19 exists_auerbach

Let $U$ be a finite-dimensional vector space over $K$, let $A$ be compact and suppose the only common zero of the linear forms $\ell_a$ is $0$. Given a field embedding $\phi:K\to L$ into a normed field $L$, assume $a\mapsto\phi(\ell_a(u))$ is continuous for every $u\in U$. We seek forms $\ell_{a_i}$ that are coordinates of a basis $z_i$, with $|\phi(\ell_a(z_i))|\le1$ for every $a,i$.

Fix a basis $b_j$ of $U$. Since the common kernel is zero, the $\ell_a$ span the dual. Some tuple gives a nonzero determinant of $(\ell_{a_i}(b_j))_{ij}$. Map the determinant into $L$ by $\phi$ and take its norm, a continuous function of the tuple $a=(a_i)$. Compactness of $A^{\dim U}$ gives a maximizing tuple $a_i$. The maximum is positive, so these forms are independent and have a dual basis $z_i$. [Lean source · Find a nonzero determinant and maximize its norm](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=31#L16)

Replace row $i$ of the matrix by the values of $\ell_a$ on the $b_j$. Since $\ell_a=\sum_j\ell_a(z_j)\ell_{a_j}$, the new determinant is the old one times $\ell_a(z_i)$. Maximality makes the ratio of norms after applying $\phi$ at most $1$, as required. In dimension zero the basis is empty and the coordinate conditions are vacuous. [Lean source · Replace one row and compare determinants](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=33#L29)

[Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=33#L19)

## Extending ring and field embeddings

### L38 exists_ringEquiv_extend

Suppose $K$ is a countable commutative ring with embeddings $f:K\hookrightarrow\mathbb C$ and $g:K\hookrightarrow L$, where $L$ is algebraically closed and has the cardinality of $\mathbb C$. The images of $K$ in the fields are domains, so the embeddings extend to two copies of its fraction field $K_0$. The field $K_0$ is countable. Over $K_0$ take transcendence bases of $\mathbb C$ and $L$. Each field is uncountable and algebraic over the rational function field on its basis, so each basis has the cardinality of its field. Pair the two bases to obtain an isomorphism of the purely transcendental extensions extending $g\circ f^{-1}$. Extend it over the algebraic closures to $\mathbb C\simeq L$. This is an isomorphism $\sigma$ with $\sigma\circ f=g$. [Lean source · Compare transcendence degrees and extend over algebraic closures](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=47#L35)

### L49 exists_ringHom_complex_extend

Let $D$ be countable, with embeddings $f:D\hookrightarrow K$ and $\phi:D\hookrightarrow\mathbb C$ into fields, and assume $K$ has cardinality at most the continuum. Take $L$ to be the algebraic closure of $K(X_c:c\in\mathbb C)$. The variables give a lower bound of the continuum, and every polynomial involves only finitely many variables. Thus the rational function field and its algebraic closure both have cardinality the continuum. Write $i:K\hookrightarrow L$ for the natural embedding. The preceding lemma applied to $\phi$ and $i\circ f$ gives $\sigma:\mathbb C\simeq L$ with $\sigma\circ\phi=i\circ f$. Hence $\psi=\sigma^{-1}\circ i:K\hookrightarrow\mathbb C$ satisfies $\psi\circ f=\phi$. [Lean source · Construct an algebraically closed field of the same cardinality and invert the resulting isomorphism](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=56#L49)

## Determinants, homogenization, and sorting

### L62 IsTraceNondeg

Let $A$ be the linear span over $k$ of the representation matrices $r(g)$. The condition `IsTraceNondeg` requires that $x\in A$ and $\operatorname{tr}(xr(g))=0$ for every $g$ imply $x=0$. The trace pairing is linear in the second argument, so testing these generators is equivalent to testing all of $A$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source#L62)

### L66 FreeInts

For integers $e_i$, assign weight $\sum_i\alpha_i e_i$ to a monomial exponent $\alpha$. The property `FreeInts` requires injectivity of this weight on nonnegative integral exponent vectors of total degree $d$, for each $d\le(n+1)^2$. The exponent vectors compared always have the same total degree. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source#L66)

### L71 minors_eq_zero_iff

Let $v_1,\ldots,v_n:X\to k$ be a finite family of functions. If they are linearly dependent, the same nonzero coefficient vector gives a relation after evaluation. Thus for every $x_1,\ldots,x_n$ the matrix $(v_j(x_i))_{ij}$ has determinant zero. Conversely, for an independent family the evaluation vectors $(v_j(x))_j$ span $k^n$. A proper span would be killed by a nonzero linear form and give a nonzero relation among the functions. Choose a basis among the evaluation vectors to get a nonzero determinant. [Lean source · Relate the span of evaluations to linear dependence of columns](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=75#L68)

### L79 exists_homogenization

Let $P$ have total degree at most $N$ and $F$ be a homogeneous linear form. Write the homogeneous decomposition of $P$ as $P=\sum_{d=0}^N P_d$ into homogeneous components and set $G=\sum_{d=0}^N F^{N-d}P_d$. Each term is homogeneous of degree $N$, so $G$ is homogeneous. For any algebra homomorphism $\phi$ over the coefficient ring with $\phi(F)=1$, each term maps to $\phi(P_d)$. Hence $\phi(G)=\phi(P)$. [Lean source · Raise each homogeneous component to the prescribed degree](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=83#L77)

### L88 exists_antitone_of_swap

Suppose the finite sequence $f$ has a permutation satisfying property $P$, and swapping an adjacent strictly increasing pair in such a permutation preserves $P$. Choose a permutation satisfying $P$ whose permuted sequence is lexicographically maximal. Swapping any adjacent increasing pair would strictly increase the first entry that changes, a contradiction. Each adjacent pair is therefore nonincreasing, and transitivity makes the whole sequence nonincreasing. [Lean source · Maximize lexicographically and rule out adjacent increases](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=92#L88)

## Commuting operators

### L97 exists_eigenvector_of_commute

Let $S$ be a finite-dimensional invariant subspace over an algebraically closed field $k$, and suppose the operators $\phi_a$ commute on $S$. For a proper subspace $U\subsetneq S$, we seek eigenvalues $\chi$ whose joint generalized eigenspace is not contained in $U$, together with a common nonzero eigenvector for these eigenvalues.

If one operator has multiple eigenvalues on $S$, decompose by its generalized eigenspaces. Commutation makes each piece invariant for all the other operators. Repeat in each piece where any operator has multiple eigenvalues. Each split strictly lowers the dimensions, so this gives finitely many common invariant pieces on each of which every $\phi_a$ has a single eigenvalue $\chi_a$. A piece lies in the corresponding joint generalized eigenspace. The pieces sum to $S$, so at least one is not contained in $U$.

In this piece take a nonzero common invariant subspace of smallest dimension. The ordinary eigenspace of any $\phi_a$ there is nonzero and is invariant under all the others by commutation. It equals the minimal subspace, so every nonzero vector in that subspace is a common eigenvector for the chosen eigenvalues. Lean obtains the decomposition through the abelian Lie algebra generated by the operators and its generalized weight spaces. [Lean source · Use generalized weight spaces and choose a common eigenvector](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=104#L94)

### L106 exists_eigenvector_of_functional'

Suppose $\ell$ is a linear functional nonzero on $S$ and $\ell(\phi_a x)=\eta_a\ell(x)$. The previous result gives eigenvalues $\chi$ whose joint generalized eigenspace is not contained in $\ker(\ell|_S)$. Choose $u$ in it with $\ell(u)\ne0$. For each $a$, there is a positive integer $N$ with $(\phi_a-\chi_a I)^N u=0$. Applying $\ell$ gives $(\eta_a-\chi_a)^N\ell(u)=0$, hence $\eta_a=\chi_a$. The common eigenvector from the previous result thus has the prescribed eigenvalues $\eta_a$. [Lean source · The functional excludes other eigenvalues](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=111#L106)

### L116 exists_words_comb_eq_zero

Let $W$ be finite-dimensional over an algebraically closed field $k$. Assign an operator $\Phi(L)$ to each word $L$, with $\Phi([a])\Phi(L)=\Phi(L[a])$ for each letter $a$. Assume the single-letter operators commute and have no common nonzero eigenvector with the prescribed eigenvalues $\eta_a$. Put $\eta(L)=\prod_{a\in L}\eta_a$.

Let $S$ be the span of $(\eta(L),\Phi(L))$ in $k\times\operatorname{End}(W)$. Left multiplication by $(\eta_a,\Phi([a]))$ preserves $S$ because it appends a letter to the word indexing a generator. These left multiplications commute. The first projection is a common eigenfunctional with eigenvalue $\eta_a$ and takes value $1$ on the empty-word generator. The preceding result gives a common nonzero eigenvector $(z,T)$ in $S$. In particular $\Phi([a])T=\eta_a T$ for every $a$. Thus every $Tw$ for $w\in W$ satisfies the prescribed eigenvector equations, forcing $Tw=0$ by hypothesis. Therefore $T=0$. Since $(z,T)\ne0$, divide by $z$ to obtain $(1,0)\in S$. Express it as a finite linear combination of the generators to get finitely supported coefficients $c_L$ with

$$
\sum_L c_L\eta(L)=1,\qquad
\sum_L c_L\Phi(L)=0 .
$$

[Lean source · Apply the eigenfunctional argument to the span of operator pairs](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=125#L113)

### L129 exists_eigencharacter

Let $W$ be a vector space over an algebraically closed field, with a representation $\rho$ of a commutative monoid on $W$ and a finite-dimensional invariant subspace $S\ne0$. The operators $\rho(m)$ commute, so there is a common nonzero eigenvector $x\in S$. Write $\chi(m)$ for its eigenvalues. The identity $\rho(1)x=x$ yields $\chi(1)=1$, and $\rho(ab)x=\rho(a)\rho(b)x$ yields $\chi(ab)x=\chi(a)\chi(b)x$. Since $x\ne0$ we can cancel $x$, making $\chi$ a multiplicative character. [Lean source · Deduce multiplicativity from the eigenvector equations](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=133#L127)
