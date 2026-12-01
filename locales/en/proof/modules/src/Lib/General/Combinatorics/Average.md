# Coefficient extraction for Schur polynomials and finite averages

### L16 sum_lagrange_smul_rootCoeffEval

Let $V(r)$ be the ordinary Vandermonde matrix and let $A(r)$ have entry $r_k^{l_j}$ at $(k,j)$. Regard each $r_k$ as a constant polynomial. The determinant of $V(r)$ is nonzero since the nodes are distinct. Multiply the desired equality by that determinant. The identity `rootCoeffEval_genericSchur_mul_det` turns the product of the Schur factor and the Vandermonde determinant into $\det A(r)$. Here embedding the constants as constant polynomials commutes with `rootCoeffEval`.

For the $i$th term on the left, let $r^{(i)}$ result from replacing $r_i$ by $Xr_i$. Use Lagrange interpolation on the column powers of degree less than $a$. The new row is a linear combination of the original rows with coefficients given by the Lagrange basis functions at $Xr_i$. Expand multilinearly in row $i$. Terms using another row vanish because they repeat that row. Thus the new Vandermonde determinant is the old determinant times the $i$th Lagrange coefficient. By the product identity, the $i$th term after multiplication by the determinant becomes $\det A(r^{(i)})$.

Expand the determinants over permutations. For a fixed permutation, replacing row $i$ multiplies its term by $X^{l_j}$, where $j$ is the column used in that row. As $i$ varies, each $j$ occurs once. The sum of determinants is therefore $\det A(r)\sum_j X^{l_j}$, which is the right-hand side after multiplication by the Vandermonde determinant. Cancel the nonzero Vandermonde factor in the domain $K[X]$. [The Schur value times the Vandermonde determinant](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l36-rootcoeffeval_genericschur_mul_det) · [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=27#L16)

### L34 algebraicIndependent_emb

Let a polynomial $P$ over the complex numbers give a relation among the functions. Express each $\alpha_i$ in an integral basis of $\mathcal O_E$ with coefficients $z_{ik}$. Replace variable $(i,\sigma)$ of $P$ by $2\sum_k z_{ik}\sigma(b_k)$ to obtain a polynomial $Q$. Every choice of natural numbers $z_{ik}$ gives algebraic integers, so the relation implies $Q(z)=0$. The natural numbers form an infinite set of values in $\mathbb C$ for each coordinate. By `MvPolynomial.funext_set` this gives $Q=0$.

In `canonicalEmbedding.latticeBasis`, the embedded $b_k$ form a complex basis of the space of all embedding coordinates. Given arbitrary complex values $v_{i,\sigma}$, express $(v_{i,\sigma}/2)_\sigma$ in this basis to choose complex $z_{ik}$ for which the substituted variables have values $v_{i,\sigma}$. Thus $P$ vanishes at every complex tuple, which gives $P=0$ by polynomial extensionality. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=41#L34)

### L46 map_prod_rootCoeffEval_eq_zero

Write $e_{\sigma k}(j)=(-1)^k e_k(x_{j,\sigma})$ for the signed elementary symmetric functions and $M_\sigma$ for their $K$-linear span. By Vieta's formulas,
$\prod_{t\in x_{j,\sigma}}(1-c_{i,\sigma}(\alpha)t)$ expands as $\sum_{k=0}^a c_{i,\sigma}(\alpha)^k e_{\sigma k}(j)$. Expand all the factors and apply $L$. The result, zero for every $\alpha$, is a linear combination of monomials in the $c_{i,\sigma}$. Distinct exponent choices give distinct monomials, and algebraic independence makes those linearly independent. Hence $L$ annihilates each $\prod_{i,\sigma}e_{\sigma,k(i,\sigma)}$ and the submodule $\prod_\sigma M_\sigma^{\#\iota}$ that these products span.

For each $\sigma$, `rootCoeffEval` sends the variables of $q_\sigma$ to coefficients of the root polynomial, which are the signed elementary symmetric functions. A monomial has degree at most $\#\iota$. Padding its product with $e_{\sigma0}=1$ shows that its value is in $M_\sigma^{\#\iota}$. Summing the monomials with their coefficients stays in that submodule. The product over all $\sigma$ then lies in the submodule already shown to be annihilated by $L$. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=66#L46)

### L74 finMean

Sum the values of $f$ on the finite set and divide, in $\mathbb C$, by its natural-number cardinality. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L74)

### L78 classInner

Form $\overline{f(g)}h(g)$ at each point and take the finite average of this complex function as in L74. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L78)

### L82 groupAlgElem

Finiteness lets us regard $f:G\to\mathbb C$ as a finitely supported coefficient family. The associated group algebra element is $\sum_g f(g)[g]$. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L82)

### L86 IsChar

Require a finite-dimensional complex representation whose character is the given $f$. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L86)

### L89 IsClassFunction

Require $f(xgx^{-1})=f(g)$ for all $g,x\in G$. Thus $f$ is constant on each conjugacy class. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L89)

### L93 IsIrrChar

Require $f$ to be a character as in L86 and $\langle f,f\rangle=1$. Also require for every class function $h$ and $y\in G$ that
$$
f(1)\operatorname{avg}_{t}\bigl(\overline{f(t)}h(ty)\bigr)
=\langle f,h\rangle f(y).
$$

[Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=94#L93)

### L101 finMean_eq

A finitely supported sum on a finite type is the ordinary sum over all its elements. The cardinality `Nat.card` agrees with that of the given finite type. Substituting these in L74 gives the formula. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L101)

### L103 finMean_const_mul

Take the constant $c$ outside the finite sum in the numerator, then use $(ca)/b=c(a/b)$. The denominator is the cardinality of the same index set. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L103)

### L105 finMean_sum

Expand the numerator of the average and exchange the finite sums in $x$ and $i\in s$. Distribute the common denominator across the terms indexed by $i$. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=106#L105)

### L108 finMean_const

The sum of the constant function is $\#\alpha$ times $c$. Nonemptiness ensures that the cardinality is nonzero in $\mathbb C$, so it cancels. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L108)

### L110 finMean_conj

Complex conjugation preserves sums and division and fixes the natural-number denominator. It therefore commutes with the average. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L110)

### L112 finMean_equiv

Reindex the sum of $f$ by the bijection $e$. The hypothesis makes each reindexed term equal to $g(x)$. The finite cardinalities agree by bijectivity, hence the averages agree. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=113#L112)

### L115 finMean_prod

Use $\#(\alpha\times\beta)=\#\alpha\,\#\beta$ and write the sum on the product as an iterated sum. Dividing by the two cardinalities gives the two successive averages. If either factor is empty, both sides are zero by the corresponding empty sum. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L115)

### L117 finMean_comp_surjective

Surjectivity gives a representative in the fiber of every $b\in\beta$. Translation by the representative identifies the fiber with $\ker p$. Thus reindex $\alpha$ by $\beta\times\ker p$, where $f\circ p$ depends only on the first coordinate. Use L112 and L115 to take successive averages, then apply L108 to average a constant function over the nonempty kernel. [Lean source](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=120#L117)
