# Trace construction of a Levi-conjugation invariant mean

### L23 ClassMean.conjSubst

For $a\in\mathrm{GL}_k(W)$ substitute $\iota(a^{-1})X\iota(a)$ for the generic matrix $X$. On individual entries this is a linear substitution whose coefficients are products of entries of the left and right matrices. Their Kronecker product encodes the substitution. [Lean source · Polynomial substitution for matrix conjugation](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=24#L21)

### L26 ClassMean.map_C_mul_mul_C

Let $\lambda$ be a linear functional on polynomials and $A,B$ constant matrices. Expand $(A X B)_{ij}$ as $\sum_{h,l}A_{ih}X_{hl}B_{lj}$. Use $O$-linearity of $\lambda$ termwise to pull out both constants, yielding the matrix $A\,\lambda(X)\,B$. [Lean source · Taking constant matrices through the functional](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=28#L26)

### L36 ClassMean.eq_top_of_eval_monomial

Let $d$ be a homogeneous polynomial of degree $e$ over $W$, taking a unit value, and suppose $n+e$ is at most the residue-field cardinality. Pull the submodule back along $\iota$ to $W$. It then contains the degree-$n$ monomial evaluation vectors wherever $d(b)$ is a unit. Over the residue field, take a linear functional vanishing on the images of these vectors. It gives a homogeneous degree-$n$ polynomial $F$. The polynomial $F\bar d$ vanishes everywhere in the residue coordinate space. Where $\bar d$ is nonzero the functional gives $F=0$, and at every other point the product is zero. [Lean source · Pullback to the local ring and passage to the residue-field dual](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=49#L33)

The homogeneous polynomial $F\bar d$ has degree $n+e$, within the bound for the finite-field zero-function criterion, so it is the zero polynomial. Since $\bar d$ is nonzero at a point, the polynomial ring over the residue field is a domain and gives $F=0$. Thus the pulled-back submodule spans the full space after reduction. Nakayama's lemma for the finitely generated quotient makes it span the coordinate space over $W$. Its standard basis therefore maps by $\iota$ into the original submodule, so that submodule is the whole space. [Lean source · From the zero-function criterion to spanning over the ring](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=50#L39)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=50#L36)

### L57 ClassMean.exists_invariant_diagonal_form

Let $O$ be a valuation domain of characteristic zero in which the prime $p$ is a nonunit. For $|\gamma|<p^f$, split the multinomial coefficient $\binom{|\gamma|}{\gamma}$ into at most $|\sigma|$ binomial factors, one per variable. The exponent of $p$ in each factor is at most the integer base-$p$ logarithm of its top parameter and so at most $f$. The prime-to-$p$ part of each factor is a unit in $O$. Thus the multinomial coefficient divides $p^{|\sigma|f}$ in $O$. Take $q_\gamma=p^{|\sigma|f}/\binom{|\gamma|}{\gamma}$ and use zero outside the degree bound. [Lean source · Factorization and prime-power divisibility of the multinomial coefficient](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=66#L54)

In a fixed degree $d$ below the cutoff we have $d!q_\gamma=p^{|\sigma|f}\prod_j\gamma_j!$. The diagonal terms $\prod_j\gamma_j!$ define the monomial Fock pairing, whose adjoint for substitution by $A$ is substitution by $A^{\mathsf T}$. Multiply the adjoint identity by $p^{|\sigma|f}$ and cancel the nonzero $d!$ to obtain

$$
[X^\alpha](A\cdot X^\beta)\,q_\alpha
=q_\beta[X^\beta](A^{\mathsf T}\cdot X^\alpha).
$$

When degrees differ, both coefficients vanish. If the degrees agree above the cutoff, both diagonal weights vanish, so the identity still holds. [Transpose substitution for the Fock pairing](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l209-fockpairing_linsubst) · [Lean source · Clear denominators and use homogeneity](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=71#L67)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=71#L57)

### L80 ClassMean.exists_mean

Let $O$ be a valuation domain of characteristic zero in which the prime $p$ is a nonunit, and let $W$ be a local ring. Assume the cutoff $D<p^f$ and $D+k<|\kappa_W|$, where $\kappa_W$ is the residue field. Given coordinate weights $x$ and a condition $P$ on allowed weights, construct a linear functional $\kappa$. It is invariant under Levi conjugation and kills monomials of unequal row and column weights. On an allowed row weight, it gives $p^{k^2 f}$ times evaluation at the identity for degree at most $D$, and zero in higher degree. It must also lie in the span of the Levi conjugates of functionals supported at allowed row weights. [Lean source · The four properties of the mean](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=85#L73)

**Integral submodule of the tensor representation.** Work in each degree $d\le D$. Let $Y$ be the block generic matrix with $Y_{ij}=X_{ji}$ within the blocks and zero across blocks. Applying a functional on degree-$d$ polynomials to the entries of $Y^{\otimes d}$ gives a linear map $S$. Evaluation at a Levi element $a\in\mathcal L$ gives $a^{\otimes d}$. Apply the spanning lemma to $\det Y$, of degree $k$ and unit value at the identity, since $d+k$ is below the residue cardinality. A block matrix with unit determinant belongs to the Levi group, so these tensor matrices span the image of $S$. Let $U$ be spanned by the image of $S$ applied to tensor basis vectors of allowed weight. Products of Levi matrices are still Levi matrices, so $U$ is stable. It is a finitely generated torsion-free submodule of a finite free tensor module, hence free over the valuation domain. [Spanning by evaluations with unit determinant](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l36-classmeaneq_top_of_eval_monomial) · [Lean source · The tensor matrices and their stable integral submodule](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=121#L88)

**Taking traces.** Send $X^\alpha$ to its coefficient functional multiplied by $q_\alpha$, then through $S$ to the tensor operator. Take its trace on $U$. The diagonal adjoint formula takes Levi conjugation of polynomials to conjugation of tensor operators, preserving traces. With different row and column weights the operator is nonzero only on source basis vectors of one weight and sends them to another weight. Its square and hence its trace are zero. If the row weight is allowed, the tensor operator kills all source basis vectors outside the allowed weight and maps the others into $U$ by definition. Cyclicity identifies its trace on $U$ with the full tensor-space trace. That trace is $q_\alpha$ times the coefficient of $X^\alpha$ in $(\operatorname{tr}Y)^d$. This is the multinomial coefficient for a diagonal monomial and zero otherwise. Thus the trace is $p^{k^2 f}$ times evaluation at the identity. [Adjoint rule for the diagonal form](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l57-classmeanexists_invariant_diagonal_form) · [Lean source · Conjugation, distinct weights, and the trace computation](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=130#L109)

**Expressing the mean using allowed weights.** Expand the trace in a basis and dual basis of $U$. Each basis vector is a linear combination of Levi translates of allowed-weight tensor basis vectors. Move each Levi factor to the polynomial argument using conjugation equivariance. The remaining functional reads only the column at an allowed-weight tensor basis vector, so it kills monomials whose row weights are excluded. This gives the required combination. Sum over $0\le d\le D$. Since substitution and conjugation preserve degree, this defines the functional on the whole polynomial ring. [Lean source · Moving Levi factors out of the trace coordinates](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=136#L131) · [Lean source · Induction over the degree cutoff](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=87#L86)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=136#L80)
