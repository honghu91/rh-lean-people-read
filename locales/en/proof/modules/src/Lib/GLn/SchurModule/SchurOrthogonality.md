# Weyl matrix coefficients and Schur orthogonality on compact unitary groups

Let $\rho$ be the conjugate Weyl representation of weight $(\kappa,e)$ and $\langle\ ,\ \rangle$ its Gram form, conjugate linear in the first argument. In the definite case the archimedean group is a product of compact unitary groups. Conjugating and averaging a rank-one operator computes the integral of matrix coefficients from its trace.

### L22 algFormCoeff

Let $\phi$ be an algebraic form with vector values on the finite adelic unitary group. For a fixed linear functional $\ell$, define

$$
F_{\phi,\ell}(x,g_f)=\ell\bigl(\rho(x^{-1})\phi(g_f)\bigr).
$$

Evaluate on the finite component, apply the archimedean action to the resulting vector, and then apply $\ell$. All three steps are linear in $\phi$. [Lean source · Composing finite evaluation, archimedean action, and the functional](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=24#L20)

### L28 ofAlgForm

In L22 take the functional $u\mapsto\langle v^+,u\rangle$, with highest vector $v^+$ determined by the parameter $l$. This gives a linear map from algebraic forms to scalar functions. [Lean source · Using the highest-vector Gram pairing as the functional](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=29#L26)

### L31 Space.IsStd.eq_stdSpace

The frame of a standard space is $I$, with all signs equal to $1$. In these signs $V$ has the same frame as the standard positive definite space. Extensionality for framed spaces makes $V$ equal to the standard positive definite space. [Lean source · Determining the space by the identity frame](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source#L31) · [The frame determines the Hermitian space](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l48-spaceext)

### L33 Space.IsStd.std_induction

Given a standard-space instance, use its equality of signatures to set the signs equal to $1$. Then L31 identifies the space with the standard positive definite space. A property of arbitrary standard spaces therefore follows by proving it for this standard object. [Lean source · Reducing to the standard signs and frame](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=34#L33)

### L39 Nonemptiness of the Weyl index set

Choose a coordinate numbering at each place to form permutation arrays. The Weyl evaluation vector has squared norm $1$ by the norm formula for permutation arrays. With an empty index set every coordinate vector would be zero and would have squared norm $0$, a contradiction. [Lean source · Nonemptiness from the nonzero norm of a permutation evaluation](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=40#L39) · [Norm formula for the permutation evaluation](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l62-polyrepweylnormsq_weyleval_permarray)

### L43 star_highestVector

The highest vector is obtained by evaluating Weyl polynomials at the $0,1$ arrays determined by $l$. Evaluation commutes with complex conjugation and those arrays are fixed by it, so the highest vector is fixed by conjugation. [Lean source · Conjugating the evaluation and fixing the array entries](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=44#L42)

### L49 conj_gramForm

The Gram matrix $G$ is positive definite and in particular $G^*=G$. Conjugating $\xi^*G\eta$ therefore gives $\eta^*G\xi$, which is $\overline{\langle\xi,\eta\rangle}=\langle\eta,\xi\rangle$. [Lean source · Hermitian symmetry of the positive definite Gram matrix](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=50#L49)

### L52 exists_equiv_decrPosition

Suppose $l$ is injective on the finite index set. Ordering by decreasing values of $l$ gives the bijection $p$, where $p(a)$ counts the indices whose values of $l$ exceed $l(a)$. Replacing the weights by $-l$ reverses the order, giving position $|n|-1-p(a)$. [Lean source · Sorting injective integer weights and computing the reversed position](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=55#L52)

### L57 continuous_conjWeylRep

Fix a vector $\xi$. The conjugate Weyl matrix is built from entrywise conjugation, Schur polynomials, and integer powers of invertible determinants. These operations are continuous on the group, as is multiplication by the fixed column vector. Thus $x\mapsto\rho(x)\xi$ is continuous. [Lean source · Continuity of the operations defining the Weyl action](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=58#L57)

### L63 exists_intertwining_mean

Let $S,R$ be two matrix representations of a compact group and $M$ a rectangular matrix of the matching size. Suppose $g\mapsto S(g)MR(g^{-1})$ is continuous. Take its entrywise Haar integral

$$
B=\int S(g)MR(g^{-1})\,dg.
$$

Left translating $g$ by $y$ changes the integrand to $S(y)S(g)MR(g^{-1})R(y^{-1})$. Left invariance of Haar measure gives $B=S(y)BR(y^{-1})$, equivalently $BR(y)=S(y)B$. A complex linear functional on the finite-dimensional matrix space is continuous and commutes with integration. Its average on the integrand is therefore its value at $B$. [Lean source · Left translation and integration against linear functionals](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=71#L60)

### L78 weylRep_coeff_eq_prod_weightMinors

Let $g$ be a tuple of general linear group elements. At place $\tau$ choose a coordinate numbering $p_\tau$, let $I_{\tau,h}$ be its first $h$ indices, and take the Weyl evaluation vector $v$ of the corresponding permutation array. By compatibility of the Gram matrix with the Weyl kernel, compute $v^{\mathsf T}G\rho_{\mathrm{Weyl}}(g)v$ by evaluating the row-substituted highest-weight polynomial. With the same permutation array at both ends, the minor of height $h$ becomes $\det(g_\tau|_{I_{\tau,h}})$. Including the determinant twist, the local factor is

$$
(\det g_\tau)^{e_\tau}\prod_{0\le h<n_\tau}
\det(g_\tau|_{I_{\tau,h}})^{\kappa_\tau(h)}.
$$

At place $\tau$ write $L_{\tau,i}=e_\tau+\sum_{p_\tau(i)<h<n_\tau}\kappa_\tau(h)$. For $0<h<n_\tau$, the number of integers $t$ for which the threshold set $\{i:L_{\tau,i}\ge t\}$ is exactly $I_{\tau,h}$ is $\kappa_\tau(h)$, the difference of the two adjacent weights. The full block occurs for $t\le e_\tau$, and the definition divides by the full determinant for $t\le0$. The overlapping factors cancel term by term, leaving exponent $e_\tau$ on the full determinant, with negative exponents coming from the denominator. The empty minor is $1$, and the rank-zero factor is $1$. Thus the displayed factor is the weight-minor value at that place. Multiply over all places. [Lean source · Expanding the Weyl kernel and collecting weight minors by height](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=89#L75) · [Definition of the weight minors at integer thresholds](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l33-weightminors)

### L94 schur_orthogonality

Use normalized Haar measure and take $M:b\mapsto\langle a,b\rangle c$. Average $\rho(x)M\rho(x^{-1})$ by L63. The resulting matrix $B$ commutes with every $\rho(x)$. Entrywise complex conjugation is surjective on the compact unitary group, and the determinant twist is a nonzero scalar, so $B$ commutes with all its Schur actions. The scalar commutant result gives $B=\lambda I$.

Conjugation preserves the trace, so $\operatorname{tr}(B)=\operatorname{tr}(M)=\langle a,c\rangle$. Let $D$ be the representation dimension. We get $\lambda=\langle a,c\rangle/D$. Apply $B$ to $b$ and then apply the functional $f$ to obtain

$$
\int f(\rho(x)c)\,\langle a,\rho(x^{-1})b\rangle\,dx
=D^{-1}\langle a,c\rangle f(b).
$$

[Lean source · Computing the scalar in the intertwining average by its trace](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=102#L91) · [The commutant of the compact unitary Schur action is scalar](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l40-scalar_of_commute_schur)

### L106 gramForm_highestVector_self

If $l$ is injective at each place, L52 gives the corresponding bijective coordinate numberings. The highest vector is the evaluation on their permutation arrays. The squared Gram norm formula for this evaluation gives $\langle v^+,v^+\rangle=1$. [Lean source · Applying the norm formula after decreasing-order enumeration](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=108#L104)
