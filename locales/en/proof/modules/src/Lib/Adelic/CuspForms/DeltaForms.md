# Schur norm bounds and forms on discrete double cosets

Use the Weyl Gram matrices to bound the norms of rectangular Schur operators. Then consider functions satisfying both left covariance under the rational group and a right eigencharacter condition at an open level. Such a form is determined by its values on double coset representatives. At trivial stabilizers these values can be prescribed independently with delta forms. [Weyl Gram matrices and positive definiteness](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef)

### L26 SmoothForm

Let $e:\Gamma\to G$ be a group homomorphism and $\rho$ a representation of $\Gamma$ on $W$. A smooth form is a function $\phi:G\to W$ satisfying $\phi(e(\gamma)g)=\rho(\gamma)\phi(g)$ whose right translation stabilizer is open. The space is the intersection of the left covariant subspace and the smooth subspace. [Lean source · Define the subspace of smooth left covariant functions](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=26#L24)

### L29 smoothFormRep

Right translation by $a$ sends $\phi$ to $g\mapsto\phi(ga)$. It commutes with left multiplication by $e(\gamma)$ and conjugates the right stabilizer to an open subgroup. Thus the right regular representation restricts to the subspace in L26. [Lean source · Restrict the right regular representation](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=31#L28)

### L36 PolyRep.schur_conjTranspose_weylGram_schur

Suppose the source and target ranks fit the shape, and let $w,z$ be families of complex matrices from the source to the target. Write $G,G'$ for the two Gram matrices and $D(Y)$ for the product of full-height determinants in rectangular substitution. For a source vector $\xi$, form the target polynomial $p=\operatorname{toPoly}'(S_\kappa(z)\xi)$ with basis coordinates $G'S_\kappa(z)\xi$.

Perform row substitution by $\bar w$ in $p$. Expanding in the rectangular Schur basis gives coordinates $S_\kappa(w)^*G'S_\kappa(z)\xi$ times the common factor $D(Y)$, since $S_\kappa(\bar w)=\overline{S_\kappa(w)}$. Alternatively, express $p$ by the Weyl kernel substitution formula and then substitute $\bar w$. The composite matrix is $z^{\mathsf T}\bar w=(w^*z)^{\mathsf T}$. The full-height factor becomes

$$
D((w^*z)^{\mathsf T}Y)
=\left(\prod_\tau\det(w_\tau^*z_\tau)^{d_\tau}\right)D(Y).
$$

The equal-rank substitution in the source polynomial gives $G S_\kappa(w^*z)\xi$. Compare the expansions and cancel the nonzero polynomial $D(Y)$. Independence of the basis and arbitrariness of $\xi$ give

$$
S_\kappa(w)^* G' S_\kappa(z)
=\left(\prod_\tau\det(w_\tau^*z_\tau)^{d_\tau}\right)G S_\kappa(w^*z).
$$

[Lean source · Compare composite substitutions using the polynomial form of the Gram action](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=41#L33) · [Transpose substitution for the Schur action on Weyl polynomials](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l120-topoly_schur)

### L46 weylNormSq_schur_le

Set $A_\tau=z_\tau^*z_\tau$. This positive semidefinite matrix is unitarily diagonalizable. Order its eigenvalues as $\rho_{\tau,i}\ge0$ in descending order. Then

$$
\sum_i\rho_{\tau,i}=\operatorname{tr}(A_\tau)
=\sum_{a,b}|z_\tau(a,b)|^2.
$$

By L36, compute the squared Gram norm of $S_\kappa(z)\xi$ in the source using $S_\kappa(A)$ and the factor $\prod_\tau\det(A_\tau)^{d_\tau}$. The equal-rank Schur action of the unitary change of basis preserves the Gram form. For diagonal $A$, the diagonal matrix $S_\kappa(A)$ has nonnegative entries and commutes with $G$. If its diagonal entries are at most $M$, then $G(MI-S_\kappa(A))$ is positive semidefinite, so its contribution before the determinant factor is at most $M$ times the squared source Gram norm. [Lean source · Order the eigenvalues and reduce the Gram estimate to diagonal form](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=65#L43)

The rows in a column of height $h$ in a tableau are distinct, so the product of their eigenvalues is at most the product of the largest $h$ eigenvalues. Multiply this bound over all columns, then multiply by the determinant factor. The total exponent of eigenvalue $i$ at $\tau$ is $d_\tau+\sum_{i<h<n_\tau}\kappa_\tau(h)$. Rank compatibility makes this equal to the diagram weight $\lambda_\tau(i)$ at the target. Therefore

$$
\|S_\kappa(z)\xi\|_{G'}^2
\le \left(\prod_{\tau,i}\rho_{\tau,i}^{\lambda_\tau(i)}\right)\|\xi\|_G^2.
$$

[Lean source · Bound each column by the largest eigenvalues and include the full-height exponent](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=71#L66) · [Distinct row indices in a tableau column](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l18-tableau_col_injective)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=71#L46)

### L77 levelSpace_smoothFormRep_apply

At level $(K,\chi)$, right multiplication by $k$ multiplies a value by $\chi(k)$. Left covariance under $\Gamma$ gives $\phi(e(\gamma)gk)=\chi(k)\rho(\gamma)\phi(g)$. [Lean source · Combine the right eigencharacter with left covariance](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=78#L77)

### L82 eq_of_eq_on_class_reps

Choose representatives $r_c$ of the double cosets $e(\Gamma)\backslash G/K$. Every $g$ has the form $e(\gamma)r_ck$. By L77 the value of a form at $g$ is determined by its value at $r_c$. Two forms agreeing on all representatives therefore agree everywhere. [Lean source · Compare values after decomposing into double cosets](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=85#L80)

### L87 Local triviality of the trivial character

The trivial character takes the value $1$ on every group element, hence is constantly $1$ in a neighborhood of the identity. [Lean source · Verify local triviality](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source#L87)

### L91 mem_smoothFunctions_of_eigen

Suppose $K$ is open and $\chi$ is constantly $1$ on a neighborhood of the identity in $K$. If $f(gk)=\chi(k)f(g)$, this neighborhood lies in the right stabilizer of $f$. Since $K$ is open, it is also a neighborhood of the identity in $G$. A subgroup containing such a neighborhood is open, so $f$ is smooth. [Lean source · Place the identity neighborhood in the right stabilizer](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=93#L89)

### L99 deltaForm

Assume $e$ is injective and the pair has finite type. For $x\in G$ and $v\in W$ define

$$
\delta_{x,v}(y)=
\sum_{\gamma:\,k_\gamma\in K}\chi(k_\gamma)\rho(\gamma)v,
\qquad k_\gamma=x^{-1}e(\gamma)^{-1}y.
$$

The summation condition is equivalent to $y=e(\gamma)xk_\gamma$. If $y$ lies outside this double coset the sum is empty. Otherwise, after choosing one decomposition, the possible $\gamma$ form one coset of the corresponding stabilizer. The stabilizer is finite, so the sum is finite.

Replacing $y$ by $yk$ right multiplies each $k_\gamma$ by $k$, so the sum is multiplied by $\chi(k)$. On replacing $y$ by $e(\eta)y$, reindex by sending $\gamma$ to $\eta\gamma$, which adds the left action $\rho(\eta)$. The right transformation law and local triviality of the character give smoothness by L91. Each term is linear in $v$, yielding a linear map into the level space. [Lean source · Verify both transformation laws by reindexing the finite sum](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=105#L97)

### L109 freeLevelEquiv

If all double coset stabilizers are trivial, only the term $\gamma=1$ contributes to $\delta_{r_c,v}$ at its representative $r_c$, giving value $v$. The form is zero at all other representatives. Hence, given a value $v_c$ for each double coset, the finite sum $\sum_c\delta_{r_c,v_c}$ has all the prescribed values. L82 gives uniqueness, making this construction the linear inverse of evaluation. [Lean source · Construct the inverse of evaluation using delta forms](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=115#L107)

### L122 classSum_deltaForm

Let $L(y)$ be an additive functional, with $L(y)(\chi(k)\rho(\gamma)v)=L(x)(v)$ whenever $y=e(\gamma)xk$. Thus applying $L(y)$ to each summand of $\delta_{x,v}(y)$ gives the same value $L(x)(v)$. At the representative of the supporting double coset this value occurs once for each stabilizer element. The reciprocal stabilizer order in the class sum cancels that multiplicity. All other double cosets contribute zero, leaving $L(x)(v)$. [Lean source · Cancel the transporter count against the stabilizer weight](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=127#L119)

### L131 finite_levelSpace_smoothFormRep

By L82 the level space injects into the space of $W$-valued functions on the double cosets. Finite type implies finitely many double cosets. As $W$ is finite-dimensional, this function space is finite-dimensional, and so is its subspace given by the image of the level space. [Lean source · Use injectivity of evaluation into a finite product](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=132#L131)

### L134 finrank_levelSpace_smoothFormRep

With trivial stabilizers, L109 identifies the level space with all $W$-valued functions on the double cosets. This is a finite product of copies of $W$, one per double coset, so its dimension is the number of double cosets times $\dim W$. [Lean source · Compute the dimension via the evaluation isomorphism](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=136#L134)
