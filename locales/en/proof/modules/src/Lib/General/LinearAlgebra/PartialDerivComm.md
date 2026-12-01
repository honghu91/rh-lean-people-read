# Characteristic polynomials, Hecke operators, and differentiation formulas

### L23 exists_adjugate_of_charpoly_mem

By lifts_iff_coeff_lifts choose $Q\in B[X]$ lifting the characteristic polynomial of $\rho(-w)$. Write $Q=XQ_1+F$ with $Q_1=Q.\mathrm{divX}$ and $F=Q(0)$. The constant term gives $\operatorname{algebraMap}(F)=\det(0-\rho(-w))=\det(\rho w)$. Take $v=Q_1(-w)$. Evaluating Cayley–Hamilton at $\rho(-w)$ gives $-\rho(v)\rho(w)+F\cdot1=0$, hence $\rho(vw)=\rho(F\cdot1)$. Since $XQ_1=Q_1X$, evaluation also shows that $\rho(w)$ and $\rho(v)$ commute, giving $\rho(w)\rho(v)=F\cdot1$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=30#L23)

### L38 amitsur_charpoly_mem_of_span

Let $D$ be the natural degree of the characteristic polynomial of $\rho(w)$ and set $e=\operatorname{revAt}(D,k)+1$. Work in $S=A[t]/(t^e)$, let $R$ be the image of $B[X]$ in $S$, and let $f\colon R\otimes_B\Lambda\to M_n(S)$ be the scalar extension of $\rho$. Set $D_t(\beta)=\det(1-t f(\beta))$. For a spanning element $s$ satisfying the coefficient condition and a scalar $c\in R$, the expression $\det(1-c f(1\otimes s))$ is the reversed characteristic polynomial of $\rho(s)$ evaluated at $c$, by reverse_charpoly. Lift the characteristic polynomial to $B[X]$ and reverse it to see that the determinant belongs to $R$. The lemma baseChange_span shows that all $1\otimes s$ span $R\otimes_B\Lambda$.

Induct downwards over $j=e,e-1,\ldots,0$ to show that $D_t(\beta)\in R$ implies $D_t(\beta+t^j\gamma)\in R$ for all $\beta,\gamma$. The case $j=e$ holds since $t^e=0$. With the result at $j+1$, use spanning induction on $\gamma$. The zero case is immediate. For a sum $\gamma_1+\gamma_2$, first add $t^j\gamma_1$, then add $t^j\gamma_2$. For $\gamma=c x$ with $x=1\otimes s$, put $\delta=\beta c x$ and $\beta'=\beta+t^j c x-t^{j+1}\delta$. Multiplication gives
$1-t f(\beta')=(1-t f(\beta))(1-t^{j+1}c f(x))$。
Both determinants belong to $R$. For the first use the premise of the implication. For the second use the evaluation identity above, since the scalar is a product of elements of the image subring. Thus multiplicativity of the determinant gives $D_t(\beta')\in R$. Apply the induction hypothesis at $j+1$ to add back $t^{j+1}\delta$ and obtain the required implication.

At $j=0$, take $\beta=0,\gamma=1\otimes w$. The value at $t$ of the reversed characteristic polynomial of $\rho(w)$ is therefore the value of a polynomial $q\in B[X]$. It follows that their coefficients agree in each degree less than $e$ after mapping the coefficients of $q$ into $A$. Take degree $e-1=\operatorname{revAt}(D,k)$. The lemmas coeff_reverse and revAt_invol identify the coefficient of the reversed polynomial there with the original coefficient at $k$. The corresponding coefficient of $q$ lifts it. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=56#L38)

### L60 charpoly_smul_coeff

Write $N=|n|$. If $k>N$, both characteristic polynomials have coefficient zero at $k$. If $k\le N$, charpoly_coeff_eq_sum_minors expresses the coefficient at $k$ as the sum of principal minors of size $N-k$ with a common sign. All $N-k$ rows of each minor are multiplied by $a$, so the determinant acquires the factor $a^{N-k}$. Factor it out of the sum. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=66#L60)

### L71 herm_represents_one

Choose $v\in S$ for which $q=\bar v^{\mathsf T}\beta v$ fails $q\le0$. The Hermitian condition gives $\operatorname{Im}q=0$ and hence $\operatorname{Re}q>0$. Scale $v$ by the real number $(\sqrt{\operatorname{Re}q})^{-1}$. The resulting vector still belongs to $S$ and has form value $q/\operatorname{Re}q=1$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=75#L71)

### L78 HasLargeSplit

HasLargeSplit requires $k$ exponent vectors $\alpha_b$ with sum $D$ such that the real value of $\prod_b N(\alpha_b)$ is at least $r$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=79#L78)

### L84 Typeclass instance L84

When a representation is used as a function, its value at $g\in G$ is the value of the action homomorphism $\rho$ at $g$, an $A$-linear endomorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L84)

### L87 rightRegular

Set $R_g(F)(x)=F(xg)$. Pointwise addition and scalar multiplication show that $R_g$ is linear. The map $R_1$ is the identity and $R_g(R_h(F))(x)=F((xg)h)=R_{gh}(F)(x)$. These identities give the representation. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=88#L87)

### L94 levelSpace

The underlying set consists of vectors satisfying $\pi(k)v=\chi(k)v$ for every $k\in K$. Zero satisfies the condition and linearity gives closure under sums. For multiplication by $a$, use commutativity of the actions of $a$ and $\chi(k)$. Thus the set is a submodule. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=95#L94)

### L99 heckeFun

Choose a representative $q.\mathrm{out}$ of each coset $q=gK$. Take the finsum of the weighted operators $f(q.\mathrm{out})\pi(q.\mathrm{out})$. This is the sum of the nonzero terms when there are finitely many, with value zero otherwise by the convention for finsum. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L99)

### L103 heckeCoset

In heckeFun take the indicator function of the double coset $KgK$. A chosen coset representative in that double coset contributes $\pi(h)$. Each other term is zero. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L103)

### L106 classAut

The underlying set of classAut is the intersection of $\Gamma$ with the preimage of $K'$ under conjugation $\gamma\mapsto g^{-1}\gamma g$. This is $\Gamma\cap gK'g^{-1}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L106)

### L109 DoubleCosets

DoubleCosets is the quotient $\Gamma\backslash G/K'$ under left multiplication by $\Gamma$ and right multiplication by $K'$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L109)

### L113 mem_levelSpace

By definition of levelSpace, membership is equivalent to the prescribed eigenvector equation for every $k\in K$. This is the same condition on both sides. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L113)

### L115 map_mem_levelSpace_of_commute

For each $k\in K$, commutation and linearity of $a$ give
$\pi(k)(a v)=a(\pi(k)v)=a(\chi(k)v)=\chi(k)(a v)$.
By mem_levelSpace, $a v$ belongs to the level subspace. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=116#L115)

### L118 mem_classAut

Unfold the intersection and conjugation preimage defining classAut. The resulting membership conditions are $\gamma\in H$ and $g^{-1}\gamma g\in K$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=119#L118)

### L123 exists_eq_map_mul_rep_mul

Let $c$ be the double coset of $g$. Since $r$ is a section, $g$ and $r(c)$ belong to the same double coset. Unfold DoubleCoset.eq to get $g=u r(c)k$ with $k\in K$ and $u\in e(\Delta)$. Write $u=e(\gamma)$ to obtain the claim. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=124#L123)

### L128 eq_and_eq_one_of_doubleCoset_rep

Let $u=(r(c))^{-1}e(\gamma)r(d)\in K$, so $r(c)=e(\gamma)r(d)u^{-1}$. The two representatives are in the same double coset, and the section property gives $c=d$. The original condition becomes $(r(d))^{-1}e(\gamma)r(d)\in K$, so $h$ gives $\gamma=1$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=131#L128)

### L135 classSum

For each double coset $c$, let $g_c=c.\mathrm{out}$ be its representative. Multiply $f(g_c)$ by $(|\Gamma\cap g_cKg_c^{-1}|:\mathbb Q)^{-1}$ and take the finite-support sum. The cardinality in the factor uses Nat.card. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=136#L135)

### L142 isLocallyConstant_of_eventually_mul

For each $x$, left multiplication by $x$ sends the neighborhood filter of $1$ to that of $x$, by map_mul_left_nhds_one. The hypothesis gives $f(xk)=f(x)$ for every $k$ sufficiently close to $1$. Hence $f$ is eventually equal to $f(x)$ in the neighborhood filter at $x$. Apply iff_eventually_eq to deduce local constancy. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=144#L142)

### L148 finite_quotient_image_of_isCompact

The quotient $G/H$ by an open subgroup $H$ is discrete by QuotientGroup.discreteTopology. The quotient map is continuous, so the compact set $C$ has compact image. Every compact subset of a discrete space is finite. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=150#L148)

### L154 IsCompact.relIndex_ne_zero

With the subspace topology, $K$ is compact. The preimage $H\cap K$ of $H$ in $K$ is an open subgroup. By Subgroup.quotient_finite_of_isOpen the coset space is finite. It contains the identity coset, so its cardinality is positive, giving $H.\mathrm{relIndex}(K)\ne0$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=156#L154)

### L162 relIndex_mul_measure_inf

In the Hausdorff group, the compact subgroup $K$ is closed and hence measurable, and the inclusion $K\hookrightarrow G$ is a measurable embedding. Pull $\mu$ back along this embedding to get a left-invariant measure on $K$. The preimage of $H$ in $K$ is open, so it is measurable, and IsCompact.relIndex_ne_zero gives its finite, nonzero index. Apply Subgroup.index_mul_measure. The measurable embedding identifies the measures of the subgroup and the whole group with $\mu(H\cap K)$ and $\mu(K)$, respectively. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=165#L162)

### L167 measure_inter_eq_inv_relIndex

By relIndex_mul_measure_inf and $\mu(K)=1$, we have $[K:H\cap K]\mu(H\cap K)=1$. Apply ENNReal.eq_inv_of_mul_eq_one_left in the extended nonnegative reals to get the reciprocal formula. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=169#L167)

### L175 hasDerivAt_det

View the determinant as a continuous multilinear map in the rows and restrict scalars to the reals. ContinuousMultilinearMap.hasFDerivAt gives the derivative as the sum over replacements of one row. Compose with the curve $\gamma$ by the chain rule. At $\gamma(s)=1$ each term replaces only row $i$ of the identity by row $i$ of $Y$. Expanding along that row by cramer_transpose_apply gives determinant $Y_{ii}$. The sum is $\operatorname{tr}Y$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=178#L175)

### L180 pderiv_comm

Compare coefficients at each exponent $m$. By MvPolynomial.coeff_pderiv, the coefficient from differentiating first in $b$ and then in $a$ is $[X^{m+\delta_a+\delta_b}]p$ times $(m(a)+1)((m+\delta_a)(b)+1)$, where $\delta_a$ is one at $a$ and zero elsewhere. If $a=b$, the two expressions are identical. If $a\ne b$, the two factors are $m(a)+1$ and $m(b)+1$. They commute, so the coefficients agree. Polynomial extensionality gives the equality. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=181#L180)
