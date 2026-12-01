# From theta lifts of algebraic forms to the Rallis inner product formula

The doubling formula first expands the product of theta kernels into Lagrangian zero terms, then writes the surviving graph terms as an integral over the source group. [Proof · The Rallis doubling argument](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l150-inner_product_formula)

For definite groups the algebraic lift uses a matrix kernel built from Schur jets. [Rational equivariance of the Schur matrix kernel](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l133-thetakernel)

## Parameters and lifts for definite groups

### L39 IsHCParam.paramsCorrespond_iff

Fix an archimedean place. Let the source rank be $n$ and the target rank $m>n$. Number the Harish–Chandra parameters in decreasing order $p=0,1,\ldots$. The matching weight condition gives $e_c=e_b+\kappa(n)$ and $\kappa(h)=0$ for $n<h<m$. The source parameter is

$$
l_p=2\left(e_c+\sum_{p<h<n}\kappa(h)\right)+n-1-2p .
$$

The matching definition centers the target row parameter and the negated source column parameter as follows.

$$
\xi_r=l'_r-2e_a+n,\qquad
\xi'_c=-l_c+2e_b-m .
$$

For $p<n$, suppose $l'_p$ is the parameter for weight $(\kappa,e_a)$. Then $\xi_p$ equals $-\xi'_p$ because $\sum_{p<h<m}\kappa(h)=\kappa(n)+\sum_{p<h<n}\kappa(h)$. This common value is at least $m-n+1$, satisfying the strict matching inequality. For $n\le p<m$, the centered parameter is $m+n-1-2p$, with absolute value less than $m-n$. Parity and injectivity follow from the Harish–Chandra parameter form. There are no opposite-sign pairs in the definite case, so the gap condition is automatic. The target parameters satisfy matching. [The matching weight and centered parameters](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l20-isliftweight) · [Matching conditions](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l124-ismatch)

Conversely, since $n-m<0$, every source column must be matched. Distinctness of the centered parameters forces exactly $n$ matching target rows with the values in the first $n$ positions above. The remaining $m-n$ centered target parameters have absolute value less than $m-n$, are distinct, and have common parity $m+n-1\bmod 2$. The integers satisfying these conditions are $m-n-1,m-n-3,\ldots,-(m-n-1)$. Thus the remaining rows are exactly the tail calculated above. The whole target tuple is the Harish–Chandra parameter of weight $(\kappa,e_a)$. Apply this at each archimedean place for the equivalence. [Lean source · Matching and the tail in both directions](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=51#L36)

### L58 exists_lift_ofAlgForm_eq_smul

Suppose the weights and parameters of the two definite spaces match and the jet scale is $c\ne0$. At each archimedean place the joint harmonic polynomial on the specified highest-weight line is unique up to scalar. The staircase highest-weight criterion supplies one such polynomial. Evaluate it and the Schur matrix coefficient of the two highest vectors on arbitrary arrays. The minor determinant formulas identify them up to a fixed scalar $\beta_0$. [The staircase joint harmonic highest vector](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest) · [Lean source · Identifying the harmonic polynomial with the Schur matrix coefficient](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=76#L64)

Express the lift integral as a class integral at source level $K$. The open stabilizer of the finite datum and automorphy of the kernel justify this step. Substituting the Schur matrix coefficient gives the jet matrix of the algebraic lift as the finite factor. Let $d$ be the number of boxes of the weight at the target rank. The jet scale $c$ contributes denominator $c^d$. The source matrix-coefficient integral contributes $\dim(\mathrm{WeylIndex})$ and the class integral contributes $[K_0:K]$ in the denominator. Thus the original lift equals the form from the algebraic lift multiplied by $\beta/[K_0:K]$, where $\beta=\beta_0/(c^d\dim(\mathrm{WeylIndex}))$ is independent of the finite datum and the level. [Lean source · Class-integral conversion and the scale factors](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=87#L77)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=87#L58)

### L94 isThetaLift_thetaKernel

Cyclicity of the highest vector expresses any given weight-coefficient functional as a finite linear combination of translates of the highest-weight coefficient functional. Treat one translate at a time. The arrow from the joint harmonic polynomial expresses the explicit theta lift as a real convolution of the target form. The preceding lemma identifies that theta lift with the lift of algebraic forms. Real convolution integrates the action of the real group representation, producing a coefficient functional for each translate. Sum these functionals to obtain the one required by `IsThetaLift`. The real definite group is compact and the associated automorphic theta integrands are integrable, so the finite sum can be moved inside the integral. [Lean source · Spanning by highest-weight coefficients, real convolution, and the finite sum](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=118#L89)

## Interchanging period integrals

### L124 Space.height_reindex

Reindexing gives a bijection of the coordinate lattices and only permutes coordinates at each archimedean embedding. It preserves the Euclidean norm, hence the first minimum and the height defined from it. [Lean source · The lattice and Euclidean norm under reindexing](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=127#L124)

### L129 Space.integrable_moderate_mul_forms

The first form $f$ is rapidly decreasing and the weight $M$ has moderate growth. Thus $Mf$ is integrable on the automorphic quotient. The second form $y$ is bounded and measurable and remains so after composition with the continuous group map and right translation. Multiplying the integrable $Mf$ by this bounded factor gives the required integrable period integrand. [Lean source · Rapid decay, moderate weight, and the bounded factor](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=132#L129)

### L136 Space.periodPairing

Define the pairing by

$$
B_r(f,y)=\int_{[U(S)]}M(g)f(g)y(j(g)(r,1))\,dg .
$$

The preceding lemma gives integrability of the integrand. Fix either argument and expand addition and scalar multiplication in the other pointwise. Linearity of integration gives linearity of $B_r$ in each variable. [Lean source · Linearity of the integral in both arguments](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=140#L134)

### L148 seesaw_periods

Suppose two theta kernels match on a spanning set of polynomials. After substitution along the two group maps and multiplication by the respective weights, the resulting functions are equal. On the lifting side, assume that at every real translate the vectors of weighted finite combinations of periods lie in $\mathbb C c$. We show that the corresponding combinations on the descent side lie in the same subspace.

First use a matched polynomial. Expand the combination of descent periods into a double integral on the two automorphic quotients. Rapid decay and the moderate weight bounds give integrability and allow the order to be exchanged. Replace the integrand by the lift-side expression using kernel matching. For its polynomial, the real convolution formula of the matching arrow expresses the result by an integral in the real variable $r$. At each $r$ the inner expression is the known combination of lift periods. If the vector is $\beta(r)c$ and the convolution kernel $\alpha(r)$, the integral is $(\int\alpha(r)\beta(r)\,dr)c$. If $c=0$, the integrand is zero. If $c\ne0$, use a nonzero coordinate of the fixed vector to determine $\beta(r)$. The same dominating bound used for the interchange proves integrability of the product. [Lean source · The two applications of Fubini, kernel matching, and real convolution](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=182#L167)

For fixed finite datum, the vector of descent periods is a continuous linear function of the archimedean Fock vector. The span $\mathbb C c$ is closed. The matching polynomials span the polynomial space, whose image is dense in Fock space. Therefore the image stays in this closed span for every required real datum, giving the common proportionality scalar for the descent periods. [Lean source · Continuity of the period map and density](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=170#L148)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=182#L148)

## Sharp data and injectivity

### L196 IsSharp.partialIntegral_eq

Let the finite datum $F$ be sharp, with stabilizer subgroup $J$ and mass $c$. On the finite integration domain of elements integral off $S_0$, its Weil matrix coefficient equals $\langle F,F\rangle$ times the indicator of $J\cap K_0$. Since this coefficient is continuous and nonzero at the identity, $J\cap K_0$ contains an open neighborhood there. Its index in the compact group is finite, and under the Haar normalization its measure is $[K_0:J\cap K_0]^{-1}$. Multiplication by $\langle F,F\rangle$ proves $c\ne0$. [Matrix coefficient and mass of sharp data](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l86-issharp) · [Lean source · Openness, finite index, and nonzero mass](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=206#L192)

Factor the full matrix coefficient into its archimedean and finite parts. On the finite support $J\cap K_0$, right $J$-invariance of the source function $y$ removes the finite integration variable from evaluation of $y$. The finite integral contributes only the mass $c$, leaving

$$
c\int_{G_\infty}\langle v,\Omega(x)v\rangle
\langle y',R(xu)y\rangle_{\rm Pet}\,dx .
$$

This gives the partial integral factorization. [Lean source · Factoring the coefficient and using right invariance](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=212#L207)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=212#L196)

### L221 integral_eq_zero_of_lift_eq_zero

In the convergent range $m>2n$, suppose the lift of $y$ by $v\otimes F$ vanishes. Apply the Rallis inner product formula to that lift and the auxiliary lift of any $y'$. Each such pairing is zero. For increasing finite sets of places, choose a finite datum dual to the original one that makes the integral equal to the prescribed cutoff at the added places. Each truncated integral is therefore zero. Absolute integrability gives convergence to the $S_0$ partial integral. By the preceding factorization, this is the mass $c$ times the required real integral. As $c\ne0$, that integral vanishes. [Lemma · Dual local data](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l245-exists_dual_datum) · [Lean source · Cutoffs, the limit, and canceling the mass](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=228#L214)

### L236 realConv_eq_zero_of_lift_eq_zero

Put $k(x)=\langle v,\Omega(x)v\rangle$ and assume it is integrable over the real group. Boundedness of $y$ makes $f=\int k(x)R(x)y\,dx$ a bounded automorphic function. Every real right translate of $y$ remains rapidly decreasing. By the preceding lemma, $f$ is orthogonal to each of those translates. The Petersson formula for a real convolution then expresses $\langle f,f\rangle$ as an integral of these zero pairings. Nondegeneracy gives $f=0$. [Lean source · Pairing with the translates and then with the convolution itself](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=243#L230)

### L250 rallis_inner_product_euler

Let the archimedean datum $v$ be an edge from type $e$ to $e'$, and suppose $m>2n$. Let the sharp datum have mass $c$, with $y$ a source form right-invariant under $J$. If $Ly=0$, the preceding vanishing result gives a zero archimedean matrix-coefficient integral with test form $y'=y$. The cusp kernel for type $e$ gives the scalar formula for $\langle y,R(x)y\rangle_{\rm Pet}$ under real translation. The integral is consequently a fixed nonzero archimedean scalar times $\langle y,y\rangle_{\rm Pet}$, with nonvanishing supplied by the pairing condition of the edge. Thus $y=0$ and the lift is injective on the specified level space. [Lemma · Real translation of the Petersson pairing at fixed type](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l176-spaceisformpetersson_real_translate) · [Lean source · Vanishing of the lift forces vanishing of the form](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=260#L250)

For arbitrary $y'$, the inner product formula in the convergent range writes $\langle Ly',Ly\rangle$ as an integral of the Weil matrix coefficient times the source Petersson pairing. Decompose the domain by finite cosets off $S_0$. The sharp datum is vacuum there, which gives the summable coset integral formula. For each coset, `partialIntegral_eq` computes the local mass $c$. The archimedean integral gives the same scalar by the fixed-type formula. The finite translated pairing and its coefficient give `cosetTerm`. The target quotient volume times the archimedean scalar is $A$, nonzero and independent of the finite datum. Thus

$$
\langle Ly',Ly\rangle_{\rm Pet}
=Ac\sum_\gamma \mathrm{cosetTerm}(y',y;\gamma),
$$

The coset integral formula gives convergence of this series. [Lemma · Summing the coset integrals](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l208-hassum_partialintegral_coset) · [Lean source · The common factor and the sum over cosets](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=266#L261)

[Lean source](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=266#L250)
