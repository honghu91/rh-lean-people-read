# Holomorphic staircase minors and Weil data at a modulus

First turn the joint highest-weight polynomial at each infinite place into a holomorphic Fock vector. Then realize functions on finite residue matrices as Weil data. Finally construct a product of staircase minors with explicit weights. [Proof · Holomorphic extension of joint highest-weight coefficients](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l99-hcparamiskhighestisholofweight_coeffmap)

The construction of the finite data uses reduction modulo the level and primitive characters. [Proof · Reduction modulo a level, vacuum data, and characters](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean) · [Proof · Kernel decay from a left inverse modulo the level](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean#l59-pairtheta_moddatum_decay)

### L28 traceChar

In the residue ring modulo $\mathfrak m$, fix a matrix $u$. Send another matrix $y$ to $\operatorname{tr}(yu)$ and apply the chosen primitive additive character. Trace and multiplication by a fixed matrix are additive, so this is an additive character in $y$. [Lean source · The finite character of the matrix trace pairing](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=29#L26)

### L42 holomorphicData

A vector $v$ belongs to the holomorphic data of weight $u$ if for every continuous linear functional $\ell$, the coefficient $x\mapsto\ell(\Omega_{\gamma,e}(x,1)v)$ on the real source group is holomorphic of weight $u$ for order $o$. [Lean source · Defining holomorphic vectors through continuous coefficients](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=43#L38)

### L47 IsAdelicHol

An adelic function $F$ is holomorphic of the given weight if for every fixed adelic point $g$, the function $h\mapsto F(g(h,1))$ on the archimedean group is holomorphic of that weight. [Lean source · Checking the weight at each adelic base point](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=47#L45)

### L53 rapidOfLevel

Intersect the space of rapidly decreasing automorphic functions with the subspace fixed by the finite principal level $K(a)$ acting on the right. Membership imposes automorphy, rapid decay, and invariance at this level. [Lean source · The intersection with principal-level invariants](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=54#L51)

### L57 prod_mem_holomorphicData

Assume the target signs are all positive and each $P_\tau$ is a joint harmonic highest vector of the standard dual pair, of source weight $u_\tau$. Rename the variables at each place with the label $\tau$, then multiply the polynomials to get $Q$. The renamings are injective and preserve nonvanishing. The polynomial ring is a domain, so $Q\ne0$. [Lean source · Multiplying the nonzero polynomials in disjoint variables](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=62#L56)

To apply the coefficient theorem, show that every upper triangular source matrix unit with $o_a<o_b$ kills $P_\tau$. If $a,b$ have equal signs, the hypothesis gives $l_a<l_b$, so the compact highest-weight condition for $-l$ gives vanishing. For opposite signs, the positive-first order puts $a$ in the positive part and $b$ in the negative part. After swapping rows and columns, the oscillator operator is the sum of $\partial_{r,a}\partial_{r,b}$ over target rows. Column harmonicity makes each term zero. This gives the full upper triangular highest-weight condition with the same weight $u_\tau$. [Proof · Oscillator operators after exchanging rows and columns](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l111-fockdualpairswap_oscrows_e) · [Lean source · Combining the same-sign and opposite-sign conditions](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=67#L63)

The real representation at each place has the required Lie algebra derivative, giving the continuous coefficient maps. The vector $v_Q$ is the Fock tensor product of the $v_{P_\tau}$, and the archimedean dual pair acts place by place. Applying $\ell$ to the global vector amounts to applying the continuous multilinear functional that takes the tensor product and then applies $\ell$. The holomorphic coefficient theorem therefore gives the global weight. [Proof · Fock tensor products and placewise Weil actions](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l192-realweil_pitensor) · [Proof · Infinitesimal actions of the real dual pair](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l141-oscillatorpair_dettwist) · [Lean source · The multilinear coefficient theorem at the infinite places](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=67#L60)

[Lean source](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=67#L57)

### L72 mem_holomorphicData_of_highestVector

Suppose $f$ intertwines the conjugate target Weyl action with the target Weil action and that the value of $f$ on the highest vector is a holomorphic datum. When the parameters are injective, the highest vector is cyclic for the compact target group. Its translates span the finite-dimensional representation. The highest vector is evaluated at a real permutation array, so it is fixed by coordinatewise conjugation. Thus every $f(\xi)$ is a finite linear combination of target real Weil translates of the highest-vector image under $f$.

The real actions of the two groups commute. Applying a source coefficient functional to a target translate is therefore the same as composing the original functional with the target action. Every coefficient of the original vector has the specified holomorphic weight, so the target translates and their finite linear combinations inherit it. [Lemma · Cyclicity of the highest vector](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l32-highestvector_cyclic "Starts at the first subsection for these definitions or lemmas") · [Lean source · Cyclicity and commutation give holomorphic data](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=78#L69)

### L80 isAdelicHol_pairTheta

Fix the source point $g$ and target point $k$. At $g(h,1)$ move the purely archimedean right factor to the Fock vector $v$ by $v\mapsto\Omega_{\gamma,e}(h,1)v$. The subsequent integration, action of the fixed pair $(g,k)$, and theta evaluation compose to a continuous linear functional on Fock space. By holomorphicity of the datum $v$, this coefficient has the specified weight. Since this holds for every $g$, the kernel is adelically holomorphic of that weight. [Proof · Moving the archimedean action to the Fock factor](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l97-pairweil_integrated) · [Lean source · The archimedean section as a continuous coefficient](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=84#L80)

### L89 maxOpNorm

Take the maximum of the matrix operator norms of an archimedean unitary element at all infinite places. Each norm comes from a finite-dimensional complex Euclidean space. [Lean source · Maximum of the archimedean operator norms](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=90#L86)

### L92 star_mem_rapidOfLevel

Pointwise complex conjugation preserves continuity, left rational invariance, and right invariance under the principal level. It preserves absolute values and therefore the rapid decay bounds, giving $\bar F$ in the same rapidly decreasing level space. [Lean source · Invariance of level and norm bounds under conjugation](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=93#L92)

### L95 mul_sum_mem_rapidOfLevel

If every $F f_i$ lies in this complex subspace, so does the finite linear combination $\sum_i c_i F f_i$. Distributivity identifies it pointwise with $F\sum_i c_i f_i$. [Lean source · Finite linear combinations in the level space](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=97#L95)

### L99 integral_mul_sum_const_mul

The rapidly decreasing automorphic functions $F f_i$ are integrable for quotient measure. Distribute the integral of $F\sum_i c_i f_i$ over the summands and pull out the constants, giving $\sum_i c_i\int F f_i$. [Lean source · Termwise integration of the finite sum](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=102#L99)

### L113 residueDatum_congr

Suppose the difference of the coordinates of $x,y$ lies in the local maximal ideal at each selected place. Then integrality is the same for both inputs. If some selected coordinate is nonintegral, both residue data values are zero. When all are integral, corresponding coordinates have equal reductions, giving equal values under $f$. [Lean source · Equality of integrality conditions and residues](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=117#L110)

### L119 reductionK₀_map_modulusResidue

Reduce the integral-lattice stabilizer modulo $\mathfrak m$, then pass to the residue field at a place dividing $\mathfrak m$. The composite of the two ring maps is reduction at that place, giving the same local reduction entry by entry. [Lean source · Composing reduction modulo the level with local reduction](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=120#L119)

### L122 liftFn_eq_residueDatum

Suppose the support of $\mathfrak m$ is exactly the selected place set. Both the lift from the modulus and the placewise residue datum require entrywise integrality at those places and give zero otherwise. For integral entries, reducing the matrix modulo $\mathfrak m$ and then passing to each residue field gives the local reductions of the original finite adelic matrix. Thus the functions agree pointwise. [Lean source · Comparing integrality and residues in the two constructions](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=125#L122)

### L127 exists_modulus_places_eq

Let $\mathfrak m$ be the intersection of the chosen prime ideals. It is nonzero since it contains their nonzero product. A prime contains the intersection exactly when it is one of the chosen primes. Indeed, containment of the intersection implies containment of the product, hence containment of a factor, which is maximal. The converse follows by inclusion of the intersection in each factor. The chosen set is disjoint from its conjugate, so the ideal is coprime to its conjugate and satisfies the modulus condition. For an empty set the intersection is the unit ideal with empty support. [Lean source · Constructing the modulus with the chosen support](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=130#L127)

### L140 isSchwartzBruhat_residueDatum

Since the place set is disjoint from its conjugate, take the modulus $\mathfrak m$ from L127. By L122 the placewise residue datum is a lift from the modulus. The lift is a finite linear combination of integral coset indicators, hence locally constant with compact support in the selected finite coordinates. [Lemma · The Schwartz–Bruhat property of a lift from the modulus](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l146-%E6%A8%A1%E5%B1%82%E6%8F%90%E5%8D%87%E7%9A%84-schwartzbruhat-%E6%80%A7%E8%B4%A8) · [Lean source · Constructing the modulus and applying the residue identity](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=142#L140)

### L147 modDatum_vacVector

First apply the lift of $\Psi$ at the finite places to the adelic vacuum, then insert the chosen real Fock vector. If that vector is the real vacuum, real integration commutes with the finite operation and projection onto the real vacuum fixes the adelic vacuum. Thus only the finite datum operation on the adelic vacuum remains. [Proof · Commutation of real integration and the finite datum operation](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l32-spaceintegrated_name) · [Lean source · The vacuum projection fixes the vacuum](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=148#L144)

### L153 exists_heis_vacElem_eq_sum_modDatum

Suppose $\mathfrak m=(\bar g)$ and $gx$ is entrywise integral. Write $S$ for the support of the modulus and $t$ for its finite idèle generator. Every integral finite adele whose reduction modulo $\mathfrak m$ is zero lies in $\bar g\widehat{\mathcal O}_E$, so its product with $\bar x$ is still integral. In particular $u=t\bar x$ is entrywise integral. So is $(e_S-1)\bar x$, since $e_S-1$ has zero reduction. Conjugating gives that $x-e_{\bar S}x$ lies in the integral lattice.

The integral-lattice displacement corrected by the half-character fixes the vacuum. The finite Heisenberg multiplication law then expresses $U(x)e$ as $U(e_{\bar S}x)e$ times a character value of $\psi_0$. Also $e_S t^{-1}u=e_S\bar x$. Hence the vacuum datum for the residue character $\Psi(r)=\psi_{\mathfrak m}(r\cdot\operatorname{red}(u))$ is $U(e_{\bar S}x)P^S e=U(e_{\bar S}x)e$.

Expand $\Psi$ as a finite sum of point indicators in the space of residue matrices. With an integral lift, each coefficient $\Psi(r)$ is a value of $\psi_0$. Multiplying by the fixed phase still gives a value $\psi_0(z_r)$. Linearity of the datum in $\Psi$ yields the required sum of data for the individual residue matrices. [Lemma · The residue character acts by finite displacement of the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l182-modulusname_char_eq_translate_projon) · [Lean source · Removing the integral displacement and expanding in point indicators](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=166#L150)

### L170 mul_modKernel_mem_rapidOfLevel

With the target point fixed, the theta kernel is continuous and left rationally invariant with moderate growth. Multiplying the rapidly decreasing $F$ by the kernel preserves rapid decay, since each required decay bound can absorb the fixed growth exponent. At principal level $K(N)$ the finite matrix reduces to the identity. The kernel transformation can change the residue matrix and the determinant character. Here the residue matrix stays fixed and the determinant character is $1$, since its finite tame part is trivial off the modulus and the level reduces to the identity on it. The kernel thus has the right-level invariance, and $F$ times the kernel is in the same rapidly decreasing level space. [Lemma · Modulus transformation of the kernel under the finite integral group](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l74-modkernel_mul_kf_left) · [Lean source · The level, rapid decay, and automorphy conditions](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=179#L170)

### L183 staircaseWeight

Let the target dimension be $n$, and let source column $c$ have sign $s_c$ and position $o_c$ among columns of that sign. The initial vacuum weight is $\gamma+n\mathbf1_{s_c=-1}$. Each minor of sign $s_c$ and height $j>o_c$ contributes $-s_c$ to this column's weight after the swap, giving

$$
\operatorname{wt}(c)=\gamma+n\mathbf1_{s_c=-1}
-s_c\sum_{o_c<j<n}k(s_c,j).
$$

[Lean source · The swapped vacuum weight and the number of occurrences](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=184#L181)

### L191 staircase_harmonic_highest

Suppose the target row parameters $l'$ and source column parameters $l$ are injective. The position $o_c$ of a column within its sign is its decreasing rank for $s_c l_c$. For sign $\eta$ and height $p$, use $k(\eta,p)$ layers. Each layer uses the first $p$ rows in decreasing order of $\eta l'_a$, and the first $p$ columns having sign $\eta$ and sign position less than $p$. The height bound ensures enough columns for each layer of nonzero multiplicity, and both index lists have no repetitions. [Lean source · Choosing rows and columns in decreasing order at each layer](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=208#L188)

The row orders for opposite signs are reverses of one another. A positive and a negative layer can share a row only if their heights sum to more than $n$, contrary to the compatibility condition when both multiplicities are nonzero. Thus layers sharing a row use the same column sign. After exchanging rows and columns, the layers sharing a column use rows with all positive signs, satisfying the swapped sign condition. Closure in each order holds because the first $p$ rows and the first $p$ columns of the specified sign are initial segments.

Row $a$ occurs in a layer of height $p$ exactly when its decreasing position for $\eta l'$ is less than $p$. Each occurrence contributes $\eta$, yielding the row weight by $h_w$. Column occurrences are likewise counted by $o_c<p$ and have sign $-s_c$ after the swap, giving L183. Both layerings satisfy the joint minor-product theorem. Their product of determinants is nonzero and harmonic on both sides, with the prescribed row weight and staircase column weight. [Proof · The two layerings give a nonzero joint highest-weight minor product](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean#l60-islayeringjoint_highest_prod_det) · [Lean source · Compatibility, closure, and weights of both layerings](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=215#L209)

[Lean source](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=216#L191)
