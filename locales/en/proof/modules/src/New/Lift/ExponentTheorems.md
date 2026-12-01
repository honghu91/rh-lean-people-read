# Colength bounds for crystalline cup products and the tame inertia exponent

Apply the preceding local lattice criteria to all crystalline cocycles to obtain two conclusions used in the Selmer length estimate. In the unramified case, bound the defect from low jumps. In the tame case, a uniform power of $p$ kills the cup products in cohomology. [Lifting with few low jumps](/proof/notes?file=src%2FNew%2FLift%2FFewLowJumps.lean) · [Cokernel bound on a tame chart](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l81-lifttamechartkillscokernel_of_iskilledby)

### L39 Lift.IsTameType

Let $M=\operatorname{lcm}_{1\le j\le r}(p^j-1)$. The predicate $K$ must hold for $X^M-1$ and for the image over $O$ of some monic polynomial over $\mathbb Z_p$ of degree at most $N$. The first condition controls the order of inertia, and the second bounds the degree entering the cokernel estimate. [Lean source](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=40#L37)

### L44 Lift.KummerChart.letterJumps

Given the jump sets $U(\gamma)$ for coefficient embeddings $\gamma:O\to\mathbb C_p$, take their union at letter $i$ over all embeddings with $\gamma(\zeta)=\theta(\omega(i))$, then include the zero jump. Here $\omega(i)$ is the Teichmüller label of the letter. [Lean source](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=45#L42)

### L50 Lift.KummerChart.universalSide

The class condition makes the restriction of $L$ to the chart subgroup crystalline and bounds its jumps by the prescribed sets $U(\gamma)$. Use $L$ as the kernel lattice and the union at each letter as its allowed jump set. Set $C=Z_f^1(L)$ with trivial action and use the identity for the parameter map $\alpha$. The crystalline cocycle module is finitely generated and torsion-free as a submodule of lattice-valued functions, so it supplies a parameter lattice. The identity map realizes every crystalline cocycle through an element of this lattice. [The crystalline cocycle module](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l53-cryscocycles) · [Lean source](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=52#L47)

### L56 Lift.KummerChart.mem_cupOrthogonal_of_scaledCupBounds

Suppose the testing class $Q$ is contained in the crystalline class with allowed jumps $U$. For each $Y\in Q$, pairing $P$, and crystalline cocycle $c$, represent $Y$ and $L$ by the universal sides. If the scaled cup bounds hold for these pairings, then the cup product of $c$ and $p^ex$ is a continuous coboundary for the topology in the open embedding hypothesis. This is the pairwise requirement defining $p^e x\in Q^\perp$. [Lean source · Passing from the universal sides to the orthogonal module](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=59#L56) · [Definition of the cup orthogonal module](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l72-liftcuporthogonal)

### L69 Lift.KummerChart.few_low_jumps

Assume the chart is unramified and $p\ge5$, with jumps from the two classes lying in opposite distant windows and a common low window. Require $b_i+W+\eta\le(p-3)a$, $6(a+\eta+W)<b_i$, and $\eta\ge1$. No integer within distance $6(a+\eta+W)$ of $0,\pm b_i$ is a nonzero multiple of $p$. Use $U'$ to bound the jumps of $L$ and $U$ to bound those of the test lattices. Let $Q^\perp$ be the module whose pairings with the test lattices give coboundaries. [Lean source · Assumptions and the two conclusions](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=76#L61)

If neither class has a jump in $[-a,0)$, or all allowed jumps of $L$ lie in $[-\eta,0]$, apply the unramified cokernel criterion to both sides and the third side of each pairing. The allowed jumps on the two sides are at most $(p-3)a$. The third-side jumps have the form $-u-v-1$ and obey the same upper bound because the distant windows are opposite. Thus $E^a$ kills all three cokernels. The different exponent is $d=0$ in an unramified chart. The cup criterion at cuts allows $\kappa=0$, so no prime power is needed and $Z_f^1(L)\subseteq Q^\perp$. [Cokernel criterion for the unramified chart](/proof/notes?file=src%2FNew%2FLift%2FCokernelKillers.lean#l192-liftkummerchartpairingsidekillscokernel_of_isunramified) · [Lean source · Zero defect](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=83#L77) · [Passing from the cokernel bounds to cup product vanishing](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l331-liftkummerchartpairingsidesidepairingscaledcupbounds_of_killscokernel)

In general suppose each embedding has at most $m$ jumps in the low window, counted with multiplicity. If letter $i$ receives $N_i$ embeddings, its low jump count times $f$ is at most $fN_i m$, and its total jump count times $f$ is at most $fN_i\operatorname{rank}_O L$. Substitute these bounds in the length theorem for few low jumps. It gives a $\mathbb Z_p$-submodule of crystalline cocycles all lying in the cup orthogonal module, with colength at most

$$
11 f\sum_i N_i\big(m(a+1)+(W+1)\operatorname{rank}_O L\big).
$$

The Teichmüller labels of distinct letters differ, so the corresponding sets of embeddings are disjoint. Hence $\sum_i N_i\le[O:\mathbb Z_p]$, the $\mathbb Z_p$-rank of $O$. [Length lemma for few low jumps](/proof/notes?file=src%2FNew%2FLift%2FFewLowJumps.lean#l148-liftkummerchartpairingsideexists_scaledcupbounds_few_low_jumps) · [Lean source · Applying the length result letter by letter](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L88)

The defect module is $D=Z_f^1(L)/(Z_f^1(L)\cap Q^\perp)$. Let $k_O$ be the residue field. Under restriction of scalars, $\operatorname{length}_{\mathbb Z_p}D=[k_O:\mathbb F_p]\operatorname{length}_O D$, since each composition factor over the local ring contributes the residue degree. Likewise $[O:\mathbb Z_p]=[k_O:\mathbb F_p]\operatorname{length}_O(O/pO)$. Substitute into the colength bound and cancel the residue degree to get

$$
\operatorname{length}_O D
\le 11 f\big(m(a+1)+(W+1)\operatorname{rank}_O L\big)\operatorname{length}_O(O/pO).
$$

[Lean source · Restricting scalars and converting lengths](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L84)

[Lean source](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L69)

### L107 Lift.tame_types_exponent

Assume $\Gamma\to G_p$ is a surjective open embedding, hence a topological group isomorphism. For an inertia element $s$, polynomials satisfying the tame predicate $K(s)$ annihilate the linear inertia action for the testing lattices, and $L$ uses $K(s^{-1})$. The two distant jump windows have opposite signs. Write $\kappa=r^2(N+1)^2$ and assume

$$
b+6(W+\eta)+\kappa+2<p .
$$

Construct a tame chart with ramification index $e=M=\operatorname{lcm}_{1\le j\le r}(p^j-1)$. Each $j$ divides $r!$, so $M\mid p^{r!}-1$. The size assumption gives $r<p$ and hence $p\nmid r!$, as required by the chart existence theorem. The product has at most $r$ factors, each at most $p^r$, so $M\le\prod_{1\le j\le r}(p^j-1)\le p^{r^2}$. [Existence of a tame chart](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l124-liftexists_tamechart) · [Lean source · Choice of the chart](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=117#L101)

For both classes the linear inertia action on the period module is trivial near the identity and satisfies $X^M-1$. Its image is finite of order prime to $p$, so the action factors through tame inertia. Tame inertia is procyclic, making this finite image cyclic of order dividing $M$. The chart subgroup fixes $\varpi$ with $\varpi^M=p$. On inertia the stabilizer of this root is the preimage of the index-$M$ subgroup of tame inertia, hence lies in the kernel of the linear action. After restriction to the chart subgroup, the potentially crystalline lattices have trivial linear inertia action and are crystalline there. The original jump bounds still apply at the coefficient embeddings. [Lean source · Crystallinity on the chart](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=130#L118) · [Tame inertia computation](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l254-isplaceovertame_inertia)

At the inertial generator of the chart and its inverse, the two sides have monic annihilating polynomials of degree at most $N$. The tensor-dual lemma gives a monic annihilator of degree at most $N^2$ for the third side $(Y\otimes L)^\vee(1)$. It takes the characteristic polynomial of multiplication by the product of the roots in the tensor product of the two polynomial quotient algebras, then inverts the inertia element when passing to the dual. The tame cokernel criterion costs $r^2$ times one plus the degree. Since $r^2(N^2+1)\le\kappa$ and $r^2(N+1)\le\kappa$, all three cokernels are killed by $p^\kappa$. [Lean source · Killing exponents for the three sides](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L131) · [Annihilating polynomial for the twisted dual tensor product](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean#l64-liftexists_iskilledby_tatedual_tensor)

Use window radius $6(W+\eta)$. Every integer in the windows centered at $0,\pm b$ has absolute value less than $p$, so none is a nonzero multiple of $p$. Take $a=0$, making the condition on small negative jumps vacuous. The chart is tame, so its different exponent is $d\le1$. The cup criterion at cuts requires an exponent at most $3(\kappa+48(W+\eta)+4)$, bounded by $3\kappa+150(\eta+W+1)$. The orthogonality criterion on universal sides puts all crystalline cocycles in the cup orthogonal module after scaling by the prime power with this exponent. [Lean source · The final uniform exponent](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L132)

[Lean source](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L107)
