# Colength bounds when there are few low jumps

Fix an unramified Kummer chart. At letter $i$, let $n_i$ and $r_i$ bound the number of low-window jumps and all jumps, respectively, counted with multiplicity and multiplied by the residue degree $f$. The length estimate deepens the local period points layer by layer and jump by jump, charging each step by its actual jump multiplicity. [Operator that deepens one step at a time](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l165-liftkummerchartpairingsideexists_reaches_deep)

### L20 Lift.KummerChart.PairingSide.deepConstants

Let $C_i(t,c)$ be the image of the local lifts in the constants at the given letter. The points themselves have exponent $t-u$ at $E$ and exponent $-u$ in the other layers. Their Galois differences have exponents specified by $c$. Intersect the two local submodules and take the image under the quotient map to obtain $C_i(t,c)$. [Lean source](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=21#L18)

### L35 Lift.KummerChart.PairingSide.relLength_deepConstants_le

Suppose depth is raised only in layer $a$ and that the target depth is antitone in the jump in this layer. The original depth is at least $-u$, and each interval $(c(0,v),c(0,v)+p^a)$ contains no multiple of $p$. The total cost from the old exponent to the new one is at most $A$ for each jump, with an additional allowance $B$ in the low window. Weighting each step by $f$ times the jump multiplicity gives totals at most $A r_{i_{-a}}$ for all jumps and $B n_{i_{-a}}$ for the extra low-window allowance. It therefore suffices to prove that a single step $(a,u,n)$ has colength at most

$$
\operatorname{cost}(a,n)\, f\operatorname{mult}_{i_{-a}}(u).
$$

Induct on the remaining number of deepening steps. Take the smallest jump $u$ still needing an increase. Each smaller jump $v<u$ has already met its antitone target, so its original depth is at least the target at $u$ and strictly greater than $n=c(a,u)$ for this step. This is the hypothesis needed for the leading-term relation controlled by the jump multiplicity. [Leading-term relation bounded by the jump multiplicity](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l366-liftkummerchartjumplatticeexists_comb_of_jumpmultiplicity_le) · [Lean source · Allocating costs and ordering the steps](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=54#L31)

Compare the old and new depths among local points of standard exponent, adding the old-depth kernel to the denominator. The one-step operator preserves the standard exponents, sends $x$ to the new depth, and acts on the quotient by $p^{\operatorname{cost}(a,n)}$. This gives the annihilating power required by the colength lemma. That lemma also requires a relation for $f\operatorname{mult}(u)+1$ old points $x_j$. Whenever each $p x_j$ equals a new point plus an old kernel vector, find a relation with a coefficient equal to $1$ whose combination is a new point plus an old kernel vector. [Lean source · The annihilating power](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=59#L52) · [Relative length bound from relations](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l194-liftrellength_le_of_relations)

Pull the differences between $p x_j$ and their associated new points back to the kernel lattice. The jump multiplicity lemma gives coefficients $b_j$, one equal to $1$, whose combination of kernel vectors is the sum of $w$ and a vector of the new depth. The vector $w$ is one layer deeper at $E$. Put $T=\sum_j b_j x_j$. Then $pT-w$ already satisfies the new depth condition. [Lean source · Obtaining the relation from the jump multiplicity](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=73#L60)

The intervals $(c(0,v),c(0,v)+p^a)$ at $E$ contain no multiple of $p$. A zero-cost operator $D$ therefore moves $w$ to $E^{p^a}w_0$, with $w_0$ satisfying the old exponents. This depth also applies to the point itself, since crossing zero would put the excluded multiple $0$ in the interval. In the unramified chart $E^{p^a}=E_a+p r$, so

$$
p\big(D(T)-r w_0\big)=D(pT-w)+E_a w_0 .
$$

The right-hand side meets the new depth condition. Apply saturation of the exponent lattice to each Galois difference to cancel $p$, since no $E_b$ divides $p$. The difference between $D(T)-r w_0$ and $T$ is an old kernel vector, so $T$ satisfies the relation condition of the colength lemma. The single-step length is at most the cost times the weighted multiplicity. Summing the steps gives $A r_{i_{-a}}+B n_{i_{-a}}$. [Saturation for factors prime to all layer parameters](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l147-liftkummerchartjumplatticemem_withexponents_of_smul) · [Lean source · Transferring depth from $E$ to $E_a$](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=94#L74)

[Lean source](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=94#L35)

### L101 Lift.KummerChart.PairingSide.exists_relLength_deepConstants_le

Suppose $p\ge5$, with low window $[-\eta,\eta]$ and far window $\epsilon_i[b_i,b_i+W]$. Assume $b_i+W+\eta\le(p-3)a$ and $b_i>6(a+\eta+W)$, and that the intervals of radius $6(a+\eta+W)$ centered at $0,\pm b_i$ contain no nonzero multiple of $p$. First prescribe difference depth $2a+\eta-u$ at $E$. The unramified cokernel lemma gives a lift after multiplying by $p^sE^{a-s}$, and deepening inside the windows has zero cost, giving that difference depth. Raise the exponent at $E$ of the point itself from $-\eta-u$ to $-u$, one step at a time. At the starting threshold take $s=0$, and each successive quotient is killed by $p^a$. Crossing a threshold $t\in[-\eta,0)$ requires relations controlled by the kernel multiplicity at $t$, since adjoining the trivial lattice to the extension adds only zero jumps. Applying the relative length lemma successively gives the first-stage cost.

$$
a\sum_{-\eta\le u<0} f\operatorname{mult}_i(u)\le a n_i .
$$

[Annihilators of the cokernel in an unramified chart](/proof/notes?file=src%2FNew%2FLift%2FCokernelKillers.lean#l192-liftkummerchartpairingsidekillscokernel_of_isunramified) · [Local lifts in windows avoiding multiples](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l317-liftkummerchartpairingsidepointsover_nonempty_of_nomultiplenear) · [Lean source · Raising the exponent of the point itself](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=129#L98)

If $\epsilon_i=1$, the depths obtained so far suffice. If $\epsilon_i=-1$, take the unique multiple $qp$ in $[b_i+W+2a,b_i+W+2a+p)$ and raise the difference depth at $E$ to $qp$. For a jump in the negative far window, the steps divisible by $p$ are in the excluded interval around $b_i$, because $qp$ is the first multiple reaching the left endpoint. The cost is thus zero for these far-window jumps. For low-window jumps the total cost is at most $v_p((qp)!)$. From $b_i+W+\eta\le(p-3)a$ we have $qp<(p-1)a+p$. Legendre's formula gives $v_p((qp)!)\le qp/(p-1)<a+2$, so its integer value is at most $a+1$. The resulting colength is at most $(a+1)n_i$. [Lean source · Raising the depth in the negative far window to a multiple of $p$](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=143#L130)

The starting depth at $E$ is now $qp$, and $(qp,qp+p)$ contains no multiple of $p$. This meets the colength lemma's condition for layer $1$. Raise the exponent in that layer by $W+1$ for each jump and by an additional $2a$ in the low window. The gap between the windows makes the target exponent antitone on the allowed jumps. Each step lies in the preceding letter's windows avoiding multiples, so the unramified cost bound gives cost at most $3$ per step. The added colength is at most $3(W+1)r_{i_{-1}}+6a n_{i_{-1}}$. We can finally relax the depth at $E$ to $b_i+W+2a$, obtaining the displayed total.

$$
(2a+1)n_i+3(W+1)r_{i_{-1}}+6a n_{i_{-1}}.
$$

[One-step cost bound in the unramified case](/proof/notes?file=src%2FNew%2FLift%2FHodgeExpansion.lean#l30-liftkummerchartjumplatticecost_le_of_isunramified) · [Lean source · Layer $1$ and the total bound](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=143#L133)

[Lean source](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=143#L101)

### L148 Lift.KummerChart.PairingSide.exists_scaledCupBounds_few_low_jumps

Assume $\eta\ge1$. For each letter take the preimage of the deep-constant module supplied above under the constant map $C\to W\otimes C$. Intersect the preimages to obtain $V\subseteq C$. The quotient $C/V$ embeds into the direct sum of the preimage quotients, so its length is at most the sum of their lengths. Since $i\mapsto i_{-1}$ permutes the letters, reindex the terms for the preceding letter by the current letter. The total coefficient on the low-window counts is $8a+1$, and that on all jumps is $3(W+1)$. This gives the displayed bound.

$$
\operatorname{length}_{\mathbb Z_p}(C/V)
\le 11\sum_i\big(n_i(a+1)+r_i(W+1)\big).
$$

[Lean source · Summing over the letters](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=153#L145)

For $d\in V$, the earlier result gives a lift at each letter to the specified depth. The other side of the pairing has the opposite window sign. Its cokernel is killed by $E^a$, so we can deepen a lift to difference depth $2a+\eta-u$ without a factor of $p$. The jumps of the third side are $0$ or $-u-v-1$. The opposite far windows and the low-window bounds allow the same $E^a$ bound for the cokernel of that side, and we lift its unit class. Take every letter as a cut. If $\epsilon_i=1$, the negative far window on the other side supplies the deep point. If $\epsilon_i=-1$, the lift of $d$ supplies that depth, and the third-side point comes from the preceding cut. The additional $W+1$ at $E_1$ and the additional $2a$ in the low window make the shifted exponent sums strictly positive. The three lifts require no factor of $p$, so the criterion at the cuts shows that the cup product itself is a coboundary. [Lean source · Applying the cut criterion](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=163#L154) · [Proof of the cut criterion](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l273-liftkummerchartpairingsidesidepairingscaledcupbounds_of_points_at_cuts)

[Lean source](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=163#L148)
