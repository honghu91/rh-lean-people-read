# Cup-product vanishing from lifts in period lattices

Write $\sigma$ for Frobenius on the letters, $\delta=z\tau$, and $E_a=\varphi^a(E)$. First turn cokernel annihilators into lifts with controlled Hodge depths. Then combine the lifts of the two sides along the orbit of $\sigma$. The last section uses coefficient extraction across several levels to build the deep lifts. [Cokernel annihilators](/proof/notes?file=src%2FNew%2FLift%2FCokernelKillers.lean) · [From safe pairings to vanishing of the cup product](/proof/notes?file=src%2FNew%2FLift%2FCupProductBound.lean#l83-liftpairingscaledcupboundsof_issafe)

### L25 Lift.KummerChart.tateLattice

Use $O(1)$ with the action through the cyclotomic character $\chi$. With the jump sign convention here, every letter has allowed set $\{-1\}$. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=27#L23)

### L37 Lift.KummerChart.PairingSide.stepBack_zero

Zero steps along $\sigma^{-1}$ give the identity, so $i_{-0}=i$. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=37#L37)

### L40 Lift.KummerChart.PairingSide.inclKer

The kernel lattice embeds in the extension by $y\mapsto(y,0)$. Since $\alpha(0)=0$, the extension acts on those vectors by the original action, so the inclusion is equivariant. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=40#L39)

### L44 Lift.KummerChart.PairingSide.projTrivLoc

Restrict the ambient quotient map $q:W\otimes\widetilde Y\to W\otimes C$ to the localized Kisin lattice of the extension and view it as a $\mathbb Z_p$-linear map. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=45#L42)

### L50 Lift.KummerChart.PairingSide.deepElements

For a letter $i$ and depth $d$, take the points $x$ of the local lattice whose quotient image is in the image of the constants map $c\mapsto y_i(c)$ and whose differences $gx-x$ have exponents $d$ on letter $i$. These are preimages of submodules under the quotient map and the difference maps. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=51#L47)

### L55 Lift.KummerChart.PairingSide.kerWithExponents

Restrict the quotient map to the period lattice at letter $i$ with exponents $o$ and take its kernel. These are the vectors with those exponents and zero image. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=56#L53)

### L61 Lift.KummerChart.PairingSide.Reaches

An additive map $A$ has cost $e$ when, for every letter, depth, and associated deep lift $x$, the difference $Ax-p^e x$ is a point of the local lattice with zero quotient image and the required depth exponents. Thus $A$ multiplies the quotient image by $p^e$ and its correction preserves the depth already reached. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=62#L58)

### L65 Lift.KummerChart.PairingSide.SidePairing

The pairing of the two sides takes inputs from their kernel lattices $Y,Y'$. Its data include an integral form, the crystalline class on the third side, and a pairing modulo $p^m$. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=65#L64)

### L69 Lift.KummerChart.PairingSide.pointsOver

The lifts are vectors of the local lattice satisfying $q(x)=p^e y_i(c)$. The point itself has exponents $o$, and all differences $gx-x$ have exponents $d$. These are the two requirements on the point and its Galois differences. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=70#L67)

### L75 Lift.KummerChart.PairingSide.HasDeepPoint

Let $o,o'$ be the exponents of the points on the two sides, and let $z$ be the exponents on the third side. Require a lift of depth $d$ and an earlier cut $i_{-r}$ such that for each allowed triple $a,u,v$

$$
z_i(a,-u-v-1)+d(a,u)+\min(-v,o'_i(a,v))>0.
$$

If the current side provides the deeper point at this cut, also require $o_i\ge\operatorname{std}_l$ and the following inequality, where $\operatorname{sh}_r$ is the Frobenius shift padding with $r$ zero levels.

$$
(\operatorname{sh}_r z_{i_{-r}})(a,-u-v-1)+d(a,u)
+\min\bigl(o'_i(a,v),(\operatorname{sh}_l o'_{i_{-l}})(a,v)\bigr)>0.
$$

The minimum accounts for both the other side's point at the current cut and the one transported from the preceding cut. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=79#L72)

### L88 Lift.KummerChart.PairingSide.wittFst_inclKer

The inclusion takes the pure tensor $r\otimes y$ to $r\otimes(y,0)$. The first projection recovers the vector and the second gives zero. Both identities extend additively to all ambient vectors. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=89#L88)

### L91 Lift.KummerChart.PairingSide.isSafe_sum

Decompose both inputs by letters. For $i\ne j$, $O$-bilinearity gives the same pairing when $\zeta$ acts on either input. On the two inputs the actions are multiplication by $\omega(i)$ and $\omega(j)$, respectively. The difference of these labels is a unit, forcing the cross-pairing to vanish. The scaled pairing of the sums is the sum of the same-letter pairings, all in the small-quantity submodule. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=100#L91)

### L105 Lift.KummerChart.PairingSide.exists_extend_form

Let $\mu$ be an equivariant form on the kernel lattice with $\mu(1\otimes Y)\subseteq W_0$. For each $\mathbb Z_p$ basis vector $c$ of $C$, the crystalline cocycle $\alpha(c)$ is the difference $gv_c-v_c$ over crystalline periods. Extend $\mu$ to a period-linear form $\Lambda$. Then $g\Lambda(v_c)-\Lambda(v_c)=\mu(1\otimes\alpha(c)(g))\in W_0$. The fixed-point lemma gives a constant $a_c$ in the fixed field with $\Lambda(v_c)-a_c\in W_0$. Set the value on extension generators $(y,c)$ to $\mu(1\otimes y)+\Lambda(v_c)-a_c$ and extend by linearity in the basis of $C$. The Galois difference of the added term compensates for the cocycle in the extension action. This gives an equivariant extension with integral lattice values in $W_0$. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=120#L102)

### L122 Lift.KummerChart.PairingSide.Reaches.mem_of_stable

Let $Q$ contain the kernel with the relevant exponents and let $x\in Q$ be a deep lift. Then $p^e x\in Q$, and the cost condition gives $Ax-p^e x\in Q$. Adding gives $Ax\in Q$. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=124#L122)

### L126 Lift.KummerChart.PairingSide.kerWithExponents_le_deepElements

A local point in the kernel with prescribed exponents maps to the zero constant. Its Galois differences preserve those exponents, placing it in the corresponding submodule of deep lifts. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=127#L126)

### L132 Lift.KummerChart.PairingSide.exists_inclKer_eq_of_projTriv_eq_zero

Let $w$ be in the extension's kernel with the given exponents. After tensoring, the kernel is still the first component, so $w$ comes from a unique kernel vector $y$. Letter projection commutes with inclusion, so $y$ lies on letter $i$. Apply the first projection after multiplying $w$ by factors that clear its localization denominators and send it into the original period lattice. This gives the integral lattice condition on the kernel component. Every equivariant form on the kernel extends to the extension, so integrality of the values at positive Frobenius powers also passes from $w$ to $y$. Thus $y$ belongs to the localized period module of the kernel lattice. [Lean source · The kernel and the localized period module](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=144#L129)

For a form of type $u$ at $i_{-a}$, first compose with the letter projector and then use the extension lemma with value submodule $F^{-u}$. The extension still has type $u$, so the exponent condition on $w$ is exactly the desired condition on $y$. If $w$ also belongs to the localized Kisin lattice, the coordinate retraction commutes with inclusion and fixes $w$. Injectivity of inclusion gives that $y$ is fixed by its own retraction. Thus $y$ belongs to the localized Kisin lattice. [Lean source · Exponents and local value fields](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=148#L139)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=148#L132)

### L153 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel

From $p^\kappa E^s\in J_{0,i}(0)$, lift $p^\kappa E^s y_i(c)$ in the localized Kisin lattice with standard exponents at level zero. Division by $E^s$ preserves the local lattice and leaves quotient image $p^\kappa y_i(c)$. It changes the exponent only at $E$, from $-u$ to $-u-s$. Galois differences satisfy that same exponent system. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=159#L150)

### L165 Lift.KummerChart.PairingSide.exists_reaches_deep

Let $I$ be a finite set of steps, with $(a,n)$ denoting the increase of depth at level $a$ from $n$ to $n+1$. The single-step operator first takes $p^{\operatorname{cost}(a,n)}x+\upsilon\sum_j(g_j-1)x/\delta$ in the ambient module, then retracts to the local lattice. Each difference has zero quotient image and preserves the exponents already reached. The retraction commutes with the quotient map, giving the claimed cost of the single-step operator. [Lean source · The single-step operator](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=176#L161) · [Increase the depth by one](/proof/notes?file=src%2FNew%2FLift%2FHodgeExpansion.lean#l54-liftkummerchartjumplatticeexists_reaches_depth_succ)

Process the steps in increasing order of $n$. Take a step $(a,n)$ of maximal depth and temporarily lower the entries at level $a$ equal to $n+1$ to $n$. Apply the other steps to reach that weaker target. For a value still to be raised, the difference condition and the fixed-point lemma give a fixed-field constant modulo $F^n$. The single-step operator makes the value congruent to a new fixed-field constant modulo $F^{n+1}$. Retraction preserves the congruence, so every Galois difference reaches the new depth. The cost condition preserves the remaining exponents. The quotient multipliers of the composed operators multiply, giving total cost $\sum_{(a,n)\in I}(v_p(n)+d+3a)$. [Lean source · Induct over the steps and add the costs](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=191#L177)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=191#L165)

### L197 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs

Suppose the starting point lifts $p^e y_i(c)$ and the new one should lift $p^{e'}y_i(c)$. First multiply by $p^{e'-e-\operatorname{cost}(I)}$, then apply the composite map $A$. The cost condition gives the required quotient image and preserves the original point exponents. The step conditions give the new difference depths. The improved-exponent lemma then raises the exponents of the point itself to those implied by its old exponents and new difference depths. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=206#L193)

### L208 Lift.KummerChart.PairingSide.smul_sub_mem_kerWithExponents

The quotient image of the lift $x$ is a fixed constant, so $gx-x$ maps to zero. Since $x$ is in the local lattice, division of $gx-x$ by $\delta$ stays in the period module. The factor $\delta$ is a filtration unit at every $E_a$, so the quotient has the existing difference exponents. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=211#L208)

### L213 Lift.KummerChart.PairingSide.sub_mem_kerWithExponents_of_pointsOver

Both points lift the same $p^e y_i(c)$, so their difference projects to zero. Both points satisfy the componentwise minimum of their exponents. Closure of the filtration under subtraction gives those exponents for the difference. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=216#L213)

### L218 Lift.KummerChart.PairingSide.phi_pow_smul_mem_pointsOver

Apply $\varphi^l$ to the lift at letter $i_{-l}$. Its quotient image is the same constant at $i$, and the exponents shift with $0$ at the first $l$ levels. For a Galois difference, divide $(g-1)x$ by $\delta$, apply $\varphi^l$, and then multiply by $\varphi^l(\delta)$. When $a<l$, divisibility $E_a\mid\varphi^l(\tau)$ raises the new zero exponent by at least one. At $a\ge l$ the shifted original depth is preserved. Hence the shift pads the difference exponents with $1$ in the first $l$ levels. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=227#L218)

### L229 Lift.KummerChart.PairingSide.wittPairing_constantAt_and_thirdPairing

Scalar multiplication by the letter constant $y_i(1)$ in the third side's trivial quotient sends $w$ to the projection of $w$ to letter $i$. On pure tensors, the third side's integral pairing of $(\lambda,o)$ with $w\otimes y$ is $(p^m\lambda+o\psi)(w\otimes y)$. Apply $O\to\mathbb Z_p$ and reduce modulo $p^m$. The first term vanishes, and the second gives the $P$ pairing scaled by the quotient image $o$. Both formulas extend from pure tensors. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=237#L229) · [The integral pairing of the third side](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l81-liftpairingthirdpairing "Starts at the first subsection for these definitions or lemmas")

### L244 Lift.KummerChart.PairingSide.SidePairing.isSafe_of_exponents

Let $w,y$ lie in the two kernels with exponents $o,o'$. Take a third-side lift at $i_{-l}$ whose quotient image is $p^\kappa$ times the constant, and transport it to $i$ by $\varphi^l$. Write its shifted exponent as $Z_a(t)$, which is antitone in $t$. Suppose each pair of allowed jumps $u,u'$ satisfies $o(a,u)+o'(a,u')+Z_a(-u-u'-1)>0$. For type $v$ of the tensor lattice use exponent $1-Z_a(-v-1)$. When $u+u'\le v$, antitonicity gives

$$
1-Z_a(-v-1)\le 1-Z_a(-u-u'-1)\le o(a,u)+o'(a,u').
$$

Addition of exponents gives this condition on the tensor point. Now apply the integral third-side pairing, whose target is the Tate lattice with jump $-1$. Whenever $t+v\le-1$, the sum satisfies $Z_a(t)+1-Z_a(-v-1)\ge1$. This gives the level-zero standard exponent $1$ for the integral pairing value at every level. [Lean source · Add exponents for the two pairings](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=259#L239)

Multiplying by $\tau$ puts this value in the integral Tate lattice. Multiplication by $z$ then puts it in the small-quantity submodule, since $z$ is the Teichmüller lift of a tilt element of positive valuation. The third-side pairing identity modulo $p^m$ identifies the result with $p^\kappa\delta$ times the original pairing. By bilinearity, placing $\delta$ in either input gives a safe pairing. [Lean source · Integrality and the small-quantity condition](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=256#L248)

### L265 Lift.KummerChart.PairingSide.SidePairing.isSafe_smul_sub

For a lift $x$ on the first side, $(g-1)x/\delta$ lies in its kernel with the prescribed exponents. If $y$ belongs to the second kernel, so does $gy$, since the action preserves both exponents and the zero quotient image. Apply the preceding result to these two kernel vectors and multiply the first input by $\delta$ again. This makes $((g-1)x,gy)$ safe. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=267#L262)

### L273 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_points_at_cuts

Let $\ell_i$ be the least positive step count from $i$ back to a cut. For a predicate $R$, put $d_R(i)=0$ if $i$ is a cut satisfying $R$, and use $\ell_i$ otherwise. Transport each local point from its specified cut to letter $i$ and sum

$$
U_R(x)=\sum_i\varphi^{d_R(i)}x_{i_{-d_R(i)}}.
$$

Put $X=U_\top(x)$, $X'=U_\top(x')$, and $W=U_Q(x)$, where $Q$ selects the cuts at which the first side supplies the deeper point. Each term lifts the scaled constant for its letter. Since the letter projectors sum to the identity, $X,W,X'$ lift the global constants $p^e(1\otimes c),p^e(1\otimes c),p^{e'}(1\otimes c')$, respectively. Nearest-cut distances satisfy $d_\bot(i)=d_\top(\sigma^{-1}i)+1$. Reindexing the sum gives $\varphi U_\top=U_\bot$. [Lean source · Construct the three global lifts](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=296#L269)

Letter orthogonality reduces the four safety conditions to one letter at a time. A difference of points satisfies the minimum of their exponents, and a Galois difference can be divided by $\delta$. Apply the positive exponent sum criterion. In the newly padded levels, Galois differences have exponent $1$ and points have exponent $0$. In the remaining levels use the exponent sum at the source cut. The four applications are as follows. [Lean source · Apply safety one letter at a time](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=306#L297)

1. For $((g-1)X,g(h-1)X')$, use the first exponent inequality for both sides at the same source cut.
2. For $(W-X,(g-1)X')$, only cuts at which the second side supplies the deep point can contribute. Its stronger inequality controls the minimum between the current and transported point exponents on the first side.
3. For $((g-1)W,g(\varphi X'-X'))$, only cuts can contribute. Use the stronger inequality if the first side supplies the deep point. Otherwise the second side's current point satisfies $\operatorname{std}_{\ell_i}$. Its minimum with the transported point still satisfies the bound needed for the first inequality at the preceding cut.
4. For $(\varphi X-W,(g-1)\varphi X')$, only cuts at which the first side supplies the deep point can contribute. The first side's current point satisfies $\operatorname{std}_{\ell_i}$, so the first inequality for the second side at the preceding cut suffices.

Sum the safe pairings over letters and apply the corrected-cochain lemma. The scaled cup product is a coboundary for every exponent $E\ge e+e'+\kappa$. [Lean source · The four comparisons at the cuts](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=309#L297) · [Proof of the corrected cochain](/proof/notes?file=src%2FNew%2FLift%2FCupProductBound.lean#l83-liftpairingscaledcupboundsof_issafe)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=309#L273)

### L317 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_noMultipleNear

Suppose all steps to be raised occur at $E$ and have depths at distance at most $n$ from $0,\pm b$. Use these windows to bound the step set. They contain no nonzero multiple of $p$, so every step costs $d$. Each pair of windows has at most $4n+2$ entries, making the total cost at most $(8n+4)d$. Thus scaling the quotient image from $p^\kappa y_i(c)$ to $p^{\kappa+(8n+4)d}y_i(c)$ realizes the target difference depth and the corresponding improved exponents of the point. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=323#L314)

### L331 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_killsCokernel

Suppose $p^\kappa E^a$ kills the cokernels on all three sides, the distant windows have opposite signs on the paired sides, and the windows of radius $6(a+\eta+W)$ contain no nonzero multiple of $p$. Starting with the lifts from the cokernel criterion, put $q=2a+\eta$. Raise the paired difference exponents at $E$ from $-a-u$ to $q-u$, retaining $-u$ at higher levels. Since $u$ lies in the specified jump windows, all needed depths lie in the integer windows above. This gives scaling at most $\kappa+(48(a+\eta+W)+4)d$ on each paired side. Keep the original lift on the third side, with exponent $-a-u$ at $E$ and $-u$ at higher levels. [Lean source · Choose depths of the lifts](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=348#L325)

If neither side has jumps in $[-a,0)$, the improved point exponents at $E$ are at least $-u$. For $u<-a$ the original exponent is positive and gives the new depth $q-u$. For $u\ge0$ use $\min(0,q-u)\ge-u$. Use every letter as a cut, with the side whose distant window is negative providing the deeper point. Its point exponent at $E$ is at least $0$, and the negative jumps of the other side are bounded below by $-\eta$. At $E$ the first exponent sum is at least $q-a+1$. Taking the minimum between the two point exponents can cost at most another $\eta$, leaving it positive. At higher levels the third-side exponent $u+v+1$ added to $-u,-v$ gives margin $1$. [Lean source · The case with no small negative jump](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=350#L337)

Suppose the chart is unramified with $p\ge5$, $\eta\ge1$, and all jumps of the second side in $[-\eta,0]$. Use that side's cokernel bound of exponent zero to make a deep lift at the preceding letter, then shift once by Frobenius. The depth padded at $E$ is $1$. Raise it further to $q-v$ while retaining the transported depth $q-v$ at $E_1$. These steps in the unramified windows cost zero, and the second side always supplies the deeper point. If the first side's distant window is positive, its negative jumps are bounded below by $-\eta$. Use the third-side point at the current cut, giving at least $q-a-\eta+1$ in the exponent sum at $E$. If the first side's distant window is negative, transport the third-side point from the preceding cut. Its exponent at $E$ is zero and the first side has nonnegative point exponent there, so the sum is at least $q-v>0$. At $E_1$ the retained depth $q-v$ of the second side absorbs the transported third side's loss of $a$ and the loss from the low window. Higher levels have margin $1$. Both cases meet the cut criterion, so if $H\ge3(\kappa+(48(a+\eta+W)+4)d)$, the cup product scaled by $p^H$ is a coboundary. [Lean source · The unramified case and the final bound](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=350#L341)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=350#L331)

### L359 Lift.KummerChart.JumpLattice.raiseExponent

Raise the single entry $(a,u)$ of the exponent family $o$ by $1$ and keep the other entries. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=359#L358)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=361#L359)

### L366 Lift.KummerChart.JumpLattice.exists_comb_of_jumpMultiplicity_le

Suppose the chart is unramified, type $u$ has multiplicity at most $n$, and each lower allowed type $v<u$ has strictly greater exponent at level $b$ than $o(b,u)$. Take $fn+1$ local points $x_l$ of the same letter and exponents. Modulo lower types the equivariant forms of type $u$ are generated by at most $n$ forms $\nu_j$. Divide each $V_b(\nu_j,x_l)$ by $t^{o(b,u)}$ and take its residue. These residues form a matrix with indices $l,j$. Lower types contribute zero to this leading term. [Lean source · Form the matrix of leading terms](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=376#L362) · [Multiplicity bound for the space of forms of a given type](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean#l157-liftkummerchartjumplatticeexists_span_formsoftype_mod_pred)

Choose Auerbach coordinates in the column space of this matrix. Each row of leading terms is then an integral combination of at most $n$ selected rows. Lift the coefficients to the Witt ring and apply $\varphi^b$ to match the evaluation at level $b$. Apply the coordinate retraction to write each $x_l$ as a remainder with the specified exponent raised by one plus a combination of the selected points. In the unramified chart, expand each coefficient at $E$ as $w_{lj}+Ey_{lj}$ with $w_{lj}\in W(\mathbb F_{p^f})$. The terms divisible by $E$ have all their exponents at $E$ raised by one. [Lean source · Integral coefficients and the coordinate retraction](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=382#L375) · [Lean source · Eliminate the leading terms](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=404#L393)

The rows $(w_{lj})_j$ of remaining coefficients lie in a $\mathbb Z_p$-module of rank at most $fn$. The $fn+1$ rows satisfy a nonzero integral linear relation. Divide by a nonzero coefficient of least valuation to make its coefficient $1$ while keeping all coefficients integral. Use the relation to combine the $x_l$. All Witt constant coefficients cancel, leaving a vector in the sum of the two submodules with raised exponents. [Lean source · Normalize the linear relation](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=396#L383)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=404#L366)

### L417 Lift.KummerChart.JumpLattice.shiftedStd

To the standard exponents of level $l$ add $o(u)$ at $E$ alone, depending on the jump $u$. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=417#L415)

### L421 Lift.KummerChart.JumpLattice.constantsModE

In the standard local lattice at letter $i$ and level $l$, take points whose Galois differences have an extra $A$ levels of depth at $E$ and the standard exponents at higher levels. Intersecting the local lattice with this difference condition gives a $\mathbb Z_p$-submodule. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=422#L419)

### L430 Lift.KummerChart.JumpLattice.coeff_mem_constantsModE

Suppose $l>0$ and write the chart coefficients as $s=w(s)+Et(s)$ with $w(s)\in W(\mathbb F_{p^f})$. Suppose $v_j,c$ belong to the submodule with difference depth $A$, and

$$
\sum_j s_j v_j-f(E)c
$$

has additional exponent $o(u)\le A$ at $E$. Split it into the constant term $D_0=\sum_j w(s_j)v_j-f_0 c$ and $E$ times the shifted expression. Since $l>0$, the second part has depth at least $1$ at $E$, so $D_0$ has depth at least $\min(1,o(u))$. The chart group fixes the Witt constants, so $D_0$ stays in the standard local lattice with difference depth $A$. If $o(u)>0$, the improved-exponent lemma raises its point depth to $A$. In the other case the standard local lattice condition supplies depth $0$. [Lean source · Extract the constant coefficient](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=445#L426)

Since $o(u)\le A$, first subtract $D_0$ and then divide by $E$. The remaining expression has additional exponent $o(u)-1$. This replaces $s_j$ by $t(s_j)$ and replaces $f$ by the polynomial obtained by removing the constant term and dividing by $X$. After $n$ induction steps the expression with difference depth $A$ is

$$
D_n=\sum_j w(t^{\,n}(s_j))v_j-f_n c.
$$

Its point exponent at $E$ is at least $A$ when $o(u)>n$ and at least $0$ otherwise. [Lean source · Induct by dividing by $E$](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=448#L434)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=448#L430)

### L453 Lift.KummerChart.JumpLattice.letterProj_mem_constantsModE

Let $l>0$ and suppose $x\in\varphi^l M$ is a point with values in the value field and every equivariant form has Galois differences of depth $A$ at $E$. Its letter projection lies in the local lattice of level $l$ for that letter. Composing a form with the projector preserves equivariance, so the projection inherits depth $A$ at $E$. The difference exponents at other levels follow from stability of the standard exponents. [Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=458#L450)

### L463 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap

Suppose the chart is unramified, $l>0$, $E^s$ kills the cokernel at the current letter, and $p^\kappa$ kills it $l$ letters earlier. At the current letter and each intermediate letter the allowed jumps are at most $g$. Choose a lift $y$ with exponent $-u-s$ at $E$ and $-u$ elsewhere. Define

$$
f(T)=T^s\prod_{j=0}^{l-1}\big((T-p)^{p^j}+p\big)^g,\qquad
N=s+g\sum_{j=0}^{l-1}p^j.
$$

Since $E=z+p$, we have $f(E)=E^s\prod_{j<l}E_j^g$. The polynomial $f$ is monic of degree $N$. Multiplying $y$ by $f(E)$ makes the first $l$ levels of exponents $g-u\ge0$ and keeps $-u$ at higher levels. This gives a point of $\varphi^l M$. [Lean source · Construct a polynomial clearing the first levels](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=476#L460)

Assume $N<A$, $3e\le p^l$, and $eA\le p^l\delta_0$. The frame theorem gives $p^{4\delta_0}f(E)y=\sum_j s_j v_j$ with differences of $v_j$ at $E$ of depth $A$. Project to the current letter and take the coefficient at degree $N$ in $E$. The coefficient lemma gives $d=\sum_j w(t^{\,N}(s_j))v_j$. Its point exponent at $E$ is at least $A$ when $g-u>N$, and at least $0$ otherwise. In the latter case we have $-u-N\le-g\le0$. Thus the exponent is at least $\min(A,-u-N)$ and the difference depth stays $A$. [Lean source · Use the frame theorem and extract the coefficient](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=482#L475)

Also take the degree-$N$ coefficient of the quotient images. Since $f$ is monic, $q(d)-p^{4\delta_0}y_i(c)$ has depth $A$ at $E$. Divide by $E^A$ to get a point of the trivial quotient with the standard exponents at level $l$. The annihilator from the earlier letter, transported by Frobenius, gives a lift $v$ at the same level with

$$
q(v)=p^\kappa E^{-A}\big(q(d)-p^{4\delta_0}y_i(c)\big).
$$

Then $p^\kappa d-E^A v$ has quotient image exactly $p^{\kappa+4\delta_0}y_i(c)$. The correction $E^A v$ and its differences have depth at least $A$ at $E$, so subtraction preserves the required point exponents, difference depth, and standard exponents at higher levels. [Lean source · Correct the quotient image of the lift](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=496#L483)

[Lean source](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=496#L463)
