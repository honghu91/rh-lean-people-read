# Fontaine regularity, the linear Weil action, and duality

### L28 eventually_tensorAction_eq

Apply Finsupp.induction_linear to the finitely supported coefficient vector $a$. The zero case is immediate. For a sum, intersect the two eventual conditions. For one coordinate, the corresponding $x_i$ is fixed, so semilinearity of the tensor action leaves only the action on the coefficient. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=31#L28)

### L33 coefEnd_tmul

The operator coefEnd is multiplication by $a$ on $T$ after base change to $B_{\mathrm{cris}}$. The formula on a pure tensor is the defining rule of base change. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source#L33)

### L38 map_eq_zero_of_roots

Let $G$ generate the kernel ideal. Since $\phi(X)^n=1$, we have $G\mid X^n-1$. Thus $G$ is nonzero and separable, since $n>0$ in characteristic zero. The equality $\phi(Q)=0$ gives $G\mid Q$, so every root of $G$ is a root of $P$. If $P=0$ the result follows. Otherwise test divisibility by root multiplicities over the algebraically closed field. Every root of $G$ is simple, so $G\mid P$ and therefore $\phi(P)=0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=42#L38)

### L44 IsWeilPair.inv

The Weil condition for index zero means the residue-field action is the identity. This holds for the inverse action as well. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source#L44)

### L48 exists_retraction

Combine the $f_i$ into one map, which is injective by hypothesis. Flatness of $B_{\mathrm{cris}}$ over $\mathbf Z_p$ preserves injectivity after tensoring. The result has a linear left inverse over $\mathbf Q_p$. Restrict it to first tensor component $1$, then use liftBaseChange and piRightInv to define a $B_{\mathrm{cris}}$-linear map $\Psi$ from the product of the tensors. On $1\otimes x$, the left-inverse identity is that of the chosen linear left inverse. By linearity and generation by these tensors, the identity holds everywhere. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=52#L48)

### L61 fontaine_regularity

Restrict each coordinate of the cross-multiplication identity to a neighborhood of the identity in $G_p$. The Witt quotient lemma gives $p^n w_i=b c_i$ with $c_i$ coming from Witt vectors over a finite field. Since $p$ is a unit in the period ring, $b\mid w_i$. Take coordinate quotients, choosing zero in each zero coordinate. The quotient has finite support, giving $w=ba$. Substitute into the original cross-multiplication identity and cancel the nonzero factors $b$ and $g b$ coordinatewise. This gives $ga=a$ eventually along $F$. [Witt coefficients for a locally fixed quotient](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l87-bcrisexists_witt_ratio) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=66#L61)

### L71 le_of_fixed_mem_of_saturated

Apply the echelon elimination lemma. For its nonzero $v\in W$, assume every vector in the submodule with support contained in the support of $v$ is proportional to it. Choose $v_k\ne0$. Along $F$, eventually $gv\in W$. The action does not enlarge the support, so the proportionality condition gives $v_k gv=(gv_k)v$. Fontaine regularity writes $v=v_k u$ with $u$ eventually fixed along $F$. Saturation puts $u\in W$, and the hypothesis then puts $u\in W'$. Canceling $v_k$ shows $u_k=1$ and that the support of $u$ is contained in that of $v$. This supplies the vector required by elimination, giving $W\subseteq W'$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=75#L71)

### L80 IsAdmissible.exists_basis

Take a maximal linearly independent family of fixed vectors. For a fixed vector $y$ outside the family, maximality gives $by=\sum_i w_i x_i$ with $b\ne0$. Apply the action along $F$ and compare coefficients in the independent family to obtain $b\,g w=(g b)w$. Regularity gives $w=ba$. The tensor module is obtained by base change from a $\mathbf Q_p$-vector space, so it is torsion-free over $B_{\mathrm{cris}}$ and one can cancel $b$. Thus $y$ lies in the span. Admissibility says all fixed vectors span the entire space, so the family is a basis. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=87#L80)

### L91 IsAdmissible.of_retraction

Choose a fixed-vector basis for each target by exists_basis. Taking coordinates for the joint map gives an injection $\Theta$. There are finitely many components, so their equivariance and coefficient action identities hold simultaneously eventually along $F$. This gives $\Theta(gx)=g\Theta(x)$ along $F$. The left inverse identifies the image of $\Theta$ with the kernel of a linear map to a torsion-free module over the period domain. Hence the image is saturated. Equivariance makes it stable along $F$. Injectivity reflects fixed vectors in the image back to fixed vectors of the source. Apply le_of_fixed_mem_of_saturated and pull back along $\Theta$ to conclude that the source is spanned by fixed vectors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=100#L91)

### L107 IsAdmissible.of_jointly_injective

By exists_retraction the joint map has a linear left inverse after base change. The identity tensorAction_periodTensorMap transfers equivariance of each $f_i$ to the base change. Apply IsAdmissible.of_retraction. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=108#L107)

### L118 IsWeilPair.smul_eq_of_fixed_nearOne

Apply exists_witt_ratio to $b/1$ to see that $p^nb$ comes from a Witt vector over a finite field. The operator $\varphi^m\operatorname{toGp}(s)$ takes this vector to another in the same Witt ring. The Weil pair condition makes their reductions agree. By wittFq_map_residue_injective the two Witt vectors are equal. The action fixes $p$, and $p$ is nonzero, so cancellation of $p^n$ shows it fixes $b$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=123#L118)

### L129 linearFrob_apply

Potential crystallinity gives a basis of fixed periods. Define a $B_{\mathrm{cris}}$-linear operator whose values on this basis are those of $\varphi^m\operatorname{toGp}(s)\otimes\rho(s)$. If $d$ is fixed near the identity, eventually_tensorAction_eq and independence of the basis give that its coordinates are fixed near the identity as well. By IsWeilPair.smul_eq_of_fixed_nearOne, the composite $\varphi^m\operatorname{toGp}(s)$ fixes these coordinates. Thus the specified linear operator agrees with the semilinear action on $d$. This witnesses the property in the choice defining linearFrob, so epsilon_spec gives the formula. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=134#L129)

### L138 linearFrob_mul

The fixed periods span, so compare the operators there. Applying the action of $(t,k)$ to a fixed period again gives a vector fixed near the identity, since conjugation $g\mapsto t^{-1}gt$ preserves the near-identity filter and the tensor action respects composition. We may therefore apply linearFrob_apply twice, obtaining the action for $(st,m+k)$. Multiplication of Weil pairs gives the condition for a final use of linearFrob_apply. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=144#L138)

### L146 linearFrob_pow

Induct on $n$. For $n=0$ the action on the fixed periods is the identity, so the operator is $1$. For the induction step use the power of a Weil pair and linearFrob_mul, together with $s^{n+1}=s^ns$ and $(n+1)m=nm+m$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=148#L146)

### L153 baseChange_linearFrob

By potential crystallinity and span induction it suffices to check the near-identity fixed generators. Equivariance of $f$ near the identity makes the image after base change fixed there as well, so both sides admit linearFrob_apply. The resulting identity is the tensor form of equivariance of $f$ at $s$. Linearity extends it to the whole space. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=156#L153)

### L158 commute_coefEnd_linearFrob

Take $f$ to be multiplication by $a$ on $T$. It commutes with the representation action. Its base change is coefEnd, so baseChange_linearFrob gives commutation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=159#L158)

### L163 linearFrob_twist_cyclotomicGp

Take the period unit $u$ from exists_tate_twist_unit. Multiplication by $u$ sends the near-identity fixed periods of $\rho$ to those of $\sigma=\chi^{-d}\rho$. For a Weil pair $(s,m)$ the unit's transformation formula makes the combined action on the period multiplied by $u$ equal to the action for $\rho$ times $u p^{md}$. Apply linearFrob_apply and cancel $u$. The two linear operators differ by the factor $p^{md}$ on the fixed periods of $\rho$. These span, proving the operator equality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=167#L163)

### L175 IsKilledBy.of_jointly_injective

Restrict equivariance to nearOne and apply IsAdmissible.of_jointly_injective to obtain potential crystallinity. Use Horner induction on $Q$. By baseChange_linearFrob each base-changed $f_i$ intertwines the variable operator. The $\phi$-semilinearity sends each coefficient through $\phi$, checked on pure tensors and extended additively. Hence each image after applying $Q$ is the value of the action of $P$ on the corresponding target, which is zero. Joint injectivity from exists_retraction gives that the action of $Q$ is zero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=181#L175)

### L185 IsCrystalline.linearFrob_eq_one

Crystallinity says the vectors fixed by all of $\Gamma$ span. On them apply linearFrob_apply with $m=0$. The resulting action is that of $s$, hence the identity. Thus the linear operator is $1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=187#L185)

### L195 IsPotCrys.eventually_linearFrob_eq_one

Choose a finite $R$-basis of $T$ and express each $1\otimes e_i$ as a finite linear combination of near-identity fixed periods. Take a common identity neighborhood fixing all the periods used. For an element $g$ in this neighborhood satisfying the inertia condition, linearFrob_apply gives the identity on these periods. It thus fixes every $1\otimes e_i$. Commutation with coefEnd extends this to every $1\otimes t$, and generation by tensors makes the operator $1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=202#L195)

### L206 baseChangePairing_mem_fixedPeriods

Intersect the two eventual fixedness conditions. For each such $g$, baseChangePairing_map and equivariance of the pairing make the action on the paired value equal to the pairing of the transformed inputs, hence leave it fixed. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=208#L206)

### L212 IsAdmissible.of_bilinear

It suffices to put each $1\otimes t'$ in the span of fixed vectors. Surjectivity of the tensor linearization of the pairing expresses it as a finite sum of values on pure tensors. Each input tensor is in the span of the fixed periods. Bilinear expansion and baseChangePairing_mem_fixedPeriods make every term a scalar multiple of a fixed pairing value, giving the result. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=216#L212)

### L220 linearFrob_baseChangePairing

Potential crystallinity on both input sides reduces the bilinear identity to near-identity fixed generators in each input. The pairing value is also a fixed period, so linearFrob_apply works in all three places. What remains is equivariance of the pairing at $s$ and multiplicativity of the period-ring action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=223#L220)

### L234 IsAdmissible.of_pairing

Let $B$ be the pairing with scalars restricted to $\mathbf Z_p$. Choose a finite $R$-basis $e_i$ of $T$. If all $B(x,e_i)$ vanish for some $x$, the associated linear form vanishes, proving joint injectivity. By exists_retraction the maps have a left inverse $\Psi$ after base change. Express each $1\otimes e_i$ as a linear combination of periods $d_{ij}$ fixed along $F$. Pairing with $d_{ij}$ gives equivariant maps along $F$ to the period module for $\chi^c$, which is admissible. Recombine the resulting values using the coefficients of the original expansions and apply $\Psi$. This is a left inverse to the joint map, giving admissibility of $\sigma$ by IsAdmissible.of_retraction.

If $\operatorname{toGp}(s)$ is in inertia, $\chi^c$ is crystalline and its $\beta_{s,0}$ is the identity. Apply linearFrob_baseChangePairing to see that simultaneous action by $\beta_{s,0}$ on both inputs leaves the pairing unchanged. By linearFrob_mul and the zeroth power identity, $\beta_{s^{-1},0}$ for $\sigma$ is inverse to its $\beta_{s,0}$. Thus $\beta_{s^{-1},0}$ for $\sigma$ and $\beta_{s,0}$ for $\rho$ are adjoint for the pairing. Iteration transfers every operator power across the pairing. By $R$-bilinearity the coefficients move across as well, and coefficient actions commute with the operators. So the adjoint relation holds for any polynomial $Q$. If $Q$ kills the operator for $\rho$, its action on the other side pairs to zero with every $1\otimes e_i$. The joint injectivity with left inverse $\Psi$ shows that $Q$ kills the inverse inertia operator for $\sigma$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=254#L234)
