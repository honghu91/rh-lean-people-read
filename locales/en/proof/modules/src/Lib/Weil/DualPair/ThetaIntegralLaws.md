# Local slices in the mixed model and theta integrals

### L16 realSlice

Let $D:X\supset W_1$ be an adapted splitting. For an adelic matrix $x$, vectorize it and take the components at the archimedean places. Use these as the real parameters of the mixed model and take the slice of the real Fock datum. This gives the real Fock datum for the pair of the remaining space with $V$. The slice is a continuous linear map. [Lean source · Taking the archimedean components of $x$ as slice coordinates](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=19#L14)

### L24 lineTermReal

Split off an isotropic line from each of the original spaces. Choose the associated adapted mixed model from the line-term expansion. For the given values $a_v\in\mathbb C$ at the archimedean places, set the last slice coordinate to $a_v$ and the other coordinates to zero. Slicing the real Fock data there gives the continuous linear map that forms the real part of the line term. [Line-term expansion in the two mixed models](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l194-tsum_lineterm) · [Lean source · Restricting the slice to the line-term coordinates](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=28#L21)

### L37 atPlaces_star

A finite unitary matrix for the standard form satisfies $g^{-1}=g^*$. Taking entrywise conjugation, evaluating at the places in $P$, and then transposing gives the same result as evaluating $g^{-1}$ at $P$. Without conjugation, entrywise evaluation gives the local matrix of $g$ by definition. [Lean source · Evaluating $g^*=g^{-1}$ entry by entry](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=39#L36)

### L42 ReadsAt.isSchwartzBruhat

Let the continuous map $\pi$ read the finite adelic components in $A$, with continuous section $\sigma$ satisfying $\sigma\pi(x)=1_Ax$. The local Schwartz–Bruhat function $\phi$ remains locally constant after pullback along entrywise $\pi$. The resulting function depends only on the components in $A$. Vectorize the compact support of $\phi$ and send it into the adeles by $\sigma$. The resulting compact set is supported in $A$. It contains the $A$-component of every point where the pullback is nonzero, which is the Schwartz–Bruhat condition relative to $A$. [Definition of reading local components and its section](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean#l44-readsat) · [Lean source · Using the continuous section to bound support by a compact set](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=45#L41)

### L49 thetaLarge

Form the Weil vector from the real datum $v$, the local function $\Phi$ at the specified ramified places, and the vacuum at the other finite places. Use $\nu^{-1}\upsilon_{U(1)}^{\lfloor n/2\rfloor}$ as both splitting characters, where $n=\dim S$, and integrate the theta kernel over $[U(T)]$. [Lean source · Splitting characters and local datum](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=50#L47)

### L54 IsTargetBounded

The datum is uniformly bounded in the target variable if there is a constant $C$ and exponent $B$ such that

$$
|\theta_{\alpha,\beta}^{S,T}(f)(g,h)|\le C\,\operatorname{ht}_S(g)^B
$$

for all splitting characters $\alpha,\beta$ and all group variables $g,h$ on the two sides, for the given $f$. [Lean source · Quantifiers in the height-power bound](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=54#L52)

### L56 exists_linear_thetaIntegral

The integrable functions on $[U(T)]$ form a complex vector subspace, and integration is linear there. Choose an algebraic complement and extend integration to all functions by setting it to zero on the complement. For each $g$, compose the linear map $f\mapsto[h\mapsto\theta_{\alpha,\beta}^{S,T}(f)(g,h)]$ with this extension. Taking these values at all $g$ gives an operator linear in $f$.

If $f$ is uniformly bounded in the target variable, then for fixed $g$ the integrand is bounded by the constant $C\,\operatorname{ht}_S(g)^B$. The kernel is measurable and the quotient measure finite, so the integrand is integrable. The extension agrees with the original integral there, giving a linear operator that equals the theta integral on these $f$. [Finite measure of the unitary quotient](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l129-spaceisfinitemeasure_quotmeasure) · [Lean source · Extending integration and verifying agreement on target-bounded data](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=60#L56)

### L62 Nontriviality of the product of local fields at the ramified places

Choose a place in the nonempty set of ramified places. Its local field has distinct elements $0$ and $1$, so the zero and identity of the product are distinct. [Lean source · Nontriviality from one factor](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source#L62)

### L66 ReadsAt.pairWeil_localDatum_of_mem_Kf

Suppose $g,h$ belong to their respective standard finite compact groups. The finite vacuum and the real vector are fixed. The local factor is pulled back under $x\mapsto h^{-1}xg$. As the local function reads only the components in $A$, entrywise application of $\pi$ gives $\phi(\pi(h^{-1})\,\cdot\,\pi(g))$. The splitting characters of the pair contribute the additional scalar $\alpha(\det h)\beta(\det g)^{-1}$. This gives the asserted identity of local data. [Action of the finite compact group on the local function](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l101-pairweil_name_of_mem) · [Lean source · Local function, vacuum, and determinant characters](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=69#L66)

### L71 thetaIntegral_pairWeil

Write $p=(p_S,p_T)$. The representation law makes the theta kernel of $\omega(p)f$ at $(g,h)$ equal to the kernel of $f$ at $(gp_S,hp_T)$. Apply the equivariance formula for theta lifts with the constant function $1$. Right invariance of quotient measure removes the translation in $h$, so

$$
I(\omega(p)f)(g)=I(f)(gp_S).
$$

[Equivariance of theta lifts](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l73-thetakernellift_equivariant) · [Lean source · Substituting the constant function in the lift formula](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=73#L71)

### L75 IsTargetBounded.isAutFunction_thetaIntegral

Suppose $f$ is uniformly bounded in the target variable. On each compact subset of $U(S)$, the compact-set height estimate bounds $\operatorname{ht}_S(g)^B$ uniformly. The kernel is thus dominated by a constant integrable for the finite quotient measure. The kernel is continuous in $g$, so dominated convergence gives continuity of the theta integral on each compact subset. The group topology is determined by these compact subsets, giving continuity on the whole group. The kernel is pointwise invariant under rational left translations, and integration preserves that invariance. [Height-power estimate on compact sets](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l41-spaceexists_mul_height_pow_le) · [Rational invariance of the theta kernel](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l45-thetakerneltheta_rat_mul) · [Lean source · Dominated convergence on compact sets and rational invariance](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=79#L75)

### L81 ReadsAt.isTargetBounded

Let the real vector $v$ have finite weighted norms of every order and let the local function $\phi$ be supported on matrices whose transpose has a left inverse. After pullback to the components in $A$, the matrices read there still satisfy this rank condition. Apply theta decay for full-rank local data at target decay exponent $0$. It gives the upper bound $C\,\mathrm{mom}_M(v)\operatorname{ht}_S(g)^B$, where $\mathrm{mom}_M(v)$ is finite. Changing the splitting characters changes the kernel by a scalar of modulus one, so the same bound works for all characters. [Theta decay for full-rank local data](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l141-pairtheta_decay_of_onto) · [Lean source · Taking target decay exponent zero and removing the character phases](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=84#L81)
