# The Siegel–Weil formula in the convergent range

Uniform bounds for the theta integrand and the zero terms control convergence. The Hecke maximum principle yields the identity. [Scaling bounds for theta and the zero terms](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l126-theta_normalisedtorus_le) · [Summable bound for the zero terms](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l135-exists_summable_zeroterm_bound) · [Hecke maximum principle](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l19-eq_zero_of_le_tsum_zeroterm)

Right translation in the quotient integral for the Weil action gives the $U(T)$ invariance needed for the error functional. [Equivariance of the theta integral](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean#l71-thetaintegral_pairweil)

### L20 siegel_weil

Let $E$ be a CM field equipped with Weil data. Let $S$ be split into $p$ hyperbolic planes, and let $T$ have rank $m$ with $m>2p$. Write $\omega$ for the Weil action of the pair, $\theta$ for the functional summing over rational points, $dh$ for quotient measure on $[U(T)]$, and $v_T=\operatorname{vol}([U(T)])$. For each Lagrangian $L$ in $S$, let $\operatorname{ev}_L$ be the zero-term functional along $L$. We show that their operator norms are summable and that for every data vector $f$ the integrand on the left below is integrable and satisfies the identity

$$
\int_{[U(T)]}\theta(\omega(1,h)f)\,dh
=v_T\sum_L\operatorname{ev}_L(f).
$$

[Lean source · Convergence assumptions and conclusion](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=24#L15)

**Establish integrability and summability.** Fix a complete splitting $P$ with dual frames $l,k$. For $x\in\mathbb N^p$ let $a_x$ be the Levi element that dilates the $k$ frame diagonally by $2_\infty^{x_i}$, where $2_\infty$ equals $2$ at archimedean places and $1$ at finite places. Write $d$ for the number of archimedean places and put

$$
A_x=2^{-dm\sum_i x_i}\omega(a_x,1).
$$

Use two uniform bounds. On $[U(T)]$ there is an integrable function $N$ with $|\theta(\omega(1,h)A_x f)|\le N(h)\|f\|$. On the Lagrangians there is a summable function $c$ with $\|\operatorname{ev}_L\circ A_x\|\le c(L)$. Taking $x=0$ makes the theta integrand integrable and the operator norms of the zero terms summable. The difference defines the continuous linear functional

$$
\ell_S(f)=v_T\sum_L\operatorname{ev}_L(f)-\int_{[U(T)]}\theta(\omega(1,h)f)\,dh .
$$

Right translation in the quotient integral accounts for the action of $U(T)$. The zero term along $L$ is also invariant under this action, so $\ell_S$ is invariant under $U(T)(\mathbb A_E)$. [Uniform integrable bound for theta](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l118-normalisedtorus "Starts at the first subsection for these definitions or lemmas") · [Uniform summable bound for the zero terms](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l135-exists_summable_zeroterm_bound) · [Lean source · Definition of the error functional](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=35#L25) · [Lean source · Invariance under $U(T)$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=93#L92)

**Use the lower-rank formula for zero terms containing a fixed line.** Induct strongly on $\dim S$. When $\dim S=0$, the unique zero term equals the constant theta value, giving the identity. Fix the line $k_iE$ of index $i$ and split off its hyperbolic plane. Denote the complement by $S_i$ and the corresponding zero-term operator by $\rho_i$. The Lagrangians containing $k_iE$ correspond exactly to the Lagrangians of $S_i$. Under the correspondence, take $\rho_i$ first and then the zero term in the complement. Since $\dim S_i=2p-2<m$, apply the induction hypothesis to $\rho_i A_x f$. This replaces that part of the sum by the theta integral for $S_i$ and gives

$$
\ell_S(A_x f)=
v_T\!\sum_{L\nsupseteq k_iE}\operatorname{ev}_L(A_x f)
+\int_{[U(T)]}
\left[\theta_{S_i}\bigl(\omega_{S_i}(1,h)\rho_i A_x f\bigr)
-\theta_S\bigl(\omega(1,h)A_x f\bigr)\right]dh .
$$

[Zero-term correspondence for Lagrangians containing a fixed isotropic subspace](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l98-exists_lagrangian_equiv_containing) · [Lean source · Base case and induction decomposition](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=51#L36)

**Bound the zero terms for Lagrangians omitting $k_iE$.** Take a frame $k'$ for such an $L$. Since $L\cap k_iE=0$, choose a linear map $Z$ with $Zk'=1$ and $Zk_i=0$. Replacing $x_i$ by zero therefore leaves $Zk\,\operatorname{diag}(2_\infty^{x_j})$ unchanged. The local estimate for the zero term bounds its modulus by $R_L\|f\|2^{-dm x_i}$. For $f$ in a compact set $C$, each term tends to zero as $x_i\to\infty$, uniformly in the remaining coordinates. The subseries is dominated by the summable bound $c(L)\sup_{f\in C}\|f\|$, so it tends to zero uniformly as well. [Only the normalization factor remains under dilation preserving the projected frame](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l174-exists_zeroterm_normalisedtorus_le) · [Lean source · Summable bound and termwise decay](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=91#L65)

**Bound the difference of theta integrals.** The operator $\rho_i$ averages over the additive quotient along the split hyperbolic direction. The original theta value is the value at translation parameter zero. The Levi action formula moves the displacement onto the data vector as a Heisenberg translation with factor $(2_\infty^{x_i})^{-1}$. For fixed $h$, use the coordinate map $B_h$ for the translation and a compact set $\Omega$ covering the additive quotient. Define

$$
W(a,h)=\sup_{b\in\Omega,\ f\in C}
\|\varrho(B_h(ab))f-f\| .
$$

Continuity and compactness give $W(a,h)\to0$ as $a\to0$. Unitarity gives $W(a,h)\le2\sup_C\|f\|$, so dominated convergence gives $\int N(h)W(a,h)\,dh\to0$. For a given error tolerance, first choose a positive integer $M$ whose finite adelic components satisfy the required neighbourhood condition at zero. Multiplication by $M$ is an automorphism of the additive quotient, so $M\Omega$ still covers it. Rational periodicity lets us use these representatives to compute the average. The parameter is then $a=M(2_\infty^{x_i})^{-1}$. Its finite components meet the chosen condition. Its archimedean components enter the required neighbourhood as $x_i$ grows. Apply the uniform theta estimate for each representative and integrate over the quotient and over $h$. The integral difference tends to zero uniformly. The estimate on the zero terms now gives $\ell_S(A_x f)\to0$ uniformly in $f\in C$ as any one fixed $x_i\to\infty$. [Quotient average defining the zero term along a frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l556-spacesplittingzeroterm "Starts at the first subsection for these definitions or lemmas") · [The Levi action on the coordinates](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi) · [Neighbourhoods of zero in the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l95-mem_nhds_zero_finadele_iff) · [Lean source · Uniform dominated convergence on compact sets](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=64#L52) · [Lean source · Rational periodicity and the Levi formula in the quotient average](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=80#L67)

**Turn cusp decay into a global bound.** The Siegel set decomposition writes $g=\gamma a_x\kappa$ with rational $\gamma$ and $\kappa$ in a fixed compact set. Rational unitary elements preserve $\theta$ and permute all zero terms, so the error is independent of the factor $\gamma$. The standard zero term of the vacuum vector $v$ is nonzero at every $\kappa$. Consequently the set

$$
\left\{\frac{\omega(\kappa,1)f}
{|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(\kappa,1)v)|}:\kappa\in\Omega_0\right\}
$$

is compact. Apply uniform convergence to this set. If some $x_i$ exceeds its threshold, the resulting bound is

$$
|\ell_S(\omega(a_x\kappa,1)f)|
\le 2^{dm\sum_i x_i}
|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(\kappa,1)v)|.
$$

By the Levi transformation law for the zero terms, the right-hand side is the modulus of the standard vacuum zero term at $a_x\kappa$. Restoring $\gamma$ makes it the modulus of one of the vacuum zero terms at $g$, which is bounded by the sum of all their moduli. If every $x_i$ lies in its finite range, then $a_x\kappa$ lies in a finite union of compact sets and the error is uniformly bounded. Together, for each $f$ the two cases bound the following expression from above as $g$ varies

$$
|\ell_S(\omega(g,1)f)|-\sum_L|\operatorname{ev}_L(\omega(g,1)v)|.
$$

Apply the Hecke maximum principle for the Siegel sets. Its hypotheses are $U(T)$ invariance, absolute convergence of the zero terms, and the upper bound just proved. It gives $\ell_S=0$ and completes the induction. [Siegel set decomposition](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l102-exists_siegel_set) · [Nonvanishing of the vacuum zero term and its Levi scaling](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l150-norm_zeroterm_parabolic_mul "Starts at the first subsection for these definitions or lemmas") · [Hecke maximum principle](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l19-eq_zero_of_le_tsum_zeroterm) · [Lean source · Bound beyond the thresholds and on the compact remainder](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=109#L92)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=109#L20)
