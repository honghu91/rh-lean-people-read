# Integrality of neighboring lattices, split-level translations, and paired evaluation

Write $\mathcal O=\widehat{\mathcal O}_E$, with star for conjugate transpose and bar for CM conjugation. A weighted translate satisfies $v_w(d_i x_i)\le1$ at each finite place $w\nmid n$. The aim is to express the finite constant term as a sum of translated neighboring-lattice vacua, with bounds on the denominator-clearing integer and on the sum of absolute values of the coefficients under any automorphism of the complex field. [Definition of weighted translations](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l46-weightedtranslations) · [Definition of admissible evaluation](#l67-isadmissibleeval)

## Weighted translations and the odd-string lattice basis

### L20 selfOrConj

For an integral finite adele $\beta$, assign $\beta$ to the left indices and $\bar\beta$ to the right indices. This supplies conjugate integrality weights to the two sides. [Lean source · Assign a weight on each side of the direct sum](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=20#L18)

### L22 mulVec_mem_weightedTranslations

Let $M$ be integral and let $y$ belong to the weighted translation group with weights $d_i$. Fix target index $j$ and $w\nmid n$. In the expansion of $d'_j(w)(M^*y)_j(w)$ the $i$th term is $d'_j(w)\overline{M_{ij}}(w)y_i(w)$. If $M_{ij}(\bar w)=0$, this term vanishes. Otherwise the assumptions give $v_w(d'_j)=v_w(d_i)$, so its valuation is

$$
v_w(\overline{M_{ij}})\,v_w(d_i y_i)\le1 .
$$

Each term is integral, hence the sum is integral. Thus $M^*y$ belongs to the weighted translation group for $d'_j$. [Lean source · Match the weights of nonzero matrix entries and sum](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=26#L22)

### L28 star_mem_weightedTranslations

Let $x$ be an admissible translate for weight $d$ and take $c\in\mathcal O$. If $w\nmid n$, then $\bar w\nmid n$ since $n$ is a rational integer. The product $d_{f(i)}x_{f(i)}$ is integral at $\bar w$, so its conjugate is integral at $w$. Multiplication by $c$ preserves integrality, giving

$$
\overline{d_{f(i)}}\,c\,\overline{x_{f(i)}}=c\overline{d_{f(i)}x_{f(i)}}
$$

integral at $w$. This is the required weight condition after reindexing and conjugating. [Lean source · Conjugate, reindex, and multiply by an integral element](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=30#L28)

### L32 inv_xFin_mulVec_mem_of_spansLattice

Let the string length $q$ be odd. Let $e$ be the last coordinate of the degree-zero block and $z$ the unique middle string coordinate. Write $G$ for the graded lattice basis of $Y$. The other degree-zero columns are the standard ones. The column for $e$ is $e/\bar\pi+u z/(\bar\pi\pi)$, and each string column is its standard vector times $u$. The given vector $v$ has last coordinate $x_e$, middle coordinate $u(\pi^{-1}x_e+c)$, and all other string coordinates zero. Take the coefficient vector $\xi$ with ordinary degree-zero coefficients $x_i$, last coefficient $\bar\pi x_e$, and string coefficient $c$ only at the middle. The assumptions make every coefficient integral. [Graded lattice basis and change to the finite frame](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l16-gradedlatticebasis "Starts at the first subsection for these definitions or lemmas")

The last basis column contributes $x_e$ at the last coordinate and $u\pi^{-1}x_e$ in the middle. The middle column adds $u c$. Thus $v=G\xi$. The condition $\mathrm{SpansLattice}$ gives $x_f=Gk$ with $k$ and $k^{-1}$ integral. It follows that $x_f^{-1}v=k^{-1}\xi$ is integral. [Lean source · Verify the integral coefficient decomposition](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=42#L32)

## Neighboring lattices in the standard space

### L60 IsNeighbourVector

The two distinguished last coordinates of a neighboring vector $x$ may have denominators. All other coordinates are integral. Require every $\bar\pi x_i$ to be integral and require $\delta c=c$. After dividing by $\pi$, the last coordinates are congruent modulo integral finite adeles to $c$ and $\bar\epsilon c$, respectively, with $\epsilon$ the fixed element of norm minus one. [Lean source · The two congruences and the integrality conditions](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=62#L58)

### L67 IsAdmissibleEval

Require a common scalar $C$. For every $n$ coprime to $N$, applying $L$ to a weighted translate of the vacuum gives a finite combination of $C$ times the paired sums of translates. Both translates in each pair are integral away from $n$ after multiplication by $\bar\beta$. The denominator-clearing parameter is the natural cardinality of the corresponding matrix space modulo $(\beta)$. When the archimedean size condition is imposed, the sum of absolute values of coefficients is at most $1$ under every complex-field automorphism. [Lean source · The common scalar, paired translates, and quantified coefficient bounds](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=72#L64)

### L81 exists_isAdmissibleEval_std

Suppose $N=\pi\bar\pi$, with $\pi$ a uniformizer at each selected place of $P$ and a unit elsewhere. Write $\bar P$ for the conjugate set, $j$ for the idempotent of $P$, $p=\bar\pi$, and $c_0$ for the integral unit in Lean satisfying $c_0\bar c_0=-1$. Assume $\delta\bar\delta=1$ and that $\delta$ and $\kappa_i\in\{1,\delta\}$ are $1$ above $N$. The original weight $d_i$ is $\beta$ in the left block and $\bar\beta$ in the right, with $\beta$ a unit above $N$. Require $d_i\kappa_i,\bar\beta\kappa_i\in\mathcal O$. Write $e,e'$ for the final standard vectors of the two blocks. [Split-place hypotheses](#l60-isneighbourvector) · [Integral unit of norm minus one](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l186-star_normnegone_mul_self)

Let $\ell=c_0j$ and $\rho=e+\bar\ell e'$, and set

$$
A=j(\pi-1)+\bar j(p^{-1}-1),\qquad
\gamma=1+A\rho\rho^* .
$$

Because $j\bar j=0$, we have $\rho^*\rho=1$. The value of $1+A$ on $P,\bar P$ and elsewhere is respectively $\pi,p^{-1},1$, so $(1+A)(1+\bar A)=1$. Hence $\gamma^*\gamma=1$. The operator fixes the other standard columns and is the identity outside $P\cup\bar P$. For column $m$, set

$$
b_m=A\pi^{-1}\bigl(\ell\,1_{m=e'}+\bar j\,1_{m=e}\bigr).
$$

The element $b_m$ is supported in $P\cup\bar P$, hence $\delta b_m=b_m$. The ordinary rows of $\gamma$ are standard rows and $p\gamma=pI+(pA)\rho\rho^*$ is integral. The remaining two neighboring-lattice congruences are

$$
b_m-\pi^{-1}\gamma_{em}=-\vartheta\,1_{m=e},\qquad
\bar c_0 b_m-\pi^{-1}\gamma_{e'm}=-\vartheta\,1_{m=e'},\qquad
\vartheta=j+(1-j)\pi^{-1}\in\mathcal O .
$$

In the first congruence substitute $\gamma_{em}=(1+A)1_{m=e}+A\ell\,1_{m=e'}$. In the second use $\bar c_0\bar j=\bar\ell$ and $\bar c_0\ell=-j$. Both reduce by $\pi^{-1}(1+Aj)=\vartheta$. Thus $(b_m,\gamma_{\cdot m})$ is a neighboring vector of the required kind. The diagonal matrix $K=\operatorname{diag}(\kappa)$ is unitary and is the identity on the support of $\gamma$, so the two matrices commute. The desired unitary matrix is $(K\gamma)\otimes I$. [Lean source · Construct the rank-one change and verify the neighboring-lattice congruences](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=120#L85)

Compute the action of $\gamma\otimes I$ on the box indicator at $\bar P$. Put $\Gamma=\gamma\otimes I$, with $\mathrm{Box}_{\bar P}$ the set of vectors integral at each place in $\bar P$. For each residue family $r\in((\mathbb Z/N)^P)^{X'}$, let $R(r_i)$ be the representative of $r_i/N$ supported at $P$. Set $(n_r)_{\cdot i}=c_0\rho\,\overline{R(r_i)}$ and write $z=\Gamma x+n_r$. At $\bar P$ we have

$$
z_{ei}=p^{-1}x_{ei}+c_0\overline{R(r_i)},\qquad
z_{\cdot i}=x_{\cdot i}+\rho(z_{ei}-x_{ei}).
$$

At $P$, the identity is $c_0\overline{z_{ei}}=c_0\pi^{-1}\overline{x_{ei}}-R(r_i)$. The residue decomposition lemma gives integrality of $z_{ei}$ at $\bar P$ exactly when $N c_0\pi^{-1}\overline{x_{ei}}$ is integral at $P$ and $r_i$ is its unique residual class. Since $N/\pi=p$ is a unit at $P$, the first condition is integrality of $x_{ei}$ at $\bar P$. The second vector identity then gives integrality of $z$ precisely when $x$ is integral at $\bar P$ and $r$ has the specified unique value. Hence

$$
1_{\mathrm{Box}_{\bar P}}(\Gamma^{-1}z)
=\sum_r 1_{\mathrm{Box}_{\bar P}}(z+n_r).
$$

The Weil operator changes variables in the box function as above and contributes an input-independent scalar $C_\gamma$. Every $n_r$ is supported in $\bar P$ disjointly from its conjugate, so its normalized Heisenberg phase is $1$. On inputs projected to the vacuum at $\bar P$, the action of $\omega(\Gamma)$ is therefore $C_\gamma$ times the finite sum of these translations. [Residue decomposition at the split places](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l467-issplitlevelexists_sub_residueovern_mem_iff) · [Weil change of variables on a box function](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l194-space%CF%89_name_on) · [Lean source · The indicator identity and the sum of translations](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=139#L121)

Suppose $x$ satisfies weights $d_i\kappa_i$ away from $n$, with $n$ coprime to $N$. Let $\Lambda=\mathcal O^{T\times X'}$ and $K_T=K\otimes I$. For every $u\in\Lambda$, the vector $K_T(x+u)$ satisfies weights $d_i$ away from $n$ by integrality of $d_i\kappa_i$. Set

$$
I_K=[\Lambda:\Lambda\cap K_T^{-1}\Lambda],\qquad
D=|\mathcal O/(\beta)|^{|T|\,|X'|}.
$$

The kernel of $u\mapsto\bar u\bmod\beta$ lies in $\Lambda\cap K_T^{-1}\Lambda$, because $\bar u=\beta v$ gives $K_Tu=K_T\bar\beta\bar v\in\Lambda$. Thus $I_K$ divides $D$. The coset average for a translated vacuum writes $\omega(K_T)\rho_f(x)\mathrm{vac}$ as an admissible combination of $\rho_f(y)\mathrm{vac}$. Extracting the common multiplier $\Delta_f(K_T)$ leaves denominator $I_K$. Multiplying by $D$ gives integrality outside $n$, and the sum of absolute values of coefficients is at most $1$ under any automorphism of the complex field. [Proof · Coset averaging of Weil vacua and the coefficient bound](/proof/notes?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean#l12-isadmissiblecomb_weil_vacelem) · [Lean source · Check the weight and divisibility conditions](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=153#L140)

Each such $y$ is integral above $N$ because $\beta$ is a unit there and $n\perp N$. Thus $\rho_f(y)\mathrm{vac}$ is fixed by the vacuum projection at $\bar P$, allowing the translation sum just proved. Recover the first tensor factor by taking the conjugate transpose of the left arrow block and multiplying by $c_0$. The right block directly gives the second factor. Both initial translates are admissible with weight $\bar\beta$. The left last coordinate $c_0\overline{R(r_i)}$ of $n_r$ becomes $-R(r_i)$, and the right one becomes $-\overline{R(r_i)}$. These are the two translations of $\tau_N$. Splitting the initial translate contributes a finite-order phase, and the normalized phase for splitting $n_r$ is $1$. After the left inverse of the tensor map, the generator is $\tau_N$ applied to the tensor of two translated vacua, times the common constant $\Delta_f(K_T)C_\gamma$. The admissible coefficient bounds are preserved. [Vacuum projection and integral translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l149-spaceprojon_finheisop) · [Split a translation of an arrow product](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l123-finheisop_arrowproduct "Starts at the first subsection for these definitions or lemmas") · [Lean source · Identify the split-level operator and apply the left inverse](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=160#L154)

[Lean source](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=160#L81)

## Transfer the standard neighboring lattice to the given pair

### L167 isAdmissibleEval_finEval

Let $D$ be a pair of adjacent lifts and $\iota_0$ its degree-zero inclusion. Suppose $\iota_0$ preserves weight valuations at nonzero entries and, after the specified left and right scalings, sends neighboring vectors into the finite lattices of $V,V''$. Take $K,\gamma,b$ from the preceding construction. Let $s$ be the factor for the frame of the negation of $V$, satisfying $s(a/\bar a)=\bar c_0\delta$. The inverse finite frame of the two sides is $\operatorname{diag}(s^{-1}x_V^{-1},x_{V''}^{-1})$. Assemble each column of $M$ from dual hyperbolic coordinate $0$, hyperbolic coordinate $s u b_j$, and remaining coordinates $\operatorname{diag}(s,1)K\gamma_{\cdot j}$. Let $J$ include the standard degree-zero block of $V'$. Define

$$
B_0=x_{V^-\oplus V''}^{-1}\iota_0 M,\qquad
B=B_0\otimes (J^{\mathsf T}x_{V'})^{\mathsf T}.
$$

The neighboring-lattice hypothesis makes $B_0$ integral, with left factor $s^{-1}$. The middle string length is even, so the rows of the graded lattice basis selected by $J^{\mathsf T}$ are standard coordinate rows. The finite frame of $V'$ differs from that basis by an integral invertible change of basis. Thus $J^{\mathsf T}x_{V'}$ is integral, and so is $B$. [Lean source · Construct and verify the two integral matrix factors](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=191#L173)

In the splitting frame of $D$, the matrix $B$ is $I k+K_{\rm iso}c$, with retained frame $I$, isotropic frame $K_{\rm iso}$ for the constant term, and $k=(K\gamma)\otimes I$. The hyperbolic coordinates of $M$ give $c$. Applying the finite constant-term lemma to $B$ gives a constant $C_0$ and a coefficient $\zeta(z)$ that is zero or of finite order, with

$$
\operatorname{zeroTermFin}_D(\rho_f(z)\mathrm{vac})
=\zeta(z)C_0\,\omega(k)\rho_f(B^*z)\mathrm{vac}_0 .
$$

By definition, evaluation first uses fixed translation $T_{\rm fin}$, where $T=(T_1^*,T_2)$ stacks the two string maps. The maps $T_1^*,T_2$ connect only string coordinates, so $T J=0$. The Gram matrix of $V'$ is the identity on its degree-zero block, giving $(J^{\mathsf T}x_{V'})^*=x_{V'}^{-1}J$. Expand $T_{\rm fin}=\operatorname{vec}(\alpha^{-1} x_{V^-\oplus V''}^{-1}T_f x_{V'})$. In the product by $B^*$ the right-hand factors contain $T_f x_{V'}x_{V'}^{-1}J=T_fJ=0$. Therefore $B^*T_{\rm fin}=0$, so combining the two translations changes the preceding formula only by a finite-order phase. [Proof · The finite constant term sends the translation to $B^*z$](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l58-zerotermfin_finheisop_vacelem) · [Finite frame coordinate formula](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l37-spacefincoord_homatpoint) · [Lean source · Compute in the split frame and cancel the string translation](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=204#L192)

Check the weights of $B^*y$. Both weights are units above $N$. For $w\nmid N$, at $\bar w$ one has $b=0$ and $\gamma=I$, so column $j$ of $M$ retains just neighboring coordinate $j$. Every nonzero entry of $\iota_0$ preserves weight valuations by hypothesis, and the inverse frame only mixes positions within a side, keeping weight $\beta$ on the left and $\bar\beta$ on the right. If source and target weight valuations at $w$ differ, the corresponding entry of $B$ at $\bar w$ is therefore zero. The weighted adjoint lemma gives $B^*y$ admissible in the standard space for $d_j\kappa_j$. Applying the admissible evaluation of the standard neighboring lattice and multiplying by $C_0$ and the two zero or finite-order factors gives the common constant $C_0 C$ with the same denominator and size conditions. [Proof · Integrality under the weighted adjoint](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l22-mulvec_mem_weightedtranslations) · [Proof · Finite-order phases preserve admissibility](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l48-isadmissiblecombsmul_of_eq_zero_or_isoffinorder) · [Lean source · Verify the weights and combine the coefficients](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=215#L205)

[Lean source](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=215#L167)
