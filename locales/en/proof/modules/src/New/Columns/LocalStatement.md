# Prime-by-prime divisibility and size bounds for the lift chain

Let $B_\mu$ be the chain of lifts defined by a good datum $\Psi$, followed by the final branching restriction. For each prime $p$ with an embedding $\iota_p$ fixed, the finite-place goal is to attain the required $p$-adic valuation of $B_\mu$ on a submodule of integral columns with a small index bound. The submodule depends only on $p$ and the column data, so it works for every twist whose level norm is coprime to $p$. For the trivial twist the complex size estimate compares row factorials with these divisibility requirements.

## Moving Hecke operators through the lift

### L42 Data.liftLoss

Let $\mathfrak r$ be the least natural number with $m\le p^{\mathfrak r}$. Given a marking $\Lambda$, put $S=\{\sigma:l(\sigma)\in\Lambda\}$ and let $r_\sigma$ count the columns of height other than one in the weight of lift $j$. The loss at this stage is
$\operatorname{liftLoss}(\Lambda,j)=\mathfrak r\sum_{\sigma\in S}r_\sigma-J_j(p,S)$. The first term bounds the cost of the diagonal Hecke action at the marked places. The second subtracts the divisibility exponent supplied by the jet. [Lean source · Definition of the loss at one stage](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=43#L40) · [Definition of the jet exponent](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l115-datajetexponent)

### L50 Data.IsGoodDatum.exists_hecke_transfer

Fix a member $l\in\Lambda$ and a tuple $x$ in the support. Since $p$ avoids $g_0g_1N$ and the twist level, the translations at $l,\bar l$ are integral and preserve the vacuum components there. The characters at each stage are unramified at these places. Thus the datum is spherical under the target local maximal compact subgroup. A spherical input remains spherical after each lift. Write $\operatorname{ord}(\operatorname{place}(-p))=2h$, so $q_l=p^{2h}$. The weight formula expresses the $p$-adic norm of each character at a uniformizer as a product over infinite places, weighted by the character's weights. The marked and conjugate weight sums agree, giving $p$-adic norms at most $1$. [Lean source · Check unramifiedness, the spherical vacuum, and the weight sums](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=78#L56) · [Proof of the weight balance at marked and conjugate places](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l88-dataismarkedsum_inducedplace_sub_star_eq_zero)

Apply the spherical Hecke transfer for pairings at each stage. Write $C_e$ for the prefix of $e$ lifts, and take an input $\phi$ spherical at $l$. Let $T_{l,i}^{(e)}$ be the Hecke operator at stage $e$. Fix the final stage $j+1$. Write the operator polynomial at stage $e$ as $H_e(U)=\sum_i U^iy_{e,i}T_{l,i}^{(e)}$, where $y_{e,i}=p^{hi(n_{j+1}-n_e)}q_l^{\binom i2}$. The rank increases by $t+1$ at each step. Extending the prefix by one lift rescales the input parameter and adds $t+1$ linear factors on the target side. Induction gives

$$
H_{j+1}(U)C_{j+1}\phi
=Q(U)\,C_{j+1}\bigl(H_0(U)\phi\bigr),
\qquad Q\in\mathcal O_\iota[U],\quad Q(0)=1.
$$

The uniformizer values and the nonnegative powers of $p$ ensure that the coefficients of $Q$ are integral. The polynomial depends only on the weights and characters at each stage and supplies the same coefficients for every term in the support. [Lemma · Hecke transfer for a bilinear pairing](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l101-hecke_transfer_of_pairing) · [Lean source · Induct on the prefix of the chain](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=89#L79)

Multiply by $Q^{-1}$ in the formal power series ring and take the coefficient of $U^{\mathfrak r}$. The input side is $y_{0,\mathfrak r}C_{j+1}T_{l,\mathfrak r}^{(0)}\phi$. Since $j<m$ and $h\le f$, we have
$v_p(y_{0,\mathfrak r})=h\mathfrak r(n_{j+1}-n_0+\mathfrak r-1)\le\delta_p$, where $\delta_p=\mathfrak r f(n_m+\mathfrak r)$ and $n_{j+1}\le n_m$. Multiplication by $p^{\delta_p}/y_{0,\mathfrak r}$ therefore preserves integrality of the coefficients. The target side becomes $\sum_{i\le\mathfrak r}c_iT_{l,i}^{(j+1)}C_{j+1}\phi$, equal to the input side $p^{\delta_p}C_{j+1}T_{l,\mathfrak r}^{(0)}\phi$. [Lemma · Extract coefficients using a reciprocal with constant term one](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l240-sum_coeff_invofunit_smul_eq) · [Lean source · Multiply by a common integral scale factor](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=101#L90)

[Lean source](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=101#L50)

### L106 Data.IsGoodDatum.mem_raises

Suppose the translation at each $l\in\Lambda$ lies in the Hecke double coset with index $i_l\le\mathfrak r$. Factor it into an integral invertible matrix, a diagonal matrix acting by $p$ on a coordinate set $J_l$, and an integral invertible matrix, with $|J_l|=i_l$. At the conjugate place the corresponding diagonal entries are $p^{-1}$. The good datum lies in the standard module $\mathrm{Std}_1$, so the weighted jet estimate applies to the middle diagonal matrix. [Lean source · Choose the diagonal representatives and verify the standard datum condition](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=121#L103) · [Lemma · A weighted Schur jet norm gives a gauge bound](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l121-parametersmem_raises_of_jet_bound)

For the Schur jet divisibility bound, take the excluded set $S=\{\sigma:l(\sigma)\in\Lambda\}$. On the $S$ side assign an extra exponent of one to boxes in columns of height one whose coordinate lies outside $J_l$. On the conjugate side assign one to every box with coordinate in $J_l$. The omitted odd Frobenius pairings exchange the two sides, so at least one member of each pairing receives a positive exponent. The jet norm estimate has exponent equal to the sum of the assigned exponents less $J_j(p,S)$. [Lemma · Schur jet divisibility with exponents assigned to boxes](/proof/notes?file=src%2FNew%2FCurve%2FJetDivisibility.lean#l65-norm_schurjet_le) · [Lean source · Choose the exponents and check the pairings](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=130#L122)

The weight embedding includes conjugation. The diagonal entries on $J_l$ therefore contribute positive gauge exponents on the $S$ side and negative ones on the conjugate side. The negative exponents cancel the additional box exponents there. The determinant powers cancel by the marked weight balance. On the $S$ side the height-one contribution from coordinates inside and outside $J_l$ combines to give $\sum_l A_l$. In each taller column the coordinates are distinct, so at most $|J_l|\le\mathfrak r$ boxes contribute a positive exponent. The remaining cost is at most $\mathfrak r\sum_{\sigma\in S}r_\sigma$, giving a gauge factor at most $p^{\sum_l A_l+\operatorname{liftLoss}(\Lambda,j)}$. [Lean source · Cancel the conjugate terms and count the remaining exponents column by column](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=143#L130)

[Lean source](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=143#L106)

### L148 Data.IsGoodDatum.exists_move_markOperator

Induct on the list $L$ of distinct marked places. For the empty list take the identity on the datum. The double-coset bound gives the gauge estimate. At a new $l$, the previously treated places avoid $l,\bar l$, so the modified datum is still spherical at $l$. Apply the target Hecke sum from the transfer identity and multiply by $p^{A_l-\delta_p}$. The resulting map commutes with the source group and the integral target level. By equivariance the target Hecke sum can be moved through the lift. The transfer identity turns it into the input operator $p^{A_l}T_{l,\mathfrak r}=Y_l$, adding $Y_l$ to the product on the input. [Lean source · Induct on the list and transfer the target operator to the input](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=172#L145)

For the gauge bound, expand the new operator into a sum of translates from double cosets with index $i\le\mathfrak r$, with integral coefficients. The previous list bound applies term by term because the new place $l$ is still untreated in that bound and the other translation conditions are the same. The common scale factor has norm $p^{\delta_p-A_l}$. The integral coefficients and the ultrametric triangle inequality add no further factor, so the upper exponent increases by $\delta_p-A_l$. [Lean source · Expand the local translates and include the cost at the new place](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=179#L173)

[Lean source](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=179#L148)

### L184 Data.IsGoodDatum.gaugeLe_markOperator_pow

Let $Y$ be the product of the listed operators $Y_l$. At stage $j$, use the preceding result to choose the modification $t_j$ for the full list. Induction shows that the modified prefix of length $j$ applied to $v$ is the original prefix applied to $Y^jv$. In each gauge exponent, $\sum_l(\delta_p-A_l)$ and $\sum_lA_l$ combine to $|\Lambda|\delta_p$. Joint invariance gives the double-coset expansion. Multiply the bounds for the successive lifts to obtain the following for an integral input column.

$$
\operatorname{gauge}(B_\mu(Y^mv))\le
p^{\sum_{j<m}(|\Lambda|\delta_p+\operatorname{liftLoss}(\Lambda,j))}.
$$

Here $p\ne N$, so the final branching restriction preserves the bound. [Lemma · Pass the gauge bound through the chain with modified data](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l324-dataisgooddatumgaugele_chain) · [Proof that the final restriction preserves gauges](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l37-datagaugelerestricttoy) · [Lean source · Identify $Y^j$ by induction and apply the restriction](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=194#L181)

## Complex size for the trivial twist

### L201 Data.weylNormSq_Bmu_le

Assume the squared norm of the $\sigma$-conjugate of the input column is at most $e^B$ at every finite point. For the trivial twist, expand the chain over tuples of double-coset representatives and apply the operator norm bound for conjugated Schur jets with cutoff $a+1$. Write $\ell_{j,\tau,i}$ for row $i$ at $\tau$ in lift $j$. Since $|\sigma(\bar\pi_G)|^2=g_0g_1$, the factorial term in the exponent for that row is $\operatorname{st}(\ell_{j,\tau,i})$, accompanied by the smaller term $\ell_{j,\tau,i}/(a+1)$. Multiply the bounds along the chain. When summing the norms, include at most $e^{x^{30}}$ classes at each stage and the total absolute value of the datum coefficients, bounded by $e^{x^{60}}$. The final branching restriction multiplies the squared norm by at most $\exp(x^{70}-\log N\sum_\tau\operatorname{branchExp}(\tau))$. [Lemma · Norm of a conjugated Schur jet at one stage](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l47-parametersnorm_jet_le_of_isadmissiblecomb) · [Lean source · Expand, bound each norm, and count the classes](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=214#L198)

The baseline length of row zero is $\kappa_\tau(1)$. Rows $0<i<k$ have baseline $w_0(\tau)$, and the remaining baselines are zero. Write $g=g_0g_1$ and let $\Omega$ be the period scale of the cyclotomic extension. Then $\operatorname{st}(r)=\log(r!)+r\log(g/\Omega)$. Apply the row length bound and the bound for $\operatorname{st}(r+e)-\operatorname{st}(r)$ to these baselines. The top places are the places where the baseline first row contributes $\operatorname{st}(a)$, and the $w_0$ direction contributes at most $k$ times. The branch exponent is at least $\kappa_\tau(1)-2b$, with main contribution $-|\mathcal T|a\log N$. The following estimates bound the errors by $\mathcal B=fa(\log b)^3$.

Put $B_b=\log b$, $W=\log x_1$, and $n_*=n_m$. The scale bounds give $m\le x$, $n_*\le x^6$, $f\le x^{12}$, $N_1\le x^{12}$, and $P.c,B_b\le x$. They also give $b_1,b_2\le3b$, $n_*h_2^2\le b$, and $xb\le a\le2xb$. Thus the sum of the row length increments at each place and each stage is at most $7b$. The baseline plus increment of any row is at most $2a$. With $\log(2a+1)\le2B_b$ and $0\le\log(g/\Omega)\le23B_b$, the factorial increments contribute at most $175mfbB_b$ in all. The inequality $\log N\le30mB_b$ bounds the branch error by $60mfbB_b$.

The common exponent in the one-step jet norm bound is at most $P.c(N_1 n_*^2+1)^2+fn_*^2\log(2a+4)\le x^{51}$. Using $\ell_{j,\tau,i}/(a+1)\le2$, the class count, the bound on the coefficients, and the branching term $x^{70}$, the remaining squared-norm exponent is at most $2mx^{51}+2mfn_*+2mx^{30}+2x^{60}+x^{70}\le x^{71}\le b$. Since $m\le x$, $a\ge xb$, and $B_b\ge 16$, the total error $235mfbB_b+b$ is at most $\mathcal B$. Thus the squared norm is at most the exponential of the following expression.

$$
B+m\left(|\mathcal T|\operatorname{st}(a)+k\sum_\tau\operatorname{st}(w_0(\tau))\right)
-|\mathcal T|a\log N+\mathcal B .
$$

[Lemma · Upper bound for row lengths](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l43-datadiagramweight_le_by_index) · [Lemma · Bound factorial increments](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l55-datajetsize_le_add) · [Scale bounds for the parameters](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#%E7%A7%A9%E4%BD%8D%E7%82%B9%E5%92%8C%E7%B4%A0%E6%95%B0) · [Logarithmic bounds for the level prime](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l161-datalog_n_mem_icc) · [Bounds for the period scale](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l128-%E5%91%A8%E6%9C%9F%E5%B8%B8%E6%95%B0%E7%9A%84%E7%95%8C) · [Lean source · Substitute the row lengths and scale bounds](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=223#L215)

Group the terms of $\operatorname{Ask}$ from the height definition by prime powers. Weight the top-place requests by $m$ and the directional requests by $mk$. The sum of these two contributions is exactly $2\sum_{p<x_1,\ \chi_K(p)\ne1}\operatorname{gain}(p)\log p$. Thus the same exponent is $B+\operatorname{heightPerRow}+2\sum_p\operatorname{gain}(p)\log p+\mathcal B$. [Proof of the regrouping by primes](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask) · [Lean source · Combine the complex height with the finite-place requests](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=226#L224)

[Lean source](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=228#L201)

## A common submodule for divisibility

### L233 Data.IsMarked.hasType_prod_markOperator_pow

Write $\mathcal A$ for the integral column module and take cutoff $s=j_p=\lceil 2mfa/p\rceil$. Each marked operator preserves $\mathcal A$. The determinantal witnesses multiply under composition, so their exponent bounds add. Repeat the list of marked operators $m$ times. The index exponent for $Y^m\mathcal A+p^s\mathcal A$ in $\mathcal A$ is bounded by

$$
m\left(\frac{128\log b}{mp}\sum_{l\in\Lambda}A_l+
|\Lambda|\left(\frac{s}{x^{14}}+x^{40}\right)\right)\dim\mathcal C.
$$

Each top place induces just one finite place. Thus $\sum_l A_l\le fa$ and $|\Lambda|\le f$. Substitute $s<2mfa/p+1$. From $m\le2\sqrt x$ and $f\le x^{12}$ we get $2m^2f/x^{14}\le1$, and $m/x^{14}+mx^{40}\le2x^{41}\le a/p$ follows from the scales, using $p<x_1$, $a\ge xb$, and $W\le B_b/10^6$ for the last inequality. Now $B_b\ge128$ shows that the bracket times $m$ is at most $(128B_b+2)fa/p\le 3\operatorname{loss}(p)$. [Lemma · The exponent for one marked operator](/proof/notes?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean#l15-dataismarkedhastype_markoperator) · [Lemma · Exponents add under composition](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l60-hastypeprod) · [Lean source · Compose $m$ rounds and bound the remaining terms](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=240#L230)

### L246 Data.IsGoodDatum.gaugeLe_one

Suppose $p\ne N,d$ and $p$ is coprime to the twist level norm. Multiplication by $\pi_G$ makes the translations of the good datum integral at $p$, so the datum lies in $\mathrm{Std}_{\pi_G}$. The scale of the one-step kernel includes $\bar\pi_G$, which cancels the $\bar\pi_G$ factor in the standard datum gauge bound. The remaining denominator $d$ is a $p$-adic unit. Each step preserves integrality, as do the good datum's coefficients, finite sums, and the final restriction. [Lean source · Use the standard datum bound with zero loss](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=250#L244)

### L255 Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked

For a full marking, the collision sum outside $S$ vanishes. The set of top places is nonempty and is covered by marked conjugate pairs, so $p$ is served and inert, with $(1-\chi_K(p))/2=1$. In subtracting the jet lower bound from the marking cost, the terms $|\mathcal T\cap S|a/x_1$ cancel. Hence each stage has $|\Lambda|\delta_p+\operatorname{liftLoss}(\Lambda,j)$ at most $(2\operatorname{loss}(p)-\operatorname{gain}(p))/m$. Sum over $m$ stages to get gauge at most $p^{2\operatorname{loss}(p)-\operatorname{gain}(p)}$ for $B_\mu(Y^mv)$. [Lean source · Cancel the marked terms and sum along the chain](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=260#L252)

### L264 Data.IsGoodDatum.gaugeLe_collisionSum

If $p<x_1$ is nonsplit, take the empty marking so $Y$ is the identity. The operator-moving cost and the excluded-set correction both vanish. At each stage the jet lower bound starts at $\operatorname{gain}(p)/m$, then subtracts the collision sum and an error at most $\operatorname{loss}(p)/m$. Summing and changing sign gives the gauge exponent bound $m\,\mathrm{coll}(p,\varnothing)+\operatorname{loss}(p)-\operatorname{gain}(p)$. [Lean source · Apply the chain estimate to the empty marking](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=268#L262)

### L272 Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul

Every collision has exponent at least $1$, so $\mathrm{coll}(p,\varnothing)\le2fa/p$. Taking $j_p=\lceil2mfa/p\rceil$ gives $j_p\ge m\,\mathrm{coll}(p,\varnothing)$. By linearity of $B_\mu$, multiplying the input by $p^{j_p}$ multiplies the gauge by $p^{-j_p}$ and absorbs the collision term. The resulting gauge is at most $p^{\operatorname{loss}(p)-\operatorname{gain}(p)}$. [Lean source · Cancel the collision loss using the rounded power](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=276#L270)

### L285 Data.exists_indexDvd_Bmu_divisible

Fix a prime $p$. Let $g_p$ be $\operatorname{gain}(p)$ for a small nonsplit prime and $0$ otherwise. Set $e_p=\operatorname{allowedLoss}(p)$. Given an integer $\beta<g_p-e_p+1$, we seek $S\subseteq\mathcal A$ with divisibility witness $p^\ell$ for its index, where $\ell\le e_p\dim\mathcal C$. For every twist of level norm coprime to $p$, every good $\Psi$, and every ramified column $\phi\in S$, we require integrality of $p^{-\beta}B_\mu\phi$. Given a gauge bound $p^c$, it suffices that $c\le-\beta$, since $|p^{-\beta}|_p=p^\beta$. [Lean source · Use the exponent bound to prove integrality after rescaling](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=291#L280)

- **The level prime $p=N$.** Let $S$ be the intersection of the integral column module with the preimage under $F^{\varrho+1}$ of columns integral at $d_0$. The determinantal witness for the preimage also works for the intersection, since combinations of integral columns with integral coefficients remain integral. The Fourier operator lemma gives $\ell\le4mfb\dim\mathcal C$. The gauge exponent at this prime is at most $3mfb$, and $mfb\ge1$ together with $\beta<-4mfb+1$ gives $\beta\le-3mfb$. [Proof of the index bound for the preimage under the Fourier power](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l128-dataexists_indexdvd_fourierop_pow) · [Proof of the gauge bound at $N$](/proof/notes?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean#l113-datagaugele_bmu_at_n) · [Lean source · The level prime case](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=296#L292)
- **$p<x_1$ is nonsplit and served.** Choose a full marking and set $S=Y^m\mathcal A+p^{j_p}\mathcal A$. The marked-chain estimate and the power estimate bound the gauge exponents of the two summands by $2\operatorname{loss}(p)-g_p$. The sum obeys the same bound. The composition of marked operators gives $\ell\le3\operatorname{loss}(p)\dim\mathcal C$. Since $\operatorname{loss}(p)\ge1$, the assumed inequality for $\beta$ gives $\beta\le g_p-2\operatorname{loss}(p)$. [Lean source · Choose a full marking and prove integrality on the two summands](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=303#L297)
- **$p<x_1$ is nonsplit and unserved.** Take $S=\mathcal A$ and the witness exponent $\ell=0$. Since $m\,\mathrm{coll}(p,\varnothing)\le\operatorname{loss}(p)$, the collision estimate again bounds the gauge exponent by $2\operatorname{loss}(p)-g_p$, and the preceding comparison with $\beta$ still applies. [Lemma · Total collision bound for unserved primes](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l138-datamul_collisionsum_le_loss) · [Lean source · Use the whole integral column module](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=305#L297)
- **Every other prime.** We have $p\ne N,d$ because the level prime was treated above and $d<x_1$ with $\chi_K(d)=0$. Take $S=\mathcal A$ with witness exponent $\ell=0$ and use the gauge bound of one. Here $g_p=e_p=0$, so the integer inequality $\beta<1$ gives $\beta\le0$. [Lean source · Exclude $d$ and apply the integrality bound](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=307#L304)

In each case the submodule is chosen before the twist and datum. Hence it works for all the stated twists at once. [Lean source · Quantifier order for the submodule, twist, and datum](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=288#L280)

[Lean source](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=307#L285)
