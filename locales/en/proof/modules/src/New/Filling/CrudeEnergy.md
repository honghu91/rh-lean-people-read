# Character cancellation, degenerate frames, and the second-moment error

Let $F=(e_0,\ldots,e_{o-1},z)$ and $Z(\gamma)=F^*J\gamma F$. Write $\mathfrak g(\gamma)$ for the frame discriminant, $\nu$ for the unipotent covolume, and $\tau=b^{kf/4}$. A term set is stable if it is invariant under the left and right actions of the rational unipotent subgroups. We first identify the terms that cancel, then bound the sum of squares of the remaining amplitudes by levels and links. [Character agreement, normal forms, and levels](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l56-hascommonflagvector "Starts at the first subsection for these definitions or lemmas")

The sum of squared amplitudes decomposes by link, and the Schur integral bounds the amplitude within a link. [Proof · Truncation error, top-level mass, and the Schur bound](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean)

For pairs with distinct links, integral lifting makes the codimension of their intersection give a saving in powers of the level prime. [Proof · Discriminants and pair estimates for link lattices](/proof/notes?file=src%2FNew%2FFilling%2FLinkPairing.lean)

Lattice indices, archimedean volume weights, and the open-cell integral give the remaining weighted counts and the amplitude of a single link. [Proof · Counting and bounding amplitudes by link](/proof/notes?file=src%2FNew%2FFilling%2FBlockBound.lean)

When the characters disagree, cancellation of the stabilizer quotient integral follows from the averaging formula on the quotient. [Proof · Cancellation by a nontrivial phase in a quotient integral](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l169-integral_quotmeasure_eq_zero_of_twist)

## Cancellation of terms whose characters disagree

### L24 Filling.amplitudeSum_eq_zero_of_not_charsAgree

Fix the classes and residual matrix $(c,s,c')$. Put $U=\mathcal U_c(g)$ and $U'=\mathcal U_{c'}(g)$. For the action of $U$ on left cosets $\gamma U'$, choose one representative coset per orbit. For a coset $x$, let $H_x$ be its stabilizer under $U$ and choose an archimedean counting cutoff $\chi_x$ for it. Give term $\gamma$ at point $y$ the weight

$$
\mathbf1_{\{\gamma U'\ \text{is the chosen representative coset}\}}
\ \beta_{c'}(\gamma_\infty^{-1})\,\chi_{\gamma U'}(y).
$$

Sum over terms $u\gamma(u')^{-1}$ from the double action of $(u,u')$. For fixed $u$, the right cutoff is evaluated at $(u')_\infty\gamma_\infty^{-1}u_\infty^{-1}$, so the sum over $u'$ is one. The remaining $u$ satisfying the representative condition form a stabilizer coset. The sum over those $u$ is also one by the normalization of the left cutoff $\chi_x$. The reweighting lemma therefore preserves the amplitude sum. [Proof · Existence of a stabilizer counting cutoff](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l343-fillingexists_cutoff_classunip) · [Proof · Reweighting preserves the orbit sum](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l119-hassum_amplitudesum_change_of_weight) · [Lean source · Choose representatives and verify the two normalizations](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=36#L24)

For a retained $\gamma$, the Bessel kernel is left invariant under $H_{\gamma U'}$. If $u$ is in the stabilizer, then $u\gamma=\gamma u'$ with $u'\in U'$, and both level characters equal one. The cutoff $\chi_{\gamma U'}$ replaces the integral in $y$ by the integral on the stabilizer quotient. When $\gamma$ fails character agreement, there are rational unipotents $v,v'$ with $v\gamma=\gamma v'$ and different finite character values. Left translation in $y$ by $v$ multiplies the kernel by a scalar of modulus one different from one. The twisted quotient integral lemma now gives zero. It applies termwise, so the amplitude sum vanishes. [Cancellation of a twisted integral on a discrete quotient](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l169-integral_quotmeasure_eq_zero_of_twist) · [Lean source · Apply cancellation on each stabilizer quotient](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=41#L37)

[Lean source](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=41#L24)

## Character agreement propagates common vectors along the flag

### L46 Filling.hasCommonFlagVector_of_le

Suppose $\gamma$ has character agreement and the common vector $Fx=\gamma Fy$ has coefficients $c,c'$ at index $a$ with all higher coefficients zero. To move the common relation to $a+1$, shift the coefficients by one, giving $Dx=(0,x_0,\ldots,x_{o-1})$ and $Dy=(0,y_0,\ldots,y_{o-1})$. Take a rational linear functional $l$ annihilating the first $a+1$ columns in each of $F$ and $\gamma F$ after retaining indices through $a$. [Lean source · Prepare the shift using a common annihilator](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=53#L43)

Construct Eichler unipotents from $Fx,l$ and $Fy,l\gamma$. The two inputs are carried into one another by $\gamma$. Since $\gamma$ preserves the Hermitian form, this gives $u\gamma=\gamma u'$. For an arbitrary rational input $t$ take Eichler parameter $-g\varpi t$. The simple-root sum formula and character agreement give $\psi_f(t\,lF Dx)=\psi_f(t\,l\gamma F Dy)$. Density of $E$ in the finite adeles, continuity of the character, and nondegeneracy of the pairing give $lF Dx=l\gamma F Dy$. [Proof · Simple-root sums for Eichler unipotents](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l165-exists_mem_besselu_eq_eichlermap) · [Lean source · Use character agreement and density to obtain the linear identity](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=61#L50)

Since the identity holds for every $l$ annihilating the earlier columns, the annihilator lemma allows the first $a+1$ shifted coefficients to be changed to make the two vectors equal. The coefficients at $a+1$ remain $c,c'$ and all higher ones remain zero. Repetition gives a common vector at each later index. At the top index $o$ its two self-pairings are $-Nc\bar c$ and $-Nc'\bar c'$, so unitarity gives $c\bar c=c'\bar c'$. [Recover a common vector from equality against all annihilating functionals](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l37-exists_mulvec_eq_of_annihilator) · [Lean source · Propagate to the top and compare self-pairings](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=53#L46)

[Lean source](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=61#L46)

### L67 Filling.CharsAgree.exists_hasLevel

Suppose $\mathfrak g(\gamma)=0$ and the characters agree. Take the least $j$ at which $\gamma$ has normal form. The value $j=o+1$ is available since there are no later frame indices. First show that if a common relation $Fx=\gamma Fy$ has all coefficients of $y$ at indices $\ge j$ zero, then $x=y=0$. Otherwise take the highest nonzero index $a$ of the two tuples. The preceding result equates the norms of the two coefficients at $a$, making both nonzero and giving $a<j$. Normalize by the right coefficient to obtain leading coefficients $c$ of norm one and $1$. The propagation lemma gives a common vector with these same two leading coefficients at every higher index. This gives normal form $a$ for $\gamma$, contradicting minimality. [Lean source · Exclude a common vector with zero tail by minimality](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=72#L67)

Let $P_j(Z)$ be the leading block completed by identity rows. If $P_j(Z)y=0$, then $y$ vanishes at indices $\ge j$ and the first $j$ entries of $Zy$ are zero. If $j\le o$, normal form for $\gamma^{-1}$ gives a common relation $Fx=\gamma Fy'$ with arbitrary prescribed coefficients of $x$ at indices $\ge j$. Pair this relation with the frame. Then $Z^*x$ can be nonzero only at its last coordinate, and $y_o=0$ gives $x^*Zy=0$. Varying the high coefficients of the common vector forces the remaining entries of $Zy$ to vanish. At $j=o+1$, the first $j$ entries already give $Zy=0$. The identity for the norm of the middle component, applied to $\gamma Fy$ with zero frame pairing, places it in the frame span. The first step now gives $y=0$. Hence $P_j(Z)$ is invertible and $D_j(Z)\ne0$. [Proof · Prescribe the tail coordinates of the common vectors](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l38-fillingexists_frameimage_eq_of_isnormalform) · [Proof · Recover the middle coordinates from the frame pairing](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l215-fillingnorm_sq_middle_part_eq) · [Lean source · Prove that the completed leading block has zero kernel](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=82#L76)

If $j=o+1$, put $y=\operatorname{adj}(Z)e_o$, so that $Zy=D_{o+1}e_o$ and $y_o=D_o$. Since $\mathfrak g=0$, the same identity for the middle component puts $\gamma Fy$ in the frame span. Here the zero-tail condition of the first step is vacuous, so $y=0$ and therefore $D_{o+1}=0$, a contradiction. Thus $j\le o$. Normal form, the nonzero minor, and the vanishing frame discriminant give level $j$. [Lean source · Exclude the top level using the last column of the adjugate](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=76#L73)

[Lean source](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=82#L67)

## Distinct links and degenerate terms in the second moment

### L108 Filling.energy_le_of_level_pairs

Suppose every term of the stable set $T$ has level $j$ and the cut energy of the retained links $R$ is at most $w\nu^2$. Every participating residual matrix has fixed-vector norm product at least $X$, with $X\ge1$. Take an error budget $C$ with $D_1\le C$, with $\tau^{20}D_1\le C$ when a level-zero normal form occurs, and with $\tau^{12}D/X^k\le C$ when there is an omitted link at the top level. The total cut energy is then at most $w+C/(b^{30}4^{n-j})$. [Lean source · Hypotheses on levels, norm products, and the error budget](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=111#L94)

For each pair of classes and residual matrix, group the absolutely convergent amplitudes by links. Bound the squared norm by the sum of pairwise products of link norms. The retained diagonal is bounded by $w\nu^2$. Use the bound on a link amplitude to expand the other products into pairs $(\gamma,\gamma')$ of character-compatible near-term representatives in frame-fixing double cosets with the same $(c,s,c')$. Each pair determines its residual matrices and links, so the nonnegative sum may be enlarged to all such pairs in the same classes. [Bound a link amplitude using sizes of near-term representatives](/proof/notes?file=src%2FNew%2FFilling%2FBlockBound.lean#l368-fillingenorm_amplitudesum_le_classsize) · [Lean source · Separate the retained diagonal from the other pairs](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=129#L112)

Let $V$ be the common link projection, $d$ the sublattice discriminant, and $i=k-\dim_E V$. For a term write $I_\gamma$ for the frame-value index, $J_\gamma$ for the saturation index, $P_\gamma=dI_\gamma J_\gamma$, and $G_\gamma$ for the scale $\mathrm{classGauge}$ used to bound its class. The pair estimate supplies an intersection codimension $h$ with $i\le h+(j-o)_+$, and

$$
P_\gamma P_{\gamma'}(X')^2
\le (2/g)^{2hf}G_\gamma G_{\gamma'},\qquad
X'=\begin{cases}X,&j=o+1,\ h=0,\\1,&\text{otherwise}.\end{cases}
$$

Each index is at least one. Since $X'\ge1$ and $g\ge2$, one gets $G_\gamma G_{\gamma'}\ge d^2$. If $h=0$, the links coincide. [Pair invariants and the common link codimension](/proof/notes?file=src%2FNew%2FFilling%2FLinkPairing.lean#l284-fillingpairinvariant_mul_le) · [Lean source · Extract the pair estimate and the index bounds](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=134#L130)

Put $D_j=D$ at $j=o+1$ and $D_j=\tau^{13-32j}D_1$ otherwise. Multiply the two amplitude bounds and divide by the normalization $\nu^2$ to get

$$
\frac{\tau^4D_j}{M_0 g^{2\min(j,o)kf}(G_\gamma G_{\gamma'})^{(k+1)/2}} .
$$

Bound the denominator factor $(G_\gamma G_{\gamma'})^{k/2}$ by the pair estimate and the remaining square root from below by $d$. Compare with the geometric mean of the two directional weights, whose denominator is $M_i g^{2\min(j,o)kf} d(P_\gamma P_{\gamma'})^{k/2}$ with $M_i/M_0=(2\tau^2)^i$. The common multiplier to be bounded is therefore at most

$$
\frac{\tau^4D_j(2\tau^2)^{(j-o)_+}\,\mathrm{codimFactor}^{h}}{(X')^{k}},
\qquad \mathrm{codimFactor}=2\tau^2(b/g)^{kf}.
$$

Here we used $i\le h+(j-o)_+$ and $2/g\le b/g$. [Lean source · Expand the weights and move the discriminant into the denominator](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=155#L134)

At the top level with $h=0$, the pair lies outside the retained diagonal, so its common link is omitted. The multiplier is $\le2\tau^6D/X^k\le C/\tau^3$. At the top level with $h>0$, use $\mathrm{codimFactor}\le1$ and $\tau^{18}\mathrm{codimFactor}D\le D_1$. The multiplier is at most $2\tau^{-12}D_1\le C/\tau^3$. At lower levels $j\ge1$, use $\tau^{17-32j}D_1\le C/\tau^3$. At $j=0$, the hypothesis $\tau^{20}D_1\le C$ gives the same bound. [Lean source · Bound the multiplier at the top, at distinct links, and at lower levels](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=145#L136)

The geometric mean of the two weights is at most their sum. Each directional weight sums to at most $2\tau^2$, so the energy from omitted or distinct links is at most $4C/\tau$. Since $\tau\ge b^{n-j+31}$ and $b\ge4$, one has $4C/\tau\le C/(b^{30}4^{n-j})$. Add the retained-link contribution $w$ to conclude. [Total weight of the pairs of representatives](/proof/notes?file=src%2FNew%2FFilling%2FBlockBound.lean#l232-fillingsum_pairweight_le) · [Lean source · Sum the weights and compare the tail powers](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=160#L156)

[Lean source](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=160#L108)

### L166 Filling.energy_le_of_level_lt

If all character-compatible terms lie below some level $l\le n$, induct on $l$. At $l=0$ there are none and the amplitude sum vanishes. In the step from $l$ to $l+1$, split off the terms of level $l$. At this level take the retained set empty because $l$ is below the top level. The preceding result bounds the energy by $C/(b^{30}4^{n-l})$. Induction gives the same bound for the remaining terms. Combine using $\|A+B\|^2\le2\|A\|^2+2\|B\|^2$ to obtain $C/(b^{30}4^{n-(l+1)})$. The level conditions are stable under both unipotent actions, so the estimates apply to the two term sets. [Lean source · Induct using stability of the level conditions](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=172#L163)

### L180 Filling.energy_le_of_linkEnergy_le

Split the cut terms by $\mathfrak g(\gamma)\ne0$ and $\mathfrak g(\gamma)=0$. The first set is at the top level. Its retained-link bound gives energy at most $w+b^{-30}C$. In the second set, character agreement forces a lower level, with energy at most $b^{-30}C$. The error between the full and cut Bessel kernels has energy at most $b^{-30}D_1\le b^{-30}C$. [Energy of the difference between the full and cut amplitudes](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l43-fillingenergy_sub_cut_le) · [Lean source · Separate the top level, degeneracy, and the cutoff error](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=191#L180)

Put $\epsilon=b^{-4}$. Combine the two cut parts and then add the cutoff error. Applying $\|A+B\|^2\le(1+\epsilon)\|A\|^2+(1+\epsilon^{-1})\|B\|^2$ twice gives coefficient $(1+\epsilon)^2$ on the retained-link main term. The other coefficients sum to at most $4+6b^4$, which times $b^{-30}C$ is at most $b^{-12}C$. Thus the full energy is at most $(1+b^{-4})^2 w+b^{-12}C$. [Lean source · Combine the squared norms and absorb the errors](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=189#L184)
