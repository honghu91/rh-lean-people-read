# Absolute convergence, reweighting, and unipotent phases of amplitude sums

Write $A_T(c,s,c')$ for the amplitude sum over rational terms $\gamma\in T$ with reduction class $(c,s,c')$. Write $\beta_c$ for the class cutoff and $K_\gamma(y)=W(y)\otimes\overline{W(\gamma_\infty^{-1}y)}$ for the Bessel kernel. We establish absolute convergence and a cutoff error bound, then change the orbit weights used to compute the sum. [Amplitudes and their sums](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l361-fillingamplitude "Starts at the first subsection for these definitions or lemmas")

The covolume in the orbit integral comes from the successive fundamental boxes for the rational unipotents at the archimedean places. [Proof · Compute the unipotent covolume layer by layer](/proof/notes?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean#l24-fillinglintegral_classcutoff_eq_unipcovolume)

## Orbit integrals and Bessel phases

### L16 isStable_besselS

Since $\mathcal U$ is contained in the Bessel subgroup $\mathcal S$, membership $\gamma\in\mathcal S$ implies $u^{-1}\gamma u'\in\mathcal S$ for $u,u'\in\mathcal U$. Multiplying by $u$ and $(u')^{-1}$ recovers $\gamma$ and gives the converse. [Lean source · Stability under subgroup multiplication and inversion](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=17#L16)

### L22 The archimedean orbit measure is σ-finite

The orbit measure has the cutoff as density with respect to Haar measure. Normalization along each orbit gives a finite density almost everywhere. Intersect a countable cover by sets of finite Haar measure with the sets on which the density is at most the integer $m$. The resulting sets have finite orbit measure and cover almost every point, giving $\sigma$-finiteness. [The cutoff density is finite almost everywhere](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l59-iscutoffae_lt_top) · [Lean source · Derive σ-finiteness from the density](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=23#L22)

### L25 measurePreserving_pi_orbitMeasure

At one archimedean place, orbit unfolding sends the product of quotient and subgroup measures to Haar measure by $(y,u)\mapsto uy$. Take the product of this identity over the finitely many places. Reordering the per-place pairs into the tuple of quotient variables and the tuple of subgroup variables preserves product measure, proving the full measure identity. [Lean source · Unfold placewise and reorder the product measure](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=28#L25)

### L30 tsum_integral_apply

Assume $\sum_j\int\|g_j(x)\|\,d\mu(x)<\infty$. Each $g_j$ is integrable and the vector integrals are absolutely summable, so the $i$th coordinate commutes with the sum. The coordinate projection is bounded linear and commutes with each integral. Since $|(g_j)_i|\le\|g_j\|$, the scalar integrals are absolutely summable as well and the sum commutes with integration. Thus $(\sum_j\int g_j)_i=\int\sum_j(g_j)_i$. [Lean source · Project to a coordinate and use absolute integrability](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=35#L30)

### L39 Finite index type for the reduction group

The reduction group is a finite product of general linear groups over finite residue fields. Each is a subset of a finite matrix space. Choose a finite indexing type for the group to use in finite sums. [Lean source · Obtain a finite type from finiteness](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source#L39)

### L41 besselFn_mul_of_mem_classUnip

If $u\in\mathcal U_c(g)$, then $h_c^{-1}u_f h_c$ lies in the principal congruence level. The finite unipotent character is trivial on it, and conjugation by class representatives in $\mathcal H$ preserves the character. Thus $\chi_\mathcal U(u_f)=1$. The Bessel equivariance for rational unipotents gives $W(u_\infty y)=W(y)$. [Proof · Phase equivariance for rational unipotents](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l98-besselfn_rattoinf_mul) · [Lean source · The principal level makes the phase trivial](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=44#L41)

### L46 besselKernel_besselU_mul

Put $\gamma'=u\gamma(u')^{-1}$ and $y'=u_\infty y$. Then $(\gamma')_\infty^{-1}y'=u'_\infty\gamma_\infty^{-1}y$. The first Bessel factor gains $\chi_\mathcal U(u_f)^{-1}$. The conjugated second factor gains $\chi_\mathcal U(u'_f)$ since character values are on the unit circle. The transformed kernel is the original kernel times the two phases. [Lean source · Apply unipotent equivariance to each Bessel factor](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=49#L46)

### L54 lintegral_classCutoff_mul_prod

Let each $w_v$ be left $\mathcal U$-invariant. Unfold Haar measure at each place, expressing $y_v$ by the action of $u_v$ on a quotient variable. The factor $w_v$ is independent of $u_v$, and integration of $\beta_c$ over the tuple of all $u_v$ gives the covolume $\nu$. The remaining integral is the product of the quotient integrals of $w_v$. Thus

$$
\int\beta_c(y)\prod_v w_v(y_v)\,dy
=\nu\prod_v\int_{\mathcal U_v\backslash G_v}w_v .
$$

[Integral of the class cutoff along the unipotents](/proof/notes?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean#l24-fillinglintegral_classcutoff_eq_unipcovolume) · [Lean source · Unfold Haar measure and extract the covolume](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=58#L53)

## Absolute convergence and the cutoff error

### L64 amplitudeAbs_lt_top_and_cut_le

Put $n=\varrho+1$, $r=k+2n-1$, and let $f$ be the number of archimedean places and $\nu$ the unipotent covolume. At each place, take the left-unipotent-invariant majorant $A_v$ and finite measure $\mu_v$ of the cut pair. Set $A(y)=\prod_v A_v(y_v)$ and $\mu=\prod_v\mu_v$. The majorant bounds both the full and cut Bessel vectors, with

$$
A(z)\le\mu\{h:\text{each }z_vh_v\text{ lies in the truncation region}\},\qquad
\mu_v(G_v)\int_{\mathcal U_v\backslash G_v} A_v\le b^{2r^3}|I_v|.
$$

[The nonnegative local majorant and integral bounds](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair)

Fix $y$ and write $z_\gamma=\gamma_\infty^{-1}y$. If $h$ makes each $(z_\gamma)_vh_v$ lie in the truncation region, choose $u\in\mathcal U_d(g)$ with $u_\infty z_\gamma h$ in the frame box. Then $\gamma u^{-1}$ represents $\gamma$ in the same right unipotent coset and has unchanged finite reduction. For all $(d,\gamma)$, restrict the weight $\beta_d(z_\gamma)$ to the truncation indicator and apply the frame counting lemma. The real space of frame coordinates has dimension $2fnr$, so the sum of weights for each $h$ is at most $b^{6 n^2(2fnr)}$. Integrate in $h$, using the indicator-set measure to bound $A(z_\gamma)$, to get

$$
\sum_{d,\gamma}\beta_d(z_\gamma)A(z_\gamma)
\le b^{12fn^3r}\prod_v\mu_v(G_v).
$$

[Move a truncated point into the frame box](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l558-fillingexists_classunip_mul_mem_boxedpoints) · [Counting bound for frame weights](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l513-fillingtsum_classcutoff_box_le) · [Lean source · Count the translated points and integrate](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=83#L70)

Since $\|W(z)\|\le A(z)$, the preceding inequality gives a uniform pointwise bound. Multiply it by $\beta_c(y)A(y)$ and integrate. The orbit integral of $\beta_c$ is $\nu$, giving

$$
\sum_{d,\gamma}\int \beta_c(y)\beta_d(z_\gamma)A(y)A(z_\gamma)\,dy
\le \nu b^{12fn^3r+2fr^3}\,C_B,\qquad C_B=\prod_v|I_v|.
$$

The Bessel-kernel norm is bounded by $A(y)A(z_\gamma)$, so finiteness of the right side proves finiteness of the absolute amplitude sum. [Lean source · Orbit integrals and the product majorant](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=90#L83)

If the full and cut kernels differ, at some place the full and cut vectors differ at one of the two endpoints. At that place the majorant gives an extra factor $b^{-3r^3 f}$ for both vectors. The norm of the kernel difference is therefore at most $2 b^{-3r^3 f}A(y)A(z_\gamma)$. With the integral bound and $C_B\le b^{2kf}$, the total error is at most

$$
2\nu b^{f(12n^3r-r^3+2k)}
\le \tfrac12\nu b^{-k^3f}.
$$

Finally $r^3-k^3\ge nr^2\ge12n^3r+2k+2$. The first inequality uses $r-k\ge n$. The second uses $r\ge16n^2$, $k\le r$, and $n\ge1$. Then $b\ge2$ and $f\ge1$ absorb the factor $2$. [Lean source · Extract decay on the support of the kernel difference](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=106#L91)

[Lean source](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=106#L64)

### L110 summable_amplitude

The norm of each amplitude is at most the corresponding absolute amplitude. The latter sum is finite by the preceding result, so the vector amplitudes are absolutely summable and hence summable. [Lean source · Deduce summability from the nonnegative norm sum](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=111#L108)

## Reweighting orbits and transformation formulas

### L119 hasSum_amplitudeSum_change_of_weight

Let $T$ be stable under both rational unipotent actions and put $\Delta=\mathcal U_c(g)\times\mathcal U_{c'}(g)$. Its action on a rational term and an archimedean point is

$$
(u,u')\cdot(\gamma,y)=(u\gamma(u')^{-1},u_\infty y).
$$

The definition of the class unipotents preserves the reduction class $(c,s,c')$, and stability keeps a term in $T$. The rational action permutes terms, and the archimedean action is a Haar-preserving left translation. Thus they preserve the product measure. Both characters are $1$ on the respective class unipotents, so the kernel is invariant. The orbit sum of the original weight $\beta_c(y)\beta_{c'}(\gamma_\infty^{-1}y)$ is $1$ because each cutoff sum is $1$. [Lean source · Measure preservation, kernel invariance, and cutoff normalization](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=141#L125)

Let the new weight $\varphi(\gamma,y)$ be nonnegative and measurable with orbit sum $1$. For any invariant nonnegative function, both weighted product-measure integrals equal its orbit-measure integral. Apply this to the kernel norm. Its integral with the original weight is finite, so it is integrable with the new weight. Each point has counting mass $1$, hence every integral indexed by $\gamma$ is integrable. Next apply the identity to the kernel and use Fubini on the product integral to show the amplitude sum is unchanged. Applying it to the norm of the difference of the two kernels preserves the original error bound. [Lean source · Compare the cutoffs on the quotient and unfold the counting integral](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=158#L142)

[Lean source](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=158#L119)

### L163 amplitudeSum_move

Let $\sigma$ be a term for $(c,t,c_1)$ and $\sigma'$ a term for $(c',t',c_1')$, both in the Bessel subgroup. The multiplication and inversion rules give

$$
\gamma\longmapsto\sigma\gamma(\sigma')^{-1}
$$

This is a bijection from terms of $(c_1,s,c_1')$ to terms of $(c,t s(t')^{-1},c')$, preserving $T$ by hypothesis. Conjugation by $\sigma$ sends $\mathcal U_{c_1}(g)$ to $\mathcal U_c(g)$. The Bessel subgroup normalizes the unipotent group, and conjugation by the position matrix of $\sigma$ preserves the principal congruence level. The matrix $\sigma'$ gives the corresponding comparison on the right. [Lean source · The term bijection and conjugation of class unipotents](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=173#L160)

On the source terms use the weight $\beta_c(\sigma_\infty y)\beta_{c'}(\sigma'_\infty\gamma_\infty^{-1}y)$. Its orbit sum is $1$ by the two conjugation identities. Change to this weight in the source sum. Then substitute $y\mapsto\sigma_\infty y$ and reindex the rational terms by the bijection. The given continuous linear operator $L$ sends the source kernel to the target kernel, so it commutes with the integrals and convergent sums. The target amplitude sum is $L$ applied to the source amplitude sum. [Lean source · Reweight before applying the linear map to the kernel](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=179#L174)

[Lean source](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=179#L163)

### L181 amplitudeSum_besselU_mul

For integral finite unipotents $u,u'$, choose rational approximations $x,x'$. Their class position matrices have the same reductions as those of $u,u'$ and their finite unipotent characters agree as well. Apply the preceding amplitude transport formula to $x,x'$. Stability gives the required invariance of $T$, and kernel equivariance makes $L$ multiplication by $\chi_\mathcal U(u)^{-1}\chi_\mathcal U(u')$. The formula on finite reduction follows. [Rational approximation preserving reduction and phase](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l152-fillingexists_rat_approx_unipotentchar_eq) · [Lean source · Apply amplitude transport to the approximations](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=187#L181)

### L192 amplitudeSum_eq_zero_of_not_agrees

If $\mathrm{Agrees}(s)$ fails, take finite unipotents $u,u'$ with $\bar u s=s\bar u'$ and unequal characters. Their action fixes the finite class $s$ and multiplies the amplitude sum by $\chi_\mathcal U(u)^{-1}\chi_\mathcal U(u')\ne1$. Thus the amplitude sum equals itself times a scalar different from $1$ and must vanish. [Lean source · A nontrivial phase acts on the same reduction class](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=194#L189)

### L201 amplitudeSum_besselS_one

Let $T$ be the rational Bessel subgroup and take residue class $1$. An admissible term $\gamma$ forces $c=c'$ by the principal level and class representative conditions. Then $\gamma\in\mathcal U_c(g)$. For $c\ne c'$ the term set is empty, so the sum is zero. For $c=c'$ use the new weight $\varphi(\gamma,y)=1_{\gamma=1}\beta_c(y)$. For each $u$, the equation $u\gamma(u')^{-1}=1$ forces $u'=u\gamma$ in $\mathcal U_c(g)$. Only the normalized sum of $\beta_c$ remains, and it is $1$. [A Bessel term of identity residue belongs to its class unipotents](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l145-fillingeq_and_mem_classunip_of_bessels) · [Lean source · Use an orbit weight supported at the identity term](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=212#L198)

It remains to compute the $(i,j)$ amplitude of the identity term, $\int\beta_c(y)W_i(y)\overline{W_j(y)}\,dy$. The two local unipotent phases cancel, so their product is invariant at each archimedean place. Passing to the quotient extracts $\nu$ from $\beta_c$. Orthonormality of the full Bessel vectors on the local quotients gives the factors $\delta_{i_v,j_v}$. The result is $\nu$ when $i=j$ and zero otherwise. [Quotient-integral orthogonality of the full Bessel vector](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean#l10-besselsystemorthonormal) · [Lean source · Extract the covolume and compute the coordinate pairings](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=220#L212)

[Lean source](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=220#L201)
