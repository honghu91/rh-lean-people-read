# Energy of cut amplitudes and the Schur bound

Put $o=\varrho$, $n=o+1$, and $r=k+2o+1$, with $k$ the positive-definite rank and $f$ the number of archimedean places. Write $C_B=\prod_v |I_v|$ for the number of Bessel coordinates, $\nu$ for the unipotent covolume, and $\tau=b^{kf/4}$. Let $A_T$ and $A_T^\flat$ be the amplitude sums for the full and cut Bessel functions. We estimate the cutoff error, the top-level open-cell mass, and the Schur integral. [Proof · Absolute convergence and cutoff error for amplitude sums](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le)

The frame determinant and the Hua integral give an integrable bound for the volume ratio. [Proof · Integrable bound for archimedean frame volumes](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l164-exists_kernel_framevolume_le)

To use these weights on a double coset, group by lattice congruences and translate the parameters to bound the absolute amplitude sum. [Proof · Schur estimate on a thin double coset](/proof/notes?file=src%2FNew%2FFilling%2FThinClasses.lean)

## Sums of squares and the cutoff error

### L20 Filling.energy

For a vector family $A$ indexed by classes $c,c'$ and finite reduction $s$, its energy is

$$
\mathcal E_\Omega(A)=\nu^{-2}\sum_{c,c'}\sum_{s\in\Omega}\|A(c,s,c')\|^2.
$$

Here $s$ ranges over the elements of the finite reduction group in $\Omega$. [Lean source · Define the normalized sum of squares](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=20#L17)

### L24 Filling.linkEnergy

Write $\operatorname{link}(\gamma)$ for the term's link. For a link set $\mathcal R$, sum the amplitudes within each link, then take the sum of squares over $(c,c',s,\Lambda)$

$$
\sum_{c,c'}\sum_{s\in\Omega'}\sum_{\Lambda\in\mathcal R}
\bigl\|A_{T\cap\operatorname{link}^{-1}(\{\Lambda\})}(c,s,c')\bigr\|_{\mathrm e}^{\,2},
$$

The subscript restricts to terms with link $\Lambda$. The norm here takes values in $[0,\infty]$, and the total is taken before division by $\nu^2$. [Lean source · Sum and take the norm separately for each link](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=25#L22)

### L30 Filling.amplitudeSum_split

Fix $(c,s,c')$. Partition the corresponding terms of $T$ by membership in $U$. Both amplitude families are absolutely summable, so splitting the sum gives $A_T=A_{T\cap U^{\mathrm c}}+A_{T\cap U}$. The coordinate identities give the vector-family identity. [Proof · Absolute summability of the rational amplitudes](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l110-summable_amplitude) · [Lean source · Split the sum over a disjoint union](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=32#L30)

### L35 Filling.energy_add_le

Let $\varepsilon>0$. The triangle inequality and $(\sqrt{\varepsilon}\|A\|-\|B\|/\sqrt{\varepsilon})^2\ge0$ give

$$
\|A+B\|^2\le(1+\varepsilon)\|A\|^2+(1+\varepsilon^{-1})\|B\|^2.
$$

Multiply each term by $\nu^{-2}$ and sum to obtain the energy bound with the same coefficients. [Lean source · Young's inequality for the cross term](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=38#L35)

### L43 Filling.energy_sub_cut_le

By summability, $A_U-A_U^\flat$ is a sum of weighted integrals of kernel differences. First use the triangle inequality to bound the amplitude difference at each $c'$ by the nonnegative integral sum of the corresponding norm differences. For fixed $c,s$, the cutoff estimate bounds the sum over $c'$ by $\nu b^{-k^3 f}/2$. Since the sum of squares of nonnegative terms is at most the square of their sum,

$$
\mathcal E_\Omega(A_U-A_U^\flat)
\le \#\{\text{class}\}\,|G_{\rm res}|\,b^{-2k^3 f}/4.
$$

At each residue field $\mathrm{GL}_r$ is contained in the set of all $r$-square matrices. Each of the two level primes has $f$ chosen places, so $|G_{\rm res}|\le g^{fr^2}\le b^{23fr^2}$. With $r\le2k$ and $k\ge1000(2n)^9$, one gets $2k^3-23r^2\ge 2k^2(k-46)\ge30$. The number of classes is at most $D_1=|\overline{\mathcal S}|\#\{\text{class}\}C_B$, since both extra factors are at least $1$. The energy is therefore at most $b^{-30}D_1$. [Proof · Total kernel difference for the two fixed indices](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le) · [Lean source · Combine class counts, the finite group order, and the decay exponent](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=58#L43)

## Sizes of term classes and top-level mass

### L65 Filling.classSize

Put $M_0=|\overline{\mathcal S}|\#\{\text{class}\}/N^{kf}$, and let $D$ and $D_1$ be the main and Bessel energies. The size bound for a term class at level $j$ is

$$
a_j(x)=\tau^2\sqrt{\frac{D_j}{M_0g^{2\min(o,j)kf}x^{k+1}}},
\qquad
D_j=\begin{cases} D,&j=n,\\ \tau^{13-32j}D_1,&j\le o.\end{cases}
$$

Later $x$ is the product of local absolute values of the top-level discriminant, or the absolute value of the nonzero principal minor at a lower level. [Lean source · Define the class-size bound](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=67#L63)

### L72 Filling.IsNear.le_classSize_and_cellMass_le

Take a near term $\gamma$ and put $z_v=|\Phi_v(\mathfrak g(\gamma))|$, $x=\prod_v z_v\ge1$. Every $z_v$ is positive. Set $a=a_n(x)$. At each place the squared top principal minor of a near term is at most $b^{11n^3}$, and $0\le z_v\le |\Phi_v(D_n(\gamma))|^2$. Hence $x\le b^{11n^3 f}$. Admissibility gives $D\ge\tau^{44} D_1$, and $D_1/M_0=C_B N^{kf}\ge1$. Thus

$$
a\ge b^{-f(46ok+11n^3(k+1))/2}\ge b^{-k^3 f}.
$$

The final step uses $k\ge46o$ and $k\ge22n^3$, making each of the two terms in parentheses at most $k^2$. [Proof · Principal minor bound for a near term](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l302-fillingisnearnorm_map_leadingminor_le) · [Lean source · Substitute the lower energy and upper minor bounds under the square root](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=87#L72)

Compute the product of the local open-cell masses $\mathcal M_v$. Set $H=10^5n^4$, $u_{va}=|\kappa_v|^{2(o-a)}/N$, and $P=\prod_{v,a}u_{va}^{k+2(o-a)}$. The archimedean frame discriminant is $G_v=(\prod_a u_{va})^2 z_v$. Write $c_G$ for the open-cell constant and $d_B=\prod_v\deg_v$. The local mass formula then gives

$$
\prod_v\mathcal M_v=
\frac{C_B^2\,2^{(k-1)f}b^{18n^3 H f}}
     {d_B c_G^f x^{H+k-1}}
\prod_{v,a}u_{va}^{-2(H+k-1)} .
$$

[Proof · Convert the archimedean frame discriminant](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l233-fillinggramdiscreal_realframegram_rattoinf) · [Local open-cell mass formula](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l44-cellmass)

Let $p_*=\mathrm{packetConst}$, $V_f=\operatorname{vol}(\widehat{\mathcal O})$, and $\delta=\mathrm{rd}_E$. Admissibility gives $p_*\le(1+b^{-9})D d_B c_G^f V_f^{-n}(\nu P/C_B)^2$. Divide the product of the masses by the target $(\nu a/2)^2$ and bound the reciprocal of $D d_B c_G^f\nu^2/C_B^2$ by this inequality. The ratio is at most

$$
\frac{4(1+b^{-9})\,2^{(k-1)f}b^{18n^3Hf}}{\tau^4}
\frac{M_0g^{2okf}}{p_* V_f^n}\,
x^{2-H}\prod_{v,a}u_{va}^{\,2(2(o-a)+1-H)}.
$$

Use $p_*=|\overline{\mathcal S}|\#\{\text{class}\}g^{fo(2k+2o+1)}c_*$ and $V_f=(\delta/2)^{-f}$, together with
$c_*=\bigl((2\pi)^k\delta^{1/2-k}/((k-1)! N^k)\bigr)^f$, to get

$$
2^{(k-1)f}\frac{M_0g^{2okf}}{p_* V_f^n}
=\left(\frac{(k-1)!\,\delta^{k+n-1/2}}
{2^{n+1}\pi^k\,g^{o(2o+1)}}\right)^{\! f}.
$$

[Mass condition and packet constant](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l271-fillingbesseldegree "Starts at the first subsection for these definitions or lemmas") · [Local Siegel constant](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l161-fillingsiegelconst) · [Volume of the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq)

Now $x^{2-H}\le1$, $u_{va}\ge 1/N$, and $2(2(o-a)+1-H)$ lies between $-2H$ and $0$. The product of all frame-scale factors is at most $N^{2Hnf}\le b^{120Hn^2 f}$. With $\delta\ge1$, $k\ge n$, and $k\delta\le b^{1/1000}$, the factorial and root discriminant factors satisfy

$$
(k-1)!\delta^{k+n-1/2}\le (k\delta)^{k+n}\le b^{k/500}.
$$

The denominator factor $2^{n+1}\pi^kg^{o(2o+1)}$ is at least $1$. Also $H(18n^3+120n^2)\le 3\cdot10^6n^7\le k/2$ by $n\ge10$ and $k\ge1000(2n)^9$. Finally $\tau^4=b^{kf}$, so the ratio is at most $8b^{-kf/3}\le1$. This proves $\prod_v\mathcal M_v\le(\nu a/2)^2$. [Lean source · Expand the mass formula and compare the scales](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=99#L88)

[Lean source](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=99#L72)

## Pair weights and averaging

### L103 Filling.boxCutoff

Let $\mathcal B$ be the set of points in the frame box satisfying the cutoff condition. Use the box cutoff $\beta_c^0=1_{\mathcal B}\beta_c$ to restrict the class cutoff to $\mathcal B$. [Lean source · Multiply by the frame-box indicator](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=103#L101) · [Conditions for a point in the box](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l106-fillingboxedpoints)

### L107 Filling.schurWeight

Write $\Delta_v(y_v)$ for the archimedean frame volume. With $z=\gamma_\infty^{-1}y$, the Schur weight is

$$
w_{c,\gamma}(y)=\beta_c^0(z)\prod_v
\left(\frac{\Delta_v(y_v)}{\Delta_v(z_v)}\right)^{k+n}.
$$

Positivity gives a well-defined ratio at every place. [Lean source · Multiply the cut weight at the inverse translate by the volume ratio](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=108#L105) · [Positivity of the frame volume](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l138-framevolume_pos)

### L114 Filling.schurIntegral

Put $K(y)=\prod_v\|W_v^\flat(y_v)\|^2$. The Schur integral is

$$
J(c,c',\gamma)=\int_{G_\infty}\beta_c^0(y)K(y)w_{c',\gamma}(y)\,dy.
$$

The first endpoint contributes the squared Bessel norm, and the second contributes the cutoff and volume ratio. [Lean source · Define the weighted nonnegative integral](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=115#L112)

### L121 Filling.inCut_of_besselKernel_ne_zero

The cut kernel is a tensor at $y$ and $\gamma_\infty^{-1}y$, whose norm is the product of the two sets of local Bessel norms. A nonzero kernel makes each factor nonzero. The support condition of each cut vector therefore puts both endpoints in the truncation region at every archimedean place. [Lean source · Nonvanishing of the product gives the local support conditions](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=123#L120)

### L125 Filling.measurable_boxCutoff

The box given by frame vector norms and the cutoff set given by the Bessel size are measurable. The class cutoff $\beta_c$ is measurable, so multiplying by the indicator of the boxed points preserves measurability. [Lean source · Combine measurability of the box and cutoff](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=126#L125)

### L128 Filling.measurable_schurWeight

The inverse translate $y\mapsto\gamma_\infty^{-1}y$ is continuous. The frame volumes are continuous from the matrix operations and norms, and they are positive. Thus the ratios and their powers are measurable. Multiplying by the box cutoff at the inverse translate gives measurability of the Schur weight. [Lean source · Use continuity, positivity, and measurability of the cutoff](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=129#L128)

### L131 Filling.amplitudeAbs_sq_le

In $J(c',c,\gamma^{-1})$ change variables to $z=\gamma_\infty^{-1}y$. Left Haar invariance makes this integral and $J(c,c',\gamma)$ use the same variable $y$. Their volume ratios are reciprocals. Wherever the absolute amplitude integrand is nonzero, the cut kernel puts both endpoints in the truncation region and both class cutoffs are nonzero. The support condition of the box partition then puts both points in the box. There the product of the two Schur integrands equals the square of the absolute amplitude integrand. The pointwise inequality also holds where the latter vanishes. Cauchy–Schwarz for nonnegative integrals gives

$$
\mathrm{amplitudeAbs}(c,c',\gamma)^2\le
J(c,c',\gamma)J(c',c,\gamma^{-1}).
$$

[Cauchy–Schwarz for nonnegative integrals](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l46-sq_lintegral_le) · [Lean source · Cancel the volume weights on the nonzero support](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=140#L131)

### L145 Filling.lintegral_boxCutoff_le_of_average

Let $U=\prod_v\mathcal U_v^0$ and let $\Gamma$ be the image of $\mathcal U_c^0(g)$ there. Suppose the nonnegative measurable function $F$ is left $\Gamma$-invariant. Let $s:X\to U$ be measurable, with $m(B)\ge1$. For every $u\in U$ and boxed point $y$, assume

$$
\int_B F(u s(x)y)\,dm(x)\le C.
$$

Write the class cutoff as $p\omega$, with $\sum_{\lambda\in\Gamma}p(\lambda y)=1$ and $\omega$ left $U$-invariant. The boxed-point set is left $U$-invariant as well. The function $K=\prod_v\|W_v^\flat\|^2$ is left $U$-invariant because the Bessel phase has modulus $1$. Unfold Haar measure along $U$. For each exterior representative $y$, the inner integral to bound is $I(y)=\int_U p(uy)F(uy)\,du$, with outer factor $\omega(y)1_{\mathcal B}(y)K(y)$. [Lean source · Choose a discrete-subgroup cutoff and unfold the orbit measure](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=160#L145)

Fix $t\in U$. Since $U$ is unimodular, $I(y)=\int_U p(ut y)F(ut y)\,du$. Insert $\sum_\lambda p(\lambda u y)=1$ and change variables by $u\mapsto\lambda u$ in its $\lambda$ term. Left $\Gamma$-invariance of $F$ gives $F(\lambda^{-1}ut y)=F(ut y)$ and $\sum_\lambda p(\lambda^{-1}ut y)=1$. Hence

$$
I(y)=\int_U p(uy)F(ut y)\,du .
$$

Set $t=s(x)$, integrate over $B$, and exchange the nonnegative integrals. For boxed $y$, use $m(B)\ge1$ and the averaging hypothesis to get $I(y)\le C\int_U p(uy)\,du$. Substituting into the outer integral gives

$$
\int \beta_c^0 K F\le C\int\beta_c^0 K\le C\int\beta_c K\le C\,\nu C_B .
$$

The last step replaces the orbit integral of the class cutoff by the covolume and uses the bound $|I_v|$ for the squared integral of each cut Bessel vector on its quotient. [Lean source · Move the cutoff, interchange integration, and use the average](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=169#L160) · [Proof · Extract the covolume from the class cutoff](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l54-lintegral_classcutoff_mul_prod)

[Lean source](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=169#L145)
