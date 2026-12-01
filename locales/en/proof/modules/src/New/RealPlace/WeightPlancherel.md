# Integrals of the weights and Plancherel bounds in fibers

Let $g_0$ be the unit of the level, $n=\varrho+1$, $D=|\iota|$, and $s$ the exponent in the volume weights. Write $\eta_{<j}$ for the convolution of the first $j$ Heisenberg measures and $\mathcal P_j(g,gx)$ for the volume weight of the first $j$ levels. [Definitions of the level data and the volume weights](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l76-levelfloorvalues)

## Floor mass and volume weights

### L20 Gauge.floorMassLe_of_chart

Suppose $f$ is left invariant under $Q_{b+1}$. For arbitrary $g$, we bound the $\theta_b$-integral of $f(\sigma g)$ over those points where $\sigma g$ is near at level $b+1$. If $g$ is not near at level $b$, the domain is empty in $H_b$. Otherwise choose $\xi\in Q_b$ with $\xi g$ in the box. The integrand multiplied by the near-set indicator remains left $Q_{b+1}$-invariant. The right-translation formula for $\theta_b$ therefore permits replacing $g$ by $\xi g$. [Nearness descends to the lower level](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l31-levelisnearof_floorgroup_mul) · [Right-translation formula for the level measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l159-levellintegral_floormeasure_mul_right) · [Lean source · Reducing to a base point in the box](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=30#L20)

Inside the box, $g$ has size $1$. When $\sigma g$ is near at level $b+1$, the orbit point $v=\sigma^{-1}f_{b+1}$ has size $7$. Assume that for each $g$ in the box there is a nonnegative measurable $\Psi$ with $f(\sigma g)\le\Psi(v)$ on $H_b$. The integral of $\Psi$ over the size-$7$ set against the quadric measure is at most $K$. The orbit-point pushforward of $\theta_b$ is the quadric measure, so the required integral is at most $K$. [Size of the orbit point](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l196-gaugeorbitpoint_mem_vecsofsize) · [Pushforward measure of the orbit point](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l95-levelmeasurepreserving_orbitpoint) · [Lean source · Bounding the integral on the orbit set of the required size](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=31#L27)

[Lean source](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=31#L20)

### L35 Gauge.floorMassLe_floorWeight_div

Fix a position $x$. The ratio of the consecutive weights is $\operatorname{vol}(\mathfrak g_a(g,gx))^{-s}$, which is unchanged by left translation by $Q_{a+1}$. For $g$ in the box, use the gauge majorant $\phi$ for the orthonormal coordinates with additional linear constraint zero. Let $v=\sigma^{-1}f_{a+1}$ and let $u$ be the orthonormal coordinates of $v$. For any admissible coordinate vector $w$ in the gauge, use the witness $\sigma F_{\mathrm{orth}}w$. Its earlier dual coordinates vanish. After cancelling the common factor $\sigma$, the two near-vector conditions are exactly those defining admissibility of $w$. The dual coordinate at $a$ is $\langle u,w\rangle$, so all these inner products lie in $\mathfrak g_a(\sigma g,\sigma gx)$. The first volume bound for $\phi$ gives the upper bound $\phi(u)^s$ for the inverse volume to the power $s$. [Formula for consecutive volume weights](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l68-levelfloorweight_succ) · [Lean source · Using inner products in the orthonormal coordinates as attainable values](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=45#L35)

Apply the preceding chart estimate with $\Psi(v)=\phi(F_{\mathrm{orth}}^*Jv)^s$. The quadric fiber bound for orbit points of size $7$ contributes $\Lambda^{99n(7+6)}$. The remaining integral in the orthonormal coordinates is over size at most $11$, where the gauge gives $\int\phi^s\le\Lambda^{99n(11+1)}$. The product is at most $\Lambda^{10^4n}$. [Fiber integration in the orthonormal coordinates](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l175-gaugesetlintegral_orthonormalpart_le) · [Lean source · Combining the two power bounds](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=41#L33)

### L49 Gauge.floorMassLe_one

Take $f=\Psi=1$ in the chart estimate. The fiber bound in the hypothesis bounds the mass of the size-$7$ quadric by $M$ times the volume of the box of size $11$ in the orthonormal coordinates. The box is a product of $D$ scalar sets, giving total floor mass at most $M\operatorname{vol}(B_{11})^D$. [Lean source · The constant function and the volume of a coordinate product box](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=52#L47)

### L56 Gauge.floorConst

The constant at level $l$ is $\operatorname{floorModulus}(l,g_0)c^D\Lambda^{4600n}$. The factors come from Heisenberg change of variables, the Plancherel constant, and the size and fiber estimates at this level. [Lean source · Constant at level $l$](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=56#L54)

### L62 Gauge.lintegral_floorWeight_le

Let $j\le\varrho$ and let $g$ be near at level $j$. We bound the $\eta_{<j}$-integral of $\mathcal P_j(g,\nu y)$ over the points where $g^{-1}\nu y$ is a position of the required size by $\prod_{l<j}K_l$. Factor the near-point witness as $\gamma u$ with $\gamma\in H_j$ and $u\in\mathcal N_{<j}$. Replace the base point by $\gamma ug$ in the box and the second point by $\gamma y$. The earlier unipotent convolution commutes with the point mass at $\gamma$ and is invariant under unipotent translations. Together with invariance of the weight under simultaneous left translation and of the relative position condition, this gives equality of the two integrals. [The Heisenberg convolution commutes with higher-level point masses](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l447-ascconv_heisenbergmeasure_dirac_comm) · [Earlier unipotent translations preserve the convolution measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l455-ascconv_heisenbergmeasure_invariant) · [Lean source · Moving the base point into the box](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=70#L58)

Induct over the levels. At level zero the weight is $1$ and the measure is the point mass at the identity. At level $a+1$, if the integral is nonzero then some $\tau\in\mathcal N_{<a+1}$ gives a position $g^{-1}\tau y$ of the required size. Use right translation to replace $y$ by $\tau y$. Expand the convolution, fixing $h=\nu_a(v,\beta)$ and integrating over the earlier unipotent variable $\nu$. When $g^{-1}\nu h y$ also has the required position size, compare it with $g^{-1}y$ using the near-identity estimate. This gives size at most $14$ for $(h^{-1}\nu^{-1}-I)/g_0$. Since $h$ normalizes the earlier unipotent group, this gives the column size required by the Heisenberg integral bound. [Near-identity estimate](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l188-gaugeconj_mul_inv_close_to_one) · [Lean source · Translating the support and expanding the convolution](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=80#L71)

Write $\mathcal P_{a+1}=\mathcal P_a\operatorname{vol}(\mathfrak g_a)^s$. If $c\in\mathfrak g_a(g,\nu h y)$ is witnessed by $w_0$, then $w_0$ has earlier dual coordinates zero and current dual coordinate $c$. For an admissible orthonormal coordinate vector $w$ in the gauge, use $w_0$ and $F_{\mathrm{orth}}w$ to produce the two pairs of nearby vectors at positions $g^{-1}\nu h y$ and $g^{-1}y$. Subtract their Hermitian pairings and divide by $g_0$. The earlier dual coordinates vanish, leaving $\langle c v/g_0,F_{\mathrm{orth}}w\rangle$. This places $\mathfrak g_a$ inside the second volume-control set of the gauge, so the new weight factor is at most $\phi(F_{\mathrm{orth}}^*J(v/g_0))^s$. This factor is independent of $\nu$, and induction bounds the integral of the earlier weight. Apply the size-$14$ Heisenberg bound to the remaining $h$ integral and then the fiber bound for the floor volume. The total $\Lambda$ exponent is at most $16+99n(14+6)+99n(18+1)\le4600n$. There is also the factor $\operatorname{floorModulus}(a,g_0)$, and we may multiply by $c^D\ge1$ for the Plancherel constant. Thus the induction acquires one factor $K_a$. [Heisenberg integral bound](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l153-gaugelintegral_heisenbergmeasure_le) · [Lean source · Bounding the new volume factor and completing the induction](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=90#L81)

[Lean source](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=90#L62)

### L93 Gauge.globalConst

For the comparison of weights across levels use $C_\Gamma=\Lambda^{10^6n^3}$. The factor $\Lambda^{10^6n^2}$ at each step occurs at most $n$ times, so their product is bounded by this constant. [Lean source · Constant for the full stack of levels](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=93#L92)

### L98 Gauge.lintegral_mul_invWeight_le

Let $p$ satisfy the head condition of length $j\le\varrho$, let $x$ be a position, and let $\rho$ be an $s$-finite measure. Suppose $\Phi\ge0$ is measurable, left invariant under $Q_b$, and zero outside the near points at level $b$, with $j\le b$. Expand $\eta_{<j}*\rho$. Since $\eta_{<j}$ is carried by $\mathcal N_{<j}\subseteq Q_b$, pull out $\Phi(\nu y)=\Phi(y)$. It suffices to bound $I_j(y)=\int \operatorname{invWeight}_j(x,w_p\nu y)\,d\eta_{<j}(\nu)$ when $\Phi(y)\ne0$. Then $y$ is near at level $j$. Factor the witness into an $H_j$ factor and an earlier unipotent factor. The first commutes with $w_p$ and preserves the inverse weight, and the second preserves the Heisenberg convolution. Thus we can use $y$ in the box. [Left invariance of the inverse weight](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l80-levelinvweight_mul) · [Lean source · Pulling out $\Phi$ and moving to the box](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=111#L95)

Induct on $j$. At level zero the inverse weight is at most $1$. For the step expand $\eta_{<a+1}=\eta_a*\eta_{<a}$ and fix the earlier-level multiplier $\nu$. If the new inverse weight is nonzero, $w_{p,a+1}h\nu y$ is near at level $a+1$. Apply the dual-column size bound to the conjugate head $\bar p$ and use Heisenberg scale $u=(-\bar p_a)^{-1}$. The scalar $\bar p_a$ and the column have size $10n$. Subtracting the identity column and multiplying by $\bar p_a$ up to sign gives size at most $20n+1$ for the column difference divided by $u$. Factor the consecutive inverse weights. Weyl factorization and the floor of $h$ make the earlier inverse weight depend only on $\nu$, so we can apply induction after integration over $\eta_a$. [Size of the dual columns from the head condition](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l158-sizehead_entries_mem_ofsize) · [Lean source · Expanding the next level and bounding the column difference](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=128#L112)

For the new inverse volume, let $\operatorname{pr}_A$ project onto the original isotropic coordinates and impose $\operatorname{pr}_A\nu F_{\mathrm{orth}}w=0$ on the admissible vectors of the gauge. Then $w_{p,a+1}h\nu F_{\mathrm{orth}}w$ witnesses an attainable value. Earlier dual coordinates vanish by the constraint and the lower-level unipotent structure, and the new dual coordinate is the inner product after scaling. Thus the volume of the inner-product image bounds the volume of $\mathfrak g_a$ from below, and the first gauge condition bounds its reciprocal by $\phi$. Apply the Heisenberg integral bound and the floor volume fiber bound. The new modulus is $\operatorname{floorModulus}(a,u)=\operatorname{floorModulus}(a,p_a^{-1})$ and the remaining factors are at most $\Lambda^{10^6n^2}$. Multiply over the layers and use $j\le n$ to get $I_j(y)\le C_\Gamma\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})$, then multiply by $\int\Phi\,d\rho$. [Fiber bound for the volume at the level](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l141-gaugehasfibrebound_floorvolume) · [Lean source · Constructing witnesses for the level values and combining the bounds](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=135#L124)

[Lean source](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=135#L98)

## Fourier integrals in the fibers

### L141 Gauge.amplitude_support_and_plancherel

Assume $t\in H_b$ and $t^{-1}q\in\mathcal N_{<b}$, with $qx$ of size $j$, and put $f(\sigma)=k_{b+1}(\sigma x,\sigma y)$. The level measure $\theta_b$ is carried by $H_b$. Within this subgroup, wherever $f(\sigma)\ne0$, the point $\sigma x$ is near at level $b+1$. Conjugating $t^{-1}q$ by $\sigma$ gives a left multiplier in the earlier unipotent subgroup, so $(\sigma t^{-1})qx$ is also near at level $b+1$. The orbit-point size bound gives size $j+6$ for $z=t\sigma^{-1}f_{b+1}$. [Orbit-point size bound](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l196-gaugeorbitpoint_mem_vecsofsize) · [Lean source · Bounding the orbit support of the kernel](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=152#L137)

The averaged kernel is invariant under the orbit stabilizer, so $f$ factors through the orbit point. In the $z$ coordinate, the pushforward of $\theta_b$ is the quadric measure $\delta_b$. The kernel becomes $\widetilde f(z)$ and may be set to zero off the size-$j+6$ set. For any unit frequency $\xi$ and fixed shift vector $y'$, the amplitude is $\int\psi(\xi h(v+y',z))\widetilde f(z)\,d\delta_b(z)$. In the quadric chart write $z$ as $(p',w',z')$ for the fixed, orthonormal, and fiber coordinates. Write the output $v$ similarly as $(p,w,\zeta)$. The part of the pairing involving $w$ is $\bar w\cdot w'$. The part involving $\zeta$ pairs only with $p'$, contributing a unit-modulus factor. The absolute value of the amplitude is therefore bounded by [Factoring an invariant function through the orbit point](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l434-exists_factor_orbitpoint)

$$
\int \bigl|\mathcal F_\xi H_{p,p'}(w)\bigr|\,dp'
$$

Here $H_{p,p'}(w')$ is obtained by multiplying $\widetilde f$ by the remaining character and integrating over the input fiber. Integrability comes from the convolution integral of the kernel and the unit modulus of the character. [Invariance of the kernel under the orbit stabilizer](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l53-levelispairingkernelupperpairing_invariant) · [Lean source · Pushing forward and separating the character in orthonormal coordinates](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=169#L153) · [Lean source · Reading the remaining phase from the Gram blocks](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=188#L182)

First apply Cauchy–Schwarz on the input fiber. The mass of the support within the fiber is at most $\mu(p')$, so $\int |H_{p,p'}|^2dw'$ is at most $\mu(p')$ times the integral of the squared modulus of $\widetilde f$ on that slice. Plancherel in $w$ contributes $(c/\operatorname{md}\xi)^D$. Expand the square of the $p'$ integral as a product of two integrals, and use Cauchy–Schwarz in $w$. The bound $\int\mu\le\Lambda^{99n(j+12)}$ combines the two square-root integrals into the following bound, uniform for fixed $p$.

$$
\int\left(\int |\mathcal F_\xi H_{p,p'}(w)|\,dp'\right)^2dw
\le \Lambda^{99n(j+12)}(c/\operatorname{md}\xi)^D\int |f|^2\,d\theta_b .
$$

Finally, apply the fiber bound of size $i$ to the output measure, introducing its total factor $M$. [Local Plancherel inequality](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l466-placeplancherel_inequality) · [Fiber integral comparison](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l108-gaugesetlintegral_le_of_hasfibrebound) · [Lean source · The two squared integrals and the fiber mass](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=181#L170)

[Lean source](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=188#L141)

### L194 Gauge.parseval_heisenbergMeasure_of_box

On the Heisenberg level, suppose $\Phi$ vanishes outside $S$ and satisfies $\Phi(n)\le C|k_{a+1}(n^\varepsilon x,ny)|^2$. If the integral is nonzero choose a center $m\in S\cap\mathcal N_a$. Assume there are correction elements $s\in Q_{a+1}\cap H_a$ and $q\in\mathcal N_{<a+1}$ with $sqx$ of size $i$. Also assume that for each $n\in S$ there is $\nu\in\mathcal N_{<a}$ such that $u^{-1}(\nu\,sm(sn)^{-1}-I)e_a^*$ has size $j$. Factor $s$ as $tr$ with $t\in H_{a+1}$ and $r\in\mathcal N_a$. The Heisenberg measure is invariant under both translations in this group and commutes with the point mass at $t$, so use the measure-preserving substitution $n=s^{-1}hsm$. Then $sm(sn)^{-1}=h^{-1}$, and the column hypothesis gives the size-$j$ support condition for the integral in $h$. [Translations and commutation for Heisenberg measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l356-heisenbergmeasure_mconv_dirac "Starts at the first subsection for these definitions or lemmas") · [Lean source · Choosing a center and changing variables](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=212#L194)

Write $k_{a+1}(n^\varepsilon x,ny)$ as the next-level integral over $\sigma\in H_{a+1}$. Let $d$ be the twisting element of the kernel and $\operatorname{sr}$ the simple-root sum. Assume each $h_0\in\mathcal N_a$ satisfies $(\operatorname{sr}(dh_0d^{-1})-\operatorname{sr}(h_0^\varepsilon))/g_0=\xi\operatorname{sr}(h_0)$. Apply the kernel transformation law and this identity to $h_0=\sigma n\sigma^{-1}$. The integrand is $k_{a+2}(\sigma x,\sigma y)$ times $\psi(\xi\operatorname{sr}(\sigma n\sigma^{-1}))$. If $v_h,v_m$ are the vector coordinates of $h,m$, then the vector coordinate of $n$ is $t^{-1}v_h+v_m$. The simple-root formula writes the character as

$$
\psi\!\left(-\xi\bar u\,
h_{\!J}(u^{-1}v_h+u^{-1}t v_m,\ t\,\sigma^{-1}f_{a+2})\right),
$$

Here $h_{\!J}$ is the Hermitian form, conjugate-linear in the first variable. This is the preceding amplitude with frequency $-\xi\bar u$, whose modulus is $\operatorname{md}(\xi u)$. Apply the size-$j$ Heisenberg bound, the fiber bound for the floor volume, and the amplitude estimate to obtain the factor

$$
C\,\operatorname{floorModulus}(a,u)
\left(\frac{c}{\operatorname{md}(\xi u)}\right)^D
\Lambda^{j+2+99n(j+6)+99n(i+12)} .
$$

This multiplies the $\theta_{a+1}$-integral of the squared kernel $k_{a+2}$. The exponent is at most $100n(i+j+31)$, proving the claimed estimate. [Simple-root coordinate formula for the character](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l217-simplerootsum_conj_heisenbergelem) · [Lean source · Writing the phase as an amplitude and inserting the constants](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=220#L210)

[Lean source](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=220#L194)
