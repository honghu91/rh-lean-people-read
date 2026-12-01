# Layer-by-layer recursion and local bounds for Bessel kernel pairings

Let $F$ be the layer data, $\Gamma$ its gauge, $g_0$ the scaling unit of $F$, $n=\varrho+1$, and $D=|\iota|$. Write $\theta_l$ for the measure at layer $l$, $\eta_l$ for the Heisenberg measure at that layer, $\mathbb M$ for the measure of the full tower, and $\mathbb M_j$ for the stack of the first $j$ factors $\eta_l*\theta_l$. For sequences of units $p,q$, let $w_p,w_q$ be the Weyl elements of length $j$ and put $d=w_q^{-1}w_p$. Write $k_l$ for the kernel averaged against the convolution of the measures at layer $l$ and above. [Convolution factorization of the stack measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l193-levelstackmeasure_zero_eq) · [Recurrence for successive averages](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l42-levelispairingkernelupperpairing_eq_integral_succ) · [Weight integrals and Plancherel bounds](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean)

## Kernels, forms, and weights

### L32 Level.headDensity

Put $d_a=k+1+2\max(0,\varrho-a-1)$, where $k$ is the dimension of the definite part. For $a<\varrho$, $d_a$ is the dimension of the Heisenberg vector coordinates at layer $a$. The head density is $\kappa_j(p,q)=\prod_{a<j}\operatorname{md}(p_aq_a)^{d_a/2}$, where $p_a,q_a$ are units of the ring. [Dimension calculation](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l41-card_succ_le_floorof) · [Lean source · Product of the layerwise modulus factors](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=33#L30)

### L36 translatePairing

For vector-valued functions $W,W'$ and a group element $d$, define the kernel $k^d(x,y)=\langle W(x),W'(dy)\rangle$. The inner product is conjugate-linear in its first argument. [Lean source · Pairing with a left translate of the second function](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=36#L35)

### L40 Place.IsBessel

A Bessel function $W$ of frequency $\eta$ is bounded and measurable and satisfies $W(ux)=\psi(\eta\operatorname{simpleRootSum}(u))W(x)$ for every element $u$ of the Bessel unipotent subgroup. The root sum uses the superdiagonal entries of the frame block. [Lean source · Boundedness, measurability, and the character transformation law](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=41#L38)

### L45 Level.IsCut

A cut Bessel function $W$ has frequency $g_0^{-1}$. If $W(x)\ne0$, there is a Bessel unipotent element $u$ such that $ux$ belongs to the box. Thus the nonzero locus lies in the union of the left translates of the box by the unipotent subgroup. [Lean source · Choosing a representative in the box from a nonzero value](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=46#L43)

### L50 Level.pairingNorm

The pairing norm $\mathcal N(W,W')$ is the nonnegative integral of $|\langle W(x),W'(y)\rangle|^2$ with respect to $\theta_{\varrho+1}*\cdots*\theta_0$ in each of $x,y$. [Lean source · Square integral in the two variables](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=50#L48)

### L53 Level.formIntegrandOne

Fix the relative position $x$. Take the self-pairing kernel $k^1$ and the twisted kernel $k^d$, both defined using $W$ in the two slots. Multiply $k_j^1(g,gx)$ by the complex conjugate of $k_j^d(w^{-1}g,w^{-1}gx)$. [Lean source · Product of two averaged kernels](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=54#L52)

### L59 Level.formIntegrand

In the preceding integrand at layer $j+1$, use base point $\sigma g$, translating element $\sigma w_p\tau^{-1}$, and twist $d=w_q^{-1}w_p$. The conjugated kernel is then based at $\tau w_p^{-1}g$. Multiply by $\omega(\sigma\tau^{-1})$ and integrate each of $\sigma,\tau$ against $\theta_j$. [Lean source · The two integration variables at layer $j$](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=60#L56)

### L64 Level.floorForm

Integrate the preceding double integral over positions $x$ with respect to $\mathbb M$ and over base points $g$ with respect to $\mathbb M_j$. Multiply by the real value of the head density $\kappa_j(p,q)$ to obtain the layer-$j$ form $\mathcal I_j(p,q;\omega)$. [Lean source · Product measure for positions and base points](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=65#L62)

### L69 Level.formModulus

Fix the relative position $x$. Take the absolute value of the same double integral, then integrate over the base point against $\mathbb M_j$ to obtain $\mathcal F_j(x;\omega)$. [Lean source · Taking the modulus before integrating over the base point](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=69#L67)

### L74 Level.formMajorant

Put $P_j(k;g,y)=\int|k_{j+1}(\sigma g,\sigma y)|\,d\theta_j(\sigma)$. The majorant $\mathcal I_j^+(x)$ is the integral over $g$ against $\mathbb M_j$ of the product of $P_j(k^1;g,gx)$ and $P_j(k^d;w_p^{-1}g,w_p^{-1}gx)$. The self-pairing uses $W,W$, and the twisted pairing uses $W,W'$. [Lean source · Product of the two integrals of the kernel moduli](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=76#L71)

### L80 Gauge.selfNormProduct

Write $Z_0(x)$ for the layer-zero self-norm of the self-pairing kernel and $Z'_j(x)$ for the layer-$j$ self-norm of the twisted kernel. Put $C_\Gamma=\Lambda^{10^6n^3}$ for the global gauge constant. The product used in the squared bounds is

$$
\mathcal D_j(x)=
\left(\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})\right)^2
C_\Gamma^3 Z_0(x)Z'_j(x).
$$

[Definition of the self-norm](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l276-levelselfnorm) · [Lean source · Combining the head modulus factors and the global constant](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=81#L78)

### L92 frameGram_diag_mul

If $t\in Q_{b+1}\cap H_b$, the orbit-point stabilizer condition gives $tf_{b+1}=f_{b+1}$. Right multiplication by $t$ gives $h(f_{b+1},ytf_{b+1})=h(f_{b+1},yf_{b+1})$. For left multiplication, use that $t$ is an isometry, so $h(f_{b+1},tyf_{b+1})=h(t^{-1}f_{b+1},yf_{b+1})$, the same diagonal entry. [Lean source · Fixing a frame vector and preserving the form](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=96#L90)

## Small volumes and self-norms

### L101 Gauge.pivotModulus_sq_le_of_capped

Fix a position $x$ and a kernel $k$ satisfying the pairing-kernel conditions. Assume that whenever $\sigma\in H_l$ and $k(\sigma g,\sigma gx)\ne0$, some $l\le a<\varrho$ has layer-$a$ value-set volume at most $\epsilon$. Write $s$ for the volume exponent and $L=\Lambda^{10^4n}$. We prove by induction on $\varrho-l$ that

$$
P_l(k;g,gx)^2
\le \epsilon^s L^{\varrho-l}\,
\frac{B_l(g)}{\mathcal P_l(g,gx)}.
$$

The base case is $l\ge\varrho$. Here $P_l\ne0$ would furnish a nonzero value of the original kernel, which by hypothesis would require a layer $a$ in the empty range. Hence $P_l=0$ and the bound holds. [The pairing-kernel conditions](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l248-levelispairingkernel) · [A nonzero kernel value from a positive modulus integral](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l18-levelexists_ne_zero_of_pivotmodulus) · [Lean source · Base case of the descending induction](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=106#L98)

For $l<\varrho$, use Cauchy–Schwarz at layer $l$ with weight $u=\mathcal P_l/\mathcal P_{l+1}$, whose mass restricted to points near at the next layer is at most $L$. If the current value-set volume is at most $\epsilon$, then $\epsilon^s u\ge1$, and $A_l=\mathcal P_l|k_{l+1}|^2$ gives the required bound on the squared kernel. Otherwise, for $\tau\in H_{l+1}$, the left translation from $\sigma g$ to $\tau\sigma g$ preserves the current value set. A nonzero value of the original kernel must therefore be accompanied by a small volume at a higher layer. Apply $|k_{l+1}|\le P_{l+1}$ and the induction hypothesis to control the squared kernel by $B_{l+1}$. The two cases give

$$
|k_{l+1}(\sigma g,\sigma gx)|^2
\le u(\sigma g)\,
\epsilon^s L^{\varrho-l-1}
\frac{(A_l+B_{l+1})(\sigma g)}{\mathcal P_l(g,gx)}.
$$

The weight $\mathcal P_l$ is invariant under $H_l$. Integrating the factor that multiplies the weight in Cauchy–Schwarz gives $B_l$ times its constant coefficient. The mass bound for $u$ supplies the remaining factor and proves the claim. [Cauchy–Schwarz on a layer](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l84-levelispairingkernelpivotmodulus_sq_le) · [Layer mass of the inverse-volume weight](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l35-gaugefloormassle_floorweight_div) · [Lean source · Small volume at the current layer or at a higher layer](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=115#L107)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=115#L101)

### L120 Gauge.lintegral_selfNorm_le

Suppose $\mathbb M$ is Haar and $k$ is a pairing kernel at layer $j$, with $j\le\varrho$. Let $X$ be the positions for which the matrix $(x-1)/g_0$ has size at most $1$. Put $E=(\prod_{a<\varrho}K_a)\iint|k(g,y)|^2\,d\theta_{\rm all}(g)d\theta_{\rm all}(y)$, where $K_a$ is the layer-$a$ constant and $\theta_{\rm all}=\theta_n*\cdots*\theta_0$. We prove $\int_X Z_j(x)\,d\mathbb M(x)\le nE$. Induct downwards from $l=n$, factoring $\mathbb M=\eta_{<l}*\rho_l$ at each stage, with $\eta_{<l}$ the convolution of the first $l$ Heisenberg measures. Define

$$
U_l(g,y)=\int \mathbf 1_X(g^{-1}\nu y)\,d\eta_{<l}(\nu),\qquad
\Phi_l(g,y)=(+\infty\cdot U_l(g,y))\wedge|k_{l+1}(g,y)|^2 .
$$

Thus $\Phi_l$ retains the squared kernel precisely where the position can land in $X$ with positive mass. We maintain $lE+\int_X Z_l\,d\mathbb M\le nE$ and an upper bound of $E$ for the double integral of $\Phi_l$ multiplied by $\prod_{a<l,\,a<\varrho}K_a$. Integrate $g$ against $\theta_l*\cdots*\theta_0$ and $y$ against $\rho_l$, with $\rho_l$ s-finite. At $l=n$ we have $Z_n=0$ and $k_{n+1}=k$. In the convolution factorization of the full stack, the final Heisenberg factor $\eta_n$ is the unit point mass. Thus taking $\rho_n=\theta_{\rm all}$ gives both initial bounds. [Definition of the layer constant](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l56-gaugefloorconst) · [Lean source · Support cutoff and the two induction invariants](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=135#L117)

On passing from $l+1$ to $l$, take $\rho_l=\eta_l*\rho_{l+1}$. By $Z_l=Z_{l+1}+\int A_l$, the new contribution must be bounded by $E$. In this contribution, use left invariance of Haar measure to set $y=gx$ and expand $\mathbb M=\eta_{<l}*\rho_l$. A unipotent translation of $y$ changes the kernel only by a character of unit modulus. What remains in the unipotent integral is the position indicator times the volume weight. The weight integral bound supplies a factor $\prod_{a<l}K_a$. Where $U_l=0$ that integral is zero, so the remaining bound is exactly the one on the integral of $\Phi_l$. This bounds the new contribution by $E$. [Additive recurrence for the self-norm](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l93-levelispairingkernelselfnorm_eq_add_succ) · [Integral bound for the volume weight](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l62-gaugelintegral_floorweight_le) · [Lean source · Bounding the added contribution to the self-norm](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=148#L136)

To propagate the integral bound for $\Phi_l$, expand the factor $\theta_{l+1}$ in the convolution for the first variable at the preceding induction stage. The Haar factorization and commutation of $\eta_{<l+1}$ with point masses in $H_{l+1}$ allow the same left translation in both variables. Use $\rho_l=\eta_l*\rho_{l+1}$ to write the current inner integral as an integral against $\eta_l$. If $U_{l+1}(g,y)=0$, the convolution formula implies that the cutoff in that integral vanishes almost everywhere. Otherwise, for $l<\varrho$, apply the Heisenberg Plancherel bound to the $\eta_l$ integral. Here $\varepsilon=0$, and the twist commutes with $\mathcal N_l\subseteq H_l\subseteq H_j$, so the frequency and scaling unit in that bound are $g_0^{-1},g_0$. [Left translation after factoring Haar measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l211-levellintegral_mul_left_eq_of_factor) · [Lean source · Expanding the convolution and translating both variables](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=164#L149)

For the support condition in Plancherel, choose a near-point witness sending $g$ into the box and split it into a higher-layer correction and an earlier unipotent element. Every support point has a position witness $g^{-1}\mu n y\in X$. Compare two such witnesses using the same base point in the box and an allowed earlier unipotent correction. The relative matrix, after subtracting the identity and dividing by $g_0$, has size at most $14$. The base point in the box has size at most $1$, so the exponent of $\Lambda$ in Plancherel is $100n(1+14+31)=4600n$. The modulus and character factors yield $K_l$, and the remaining square integral is that of $\Phi_{l+1}$ with the same left translation in both variables. For $l=\varrho$, $\eta_l$ is the unit point mass, and Cauchy–Schwarz for the top measure, of mass at most $1$, gives the required bound. This propagates the bound on the truncated square integral and hence the self-norm bound. At $j$, discard the nonnegative term $jE$. [Bound for the conjugated relative difference](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l188-gaugeconj_mul_inv_close_to_one) · [Heisenberg Plancherel bound](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l194-gaugeparseval_heisenbergmeasure_of_box) · [Lean source · Support estimate and the top-layer case](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=175#L165)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=175#L120)

## Cut Bessel kernels

### L178 Level.enorm_floorForm_le

Apply the triangle inequality to the complex integral in $\mathcal I_j$, and use the iterated nonnegative integral for the two variables of $\mathbb M\times\mathbb M_j$. The inner integral is $\mathcal F_j(x;\omega)$. The absolute value of the real head density is at most its original extended nonnegative value, so $|\mathcal I_j|\le\kappa_j\int\mathcal F_j\,d\mathbb M$. [Lean source · Bounding the modulus of the form by an integral of moduli](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=181#L177)

### L183 Level.stackMeasure_top

At the top two layers, $\varrho$ and $n=\varrho+1$, the two Heisenberg measures are point masses at the identity and $\theta_n=\mu_H$. Thus $\operatorname{stackMeasure}(\varrho,2)=\mu_H*\theta_\varrho$. [Lean source · Removing the two identity point masses](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=184#L183)

### L186 Gauge.isCompact_hasMatSize

Matrices of size $j$ have every entry in the compact set $B_j$, so these matrices form a finite product of compact sets. The unitary group includes into the matrix space by a closed embedding, and the preimage of this compact set is compact. [Lean source · Pulling back a compact matrix set by a closed embedding](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=187#L186)

### L191 Level.IsCut.isNear_of_ne_zero

From $W(x)\ne0$, choose a Bessel unipotent element $u$ with $ux$ in the box. The Bessel unipotent subgroup lies in every $Q_j$, so the same $u$ witnesses that $x$ is near at layer $j$. [Lean source · Deriving nearness from the cutoff](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=192#L189)

### L197 Level.IsCut.formModulus_le_formMajorant

Apply the triangle inequality to both complex integrations defining $\mathcal F_j$. The bound $|\omega|\le1$ lets us omit that factor. The two remaining kernel moduli depend separately on $\sigma$ and $\tau$, so the double integral factors into the two corresponding $P_j$ integrals. Integrating over $g$ then gives $\mathcal I_j^+(x)$ with $W'=W$. [Lean source · Taking moduli and factoring the double integral](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=203#L194)

### L209 Gauge.hasMatSize_of_ne_zero

Let $p$ be a head of length $\varrho$ and let $x\in H_\varrho$. From $W(y)\ne0$, choose $u\in\mathcal N_{<\varrho}$ with $uy$ in the box. If $W((w_px)^{-1}y)\ne0$, then $x^{-1}w_p^{-1}y$ is near at layer $\varrho$. Since $x^{-1}\in H_\varrho$, the same nearness condition holds for $w_p^{-1}y$. The head-size lemma bounds the matrix size of $y$ by $60n^2$. [Matrix size from a head and two box conditions](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l168-sizehasmatsize_of_ishead) · [Lean source · The two nonzero values give the box conditions](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=213#L207)

### L218 Gauge.inner_besselCorrelation

Let $\mu$ be Haar, let $W$ be continuous and cut, let $p,q$ be heads of length $\varrho$, and let $x\in H_\varrho$. Put $J_W(\gamma)=\int W(y)\otimes W(\gamma^{-1}y)^*\,d\mu(y)$. Expand the inner product of $J_W(w_px)$ and $J_W(w_qx)$ as a sum over coordinates with two integration variables. Where a coordinate term is nonzero, the preceding size lemma restricts each of $y$ and $y'$ to a compact size set. Continuity makes the terms integrable for the product measure, so Fubini applies and the finite sums can be taken inside the integrals. Combining the coordinate sums into inner products gives

$$
\iint \langle W(y),W(y')\rangle\,
\overline{\langle W((w_px)^{-1}y),W((w_qx)^{-1}y')\rangle}
\,d\mu(y)\,d\mu(y').
$$

[Definition of the correlation tensor](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l49-besselcorrelation) · [Lean source · Compact support justifies the exchanges of integrals and sums](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=227#L215)

### L231 Gauge.isPairingKernel_translatePairing

Let $W$ be cut and let $W'$ be Bessel at the same frequency. The kernel $k^d(g,y)=\langle W(g),W'(dy)\rangle$ is measurable. Evaluate its layer-$l+1$ average at $(u g,v y)$ with $u,v\in\mathcal N_{<l}$. The averaging variable $\sigma$ belongs to $H_{l+1}$ almost everywhere. Moving the unipotent factors to the left gives $\sigma u\sigma^{-1}$ and $d\sigma v\sigma^{-1}d^{-1}$. Apply the two Bessel transformation laws. Conjugate-linearity gives a negative sign in the exponent from the first slot. Conjugation by $\sigma$ preserves the relevant superdiagonal root coordinates, so the common character factor is

$$
\psi\!\left(g_0^{-1}\bigl(
\operatorname{simpleRootSum}(d v d^{-1})-\operatorname{simpleRootSum}(u)
\bigr)\right).
$$

Both Weyl elements of length $j$ commute with $H_j$, so $d$ also commutes with $H_j$. [Lean source · Combining two Bessel characters into the kernel transformation law](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=250#L243)

The kernel modulus is bounded by the product of the two uniform bounds. A nonzero value requires the first argument to be near at the top layer $\varrho+2$. Thus only the part of the upper measure satisfying that nearness condition contributes to the average. The finite layer mass bounds give a uniform finite bound for the modulus integral. If $g$ is not near at layer $l$, then $\sigma g$ cannot lie in the cutoff support for almost every $\sigma\in H_l$ under the upper measure, and $k_l^d(g,y)=0$. This proves the integrability and support conditions for a pairing kernel. [Upper measure of the near set](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l41-leveluppermeasure_isnear_le) · [Lean source · Finite integral and support of the averaged kernel](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=242#L229)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=251#L231)

### L255 Gauge.isPairingKernel_self

In the preceding result, set $W'=W$ and take identical unit sequences for the two heads. The Weyl ratio is the identity, giving the pairing-kernel conditions for the self-pairing at every layer. [Lean source · The identity Weyl ratio](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=256#L253)

### L261 Level.formIntegrandOne_eq

Apply the recurrence to each of the two layer-$j$ averages, writing it as an average of the layer-$j+1$ kernel against $\theta_j$. Move complex conjugation inside the second integral. The product becomes the double integral with weight $\omega=1$ and second base point $\tau w_p^{-1}g$. [Recurrence for the averaged kernel](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l42-levelispairingkernelupperpairing_eq_integral_succ) · [Lean source · Expanding the two averages and moving conjugation inside](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=264#L258)

## Passing from one layer to the next

### L270 Level.integral_succ_floor_eq

Let $b\le\varrho$, and let $\theta_b$ be the law of $t=v(c)^{-1}\nu$, with measurable $v$, density $\rho(c)\,dc$ in $c$, and an s-finite measure $\zeta$ supported on $Q_{b+1}\cap H_b$ in $\nu$. Assume the density $\rho$ is measurable and finite almost everywhere. Write $\omega(s)=\psi(\eta Z_{bb}(s))$. In the double integral for $\mathcal I_b$, fix $\sigma\in H_b$ and set $\tau=t\sigma$. The conjugated kernel is invariant under the corresponding simultaneous left translation, and the frame diagonal entry is invariant under right multiplication by the stabilizer. Hence the integrand is invariant under left multiplication of $\tau$ by $Q_{b+1}\cap H_b$, as required by the right translation formula for the layer measure. After the substitution, $\sigma\tau^{-1}=t^{-1}$ and the conjugated kernel is based at $t w_p^{-1}\sigma g$. [Right translation formula for a layer measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l159-levellintegral_floormeasure_mul_right) · [Lean source · Translating the second layer variable on the right](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=295#L266)

Substitute $t=v(c)^{-1}\nu$. Since $\nu^{-1}$ fixes the frame vector, $\omega(t^{-1})=\omega(v(c))$. The factor $\nu$ of $t$ commutes with $w_p$, and the first kernel is invariant under simultaneous left translation by $\nu$. We can therefore use the common base point $\nu\sigma g$ and translating element $w_pv(c)$ in the two kernels. The base-point law becomes $\zeta*\theta_b*\mathbb M_b$. The same computation for any nonnegative measurable test function of the integrand gives equality of the pushforward measures of the two complex-valued integrands. [Invariance of the frame diagonal entry](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l92-framegram_diag_mul) · [Lean source · Expanding the law of the translating element](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=295#L281)

In the case $W'=W$, the assumption $\int\mathcal I_b^+\,d\mathbb M<\infty$ and the unit modulus of the character imply integrability of the original four-variable integrand, and hence of the identically distributed integrand. Fubini gives the integral over positions and base points followed by integration over $c$. Since $\rho(c)$ is finite almost everywhere, convert the weighted measure integral to an ordinary integral using the real value of $\rho(c)$. Let $\Psi(c)$ equal almost everywhere the integral over positions and base points with the new law, multiplied by $\omega(v(c))$, $(\kappa_b(p,q)\rho(c)).\mathrm{toReal}$, and the complex scalar $t_0$. Then $\Psi$ is integrable and $\int\Psi(c)\,dc=t_0\mathcal I_b(p,q;\omega)$. [Lean source · Transferring integrability and incorporating the density](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=303#L296)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=303#L270)

### L310 Gauge.integral_floorForm_succ

At layer $a<\varrho$, take $v(c)$ to be the single-layer Weyl element, with $\zeta=\eta_a$ and $\rho(c)=\operatorname{md}(c)^{d_a}$. This is the convolution defining $\theta_a$, and $\eta_a$ is supported on $Q_{a+1}\cap H_a$. Almost every $c$ is a unit. Append the same $c$ at index $a$ in $p,q$. The ratio of their Weyl elements stays fixed, $w_p$ extends to $w_pv(c)$, and the head density acquires the factor $\operatorname{md}(c)^{d_a}$. Also $\mathbb M_{a+1}=\eta_a*\theta_a*\mathbb M_a$ and $Z_{aa}(v(c))=c$. The equality of the two integrands at weight $1$ identifies the preceding $\Psi$ with $\psi(\eta c)t\,\mathcal I_{a+1}((p,c),(q,c);1)$. The descent formula gives its integrability and its integral $t\,\mathcal I_a(p,q;\psi(\eta Z_{aa}))$. [Diagonal entry of a single-layer Weyl element](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l223-framegram_floorweyl) · [Lean source · Extending both heads by the same coordinate](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=318#L305)

## Position integrals and frequency bounds

### L326 Gauge.lintegral_positions_le

Suppose $\mathbb M$ is Haar, $W$ is cut, $W'$ is Bessel at the same frequency, and $q$ is a head of length $j\le\varrho$. Let $S$ be contained in the size-restricted positions for another gauge $\Gamma'$, and assume $f(x)^2\le e^2\mathcal D_j(x)$ on $S$. Taking square roots and applying Cauchy–Schwarz on $S$ bounds the integral of the square root of $Z_0Z'_j$ by the geometric mean of the two self-norm integrals. Use the position integral bound for $\Gamma'$ on each. In the twisted kernel the second variable is translated by $w_q^{-1}w_p$, so use the change of variables for the Weyl ratio. Let $M_p=\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})$. Squaring the combined factor from the head density, $M_p$, and the Weyl change of variables gives

$$
\kappa_j(p,q)^2M_p^2\prod_{a<j}\operatorname{md}(p_a/q_a)^{d_a+1}
=\prod_{a<j}\operatorname{md}(q_a)^{-1}.
$$

Since $q$ is a head, $\prod_{a<j}q_a^{-1}$ has gauge size at most $1$. The bound on the modulus for such an element gives an upper bound of $\Lambda^2$ for the squared factor. [Position integral bound for the self-norm](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l120-gaugelintegral_selfnorm_le) · [Change of variables for the Weyl ratio](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l144-levellintegral_weylratio_mul) · [Lean source · Cauchy–Schwarz and cancellation of modulus factors](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=343#L323)

The product of the two pairing norms is at most $\Theta^2$. The remaining common factor $\prod_{l<\varrho}K'_l$ expands into the product of $\prod_{l<\varrho}\operatorname{floorModulus}(l,g_0)$, $c^{D\varrho}$, and $(\Lambda')^{4600n\varrho}$. Each self-norm bound contributes a factor $n$, and their geometric mean still contributes $n$. By $n<2^n\le(\Lambda')^n$, this factor together with $(\Lambda')^{4600n\varrho}$ is bounded by $(\Lambda')^{50000n^2}$. Finally $C_\Gamma^{3/2}=\Lambda^{1500000n^3}$, giving $\kappa_j\int_S f\,d\mathbb M\le e\Theta c^{D\varrho}(\prod_{l<\varrho}\operatorname{floorModulus}(l,g_0))\Lambda^{1500000n^3+1}(\Lambda')^{50000n^2}$. [Lean source · Expanding the constants and bounding the powers](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=343#L337)

### L349 Gauge.sq_lintegral_le_selfNormProduct

Under the same Haar, cutoff, and common-frequency assumptions, let $j\le\varrho$, let $p$ be a head of length $j$, and let $x$ be a position. Assume $f(g)^2\le K C_\Gamma(B_j/\mathcal P_j)(g)(B'_j/\mathcal P_j)(w_p^{-1}g)$ whenever $f(g)\ne0$. Then both square sums are nonzero, so $g,w_p^{-1}g$ are near at layer $j$. Replace the reciprocal denominators by the inverse weights and pair them crosswise. Set

$$
U(g)=B_j(g)\operatorname{invWeight}_j(x,w_p^{-1}g),\qquad
V(g)=B'_j(w_p^{-1}g)\operatorname{invWeight}_j(x,g).
$$

Cauchy–Schwarz now gives $(\int f)^2\le K C_\Gamma\int U\int V$, with all integrals taken against $\mathbb M_j$. [Near-set support of the square sum](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l73-levelispairingkernelweightedsquaresum_invariant_support) · [Lean source · Pairing each square sum with the other inverse weight](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=363#L349)

In the integral of $V$, remove the translation by $w_p^{-1}$, giving the integrand $B'_j(g)\operatorname{invWeight}_j(x,w_p g)$. The Weyl change of variables applies because the square sum and the inverse weight are invariant under $H_j$, and $H_j$ commutes with $w_p$. Factor $\mathbb M_j$ into the earlier Heisenberg measures and layer measures. Apply the inverse-weight integral bound to $U,V$ with the conjugate and original heads respectively, each giving $M_pC_\Gamma$. The remaining integrals are $Z_j,Z'_j$. Since $Z_j\le Z_0$, the full bound is $K\mathcal D_j(x)$. [Weyl change of variables in the stack measure](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l228-levellintegral_stackmeasure_mul_left) · [Inverse-weight integral bound](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l98-gaugelintegral_mul_invweight_le) · [Lean source · Combining the two self-norms and three global constants](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=361#L354)

### L368 Gauge.formMajorant_sq_le

Let $\mathbb M$ be Haar, $j\le\varrho$, $p$ a head of length $j$, and $x$ a position. Let $W$ be cut and $W'$ be Bessel at the same frequency, with each nonzero value of $W'$ at a point near at layer $j$. Suppose the layer-$j$ measure has mass at most $V$ on the next layer’s near set, with $V\ge1$. For the squared modulus integral of the twisted kernel in $\mathcal I_j^+(x)$, layerwise Cauchy–Schwarz and the square integral bound for the averaged kernel give $V B'_j(w_p^{-1}g)/\mathcal P_j(w_p^{-1}g)$. If $\sigma\ge1$, bound the self-pairing kernel in the same way and multiply by $\sigma^s\ge1$. [Square integral bound for the averaged kernel](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l23-levellintegral_upperpairing_sq_le) · [Lean source · Applying the near-set mass bound to both kernels](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=376#L365)

If $\sigma<1$, assume that a nonzero self-pairing at $(y,yx)$ with $w_p^{-1}y,w_q^{-1}yx$ both near at layer $j$ forces a value-set volume at most $\sigma$ at some layer $j\le a<\varrho$. Now suppose the product of the two modulus integrals is nonzero. The twisted integral gives a witness $\tau\in H_j$ with both $W(\tau w_p^{-1}g)$ and $W'(\tau w_q^{-1}gx)$ nonzero. These give the two nearness conditions at layer $j$. As $H_j$ commutes with both Weyl elements, $w_p^{-1}\rho g,w_q^{-1}\rho gx$ are near at that layer for every $\rho\in H_j$. Thus whenever the self-pairing is nonzero at $(\rho g,\rho gx)$, the hypothesis supplies a small volume. The small-volume modulus bound gives $\sigma^s(\Lambda^{10^4n})^{\varrho-j}B_j(g)/\mathcal P_j(g)$ for the square of the modulus integral. The power of $\Lambda$ is at most $C_\Gamma$, and $V\ge1$ lets us insert a factor $V$. The preceding combined bound yields $\mathcal I_j^+(x)^2\le\sigma^s V^2\mathcal D_j(x)$ in both cases. [Combined bound for the squared integral](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l349-gaugesq_lintegral_le_selfnormproduct) · [Small-volume bound for the kernel modulus integral](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l101-gaugepivotmodulus_sq_le_of_capped) · [Lean source · Using a nonzero twisted value to invoke the small-volume hypothesis](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=380#L372)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=380#L368)

### L389 Gauge.formModulus_sq_le_of_char

Suppose $\mathbb M$ is Haar, $W$ is cut, $p$ is a head of length $j\le\varrho$, $x$ is a position, and $\xi$ is a unit. Use the weight $\omega(s)=\psi(\eta Z_{jj}(s))$, and suppose $\psi(\eta z)=\psi(\xi z)$ for every $z$ of size at most $200n^2$. Fix a base point $g$. If the double integral is nonzero, choose $\sigma,\tau$ in the support $H_j$ of the two layer measures with both averaged kernels nonzero. Thus $g,w_p^{-1}g$ are near at layer $j$. The head-size lemma gives a common $t\in H_j$ for which $tg$ and $tw_p^{-1}g$ have sizes at most $60n^2,99n^2$ respectively. The orbit support bound then puts the orbit points for the two kernels, after multiplication by $t$, in the size sets $60n^2+6$ and $99n^2+6$ respectively. [A common translate bounding both matrix sizes](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l203-gaugeexists_hasmatsize_of_isnear) · [Lean source · Obtaining common orbit support from a nonzero integral](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=402#L389)

The phase argument $Z_{jj}(\sigma\tau^{-1})$ is the Hermitian pairing of the two orbit points, unchanged by multiplying both by $t$. The size bounds for the two points and the Gram matrix bound the pairing by $159n^2+15\le200n^2$, so use $\psi(\xi\,\cdot)$ in the integral. The inner integral is the conjugate of the amplitude of the second kernel at frequency $-\xi$. Apply Cauchy–Schwarz to the outer integral. One factor is the square integral of the first kernel, the other the square integral of the amplitude. Push the latter forward by the first orbit-point map to the size-$60n^2+6$ part of the quadric, and apply sliced Plancherel for the second kernel at base-point size $99n^2$. The powers of $\Lambda$ from the fibre bound and Plancherel combine to give $\Lambda^{99n(159n^2+24)}\le C_\Gamma$. Thus the second factor is bounded by the square integral of the second kernel times $(c/\operatorname{md}\xi)^D C_\Gamma$. Bound the two kernel square integrals by their respective $B_j/\mathcal P_j$ terms and apply the combined bound to get $\mathcal F_j(x;\omega)^2\le(c/\operatorname{md}\xi)^D\mathcal D_j(x)$, with $W$ in both kernels. [Fibre bound on the layer quadric](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l135-gaugehasfibrebound_floorquadric) · [Orbit-point pairing for the frame diagonal entry](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l219-framegram_eq_form_orbitpoint) · [Sliced Plancherel bound](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l141-gaugeamplitude_support_and_plancherel) · [Lean source · Replacing the character and pushing the amplitude integral to the quadric](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=416#L403)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=416#L389)

### L421 Gauge.formModulus_sq_le_of_heads

Suppose $\mathbb M$ is Haar, $W$ is cut, $p$ is a head of length $j=i+1\le\varrho$, $x$ is a position, and $\xi=g_0^{-1}(p_i^{-1}-q_i^{-1})$ is a unit. Take $\omega=1$ and write the inner integral as the pointwise product of two averaged kernels at layer $j$. Put $A_i(g)=\mathcal P_i(g,gx)|k_j(g,gx)|^2$ and define

$$
r(g)=\mathcal P_j(g,gx)\operatorname{invWeight}_i(x,w_{p,i}g).
$$

Put $u(g)=r(g)|k'_j(g,gx)|^2$ and set $u(g)$ to zero where $w_pg$ is not near at layer $j$. Wherever the kernel product is nonzero, its squared modulus equals $A_i(g)\operatorname{invWeight}_j(x,w_p^{-1}g)\,u(w_p^{-1}g)$. Indeed, $w_{p,i}w_p^{-1}$ is the inverse of the single-layer Weyl element at layer $i$ and lies in $Q_i$. This preserves the layer-$i$ weight and nearness, and the layer-$j$ weight cancels with its reciprocal. Use these two factors in Cauchy–Schwarz. For the first factor, apply the inverse-weight bound of length $j$. The remaining layer integral of $A_i$ is at most $Z_i\le Z_0$. For the second factor remove the translation by $w_p^{-1}$ and expand $\mathbb M_j$, leaving first the integral $\int u(ng)\,d\eta_i(n)$. [Recurrence and monotonicity of the self-norm](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l93-levelispairingkernelselfnorm_eq_add_succ) · [Lean source · Factoring the squared kernel product](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=436#L421) · [Lean source · Cancelling the weights on the nonzero locus](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=458#L454)

On $\mathcal N_i$ we have $r(ng)=r(g)$. Conjugation by the twist $d=w_q^{-1}w_p$ changes only the root coordinate that contributes on this layer, giving

$$
g_0^{-1}\bigl(\operatorname{simpleRootSum}(dnd^{-1})
-\operatorname{simpleRootSum}(n)\bigr)
=-\xi p_i\,\operatorname{simpleRootSum}(n).
$$

Apply the Heisenberg Plancherel bound with $\varepsilon=1$, frequency $-\xi p_i$, and scaling unit $p_i^{-1}$. The modulus of the product of frequency and scale is $\operatorname{md}\xi$. A nonzero value of $u(ng)$ supplies nearness of $ng,w_p ng$. The head-size lemma gives $\tau_n\in H_j$ with $\tau_nng$ of size at most $99n^2$, and the head-entry bound gives size at most $10n$ for $p_i$. For support points $m,n$, both $\tau_m,\tau_n$ fix the $i$th dual basis vector. Thus the corresponding column of $\tau_m m(\tau_m n)^{-1}$ equals the same column of $(\tau_m mg)(\tau_n ng)^{-1}$. Inversion adds at most $4$ to the size, and matrix multiplication adds at most $1$ to the sum of the sizes. After subtracting the identity column and multiplying by $p_i$, the difference column has size at most $198n^2+10n+6$. The exponent of $\Lambda$ in Plancherel is therefore at most $100n(99n^2+198n^2+10n+6+31)\le10^6n^3$. [Size of a head entry](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l158-sizehead_entries_mem_ofsize) · [Matrix size under inversion](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l99-sizehasmatsizeinv) · [Heisenberg Plancherel bound](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l194-gaugeparseval_heisenbergmeasure_of_box) · [Lean source · Root-coordinate frequency and size of the difference column](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=449#L436)

The remaining square integral of the higher-layer kernel is bounded by $B'_j(g)/\mathcal P_j(g,gx)$. Multiplying by $r(g)$ cancels $\mathcal P_j$, leaving $B'_j$ times the inverse weight of length $i$. The inverse-weight bound of length $i$, together with the layer-$i$ modulus factor from Plancherel, gives $\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})$ and the self-norm $Z'_j$. Combining with the first Cauchy–Schwarz factor gives $(c/\operatorname{md}\xi)^D\mathcal D_j(x)$ as the upper bound for the squared form modulus. [Inverse-weight integral bound](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l98-gaugelintegral_mul_invweight_le) · [Lean source · Extracting the last modulus factor and combining the integrals](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=453#L450)

[Lean source](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=458#L421)
