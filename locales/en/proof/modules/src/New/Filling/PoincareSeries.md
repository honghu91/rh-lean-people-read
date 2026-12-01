# Constructing Poincaré series and unfolding the Petersson pairing

Let $V$ be compatible with the filling data. Write $K_{\rm st}(g)$ for the principal level in standard finite coordinates and $K(g)$ for the principal level in the filling lattice coordinates. Write $h_c$ for the lattice-coordinate representative of class $c$ and $h_\eta$ for the embedding of the chosen central point. A column index $a=(c,i)$ specifies a class and a Bessel coordinate. We prove convergence and automorphy of the Poincaré series and express its inner products by sums of amplitudes. [Compatibility conditions and the main theorem](#l26-fillingfits)

The absolute convergence and exchange of integrals used in the unfolding follow from nonnegative bounds on the amplitude sums. [Proof · Absolute convergence and cutoff error for amplitude sums](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le)

## Congruence levels in the two coordinate systems

### L26 Filling.Fits

Compatibility has five parts. At each archimedean place the Bessel system has the specified form parameter and column type. The graded indices are arranged by the standard frame. The archimedean convolution kernel is idempotent. The finite frame is the product of a scalar idèle, the embedded $\eta$, and the filling lattice basis, followed on the right by an integral invertible matrix reducing to the identity at the chosen places. Finally $\eta$ is central in the column group. These conditions control archimedean convolution, the finite congruences, and change of basis under the column embedding. [Lean source · The five compatibility fields](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=32#L22)

### L36 Filling.stdPrincipalLevel

Reduce the standard lattice stabilizer at the chosen places above the auxiliary primes and take the kernel. This is open, since the residual target is finite discrete and the lattice stabilizer is open. [Lean source · Pull back the identity in the residual group](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=37#L34)

### L45 J_eq_ratGram

The graded Gram formula is the identity block on $X_0$ and pairs only opposite degrees on the string. The prescribed indexing makes the reversed string pairs the hyperbolic pairs $e_a$ and $e_a^*$. The central vector $z$ has self-pairing $-N$. Thus the rational Gram matrix of $V$ equals that of the filling data. [Lean source · Check the indexing, hyperbolic blocks, and central term](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=46#L45)

### L50 ratEquiv

Equal Gram matrices give the same rational isometry group. The rational embedding for $V$ is injective with image $\Gamma$ by definition. It thus identifies the rational filling group with $\Gamma$. [Lean source · Compose the Gram identification with the rational embedding](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=51#L48)

### L55 adelicEquiv

Let $X$ be the adelic frame of $V$. The map $g\mapsto XgX^{-1}$ identifies the standard unitary group with the adelic isometry group of the rational Gram matrix. This matrix is the rational filling Gram matrix, giving the desired adelic isomorphism. [Lean source · Adelic isomorphism from the frame](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=56#L53)

### L58 adelicEquiv_ratEquiv

The rational embedding takes the diagonal adelic point and changes to the standard group by the frame. Changing back to rational coordinates cancels the conjugation and gives the diagonal adelic image of the rational matrix. [Lean source · Cancel the two frame changes](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=59#L58)

### L63 realHomeo

At an archimedean place $v$, let $D_v$ be the filling scale matrix and $p$ the sign frame. The map

$$
R_v(g)=D_v^{-1}X_v g p^{-1}
$$

First change from the standard sign group to the archimedean group by $p$. Then left-multiply by the fixed matrix $D_v^{-1}X_vp^{-1}$. This belongs to the archimedean group by the Gram identities for $D_v,X_v,p$. Both steps have continuous inverses. Taking the product over places gives $R$. The frame change and left translation preserve the specified Haar measures. [Lean source · Construct the archimedean homeomorphism](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=66#L61) · [Measure preservation for the inner-product calculation](#l177-petersson_poincare)

### L68 realHomeo_mul

Expanding $R_v(g g')$ gives

$$
D_v^{-1}X_v gg'p^{-1}
=(D_v^{-1}X_vgX_v^{-1}D_v)(D_v^{-1}X_vg'p^{-1}).
$$

The first factor is the archimedean filling-coordinate matrix of the image of $g$ under the adelic isomorphism. The second is $R_v(g')$. The product over places gives equivariance. [Lean source · Equivariance by matrix associativity](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=71#L68)

### L75 finiteEquiv

Let $B$ be the filling lattice basis. At the finite places, use $X_f$ to change to rational coordinates and $B$ to change to lattice coordinates, then conjugate by $h_\eta^{-1}$. Each is a group isomorphism, and their composite is $F_f$. [Lean source · The three finite coordinate changes](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=76#L73)

### L78 finiteEquiv_eq_adelicToFin

The first two changes are the finite component of $\mathrm{adelicEquiv}$ followed by conversion to lattice coordinates. Hence $F_f(g_f)=h_\eta^{-1}\,\mathrm{adelicToFin}(\mathrm{adelicEquiv}(g))\,h_\eta$. [Lean source · Compare the finite map with the adelic map](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=80#L78)

### L82 reduction_finiteEquiv_iff

Compatibility writes $X_f$ as a scalar times $H_\eta B L$, where $H_\eta=B h_\eta B^{-1}$ and $L$ is integral invertible with reduction $1$ at the chosen places. In $F_f$ the scalar and $h_\eta$ cancel, giving $F_f(k)=LkL^{-1}$. Integral invertible conjugation preserves lattice stabilization. At the chosen places $L$ and $L^{-1}$ reduce to the identity, so the reductions agree. This proves equivalence of integrality and of membership in the specified residue class in the two coordinate systems. [Lean source · Reduce the finite coordinate change to integral conjugation](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=89#L82)

### L91 mem_stdPrincipalLevel_iff

Take the identity residue class in the preceding equivalence. Each principal level is the reduction kernel in its own coordinates. Thus $k\in K_{\rm st}(g)$ is equivalent to $F_f(k)\in K(g)$. [Lean source · Specialize the reduction equivalence to the identity](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=92#L91)

## Absolute convergence and automorphy of the series

### L96 cutBessel

For $a=(c,i)$, the seed is $\beta_c(R(g_\infty))W_i(R(g_\infty))$ when $h_c^{-1}h_\eta F_f(g_f)\in K(g)$, and zero otherwise. The function $\beta_c$ is the class cutoff for $c$, and $W_i$ is coordinate $i$ of the full Bessel vector. The principal-level equivalence gives the corresponding coset condition in standard finite coordinates. [Lean source · The two factors of the cut seed](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=97#L94)

### L99 cutBessel_ratEquiv_mul

Apply the seed to $\mathrm{ratEquiv}(\gamma)g$. Equivariance gives archimedean variable $y=\gamma_\infty R(g_\infty)$. At the finite places $F_f((\mathrm{ratEquiv}(\gamma))_f)=h_\eta^{-1}\gamma_f h_\eta$, making the condition $h_c^{-1}\gamma_f h_\eta F_f(g_f)\in K(g)$. When it holds the value is $\beta_c(y)W_i(y)$. [Lean source · Expand the seed after rational left translation](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=103#L99)

### L107 poincare

For each $a$, sum left translates of the seed over a rational subgroup $\Delta$. For column vector $\phi$, take the finite linear combination of these sums with coefficients $\phi(a)$. The default subgroup is $\Delta=\Gamma$. [Lean source · Definition of the series](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=107#L105)

### L111 measurable_cutBessel

The finite support is the inverse image of an open principal level under a continuous map and is measurable. The archimedean factor is a measurable cutoff times a continuous Bessel function. Its extension by zero off the finite support is measurable. [Lean source · Restrict the seed to the finite level condition](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=112#L111)

### L116 tsum_cutBessel_classUnip

For $u\in\mathcal U_c(g)$ one has $h_c^{-1}u_f h_c\in K(g)$. Hence the finite conditions for $C_a(ug)$ and $C_a(g)$ agree. The Bessel function $W_i$ is left invariant under the archimedean image of $\mathcal U_c(g)$ because the rational unipotent's finite character is trivial there. Only the argument of $\beta_c$ changes with $u$. Summing the cutoff over the subgroup gives $1$, so the sum of the seed is the finite indicator times $W_i(R(g_\infty))$. [Sum of the class cutoff weights](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l507-fillingtsum_classcutoff_eq_one) · [Invariance of Bessel functions under the class unipotents](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l41-besselfn_mul_of_mem_classunip) · [Lean source · Cancel the finite translates and sum the cutoff](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=121#L114)

### L127 tsum_cutBessel_le

Fix $g$. If every rational $\gamma$ fails the finite condition, every term is zero. Otherwise take one admissible $\delta$. Put $q=h_\eta F_f(g_f)$ and for any other admissible $\gamma$ set $\lambda=\delta\gamma^{-1}$. Then

$$
h_c^{-1}\lambda_f h_c
=(h_c^{-1}\delta_f q)(h_c^{-1}\gamma_f q)^{-1}\in K(g).
$$

Thus $\lambda$ belongs to the rational term set for $(c,1,c)$. Set $y=\delta_\infty R(g_\infty)$ so that $\gamma_\infty R(g_\infty)=\lambda_\infty^{-1}y$. Reindex by $\lambda$ and bound the absolute value of a coordinate by the product of Bessel vector norms at the archimedean places. The absolute sum of the seeds is bounded by the sum in the amplitude estimate

$$
\sum_{\lambda\ \mathrm{over}\ (c,1,c)}
\beta_c(\lambda_\infty^{-1}y)\prod_v\|W_v((\lambda_\infty^{-1}y)_v)\| ,
$$

This sum has a uniform bound in $y$, giving a bound independent of $g$ for the Poincaré series. [Uniform pointwise bound in the amplitude estimate](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le) · [Lean source · Reindex the sum from a single term satisfying the finite condition](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=136#L123)

### L143 integral_poincare

The absolute-value sum of the seed over $\Gamma$ is uniformly bounded and the $\Gamma$ quotient has finite volume. Nonnegative unfolding therefore makes each $C_a$ integrable over the adelic group. For bounded automorphic $y$, the product $y C_a$ is also integrable. When $\Delta\subseteq\Gamma$, the invariance $y(\gamma g)=y(g)$ for $\gamma\in\Delta$ moves $y$ inside the $\Delta$ sum. Unfold the integral of $y C_a$ and sum over the finite column index set to get

$$
\int_{\Delta\backslash G}y(g)\mathcal P_\phi(g)\,d\bar g
=\sum_a \phi(a)\int_G y(g)C_a(g)\,dg .
$$

[Proof · Integral unfolding for a discrete group](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l92-integral_quotmeasure_tsum) · [Lean source · Integrability and the finite sum of integrals](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=152#L138)

### L156 poincareMap

For a column index $a$, group the rational sum over $\mathcal U_c(g)\backslash\Gamma$. Absolute summability justifies the grouping and uniformly bounds the sum of norms of the groups. Each inner orbit sum is the finite indicator times $W_i$ by the earlier identity, evaluated at the translated coset representative. It is measurable and the seed is invariant under right $K_{\rm st}(g)$. The general Poincaré-series theorem applies to the sum of the archimedean convolutions, producing a form of the required kernel type and level. [Construct Poincaré forms for an idempotent archimedean kernel](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l83-spaceexists_form_eq_tsum) · [Lean source · Group by class unipotents and apply the general theorem](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=165#L156)

At each archimedean place $W_v$ is fixed by its discrete-series kernel. Both the full $W_i$ and the archimedean kernel are products over places, so right convolution fixes each group term, with the finite indicator unchanged. Thus the constructed form equals the original Poincaré series pointwise. Construct it for each standard column basis vector and extend linearly to all columns. [Lean source · Apply kernel fixedness at each place and extend linearly](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=171#L166)

[Lean source](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=171#L156)

## The Petersson inner product as an amplitude sum

### L177 petersson_poincare

Let $a=(c,i)$ and $a'=(c',i')$, and let $k$ be in the standard integral lattice stabilizer with residue $s$. The inner-product integrand is $\overline{\mathcal P_{a'}(gk)}\,\mathcal P_a(g)$. Unfold the second series to integrate $\overline{\mathcal P_{a'}(gk)} C_a(g)$ over $G$. Index the first series by $\gamma^{-1}$. The finite condition of $C_a(g)$ is $h_\eta F_f(g_f)=h_c m$ with $m\in K(g)$. Setting $L_\gamma=h_c^{-1}\gamma_f h_{c'}$ makes the finite condition for $a'$ the following

$$
L_\gamma^{-1}m F_f(k)\in K(g).
$$

By reduction compatibility, $F_f(k)$ belongs to the filling lattice stabilizer and has residue $s$. The displayed condition is therefore equivalent to $L_\gamma$ lying in that stabilizer with residue $s$. This says $\gamma$ is in the term set for $(c,s,c')$. The equivalence is independent of $m\in K(g)$ because $K(g)$ is the reduction kernel. [Lean source · Unfold one series and invert the other rational index](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=185#L173) · [Lean source · Identify the amplitude terms by the two level conditions](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=196#L191)

The finite integral is now over one left coset of the standard principal level, contributing volume $\operatorname{vol}(K_{\rm st}(g))$. Change variables by the measure-preserving map $y=R(g_\infty)$. The archimedean factor is

$$
\beta_c(y)\beta_{c'}(\gamma_\infty^{-1}y)
W_i(y)\overline{W_{i'}(\gamma_\infty^{-1}y)} .
$$

Its integral is entry $(i,i')$ of the amplitude for $\gamma$. The absolute amplitudes have finite sum, still finite after multiplication by the coset volume, so the sum can be moved inside the integral. The result is $\operatorname{vol}(K_{\rm st}(g))$ times entry $(i,i')$ of the full amplitude sum for $(c,s,c')$. [Absolute summability of the amplitudes](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le) · [Lean source · Take out the finite volume and change archimedean variables](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=190#L182)

[Lean source](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=196#L177)
