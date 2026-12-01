# Mean-square bound for the Bessel kernel on the open cell

Write $o=\varrho$, $n=o+1$, $k=\dim X_0$, and $r=k+2o+1$. Let $W$ be the full Bessel vector, with coordinate set $I$ and formal degree $\deg>0$. The open cell of frame matrices $Z$ is characterized by $\mathfrak g(Z)=|\det Z|^2-|D_o(Z)|^2>0$. [Equivalent descriptions of the open cell and its discriminant](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l57-gramdiscreal_eq "Starts at the first subsection for these definitions or lemmas")

The open-cell representative has an explicit matrix formula. It preserves the Hermitian form and represents elements with the same Gram data up to their two frame stabilizers. [Proof of the open-cell section](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean)

Integrate over a small neighbourhood in the Gram data and take a Sobolev trace in each coordinate. This allows the Schur derivative bound to be used at the fixed section point. [Mean-square estimate at a fixed section](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean)

Removing a left factor in the Bessel subgroup applies a fixed unitary transformation to the vector integral. [Norm invariance of Bessel integrals](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean#l15-isbesselfunctionenorm_integral_bessels_mul)

The compact integration domain comes from a layer in the unipotent norm balls on which volume grows slowly. [Construction of the compact integration domain and the uniform orbit-fibre bound](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l162-exists_tube)

### L16 BesselSystem.open_cell

Suppose $Z=Z(\gamma)$ belongs to the open cell and both $y_0,\gamma^{-1}y_0$ lie in the frame box $\operatorname{Box}(\rho)$. Assume $\rho$ is at least the Bessel system's base scale $B$. Put $g_0=\mathfrak g(Z)$ and $M=\rho^{9n}/g_0$. The frame bounds at both points give $|Z_{ab}|\le\rho^2$, so the operator norm is at most $n\rho^2$. The determinant bound by operator norm and $n\le\rho$ yield $g_0\le|\det Z|^2\le\rho^{8n}$. Hence $M\ge\rho\ge B\ge8r$ and $M^{-1}\le g_0$. Set

$$
P_0=M^{9n},\qquad T=P_0^5,\qquad P=T^n.
$$

The neighbourhood lemma gives $\|Z^{-1}\|,\|Z\|,\mathfrak d(Z)^{-1/2}\le P_0$, where $\mathfrak d(Z)=1-|(Z^{-1})_{oo}|^2$. Within the $P^{-6}$ neighbourhood of $Z$, the discriminant remains at least $g_0/2$ and the three corresponding bounds are $P$. [Bounds on Gram matrix entries from two sets of frame vectors](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l92-norm_realframegram_le_mul) · [Quantitative bounds in a neighbourhood of the open cell](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l138-mem_opencell_and_bounds_of_near) · [Lean source · Cell scales from the two frame bounds](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=36#L23)

**Choose the compact domain and the random translation.** The open-cell section gives the factorization

$$
\gamma=a\,\gamma_Z\,b^{-1},
\qquad a,b\in\mathcal U^0\mathcal H .
$$

At scale $T$ the tube lemma gives a compact set $A$ and $\Omega\subset\mathcal U^0$ with $0<\nu_0(\Omega)<\infty$ and $\Omega\{w:\|w\|\le T\}\subset A$. For each $y$, we have $\nu_0\{u:uy\in A\}\le T\nu_0(\Omega)$, and the operator norm on $A$ is at most $P^{20}$. Choose $h,u$ independently with normalized Haar measure on $\mathcal H$ and normalized restriction of Haar measure to $\Omega$, respectively. Set $t(h,u)=b(uh)^{-1}$. Then $t(h,u)\in\mathcal U^0\mathcal H$ and $\gamma t(h,u)=a\gamma_Z(uh)^{-1}$. [Frame stabilizers on both sides of the open-cell section](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean#l66-exists_eq_mul_gramsection_mul) · [Compact tube and measures of unipotent orbit fibres](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l162-exists_tube) · [Lean source · Compact domain and conditional probability measure](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=52#L35)

**Take the mean square of the full kernel.** Let $\phi$ be bounded and measurable. The Bessel function transforms by a unitary representation of $\mathcal U^0\mathcal H$. In the integral over $y\in A$, the factors $a$ and $t(h,u)$ therefore act by fixed unitary transformations on the two vector factors, preserving the Euclidean tensor norm. The mean square is thus the one for the kernel $W(\gamma_Z(uh)^{-1}y)\otimes\overline{W(y)}$. For each second coordinate $i$, use the test function $1_A(y)\phi(y)\overline{W_i(y)}$. It is integrable and supported on a set of norm at most $P^{20}$. Each $u\in\Omega$ also satisfies $\|u\|\le P^{20}$, so the Sobolev integral bound for the section applies. At scale $P\ge B^5$, the Schur derivative estimate has constant $|I|/\deg$. Sum over $i$ and divide by $\nu_0(\Omega)$ to recover the conditional probability measure. This gives

$$
\mathbb E_{h,u}\left\|
\int_A \phi(y)\,W(\gamma t(h,u)y)\otimes\overline{W(t(h,u)y)}\,dy
\right\|^2
\ \le\ \int |\phi(y)|^2\,d\lambda(y),
$$

Here the measure $\lambda$ has density

$$
\frac{P^{2000n^2}|I|}
{\deg\,c_G(g_0/2)^{k-1}\nu_0(\Omega)}
\,1_A(y)\|W(y)\|^2.
$$

[Sobolev integral bound for the section](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l62-lintegral_gramsection_integral_le) · [Lean source · Removal of unitary factors and coordinatewise mean-square estimate](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=73#L53)

**Bound the total mass on the right.** If $y,sy\in A$ with $s\in\mathcal U$, then $\|s\|\le\|sy\|\|y^{-1}\|\le P^{40}$. The entries of its frame matrix are therefore at most $P^{40}$. Apply the integral bound from frame matrices to the left $\mathcal S$-invariant function $\|W\|^2$. The integral of this squared norm on the quotient is $|I|$, giving

$$
\int_A\|W\|^2\le T\nu_0(\Omega)(2P^{40})^{2n^2}|I|.
$$

Substitution into the density cancels $\nu_0(\Omega)$. Since $P=M^{45n^2}$, $T=M^{45n}$, and $M\ge2$, we have $P^{2000n^2}T(2P^{40})^{2n^2}\le M^{93600n^4+45n+2n^2}\le M^{10^5 n^4}$. Thus $\lambda$ is finite, with total mass at most

$$
M^{10^5 n^4}\frac{|I|^2}{\deg\,c_G(g_0/2)^{k-1}}=\mathrm{cellMass}(\gamma).
$$

[Weighted integral bound from orbit fibres and frame entries](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l38-lintegral_mul_le_of_framematrix_le) · [Lean source · Norm bounds on the compact domain and total mass](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=46#L42) · [Lean source · Combining the powers of the cell scale](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=75#L74)

**Show that the compact domain contains the required support.** Fix $u\in\Omega$ and $h\in\mathcal H$. Suppose $y\in\operatorname{Box}(\rho)$ and $\mathrm{besselSize}(\gamma t(h,u)y)\le\rho$. Put $z=(uh)^{-1}y$. Since $uh$ fixes the frame, $z$ stays in the frame box. Bessel size is left invariant under $\mathcal S$, so $\mathrm{besselSize}(\gamma_Z z)\le\rho$. Take $w\in\mathcal U$ with $\|w\gamma_Z z\|\le\rho$ and put $Z'=Z(w\gamma_Z)$. The two sets of frame bounds give $|Z'_{ab}|\le\rho^2$. The left unipotent action preserves the discriminant, so $Z'$ still has discriminant $g_0$ and the same scale gives $\|(Z')^{-1}\|\le P_0$. [Attaining the size bound on the unipotent orbit](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le) · [Lean source · Gram matrix bounds after the two frame estimates](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=87#L76)

Let $F$ be the original frame matrix and $F'$ the complementary dual frame matrix, with first $o$ columns $e_a^*$. Put $Y'=\mathrm{sectionCoeff}(Z^*,Z)$ and $D_s=\operatorname{diag}(1,\ldots,1,\sqrt{\mathfrak d(Z)})$. The explicit column formula for the section gives

$$
z^{-1}F'=\bigl(z^{-1}(w\gamma_Z)^{-1}F(Z')^{-*}-z^{-1}F Y'\bigr)D_s^{-1}.
$$

The formula for the section first gives the right-hand side with $\gamma_Z^{-1}FZ^{-*}$ in place of $(w\gamma_Z)^{-1}F(Z')^{-*}$. The relation $Z=\mathrm{frameMatrix}(w)^*Z'$ and the action of $w^{-1}$ on $F$ make these terms equal. Here $Z^{-*}$ denotes $(Z^*)^{-1}$. The columns of the two frame matrices $z^{-1}(w\gamma_Z)^{-1}F,z^{-1}F$ have norm at most $\rho$. The coefficient formula gives $\|Y'\|\le1+P_0^2$, and $D_s^{-1}$ is the identity on the first $o$ coordinates. Consequently each $\|z^{-1}e_a^*\|$ is at most $3n\rho P_0^2\le P_0^4$. The original frame columns meet the same bound. The norm comparison using both frames gives $\|z\|+1\le8nP_0^4\le T$. Finally $h$ preserves the Euclidean norm, so $\|hz\|\le T$. Since $y=u(hz)$, the tube property gives $y\in A$. This proves the support inclusion under the conditional probability measure. [Explicit section columns on the frame and its complement](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l39-sectioncoeff "Starts at the first subsection for these definitions or lemmas") · [Operator-norm bound from both frames](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l64-norm_le_of_mem_framebox) · [Lean source · Solving for dual frame columns and verifying the compact-domain inclusion](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=100#L88)

[Lean source](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=100#L16)
