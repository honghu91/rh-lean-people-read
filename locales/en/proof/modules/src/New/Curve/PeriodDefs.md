# Curve periods and normalization of theta derivatives

### L13 Parameters.vacuumRoot

Let $f$ be the number of infinite places of $E$. Let $s_0$ be the principal $f$-th root of the inverse of the finite vacuum multiplier $\chi_{\rm fin}(\alpha)$. [Lean source · Definition by the principal complex power](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=13#L11)

### L19 Parameters.norm_gal_vacuumRoot

The power formula for the finite multiplier and the norm identity give some $k>0$ such that $\chi_{\rm fin}(\alpha)^k\in K$. Since $s_0^f=\chi_{\rm fin}(\alpha)^{-1}$, any $\sigma$ fixing $K$ fixes $s_0^{fk}$, so $|\sigma(s_0)|=|s_0|$. The character phase has modulus one, so $|s_0|^{2f}=|\alpha|_{\mathbb A}$. Let $y$ be the specified generator of the relative different. The components of $\alpha\bar\alpha y$ are units at all finite places. The product formula and invariance of the product of local absolute values under conjugation give $|\alpha|_{\mathbb A}^2=\prod_{v\mid\infty}|y|_v$. Expressing the right-hand side in terms of the root discriminant and taking positive roots gives

$$
|\sigma(s_0)|^2=\frac{\operatorname{rd}(E)}{\sqrt d}.
$$

Here $\operatorname{rd}(E)$ is the root discriminant of $E$. [Power formula for the finite multiplier](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l70-weildataexists_chifin_pow_eq_prod) · [The product over infinite places as a relative norm](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l249-parametersprod_phi_eq_norm) · [The generator of the relative different and the unit condition at finite places](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l211-parametersv_alpha_mul_reldifferentgen) · [Product formula for the root discriminant](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l358-parametersprod_varpi_eq_rootdiscr_pow) · [Lean source · Fixed powers and the calculation with the relative different](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=30#L17)

### L33 Parameters.cmCurve

Over the imaginary quadratic field $K=\mathbb Q(\sqrt{-d})$, choose CM curve data whose lattice is a complex multiple of the ring of integers. [A CM curve with the specified scaled ideal lattice](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l198-quadfieldexists_latticemodule_eq_scaledideal) · [Lean source · Choice of a CM lattice model](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=34#L32)

### L37 Parameters.Ω₀

From the same choice as in L33, take the nonzero scale period $\Omega_0$ of the lattice $\Omega_0\mathcal O_K$. [Lean source · The period from the same existence theorem](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=38#L36)

### L41 Parameters.areaScale

Take the positive square root $\sqrt{2\pi/\sqrt d}$ and regard it as a unit of the complex numbers, since it is nonzero. [Lean source · Positive area scale](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=42#L40)

### L46 Parameters.periodFactor

Let $u_0$ be the unit chosen by the Chowla–Selberg normalization of the CM curve, and define $s_1=s_0/u_0$. [Chowla–Selberg normalization](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l82-cmlatticechowla_selberg) · [Lean source · Period factor](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=47#L44)

### L51 Parameters.jetScale

Use $\mathrm{per}=s_1\sqrt{2\pi/\sqrt d}/\Omega_0$ as the variable scale for the Taylor series of theta functions. [Lean source · Derivative scale](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=51#L49)
