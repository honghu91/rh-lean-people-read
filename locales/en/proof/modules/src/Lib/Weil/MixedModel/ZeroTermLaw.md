# Parabolic action on the zero term of the mixed model

Write $Z$ for the zero-term operator of the splitting $D$. The mixed coefficient is $f[x]=Z\varrho(lx)f$. With splitting character $\upsilon$, put $\chi_{\mathbb A}(t)=\upsilon(t)|t|_{\mathbb A}^{-1/2}$. [Precise statement of the parabolic zero-term formula](#l100-spacesplittingzeroterm_omega)

The following proofs construct the zero term by averaging over a quotient and determine the vacuum value used to compute its scaling. [Proof · Construct the zero-term operator](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l535-spacesplittingexists_zeroterm) · [Proof · Mixed coefficients of an adapted vacuum](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem)

Uniqueness of the inner product determines the absolute value, and the vacuum matrix coefficient determines the phase. [Proof · Uniqueness of the translation-invariant inner product](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Proof · Multiplier formula for the Weil vacuum coefficient](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem)

### L29 Space.Splitting.exists_hyp_levi_multiplier_nonneg

In a space of $p$ hyperbolic planes take $a\in\operatorname{GL}_p(\mathbb A_E)$. In the hyperbolic frame the block diagonal matrix $\operatorname{diag}(a^{-*},a)$ preserves the form. Transport it to standard coordinates to obtain $g_1$. To prove that the Weil multiplier $\Delta(g_1)$ times $\upsilon(\det a)$ is a nonnegative real number, factor the multiplier and the character into their infinite and finite parts. [Lean source · Construct the hyperbolic Levi element and factor the multiplier](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=34#L26)

At an infinite place the multiplier is the conjugate of the determinant of the negative principal block. In standard positive and negative coordinates this conjugate determinant is $2^{-p}\det(a_v^{-1}+a_v^*)$. Multiplying by the infinite phase $\det a_v/|\det a_v|$ of $\upsilon$ gives

$$
2^{-p}\frac{\det(1+a_va_v^*)}{|\det a_v|}\ge0 .
$$

At the finite places the change from hyperbolic coordinates is invertible over the integral ring. Apply the change-of-basis formula for the finite multiplier and factor over the two blocks. For $b=a_f$ the product is $\Delta_f(b^{-*})\Delta_f(b)=|\Delta_f(b)|^2\overline{\chi_f(\det b)}$. The finite factor of $\upsilon$ cancels the conjugate character, leaving a nonnegative real number. Multiplying the factors proves the claim. [Lemma · Infinite and finite factorization of the splitting character](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq) · [Lemma · Multiplier formula for the conjugate inverse](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l140-glmultiplier_star_inv_mul) · [Lean source · Compute the negative block determinant and simplify the finite multiplier](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=45#L35)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=45#L29)

### L47 Space.Splitting.integrable_dataInner_mixedTerm

The data inner product on the residual space is a bounded sesquilinear form. One mixed coefficient is uniformly bounded in norm by $\|Z\|\|f\|$ because $\varrho(lx)$ preserves norms. The other mixed coefficient has integrable norm as a function of $x$. The modulus of the inner product is bounded by a constant times that integrable function, and continuity gives measurability. Hence the inner product is integrable. [Proof · Integrability of mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean#l20-spacesplittingintegrable_mixedterm) · [Lean source · Dominate the integrand by the inner product norm bound](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=49#L47)

### L51 Space.Splitting.integral_dataInner_mixedTerm

Consider the sesquilinear form built from the mixed coefficients.

$$
B(f,f')=\int\langle f[x],f'[x]\rangle_0\,dx .
$$

Translate both $f,f'$ by the same Heisenberg element. The mixed-model action applies the same unit-modulus character and the same residual Heisenberg action to both coefficients, and translates $x$ by the same amount. The character cancels in the inner product, the residual action preserves the inner product, and Haar translation invariance gives invariance of $B$. Uniqueness of the Heisenberg inner product gives a scalar $C$ with $B(f,f')=C\langle f,f'\rangle$. The uniqueness lemma applies directly to an integral of the family of sesquilinear forms. [Lemma · Invariance and uniqueness of the integrated Heisenberg form](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Lean source · Check invariance under simultaneous translation](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=55#L51)

### L58 Space.Splitting.exists_zeroTerm_omega_eq_smul

Suppose $g$ preserves the $k$ frame and induces $g_0$ on the residual space. Put $R=\omega_0(g_0^{-1})Z\omega(g)$. Check the invariance of $R$ in the $k$ direction required of a zero term and its Heisenberg equivariance along the residual direction. The former uses $gk=ka$. The latter uses $g\iota=\iota g_0+kc$ and the fact that the zero term removes the $k$ component. Hence $R\varrho(lx)$ also satisfies the mixed-model law.

Choose an adapted frame $\kappa$. On the adapted vacuum $u=\omega(\kappa)v$, both $Z\varrho(lx)u$ and $R\varrho(lx)u$ are the same vacuum function times the residual vacuum, with scalar coefficients $c'\ne0$ and $c$ respectively. The mixed-model law extends the ratio $c/c'$ to every Heisenberg translate of $u$. Such translates determine continuous linear operators, so $R=(c/c')Z$. Compose with $\omega_0(g_0)$ to obtain the zero-term transformation with the scalar still to be computed. [Lemma · Mixed coefficients of an adapted vacuum](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lemma · Compare continuous operators on translates of the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l227-spaceext_of_vacelem) · [Lean source · Remove the residual action and compare the two mixed models](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=65#L57)

### L70 Space.Splitting.zeroTerm_omega_levi

Set $g=\operatorname{levi}(a,g_0)$ and apply the preceding result to write $Z\omega(g)=c\,\omega_0(g_0)Z$. The operator $g^{-1}$ acts on the $l$ frame by $a^*$, so Heisenberg covariance gives

$$
(\omega(g)f)[x]=c\,\omega_0(g_0) f[a^*x].
$$

For an adapted vacuum $u=\omega(\kappa)v$, the mixed coefficient is $c_0 W(x)v_0$, with $W$ continuous and nonnegative, $W(0)>0$ and $c_0\ne0$. This gives $B(u,u)>0$. By $B=C\langle\cdot,\cdot\rangle$ and invariance of the inner product under the Weil action, $B(\omega(g)u,\omega(g)u)=B(u,u)$. Changing variables by $a^*x$ also gives $B(\omega(g)u,\omega(g)u)=|c|^2|\det a|_{\mathbb A}^{-1}B(u,u)$. Comparing yields $|c|=|\det a|_{\mathbb A}^{1/2}$. [Proof · Adelic matrix change of variables](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l73-volume_map_mulvec_adele) · [Lean source · Obtain the absolute value by the mixed inner product and change of variables](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=91#L70)

Now compare the two expressions for $B(u,\omega(g)u)$. The mixed coefficients give

$$
|c_0|^2 c\,\langle v_0,\omega_0(g_0)v_0\rangle_0
\int W(x)W(a^*x)\,dx .
$$

The last integral is positive because its integrand is continuous, nonnegative and positive at zero. The full-space expression is $C\langle v,\omega(\kappa^{-1}g\kappa)v\rangle=C\,\overline{\Delta(\kappa^{-1}g\kappa)}^{-1}$ with $C>0$. In the adapted frame the multiplier of $\kappa^{-1}g\kappa$ factors into the hyperbolic Levi multiplier $\Delta(g_1)$ and the residual multiplier $\Delta(g_0)$. Cancel the nonzero residual vacuum coefficient. The phase of $c$ is then the phase of $\overline{\Delta(g_1)}^{-1}$, namely $\upsilon(\det a)^{-1}$ by the positivity proved above. Together with the absolute value, this gives $c=\chi_{\mathbb A}(\det a)^{-1}$. [Lemma · Compute the vacuum matrix coefficient using the Weil multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l208-spacedatainner_omega_of_vacelem) · [Lean source · Factor the multiplier over the hyperbolic and residual spaces and compute the phase](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=93#L76)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=93#L70)

### L100 Space.Splitting.zeroTerm_omega

Suppose $g$ preserves $k$, acts there by $a$, and induces the residual isometry $g_0$. The parabolic decomposition gives $g=u\,\operatorname{levi}(a,g_0)$. For a unipotent element $u$ the diagonal actions on the $k$ frame and residual space are identities, so the zero-term transformation has the form $Z\omega(u)=c_u Z$.

The Levi and unipotent coordinate identities give $b$ and a unipotent element $u'$ with $b u'=u' u b$, where $b$ is Levi with identity residual action. Applying the zero-term operator for $k$ gives $c_b c_{u'} Z=c_{u'}c_u c_b Z$. The zero-term operator is nonzero by its value on the adapted vacuum at zero. The group operators are invertible, so $c_{u'}$ is nonzero, and the Levi formula makes $c_b$ nonzero too. Cancelling gives $c_u=1$. Thus the zero term for $g$ has the Levi factor $\upsilon(\det a)^{-1}|\det a|_{\mathbb A}^{1/2}$ and residual action $\omega_0(g_0)$. [Lemma · Commutation between Levi and unipotent elements](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l230-spacesplittingexists_levi_mul_radicalelt_eq) · [Lean source · Decompose the parabolic element and cancel the unipotent factor](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=106#L95)
