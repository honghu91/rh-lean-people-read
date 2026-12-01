# The de Rham period field and the fundamental exact sequence

### L27 Lift.wittMaxIdeal

Define $W(\mathfrak m^\flat)$ as the kernel of the reduction map from $A_{\inf}$ to the Witt ring of the residue field. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L27)

### L29 Lift.mem_wittMaxIdeal

Witt reduction acts coefficientwise. By WittVector.ext_iff, the reduction vanishes exactly when every coefficient maps to zero in the residue field, or equivalently belongs to the maximal ideal. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=30#L29)

### L32 Lift.teichmuller_mem_wittMaxIdeal

The zeroth coordinate of $[x]$ is the nonunit $x$. All the other coordinates are zero. Apply mem_wittMaxIdeal. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=33#L32)

### L37 Lift.WittCFlat.eventually_smul_sub_mem

First prove continuity of the orbit map $g\mapsto gx$ for every $x\in O^\flat$. The positive radius of a valuation ball can be written as the value of a fraction $c/e$. Choose a nonzero tilt coordinate $n$ of $c$. By continuity of the orbit of the untilt root of $x$ at index $n$ in $C_p$, for $h$ sufficiently close to $g$ the corresponding roots differ by a multiple of $p$. Thus coordinate $n$ of $hx-gx$ is zero. If the difference lies outside the ball, comparison of valuations makes $c$ an $O^\flat$-multiple of $(hx-gx)e$, forcing the chosen coordinate to vanish, a contradiction. Passing to fractions extends continuity to $C^\flat$, since the denominator has a nonzero image throughout its orbit.

Express $(ga-a)d$ by pointwise evaluation of a Witt vector over a ring of continuous functions. Each Witt coordinate is then continuous in $g$ and vanishes at $g=1$. Intersect finitely many neighborhoods so the first $m$ coordinates all lie in the open unit ball $\mathfrak m^\flat$. Take those coordinates and fill the remaining ones with zeros to form $b\in W(\mathfrak m^\flat)$. By pow_dvd_sub_iff_coeff_eq, agreement of the first $m$ coordinates gives the desired congruence modulo $p^m$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=58#L37)

### L64 Lift.iterate_frobEnd_teichmuller

Induct on $n$. The zeroth iterate is the identity. For the successor step use $\varphi([x])=[x]^p$ and $(a^{p^n})^p=a^{p^{n+1}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=65#L64)

### L69 Lift.pow_p_pow_sub_mem_of_xi_dvd

Put $I=(p,\xi)$ and note $x-y\in I$. If two elements agree modulo $I^r$ and $r\ge1$, their $p$-th powers agree modulo $I^{r+1}$. The middle terms in the binomial expansion contain $p$ and at least one factor of the difference, and the final term contains its $p$-th power. This is the lifting step in SModEq.pow_pow_add_one. After $m$ steps the difference lies in $I^{m+1}$ and hence in $I^m$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=71#L69)

### L75 Lift.mu_sq_dvd_smul_mu_sub

By dvd_of_approx it suffices to verify divisibility by $\mu^2$ modulo every $(p,\xi)^m$. The required primality is given by prime_p and prime_xi, and $p\nmid\mu^2$ follows from the nonzero constant coefficient of $\mu$. Set $u=[\varepsilon^{1/p^m}]$ and choose $a$ as the natural number representative of the cyclotomic character modulo $p^m$. Since $\theta(u)$ is a root of unity of order dividing $p^m$, $\theta(gu)=\theta(u^a)$. Use $\ker\theta=(\xi)$ and pow_p_pow_sub_mem_of_xi_dvd and take $p^m$-th powers to get $g(1+\mu)\equiv(1+\mu)^a\bmod(p,\xi)^m$. The binomial formula gives $(1+\mu)^a=1+a\mu+\mu^2v$. Since $a-\chi(g)$ is divisible by $p^m$, one can replace $a\mu$ by $\chi(g)\mu$ in the congruence, giving the required divisibility at every level. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=85#L75)

### L90 Amax.exists_sub_mul_frobEnd_eq

The map $c\mapsto c-u\varphi(c)$ is additive and commutes with multiplication by $p$. By $p\mid u$ it reduces to the identity modulo $p$. Use mem_range_of_approx in the $p$-adically complete ring to lift successively and obtain a preimage of any $w$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=92#L90)

### L96 exists_tPeriod

Choose a unit $u$ with $\varphi(\xi)=pu$. Apply Frobenius to $\tau\mid\xi-p$ and use $\varphi(\tau)=\mu$ to write $pu-p=\mu w$. Choose $c$ satisfying $c-pu^2\varphi(c)=w$ by exists_sub_mul_frobEnd_eq and set $t=\mu(p+\mu c)$. Substitution gives $t=\mu p(u+\mu u^2\varphi(c))$. Since $p\mid\xi\mid\mu$, the term in parentheses reduces to the unit $u$ modulo $p$ and is a unit by completeness. Substituting $\varphi(\mu)=pu\mu$ into the formula for $t$ yields $\varphi(t)=pt$.

For arbitrary $g$ let $\delta=gt-\chi(g)t$. Use mu_sq_dvd_smul_mu_sub to write $g\mu=\chi(g)\mu+\mu^2d$ and expand to obtain $\mu^2\mid\delta$. As $\varphi$ commutes with $g$ and fixes $\chi(g)$, $\varphi(\delta)=p\delta$. If $\delta=p^n\mu^2z$, applying $\varphi$ and cancelling $p$ gives $\delta=p^{n+1}\mu^2u^2\varphi(z)$. Induction gives divisibility of $\delta$ by every $p^n$. By $p$-adic separatedness, $\delta=0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=107#L96)

### L111 tPeriod

Choose $t\in A_{\max}$ from exists_tPeriod with the required association, Frobenius equation, and Galois equation. Take its image in $B_{\mathrm{dR}}^+$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L111)

### L115 exists_Ainf_eq_of_contraction

For every $v\in V$ choose a representative $y_v$ in $A_{\max}$. By induction on the precision $k$ construct $a_k\in A_{\inf}$ and $z_k\in A_{\max}$ with $p^{n+1}y_v-a_k=\tau^{n+1}p^kz_k$. For $k=0$ use exists_p_pow_mul_eq_add and $\tau\mid\xi-p$. For the induction step take $w\in V$ with $\xi^nv=u\varphi(w)$ and use the level $k$ approximation $c,z$ for $w$. Applying Frobenius and multiplying by $u$, then using $\varphi(\tau)=\xi\tau$ and $\xi=pX$, gives
$$
u\varphi(c)=\xi^n\bigl(p^{n+1}y_v-\tau^{n+1}p^{k+1}uX\varphi(z)\bigr)
$$
in $B^+$. Divisibility by $\xi$ is characterized by the kernel of $\theta$ in both rings. Therefore pow_dvd_of_map transfers divisibility by $\xi^n$ back to $A_{\inf}$. Take the resulting quotient as $a_{k+1}$, cancel $\xi^n$, and use injectivity of $A_{\max}\to B^+$ to obtain the induction formula.

If $l\ge k$, $a_k-a_l$ is divisible by $p^k$ in $A_{\max}$. By mem_span_pow_of_p_pow_dvd it lies in $(p,\xi)^k$ in $A_{\inf}$. By $(p,\xi)$-adic completeness the sequence has a limit $b\in A_{\inf}$. The ideal $(p,\xi)^k$ maps into $(p^k)$, so $p^{n+1}y_v-b$ is divisible by every $p^k$ and vanishes by $p$-adic separatedness. Map into $B^+$ to conclude. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=134#L115)

### L143 Typeclass instance L143

Frobenius and the Galois action give $\mathbf Z_p$-algebra maps. Extend them to $\mathbf Q_p$-algebra maps using extendScalarsOfIsLocalization, and use map_smul to obtain compatibility with $\mathbf Q_p$-scalar multiplication. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=144#L143)

### L147 actBdRPlus

On $B^+$, $\theta$ commutes with $g$. Thus $g$ preserves $\ker\theta=(\xi)$, inducing adicMap on the completion. Verify identity and composition on each quotient modulo $\xi^n$. Coordinatewise equality in the completion gives the action laws. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=150#L147)

### L152 Typeclass instance L152

Apply smulDistribClass_of_tower. On images of elements of $B^+$, adicMap_algebraMap gives compatibility of the action with the embedding. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=153#L152)

### L156 BdR

Take the fraction ring of the domain $B_{\mathrm{dR}}^+$. The construction supplies the field structure. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L156)

### L160 Derived instance L160

The ring $B_{\mathrm{dR}}$ is the fraction field of the domain $B_{\mathrm{dR}}^+$. It contains this domain and every element is a fraction with numerator and nonzero denominator in the domain. This gives `IsFractionRing`. Compose the original structure maps from $R$ and $S$ with the embedding into the fraction field to retain the scalar tower. The faithful action of $R$ on $B_{\mathrm{dR}}^+$ means that its algebra map is injective. Composing the injections shows that the action of $R$ on $B_{\mathrm{dR}}$ is faithful. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L160)

### L162 Typeclass instance L162

Use the field embedding of $\mathbf Q_p$ and charZero_of_charZero to transfer characteristic zero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L162)

### L165 actBdR

The group $G_p$ acts on $B_{\mathrm{dR}}^+$ by automorphisms. Extend the action to $B_{\mathrm{dR}}$ by the universal property of the fraction ring. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L165)

### L167 Typeclass instance L167

The action on the localization agrees with the original action on the image of $B_{\mathrm{dR}}^+$. Apply smulDistribClass_of_tower to obtain compatibility with scalars from $R$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L167)

### L169 Typeclass instance L169

We have $B_{\mathrm{cris}}=B^+[1/\mu]$. Since $\mu$ is nonzero in $B_{\mathrm{dR}}$, it is a unit there. Use Away.lift to extend $B^+\to B_{\mathrm{dR}}$ and take the resulting algebra structure. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=170#L169)

### L172 Typeclass instance L172

Away.lift agrees on $B^+$ with the original structure map, so $R\to B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ agrees with the direct action of $R$. Apply of_algebraMap_eq to obtain the scalar tower. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L172)

### L174 Typeclass instance L174

The original map $B^+\to B_{\mathrm{dR}}$ is injective. By lift_injective_iff, injectivity of the map out of the localization $B_{\mathrm{cris}}$ reduces to injectivity on numerators. This gives faithfulness of its scalar action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=175#L174)

### L179 Typeclass instance L179

Compose $\overline{\mathbf Q}_p\to C_p$ with the inverse of thetaEquiv to obtain a map into the quotient modulo $\xi$. Separability gives formal étaleness, so exists_adicCompletionEvalOneₐ_comp_eq supplies a lift to the completion. Use the chosen lift as the structure map. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=180#L179)

### L182 Typeclass instance L182

The lift is a $\mathbf Q_p$-algebra map. Restrict scalars from $\mathbf Q_p$ to $\mathbf Z_p$ and compose the scalar towers. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L182)

### L185 BdRPlus.associated_xi_tPeriod

By $\mu=\xi\tau$ and because $\tau$ and $p$ are units in $B_{\mathrm{dR}}^+$, $\mu p$ and $\xi$ are associates. After mapping into this ring, the first property of exists_tPeriod shows that $\mu p$ and tPeriod are associates. Use transitivity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=186#L185)

### L190 thetaBdR_algebraMap_qpBar

The chosen lift reduces modulo $\xi$ to the map obtained using the inverse of thetaEquiv. Composing back with thetaEquiv shows that $\theta$ restricts on $\overline{\mathbf Q}_p$ to the embedding into $C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=191#L190)

### L193 thetaBdR_smul

Use exists_Ainf_approx to obtain $p^m x\equiv r\bmod\xi$ with $r\in A_{\inf}$. Since $g$ preserves $(\xi)$ and $\theta$ commutes with $g$ on $A_{\inf}$, the two $\theta$-values agree after multiplication by $p^m$. Cancel $p^m$ in $C_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=194#L193)

### L196 Typeclass instance L196

Compare the two composites of $B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ with the Galois actions on its domain and codomain. By IsLocalization.ext, it suffices to check on $B^+$. There both composites agree by compatibility with the completion and fraction field embeddings, giving the desired equivariance. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=197#L196)

### L201 BdR.smul_algebraMap_qpBar

The element $g$ induces a $\mathbf Q_p$-algebra automorphism of $B_{\mathrm{dR}}$. Normality ensures it restricts to the embedded $\overline{\mathbf Q}_p$. This embedding takes values in $B_{\mathrm{dR}}^+$, so apply $\theta$ to the restriction equality. By thetaBdR_algebraMap_qpBar and thetaBdR_smul the two images in $C_p$ are given by the restricted action and the original action. Injectivity of $\overline{\mathbf Q}_p\to C_p$ identifies them. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=203#L201)

### L209 Bcris.fundamental_sequence_surjective

Both $\xi$ and $\tau$ divide $\mu$, so they are units in $B_{\mathrm{cris}}$. Write $\beta$ as $x/(\xi^ku)$ with $u$ a unit in $B_{\mathrm{dR}}^+$. Use exists_xi_pow_dvd_sub to write $x/u=y_0+\xi^kx_0$ with $y_0\in B^+$. Then $y_*=y_0/\xi^k\in B_{\mathrm{cris}}$ and $y_*-\beta=-x_0$ belongs to $B_{\mathrm{dR}}^+$.

Set $a'=a-(\varphi(y_*)-y_*)$. The localization gives $a'=b/\mu^m$, and exists_Ainf_approx gives $p^nb=e+p^n\mu^{m+1}w$ with $e\in A_{\inf}$ and $w\in A_{\max}$. Use exists_frobEnd_sub_xi_pow_mul_eq to take $c$ with $\varphi(c)-\xi^mc=e$. Since $p\mid\varphi(\xi)$, take $d$ with $d-\varphi(\xi)\varphi(d)=w$. The expression
$$
y_1=\frac{c}{p^n\tau^m}-\mu d
$$
is defined in both $B_{\mathrm{cris}}$ and $B_{\mathrm{dR}}^+$. Using $\varphi(\tau)=\xi\tau=\mu$ and $\varphi(\mu)=\varphi(\xi)\mu$ to compute its Frobenius difference gives $(\varphi-1)y_1=e/(p^n\mu^m)+\mu w=a'$. Set $y=y_*+y_1$. Then $\varphi(y)-y=a$ and $y-\beta$ is the image of $y_1-x_0$ in $B_{\mathrm{dR}}^+$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=222#L209)
