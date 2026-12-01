# Functoriality, projections, and pole orders for Kisin modules

### L30 Lift.KummerChart.JumpLattice.Hom.wittMap_smul

On a pure tensor $a\otimes t$ the extension of $F$ acts only on $t$. It intertwines the $\Gamma$-action, and Frobenius acts on coefficients. This gives compatibility with every $m\in\mathbb Z\times\Gamma$. The maps are additive, so diagTensor_induction extends the equality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=31#L30)

### L33 Lift.KummerChart.JumpLattice.wittMap_mem_ainfLattice

Each generator $1\otimes t$ maps to $1\otimes F(t)$, a generator of the target lattice. The extension is still linear over $A_{\inf}$, so it sends the entire span into the target lattice. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=34#L33)

### L36 Lift.KummerChart.JumpLattice.Hom.comp_wittMap_mem_forms

The map $F$ sends $1\otimes t$ to $1\otimes F(t)$ and intertwines $\Gamma'$. Equivariance of $\mu$ on these generators gives the equivariance of $\mu\circ F$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=37#L36)

### L39 Lift.KummerChart.JumpLattice.Hom.map_mem_kisinAinf

If a power of $\tau$ carries $x$ into the original lattice, linearity and wittMap_mem_ainfLattice show the same power carries its image into the target lattice. For every $n\ge1$ and target invariant form $\mu$, commute the Frobenius power through $F$ by Hom.wittMap_smul. By Hom.comp_wittMap_mem_forms, $\mu\circ F$ is an original invariant form, so the original Kisin condition puts the value in $\mathrm{Fil}^0B_{\mathrm{dR}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=41#L39)

### L43 Lift.KummerChart.JumpLattice.Hom.wittMap_mem_frobKisinAinf

Commute $\varphi^{-l}$ through the extension of $F$ by Hom.wittMap_smul. Apply Hom.map_mem_kisinAinf to transfer the original Kisin condition. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=44#L43)

### L46 Lift.KummerChart.JumpLattice.letterOp_pow_mk

The zeroth power acts as the identity. In the induction step letterOp multiplies the coefficient by $\omega(i^{-1})$ and the lattice factor by $\zeta$. The two multiplications commute, giving powers $\omega(i^{-1})^n$ on coefficients and $\zeta^n$ on the lattice factor. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=48#L46)

### L50 Lift.KummerChart.JumpLattice.mem_letterPart_iff_mulZeta

By definition letterPart is the kernel of $\omega(i^{-1})\zeta-1$. Membership is therefore equivalent to $\omega(i^{-1})\zeta x=x$. Multiply by the unit $\omega(i)$ to get the claimed equivalence. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=51#L50)

### L53 Lift.KummerChart.JumpLattice.S_smul

The action of $S$ is through inclusion into $A_{\inf}$. Thus $s$ acts by its underlying element $s.1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L53)

### L55 Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj

The map $F$ is $O$-linear, so it commutes with multiplication by $\zeta$ on the lattice, and its extension commutes with the coefficient $\omega(i^{-1})$. It then commutes with every power of letterOp and their normalized sum. The identities on pure tensors extend by diagTensor_induction. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=56#L55)

### L58 Lift.KummerChart.JumpLattice.smul_letterProj

When $m$ acts on a pure tensor, multiplication by $\zeta$ on the lattice commutes with the representation action, and the coefficient $\omega(i^{-1})$ becomes $\omega(i'^{-1})$. This transports each power of letterOp to the corresponding term for $i'$. The normalization coefficient belongs to $\mathbb Z_p$ and is fixed. Extend by additivity in the tensors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=60#L58)

### L62 Lift.KummerChart.JumpLattice.gal_smul_letterProj

Represent $g$ by an element from $\Gamma'$. The fixes condition fixes the Witt constants, including $\omega(i^{-1})$. Take $i'=i$ in smul_letterProj. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=63#L62)

### L65 Lift.KummerChart.JumpLattice.phi_pow_smul_letterTeich

The $l$-th Frobenius power sends a Teichmüller lift to the lift of the $p^l$-th power of the residue-field element. That is the $l$-fold iterate of letterFrob, which commutes with inversion. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=67#L65)

### L69 Lift.KummerChart.JumpLattice.letterProj_mem_letterPart

Set $q=|\mathrm{Letter}|$ and $D=\omega(i^{-1})\zeta$. Both factors have $q$-th power $1$, so $D^q=1$ on pure tensors and hence everywhere. By the geometric sum identity $(D-1)\sum_{n<q}D^n=D^q-1=0$, the projection takes values in the kernel of $D-1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=71#L69)

### L73 Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj

If $x$ lies in the kernel of $D-1$, then $D^n x=x$ for all $n$, hence $q^{-1}\sum_{n<q}D^n x=x$. Conversely, letterProj_mem_letterPart puts each fixed point of the projection in the submodule. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=74#L73)

### L76 Lift.KummerChart.JumpLattice.gal_smul_mem_letterPart

By gal_smul_letterProj, the projection fixes $gx$ exactly when the two sides of the corresponding identity agree after applying $g$. Cancel the invertible action of $g$ to obtain that the projection fixes $x$. Apply mem_letterPart_iff_letterProj. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=78#L76)

### L80 Lift.KummerChart.JumpLattice.phi_pow_smul_mem_letterPart_iff

Set $i_0=(\mathrm{letterFrob}^a)^{-1}i$. By phi_pow_smul_letterTeich and smul_letterProj, $\varphi^a$ transports the projection for $i_0$ to the projection for $i$. Invertibility of Frobenius and the fixed-point description of the projected submodules give the equivalence. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=82#L80)

### L84 Lift.KummerChart.JumpLattice.frobKisinAinf_zero

When $\varphi^0=1$, the inverse action in the definition is the identity. Its inverse image preserves the submodule. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L84)

### L86 Lift.KummerChart.JumpLattice.frobEUnit_pow_smul

The underlying value of $frobEUnit$ is the image of $\varphi^a(E)$ in $W(C^\flat)$. Coercion from units commutes with natural powers, so the scalar actions agree. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=87#L86)

### L89 Lift.KummerChart.JumpLattice.finrank_wittFq

Let $d$ be the rank. The quotient by multiples of $b$ has cardinality $b^d$ by freeness over $\mathbb Z_b$. This subgroup is also the additive group of the principal ideal $(b)$, and by quotientPEquiv the quotient is the residue field of the Witt constant ring, of cardinality $b^f$. Since $b>1$, comparing powers gives $d=f$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=91#L89)

### L93 Lift.KummerChart.JumpLattice.zTauUnit_smul

By definition the underlying value of $zTauUnit$ is the image of $z\tau$, so their scalar actions agree. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L93)

### L95 Lift.KummerChart.JumpLattice.frobEUnit_smul

By definition the underlying value of $frobEUnit$ is the image of $\varphi^a(E)$, so the actions agree. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L95)

### L99 Lift.KummerChart.JumpLattice.basisValues

Evaluation at each $1\otimes e_l$ is $\mathrm{BdR}$-linear because addition and scalar multiplication of forms are pointwise. Assemble the evaluations into the map to the product of coordinate spaces. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=100#L99)

### L102 Lift.KummerChart.JumpLattice.ainfLattice_eq_span_basis

The $\mathbb Z_p$-basis spans $L$. By linearity of $t\mapsto1\otimes t$, each $1\otimes t$ is in the $A_{\inf}$-span of the images of the basis vectors. The reverse inclusion holds because the basis images are themselves generators. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=103#L102)

### L105 Lift.KummerChart.JumpLattice.apply_eq_of_mem_fracSpan

If two forms have equal basis values, ainfLattice_eq_span_basis and linearity give equality throughout the lattice. For $x$ in the fraction span, take nonzero $a\in A_{\inf}$ with $ax$ in the lattice. Then $af(x)=af'(x)$, and $a$ can be cancelled in the field $B_{\mathrm{dR}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=108#L105)

### L110 Lift.KummerChart.JumpLattice.inr_smul

The Frobenius component of $\operatorname{inr}(g)$ is zero. By definition it acts on $A_{\inf}$ just by $j(g)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L110)

### L114 Lift.KummerChart.JumpLattice.conjForm

Consider $x\mapsto j(g)^{-1}\mu(gx)$. Both actions and $\mu$ preserve addition. The action of $g$ on $a x$ changes the coefficient to $j(g)a$. After applying linearity of $\mu$, the outer $j(g)^{-1}$ restores the coefficient to $a$. This gives an $A_{\inf}$-linear form. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=115#L114)

### L117 Lift.KummerChart.JumpLattice.form_gal_smul

Represent $g$ by an element from $\Gamma'$. By invariance of $\mu$, conjForm applied to $\mu$ agrees with $\mu$ on every $1\otimes e_l$. By apply_eq_of_mem_fracSpan the two forms agree on the fraction span. Apply $j(g)$ to $j(g)^{-1}\mu(gx)=\mu(x)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=120#L117)

### L122 Lift.KummerChart.JumpLattice.smul_mem_ainfLattice

The semilinear action of $m$ sends $1\otimes t$ to a pure tensor with coefficient $1$ and lattice factor given by the representation action. It therefore preserves the $A_{\inf}$-span of the generators. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=123#L122)

### L125 Lift.KummerChart.JumpLattice.smul_mem_fracSpan

Take nonzero $a$ with $ax$ in the lattice. Apply $m$ to obtain $(m a)(m x)$ in the lattice by smul_mem_ainfLattice. The action of $m$ on coefficients is an automorphism, so $m a\ne0$ witnesses that $mx$ belongs to the fraction span. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=126#L125)

### L128 Lift.KummerChart.JumpLattice.valueAt_frobEUnit_zpow_smul

For nonnegative powers, use frobEUnit_pow_smul and semilinearity of valueAt along $\varphi^{-a}$. If $n<0$, set $r=-n$. Write $x$ as $(\mathrm{frobEUnit}_b)^r y$ by invertibility of the unit action. Apply the positive-power identity and cancel $\varphi^{-a}(\varphi^b E)^r$ in $B_{\mathrm{dR}}$ to get the inverse-power identity. The factor is nonzero by $\varphi^b(E)\ne0$ and preservation of nonzero elements by the structure map and Frobenius. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=130#L128)

### L132 Lift.KummerChart.JumpLattice.mk_one_mem_ainfLattice

The tensor $1\otimes t$ belongs to the defining set of generators of the lattice, hence to its span. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L132)

### L134 Lift.KummerChart.JumpLattice.letterProj_mk_mem_ainfLattice

Use letterOp_pow_mk to expand the projection. Each term is an $A_{\inf}$-scalar multiple of some $1\otimes t'$, and the normalizing coefficient comes from $\mathbb Z_p$. The lattice is closed under those scalars and finite sums. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=135#L134)

### L137 Lift.KummerChart.JumpLattice.comp_letterProj_mem_forms

For $t\in L$, the projection of $1\otimes t$ lies in the lattice and hence in the fraction span. By form_gal_smul, $\mu$ is compatible with the action of $g$ on this vector. By gal_smul_letterProj, the projection also commutes with $g$. Together these give equivariance of the composite form. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=139#L137)

### L141 Lift.KummerChart.JumpLattice.valueAt_comp_wittMap

The operation valueAt applies $\varphi^{-a}$ to the vector before evaluation. By Hom.wittMap_smul, $F$ commutes with that action, so $F$ can be moved before the action or applied just before evaluation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=142#L141)

### L144 Lift.KummerChart.JumpLattice.sum_letterProj

Write $q=|\mathrm{Letter}|$. Expand the sum of projections and exchange the sums. For $0<n<q$, $i\mapsto\omega(i^{-1})^n$ is a nontrivial character. There is an element of the cyclic group with $i^n\ne1$, and Teichmüller lifts are distinguished by their residue coordinates. The sum over the group vanishes by sum_hom_units_eq_zero. The $n=0$ term contributes $q$ times the identity, and multiplication by $q^{-1}$ yields $x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=149#L144)

### L157 Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred

For a form $\mu$ and $t\in L$, the pole-order condition gives a unique expression
\[
 \mu\bigl(\operatorname{pr}_i(1\otimes t)\bigr)=t_{\mathrm{dR}}^{-u}\,a_{\mu,t},
 \qquad a_{\mu,t}\in B_{\mathrm{dR}}^+ .
\]
Set $f_\mu(t)=\theta(a_{\mu,t})$. Cancel the nonzero period power and use linearity of $\theta$ to see that $f_\mu$ is semilinear along the canonical map from $\mathbb Z_p$. By comp_letterProj_mem_forms and $g(t_{\mathrm{dR}})=\chi(g)t_{\mathrm{dR}}$, for each $g\in\Gamma'$ we obtain $f_\mu(\rho(g)t)=\chi(g)^{-u}j(g)f_\mu(t)$. By mem_letterPart_iff_mulZeta, multiplication by $\zeta$ on the projected subspace acts by $\omega(i)$. Thus $f_\mu(\zeta t)=\theta(\omega(i))f_\mu(t)$.

Choose a basis $f_{\nu_m}$ from $\{f_\mu\}$ for its $\mathbb C_p$-span. The dimension bound in IsPotCrys.sum_jump_eq_jump_overZp gives that its cardinality $r$ is at most the indicated sum of jump multiplicities. Write $f_\mu=\sum_m c_m f_{\nu_m}$. For any $g\in\Gamma'$, compare the equivariance identities for this equation. Bijectivity of $\rho(g)$ and independence of the basis give $j(g)c_m=c_m$. By forall_smul_eq_iff_mem_localFieldOf each coefficient comes from the algebraic fixed field and can serve as a coefficient in $\overline{\mathbb Q}_p$. The form $\mu-\sum_m c_m\nu_m$ is still invariant. On each projected $1\otimes t$ its value divided by $t_{\mathrm{dR}}^{-u}$ is killed by $\theta$. By algebraMap_mem_hodgeFil_one_iff the resulting value lies in $\mathrm{Fil}^1$. Restoring the period power gives $\mathrm{Fil}^{1-u}$, the pole-order condition one step lower. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=181#L157)

### L185 Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem

If $n\notin U_i$, for every embedding above the letter $i$, every weight of nonzero multiplicity is in $U_i$. Thus the multiplicities at $n$ vanish and jumpMultiplicity is zero. In exists_span_formsOfType_mod_pred the integer $r$ is then zero. The sum is empty, so the original form already has the lower pole order. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=187#L185)
