# Raising the Hodge filtration and shifting Frobenius levels

Keep $E_a=\varphi^aE$, $\delta=z\tau$, and $F^n=t^n B_{\rm dR}^+$. On the localized lattice $\mathcal N$, the values of equivariant forms after $\varphi^{-a}$ lie in the chart's value field $\mathcal K_a$. This condition allows Galois differences to act on the leading term at a specified depth. [Period lattices and the difference formula](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l203-liftkummerchartjumplatticevalueat_mem_valuefield)

### L19 Restriction of scalars for the localized period lattice

The localized lattice $\mathcal N$ is a module over the chart's coefficient ring $\mathfrak S$. Restrict scalars along $\mathbb Z_p\to\mathfrak S$ to view the same lattice as a $\mathbb Z_p$-module. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=19#L19)

### L23 Lift.KummerChart.JumpLattice.locKisinPart

For an $A_{\inf}$-submodule $Q$ of the ambient module, take the points of $\mathcal N$ lying in $Q$ and view them as a $\mathbb Z_p$-submodule. This is the preimage of $Q$ under the inclusion of $\mathcal N$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=23#L21)

### L27 Lift.KummerChart.JumpLattice.invariantsMod

$I(Q)=\{x:(g-1)x\in Q\text{ for all }g\in\Gamma'\}$. This is the intersection of the preimages of $Q$ under the difference maps $g-1$, hence a $\mathbb Z_p$-submodule. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=28#L25)

### L30 Lift.KummerChart.JumpLattice.cost_le_of_isUnramified

For an unramified chart $d=0$. If $n$ is divisible by $p$ only when $n=0$, then $v_p(n)=0$, using the source's convention at $n=0$. Thus the cost at level $a$ is at most $3a$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=31#L30)

### L35 Lift.KummerChart.JumpLattice.improvedExponent

Given starting exponents $\ell(a,u)$ and difference exponents $h(a,u)$, choose improved exponent $h(a,u)$ where $\ell(a,u)>0$ and $\min(h(a,u),0)$ where $\ell(a,u)\le0$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=36#L33)

### L41 Lift.KummerChart.JumpLattice.mem_withExponents_of_deep

Fix an evaluated value $y=V_a(\mu,x)$. The original exponent gives $y\in F^\ell$, and the difference exponent gives $gy-y\in F^h$. By the fixed-point lemma for de Rham periods, there is a constant $c$ in the chart's fixed field with $y-c\in F^h$. Consequently $c\in F^{\min(\ell,h)}$. If $\ell>0$ and $h>0$, a nonzero algebraic constant has $t$-order zero, forcing $c=0$. If $h\le0$, the constant already lies in $F^h$. In the remaining case $c\in F^0$ gives $y\in F^{\min(h,0)}$. Apply the argument to every value to get the improved exponents. [Fixed-point lemma](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean#l60-bdrexists_sub_mem_of_smul_sub_mem) · [Lean source · Improve the exponents](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=46#L38)

### L48 Lift.KummerChart.JumpLattice.galMonoid_smul_localFieldOf

The chart's local field is the fixed field of the chart subgroup inside the algebraic closure. Its embedding into $B_{\rm dR}$ commutes with Galois, so the image of every local field element is fixed by each element of the chart subgroup inside the algebraic closure. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=49#L48)

### L54 Lift.KummerChart.JumpLattice.exists_reaches_depth_succ

Suppose the equivariant value $y=V_a(\mu,x)$ of a localized point $x$ at level $a$ satisfies $y-c\in F^n$ for a fixed-field constant $c$. If $n\ne0$, choose $g,\omega,\upsilon,X$ from the depth step lemma and put $P=p^{v_p(n)+d+3a}$. In $B_{\rm dR}$ write $y-c=e_a^n u$ with $e_a=\varphi^{-a}(E_a)$. Since $u\in\mathcal K_a\cap F^0$ and $g$ fixes $\mathfrak S$ modulo $E_a$, the value-field lemma gives $gu-u\in F^1$. Consequently

$$
gy-y\equiv\varphi^{-a}(\omega^n-1)(y-c)\pmod{F^{n+1}}.
$$

Since $\varphi^{-a}(\delta)$ is a filtration unit, substituting $\omega^n-1=\delta X$ gives

$$
P(y-c)-\varphi^{-a}(\upsilon)\frac{gy-y}{\varphi^{-a}(\delta)}
\equiv \bigl(P-\varphi^{-a}(\upsilon X)\bigr)(y-c)
\equiv 0\pmod{F^{n+1}}.
$$

Thus the operator $P-\upsilon(g-1)/\delta$ applied to $x$ has a new value congruent to the fixed-field constant $Pc$ modulo $F^{n+1}$. [Depth step lemma](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l32-liftkummerchartexists_depth_step) · [Lean source · Nonzero depth](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=69#L54) · [Differences on the value field](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l101-liftkummerchartsmul_sub_mem_hodgefil_of_valuefield)

If $n=0$, then $y$ already lies in $F^0$. Choose the $P=p^{d+3a}$ chart group elements $g_l$ given by the zero-depth lemma. The operator $P+\sum_l(g_l-1)$ equals $\sum_l g_l$. All Galois differences of the resulting value belong to $F^1$. The fixed-point lemma then lets us subtract a fixed-field constant to reach $F^1$. [Sum of chart group elements at depth zero](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l68-liftkummerchartexists_depth_step_zero) · [Lean source · Zero depth](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=74#L70)

[Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=74#L54)

### L82 Lift.KummerChart.JumpLattice.wittPairing

View the $O$-bilinear pairing $b:A\times L\to C$ as $\mathbb Z_p$-bilinear and extend scalars to the Witt ring $W=W(\mathbb C_p^\flat)$. On pure tensors the extension is $(r\otimes y,s\otimes x)\mapsto rs\otimes b(y,x)$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=83#L80)

### L87 Lift.KummerChart.JumpLattice.wittPairing_letterProj_left

The letter projector is built from scalars and multiplication by $\zeta$. Since $b$ is $O$-linear in the left input, inserting that projector in the left input transfers each factor to the output and gives the same projection on the target lattice. The equality on pure tensors extends by bilinearity. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=88#L87)

### L90 Lift.KummerChart.JumpLattice.wittPairing_mem_saturateBy

Suppose $ry\in S$ and $sx\in T$, where $r,s$ belong to the same multiplicative set used for saturation. If the pairing of $S,T$ lies in $Q$, then $b_W(ry,sx)=rs\,b_W(y,x)\in Q$. The product $rs$ is in the multiplicative set, so the unscaled pairing belongs to the saturation of $Q$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=92#L90)

### L96 Lift.KummerChart.JumpLattice.frobExponent

Shift the exponents $c$ by $l$ levels. Use $n$ for $a<l$ and $c(a-l,u)$ for $a\ge l$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=96#L94)

[Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=98#L96)

### L102 Lift.KummerChart.JumpLattice.mem_hodgeFil_of_hodge_basis

Suppose $x$ belongs to the fraction span of the integral lattice. Choose a Hodge basis matrix $A=P\operatorname{diag}(t^{\kappa_j})$ and extend the rows of $A^{-1}$ to forms $\nu_j$. The Galois equivariance identity for the matrix makes $\nu_j$ equivariant, and its values on the projected integral vectors make it of type $\kappa_j$. For a test form $\mu$, let $D_j(\mu)$ be the $j$th entry of its coordinate row multiplied by $A$. Then

$$
\mu(x)=\sum_j D_j(\mu)\nu_j(x).
$$

This is the dual basis identity on the integral generators, extended to $x$ by clearing denominators. The functional $D_j$ satisfies the equivariance in the hypothesis. If the values of $\mu$ on the integral lattice lie in $F^m$, the factor $t^{\kappa_j}$ in column $j$ of $A$ gives $D_j(\mu)\in F^{m+\kappa_j}$. The hypothesis therefore applies to each product $D_j(\mu)\nu_j(x)$. Adding the products gives $\mu(x)\in F^n$. [Lean source · Hodge basis criterion](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=118#L99) · [Existence of a Hodge basis](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean#l19-ispotcrysexists_hodge_basis)

### L120 Lift.KummerChart.JumpLattice.valueAt_coordRetract_sub_mem_hodgeFil

Write $y=\sum_j a_j v_j$ with $v_j\in\mathcal N$. Each $V_l(\mu,v_j)$ lies in the value field $\mathcal K_l$. Regard $V_l(\mu,y)-v$ as a finite linear combination of these values and $-v$, with coefficient $1$ on $-v$. The coordinate lemma for the value field allows each $a_j$ to be replaced by $\lambda_0(a_j)$ while preserving membership in $F^n$. The coefficient $1$ is fixed, so the resulting relation is $V_l(\mu,r(y))-v\in F^n$. [Lean source · Coordinate retraction](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=125#L120) · [Preservation of the filtration relation](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l82-liftkummerchartsum_map_mem_of_valuefield)

### L127 Lift.KummerChart.JumpLattice.coordRetract_mem_withExponents

The retraction commutes with multiplication by $\zeta$, preserving the letter condition $\zeta x=\omega(i)x$. Apply the preceding result with $v=0$ to each Hodge exponent. Every value after retraction still has the same required depth. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=132#L127)

### L134 Lift.KummerChart.JumpLattice.phi_pow_mem_withExponents

The map $\varphi^l$ preserves the localized ambient module and takes letter $i_{-l}$ to $i$. For $a\ge l$, the identity $\varphi^{-a}\varphi^l=\varphi^{-(a-l)}$ gives the new exponent from the old condition at level $a-l$. For $a<l$ the value uses positive Frobenius $\varphi^{l-a}$, where the original period lattice requires integral values of equivariant forms. Each denominator-clearing factor $E_b$ in the localization remains a filtration unit after this positive Frobenius, so integrality also holds on the localized lattice. This gives exponent $0$ in the first $l$ levels. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=143#L134)

### L148 Lift.KummerChart.JumpLattice.mem_withExponents_stdExponent_iff

If $x=\varphi^l y$ with $y$ in the original period lattice, a power of $\tau$ multiplies $y$ into the integral lattice. Since $\tau$ is a filtration unit at every $E_a$, the letter component of $y$ has exponent $-u$. Apply the Frobenius shift to see that $x$ has exponent $0$ at $a<l$ and $-u$ at $a\ge l$. [Lean source · From the Frobenius period lattice to the standard exponents](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=155#L145)

Conversely suppose $x$ satisfies the standard exponents. First show $x$ enters the integral lattice after multiplication by a power of $\varphi^l(\tau)$. Start from a denominator-clearing presentation of the localized module. A $\tau$ denominator can be absorbed by $\varphi^l(\tau)$, and a factor $E_a$ with $a<l$ also divides $\varphi^l(\tau)$. If $a\ge l$, apply the Hodge basis criterion to the integral coordinate forms. For a basis form of type $\kappa$, the permitted jump $u\le\kappa$ gives depth at least $-\kappa$, and the coefficient matrix contributes depth $\kappa$. Therefore each integral coordinate value has depth at least $0$. On multiplying by one more factor $E_a$ to clear a denominator, those coordinates have depth at least $1$, which means divisibility by $E_a$ in the coefficient ring. Cancel such denominator factors one at a time. [Lean source · Clear the denominators](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=169#L156)

Thus $y=\varphi^{-l}x$ is in the $\tau$-saturation of the integral lattice. Membership in the original period lattice also requires every evaluation after positive Frobenius on $y$ to have depth at least $0$. For $m\ge1$, we have $\varphi^m y=\varphi^{-l}(\varphi^m x)$. The Frobenius shift gives $\varphi^m x$ exponent zero at level $l$ when $l<m$. When $l\ge m$, its exponent there is the exponent of $x$ at level $l-m<l$, again zero. The Hodge basis criterion combines these integral values by type to give integrality for every equivariant form. Hence $y$ belongs to the original period lattice and $x$ belongs to its $l$th Frobenius image. [Lean source · Integrality after every positive Frobenius](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=174#L170)

[Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=174#L148)

### L176 Lift.KummerChart.JumpLattice.letterProj_mem_withExponents

The letter projector is a finite linear combination of scalar and multiplication-by-$\zeta$ operations. It therefore preserves the $l$th Frobenius period lattice. Its image is on letter $i$, and the standard exponent criterion gives the desired exponents. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=179#L176)

### L181 Lift.KummerChart.JumpLattice.letterProj_mem_of_valueFieldPoints

Suppose the point of the Frobenius period lattice has values in $\mathcal K_0$ under all equivariant forms. That remains true after projection because the composition of any such form with the letter projector is still equivariant. Together with the standard exponents of the projection, this puts it in the level-$l$ letter part of $\mathcal N$. [Lean source](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=183#L181)

### L188 Lift.KummerChart.JumpLattice.wittPairing_mem_withExponents

Suppose $b$ is equivariant and $y,x$ are both on letter $i$, with exponents $c',c$ respectively. Expand the target form applied to the pairing using a Hodge basis on the second side. For target type $v$, a basis form on the second side of type $\kappa$ pairs with a first-side form of type $\le v-\kappa$. Indeed, the target form has values in $F^{-v}$ on the integral lattice and the Hodge basis coefficient contributes a factor in $F^\kappa$. Thus the factors' depths are bounded below using permitted jumps $u\le v-\kappa$ and $u'\le\kappa$, giving $u+u'\le v$. The inequality $c''(a,v)\le c'(a,u)+c(a,u')$ puts their product in $F^{c''(a,v)}$. Adding the terms preserves that filtration condition. [Lean source · Add the filtration exponents of the two factors](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=207#L185)

The same Hodge basis calculation verifies the ambient module condition. For points before localization, clear their $\tau$ denominators. The pairing takes the integral lattices into the integral target lattice. The equivariant values at positive Frobenius powers are integral, giving membership in the original period lattice. Then use the factors $E_a$ clearing the two localization denominators and apply the saturation result. The letter condition passes directly from the letter projection of the left input to the target. [Lean source · Check the period lattice and letter conditions](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=204#L192)
