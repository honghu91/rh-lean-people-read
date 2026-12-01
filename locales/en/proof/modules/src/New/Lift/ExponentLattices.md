# Exponents and Galois differences in period lattices

Put $E_a=\varphi^a(E)$ and $\delta=z\tau$. Write $\mathcal N$ for the localized Breuil–Kisin lattice and $M_{\rm loc}$ for its $A_{\inf}$-span. Let $F^n=t^n B_{\rm dR}^+$ be the Hodge filtration. Use $\theta_a=\theta\circ\varphi^{-a}$ to test divisibility at $E_a$, and write $V_a(\mu,x)=\mu(\varphi^{-a}x)$.

### L24 Lift.KummerChart.cost

The $p$ exponent required for a depth step from $n$ at $E_a$ is $v_p(n)+d+3a$. The valuation convention is $v_p(0)=0$. The exponent $d$ controls divisibility of the derivative of the chart polynomial. It is $0$ for $e=1$ and $v_p(e)+1$ otherwise. [Lean source · The cost of a depth step](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=24#L24) · [The exponent $d$](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean#l162-liftkummerchartdifferentexp "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=26#L24)

### L32 Lift.KummerChart.exists_depth_step

Suppose $n\ne0$. Take a chart group element $g$ with $gz=[\epsilon]^{p^a}z$. The chart's Eisenstein element satisfies $gE=\omega_0 E$ for a unit $\omega_0$. The action of $g$ fixes $\mathfrak S$ modulo $E_a$ because it fixes the coefficients and $\theta_a(gz)=\theta_a(z)$. Put $\omega=\varphi^a(\omega_0)$, giving $gE_a=\omega E_a$. From $\delta\mid\omega_0-1$, Frobenius divisibility, and the difference-of-powers identity we obtain $\omega^n-1=\delta X$. For a negative exponent the difference contributes an additional unit factor. [Lean source · Choose $g$ and $X$](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=49#L30)

Choose a polynomial $P$ with $P(z)=E G$ and $\theta(P'(z))\mid p^d$. Expand $P(gz)-P(z)$, divide by $E$, and apply $\theta$. Higher terms vanish since $E\mid gz-z$, leaving

$$
\theta(G)\bigl(\theta(\omega_0)-1\bigr)
=\theta(P'(z))\,\theta\bigl((gz-z)/E\bigr).
$$

In the final term $E\tau$ is associated to $[\epsilon]-1$, and the geometric sum $\sum_{j<p^a}[\epsilon]^j$ has $\theta$ image $p^a$. Thus $\theta(\omega_0)-1\mid p^{d+a}\theta(\delta)$. Lifting the exponent adds $v_p(n)$. Since $\delta X=\varphi^a(\omega_0^n-1)$, this gives $\theta_a(\delta)\theta_a(X)\mid p^{v_p(n)+d+a}\theta(\delta)$. When $a=0$ cancel $\theta(\delta)$. When $a>0$, both $\theta(z)$ and $\theta(\tau)$ divide $p$, so $\theta(\delta)\mid p^{2a}\theta_a(\delta)$. Both cases give $\theta_a(X)\mid p^{v_p(n)+d+3a}$. Surjectivity of $\theta_a$ lets us lift the quotient, giving $\upsilon X\equiv p^{v_p(n)+d+3a}\pmod{E_a}$. [Lean source · Valuation computation](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=64#L50) · [Bound on the derivative of the polynomial](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l129-liftkummerchartexists_derivative_dvd_p_pow) · [Lifting the exponent](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean#l21-liftlifting_the_exponent)

[Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=64#L32)

### L68 Lift.KummerChart.exists_depth_step_zero

Let $M=p^{d+3a}$ and choose $g_l$ with $g_l z=[\epsilon]^l z$ for $0\le l<M$. Modulo $E_a$, every element of $\mathfrak S$ is a finite sum of powers $z^m$ with fixed coefficients. If $p^a\mid m$, the chart group fixes $z^m$ modulo $E_a$. Otherwise $\theta_a([\epsilon])^m$ is a nontrivial root of unity of order dividing $p^a$, so the geometric sum with $M$ terms vanishes. Adding the monomial calculations shows that the chart group fixes $\sum_l g_l s$ modulo $E_a$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=81#L66)

### L88 Lift.KummerChart.JumpLattice.withExponents

The module $M(i,c)$ consists of vectors $x$ in $M_{\rm loc}$ on letter $i$ with the following property. For each level $a$, every allowed jump $u$ of the letter $i_{-a}$ reached by taking $a$ backward steps, and every equivariant form $\mu$ of that type, we have $V_a(\mu,x)\in F^{c(a,u)}$. All these conditions are stable under addition and $A_{\inf}$ scalar multiplication, giving a submodule. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=90#L85)

### L94 Lift.KummerChart.JumpLattice.locLetterPart

The local lattice's letter-$i$ part at level $l$ is $\mathcal N\cap M(i,c_l)$, where $c_l(a,u)=0$ for $a<l$ and $c_l(a,u)=-u$ for $a\ge l$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=94#L92)

### L99 Lift.KummerChart.JumpLattice.valueAt_zero

The identity $V_0(\mu,x)=\mu(x)$ follows because the zeroth power of Frobenius is the identity. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=99#L99)

### L101 Lift.KummerChart.JumpLattice.frobE_smul_mem_kisinLocAinf_iff

If $x\in M_{\rm loc}$, then $E_a x\in M_{\rm loc}$ since it is an $A_{\inf}$-module. Conversely, if a finite product of factors $E_b$ sends $E_a x$ into the original period lattice, including $E_a$ in that product shows $x\in M_{\rm loc}$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=102#L101)

### L104 Lift.KummerChart.JumpLattice.frobEUnit_zpow_smul_mem_kisinLoc

Multiplication and division by $E_a$ preserve $M_{\rm loc}$. The local lattice additionally requires the values of equivariant forms to lie in the field $\mathcal K_0$. The image of $E_a$ in the de Rham ring is nonzero and belongs to that field, so multiplying or dividing by it preserves the value-field condition. Thus every integer power $E_a^n$ preserves $\mathcal N$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=108#L104)

### L110 Lift.KummerChart.JumpLattice.Hom.wittMap_mem_kisinLocAinf

The map $F_W$ induced by the equivariant lattice map $F$ takes the original period lattice into the target period lattice. If a finite product of factors $E_b$ sends $x$ into the original period lattice, the same product sends $F_Wx$ into the target period lattice. Thus $F_W$ also preserves the localization condition. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=111#L110)

### L113 Lift.KummerChart.JumpLattice.Hom.wittMap_mem_kisinLoc

For each target equivariant form $\mu'$, the composite $\mu'\circ F_W$ is an equivariant form on the source lattice. Its value on $x\in\mathcal N$ lies in $\mathcal K_0$, giving the value-field condition for $F_W x$. The preceding lemma gives its ambient module condition. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=114#L113)

### L116 Lift.KummerChart.JumpLattice.gal_smul_mem_kisinLocAinf

The chart group preserves the original period lattice and sends each $E_a$ to an associated element. Apply $g$ to a denominator-clearing equality for $x\in M_{\rm loc}$ and cancel the unit factors. This gives a denominator-clearing equality for $gx$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=120#L116)

### L122 Lift.KummerChart.JumpLattice.mem_withExponents_of_mem_hodgeFil

To put $x$ from $M(i,c)$ in $M(i,c')$, check the components where $c'(a,u)>c(a,u)$. In the other components the new conditions follow from the decreasing filtration. The letter and ambient module conditions are identical. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=125#L122)

### L127 Lift.KummerChart.JumpLattice.mem_withExponents_of_le

If every allowed component satisfies $c'(a,u)\le c(a,u)$, each new filtration step contains the previous one. Hence $M(i,c)\subseteq M(i,c')$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=128#L127)

### L130 Lift.KummerChart.JumpLattice.valueAt_mem_hodgeFil_of_mem_ainfLattice

If $x\in A_{\inf}\otimes L$ is on letter $i$, then $\varphi^{-a}x$ remains integral and belongs to $i_{-a}$. The generators of the integral lattice have the form $1\otimes y$, so their projections generate this letter part. A form of type $u$ has values in $F^{-u}$ on those projected generators, giving $V_a(\mu,x)\in F^{-u}$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=134#L130)

### L139 Lift.KummerChart.JumpLattice.Hom.map_mem_withExponents

Suppose at each letter the allowed jumps of the target lattice are also allowed in the source. The extension of an equivariant map commutes with letter projection and Frobenius and preserves the localized period module. Composing each target test form of type $u$ with the map gives a source form of type $u$ on the same letter. Thus the source exponent conditions imply all the target conditions. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=142#L136)

### L147 Lift.KummerChart.JumpLattice.mem_withExponents_of_smul

Suppose no $E_a$ divides $r$, with $x\in M_{\rm loc}$ and $rx\in M(i,c)$. Cancel the nonzero scalar $r$ from the letter projection identity to put $x$ on letter $i$. Now $V_a(\mu,rx)=\varphi^{-a}(r)V_a(\mu,x)$. The factor $\varphi^{-a}(r)$ is a unit in $B_{\rm dR}^+$, so canceling it preserves the filtration depth. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=150#L144)

### L155 Lift.KummerChart.JumpLattice.frobEUnit_zpow_mem_withExponents

Multiplication by $E_b^m$ preserves the localization and the letter part. At the evaluation of level $a$, the multiplier becomes $\varphi^{-a}(E_b)^m$. Its $t$-order is $m$ when $a=b$ and $0$ otherwise, because $E_b$ and $E_a$ are distinct primes at that evaluation. Thus $E_b^m x$ has the exponents obtained by adding $m$ at level $b$, and satisfies any componentwise weaker exponents. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=161#L152)

### L163 Lift.KummerChart.JumpLattice.kisinLocAinf_le_fracSpan

A power of $\tau$ sends a point of the original period lattice into $A_{\inf}\otimes L$. Localization introduces only finitely many additional factors $E_a$ in its denominator. All these factors are nonzero, so every localized point still lies in the span over $\operatorname{Frac}(A_{\inf})$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=164#L163)

### L166 Lift.KummerChart.JumpLattice.valueAt_smul_sub

On the fraction span, an equivariant form commutes with the chart group's action. Also $g\varphi^{-a}=\varphi^{-a}g$, so
$V_a(\mu,gx-x)=gV_a(\mu,x)-V_a(\mu,x)$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=168#L166)

### L170 Lift.KummerChart.JumpLattice.smul_sub_mem_withExponents

The element $g$ preserves localization and letter projection, and $V_a(\mu,gx-x)$ is the Galois difference of $V_a(\mu,x)$. Each step of the Hodge filtration is stable under $g$ and under subtraction. Thus $gx-x$ retains all the original exponents. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=172#L170)

### L176 Lift.KummerChart.JumpLattice.smul_sub_mem_zTau_kisinLocAinf

First suppose $x$ is in the unlocalized Breuil–Kisin module. The frame theorem identifies $E^h\mu(x)$ for a crystalline form with an element of the chart's bicommutant. Galois differences on that ring are divisible by $\delta$. Expanding the difference of $E^h\mu(x)$ shows that $E^{2h}\mu(gx-x)$ is divisible by $\delta$. The frame theorem's divisibility criterion then gives $gx-x\in\delta M$, where $M$ is the unlocalized period module. [Differences of crystalline forms](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean#l14-liftkummerchartjumplatticepow_smul_gal_sub_mem_span_of_dvd) · [Lean source · Apply the divisibility criterion](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=181#L174)

For a general $x\in\mathcal N$, reverse the denominator-clearing process one factor $E_a$ at a time. The identity is

$$
(g-1)(E_a x)=E_a(g-1)x+(gE_a-E_a)\,gx .
$$

The last term is divisible by $\delta$, the point $gx$ belongs to the localized period module, and $E_a$ acts invertibly there. Hence reversing each denominator step preserves divisibility of the difference by $\delta$ in the localized module. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=186#L182)

[Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=188#L176)

### L190 Lift.KummerChart.JumpLattice.phi_pow_mem_kisinLoc

For the unlocalized Kisin module, the frame theorem gives $E^h\varphi(x)\in N$, hence $\varphi(x)\in\mathcal N$ after localization. If the denominator is cleared first using $E_a$, after applying Frobenius the clearing factor is $E_{a+1}$. Treat the factors one at a time to see that $\varphi$ preserves the local lattice, then iterate $l$ times. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=195#L190)

### L197 Lift.KummerChart.JumpLattice.span_kisinLoc

The frame theorem gives $M=A_{\inf}N$. In the localization, $E_a^{-1}$ sends elements of $N$ and points already known to be local into $\mathcal N$. Dividing the original spanning expressions by the factors clearing the denominators shows that each point of $M_{\rm loc}$ is an $A_{\inf}$-linear combination of points of $\mathcal N$. The other inclusion follows from $\mathcal N\subseteq M_{\rm loc}$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=201#L197)

### L203 Lift.KummerChart.JumpLattice.valueAt_mem_valueField

Take $x\in\mathcal N$ and an equivariant form $\mu$. Choose nonzero $d\in A_{\inf}$ with $d\varphi^{-a}x$ in the original period module, and write $d\varphi^{-a}x=\sum_j r_j v_j$ with $v_j\in\mathcal N$. After applying $\varphi^a$ to this relation, the frame theorem permits the same $\mathfrak S$-linear coordinate functional on every scalar. Take a coordinate with $\lambda(\varphi^a d)\ne0$ and apply $\varphi^{-a}$ and $\mu$. This gives

$$
\varphi^{-a}\bigl(\lambda(\varphi^a d)\bigr)V_a(\mu,x)
=\sum_j \varphi^{-a}\bigl(\lambda(\varphi^a r_j)\bigr)\mu(v_j).
$$

The images of $\varphi^{-a}\mathfrak S$ and $\mathcal K_0$ belong to $\mathcal K_a$. Thus the right side and the nonzero multiplier belong to this field. Divide by the multiplier to get the value-field assertion. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=214#L203)

### L216 Lift.KummerChart.JumpLattice.exists_coordRetract

By the spanning result every $y\in M_{\rm loc}$ can be written as $\sum_j a_j v_j$ with $v_j\in\mathcal N$. Put $r(y)=\sum_j\lambda_0(a_j)v_j$. If two expressions give the same $y$, subtract them to obtain a zero relation. The frame theorem preserves that relation when any $\mathfrak S$-linear coordinate is applied to its coefficients. Thus $r(y)$ is independent of the expression. The construction is $\mathfrak S$-linear and satisfies $r(av)=\lambda_0(a)v$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=221#L216)

### L225 Lift.KummerChart.JumpLattice.coordRetract

Fix the preceding $\mathfrak S$-linear retraction and call it $r$. The functional $\lambda_0$ is the coordinate of $1$ in $A_{\inf}$ viewed as a module over the chart's coefficient ring. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=225#L223)

### L227 Lift.KummerChart.JumpLattice.coordRetract_sum

Additivity and the scalar formula for $r$ give $r(\sum_j a_jv_j)=\sum_j\lambda_0(a_j)v_j$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=229#L227)

### L231 Lift.KummerChart.JumpLattice.coordRetract_of_mem_kisinLoc

If $v\in\mathcal N$, write it as $1\cdot v$. The identity $\lambda_0(1)=1$ gives $r(v)=v$, proving that $r$ is a retraction. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=232#L231)

### L234 Lift.KummerChart.JumpLattice.Hom.map_coordRetract

Use the expression $y=\sum_j a_jv_j$. The map $F_W$ takes each $v_j$ into the target local lattice, so $r(F_W y)=\sum_j\lambda_0(a_j)F_Wv_j=F_W(r(y))$. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=238#L234)

### L243 Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le

Suppose $x\in M(i,c)$, let $\mu$ have type $u$, and assume $W$ contains $F^{c(a,v)}$ for each allowed jump $v\le u$. If $V_a(\mu,x)\notin W$, the type $u$ of $\mu$ cannot be an allowed jump, since the exponent condition would give membership. At an integer with no jump, every form of type $\le u$ already has type $\le u-1$. Repeat downward. At any allowed jump reached, the exponent condition would again give the forbidden membership, so $\mu$ has arbitrarily low type. Clear the denominators of $x$ by a fixed nonzero scalar to get an integral point of the same letter. Its value under $\mu$ lies in arbitrarily deep steps of the Hodge filtration. Separation forces that value to vanish. Cancel the nonzero scalar to get $V_a(\mu,x)=0\in W$, a contradiction. [Lower the type of a test form](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean#l185-liftkummerchartjumplatticeformsoftype_subset_pred_of_notmem) · [Lean source · The filtration range of the evaluation](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=252#L240)

### L256 Lift.KummerChart.JumpLattice.smul_sub_mem_zTauUnit_smul_of_deep

For $x\in\mathcal N$ the quotient $(g-1)x/\delta\in M_{\rm loc}$. If $(g-1)x$ already satisfies the exponent conditions, none of the $E_a$ divides $\delta$. The saturation property of the exponents therefore lets us cancel $\delta$, giving the same exponents for the quotient. [Lean source](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=258#L254)
