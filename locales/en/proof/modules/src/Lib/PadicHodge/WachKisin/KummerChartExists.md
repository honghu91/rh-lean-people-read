# Weil pairs, Witt constants, and existence of Kummer charts

### L24 IsWeilPair.mul

Taking inverses reverses the order of multiplication. On the residue field the two actions are the $p^m$ and $p^{m'}$ power maps. Their composite is the $p^{m+m'}$ power map. Apply IsFrob.mul_iff and multiplicativity of $j$ to get the stated Weil pair. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=25#L24)

### L27 IsWeilPair.pow

By IsFrob.pow the $n$th power acts on the residue field by raising to $(p^m)^n$. Use $(p^m)^n=p^{nm}$, $j(s^n)=j(s)^n$, and commutation of inverses with powers. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=28#L27)

### L32 IsWeilPair.eq_pow_of_isFrob

Take a prime $\ell>p$. Since $p\nmid\ell$, the multiplicative valuation of $\ell$ at $p$ is $1$. Apply IsFrob.cycChar_eq to both Frobenius descriptions of $j(s)^{-1}$. The $\ell$-adic cyclotomic value is both $q$ and $p^m$. Since natural numbers embed injectively in $\mathbb Z_\ell$, we get $q=p^m$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=35#L32)

### L46 Lift.wittToQpBar

Map $W(\mathbb F_{p^f})$ into $A_{\inf}$, apply $\theta$, then include into $\mathbb C_p$. The Witt constant ring is algebraic over $\mathbb Z_p$. By exists_algHom_lift, lift the algebra homomorphism to $\overline{\mathbb Q}_p$ and choose such a lift. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=47#L46)

### L49 Lift.coe_wittToQpBar

The defining property from exists_algHom_lift identifies the composite of the lift into $\mathbb C_p$ with the original composite through $\theta$. Evaluate at $c$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=50#L49)

### L52 Lift.wittToQpBar_injective

The ring $W(\mathbb F_{p^f})$ is integral over $\mathbb Z_p$. The kernel of the lift contracts to zero in $\mathbb Z_p$, because the lift is a $\mathbb Z_p$-algebra homomorphism and $\mathbb Z_p$ embeds into the target. Ideal.eq_bot_of_liesOver_bot gives zero kernel and hence injectivity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=53#L52)

### L55 Lift.smul_witt_eq_iff

By WittFq.exists_smul_algebraMap_eq, the action of $g$ on the image of $c$ is again the image of some $b$. Injectivity of the Witt inclusion makes the left condition equivalent to $b=c$. Apply $\theta$ to the action identity. By equivariance of $\theta$ and coe_wittToQpBar, we get $w(b)=g(w(c))$, where $w$ is wittToQpBar. Injectivity of the inclusions makes $b=c$ equivalent to the fixedness condition on the right. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=58#L55)

### L71 Lift.FrobGroup

Write the additive group $\mathbb Z$ multiplicatively and take its product with $\Gamma$. The operations are componentwise and inherit the group laws from the factors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L71)

### L74 Lift.FrobGroup.snd

Project to the second coordinate. The product multiplies componentwise, so the projection preserves multiplication and identity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L74)

### L78 Lift.FrobGroup.φ

Define $\varphi$ as the element whose first coordinate corresponds to integer $1$ and whose second coordinate is the identity of $\Gamma$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L78)

### L81 Lift.FrobGroup.inr

Include the second factor by sending $g$ to $(0,g)$. Componentwise multiplication gives preservation of multiplication and identity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L81)

### L83 Lift typeclass instance at L83

The group $\mathbb Z$ acts by integer powers of the Frobenius automorphism, and $\Gamma$ acts through $j$ by tilt-ring automorphisms. The latter preserve $p$th powers and commute with Frobenius and all its integer powers. The two actions therefore combine into a product-group action by ring automorphisms. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=85#L83)

### L87 Lift.phi_smul_oFlat

The second coordinate of $\varphi$ is the identity. The first acts by raising to the $p$th power, giving Frobenius on $\mathcal O^\flat$ by frobEnd_apply. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=88#L87)

### L90 Lift.frobGroup_phi_smul

At each Witt coordinate, $\varphi$ acts as tilt Frobenius by phi_smul_oFlat. Over a base of characteristic $p$, Witt-vector Frobenius acts coordinatewise by this map. Extensionality gives the equality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L90)

### L92 Lift.phi_smul_wittCFlat

The homomorphism of $C^\flat$ induced by $\varphi$ agrees on $\mathcal O^\flat$ with taking $p$th powers by phi_smul_oFlat. Extensionality on the fraction field identifies them on the whole field. Now frobenius_eq_map_frobenius gives equality of the two Witt actions. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=94#L92)

### L96 Lift.FrobGroup.phi_pow_smul

Iterate the action of $\varphi$ a total of $n$ times. Each action is Frobenius by frobGroup_phi_smul, giving its $n$th iterate. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=97#L96)

### L101 Lift.isUnit_teichmuller_sub

The first Witt coordinate of $[a]-[b]$ is $a-b\ne0$. It is invertible in the finite subfield and so in the tilt integer ring. By Ainf.isUnit_iff_isUnit_constantCoeff the difference is a unit. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=102#L101)

### L104 Lift typeclass instance at L104

Since $|\mathbb F_{p^f}|=p^f$, its unit group is cyclic of order $p^f-1$. Apply of_card_le to get roots of unity of the required order. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=105#L104)

### L109 Lift.exists_flatFq_root

If $x=0$, take $a=0$. If $x\ne0$, take a generator $g$ of the finite-field unit group and put $q=p^f-1$. Teichmüller lifting preserves multiplication and distinct lifts differ by a unit by isUnit_teichmuller_sub. Their images under $s$ remain distinct, so $s([g])$ is a primitive $q$th root. By eq_pow_of_pow_eq_one, each $x$ with $x^q=1$ is a power of this root. Take $a$ to be the same power of $g$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=113#L109)

### L115 Lift.fixes_roots_iff_fixesLambda

Suppose $g$ fixes all roots of unity of order dividing $q=p^f-1$. The image in the algebraic closure of the Teichmüller lift of a nonzero finite-field element is a $q$th root, and zero is fixed as well. By smul_witt_eq_iff the lifts are fixed. Their first Witt coordinates show that $g$ fixes the finite field pointwise, and hence fixes the Witt constants coordinatewise. Conversely, if $g$ fixes that ring, then by exists_flatFq_root each $q$th root is the image of a Teichmüller lift. It is fixed by smul_witt_eq_iff. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=118#L115)

### L131 Lift.exists_smul_teichmuller_eq

For $y=u,v$ and each $n$, the $n$th untilted root $y_n$ satisfies $y_n^{p^n}=y^\sharp$, so its $p^ne$th power is $\pi$. This exponent is nonzero, so these roots come from $\overline{\mathbb Q}_p$. In the given closed subgroup $C$, let $X_n$ be the elements sending $u_n$ to $v_n$. Continuity of the action makes $X_n$ closed, and transitivity on the roots makes it nonempty. Successive roots are related by the $p$th power map, so $X_{n+1}\subseteq X_n$. Compactness of $G_p$ gives a common element $g$. Reduce the root sequences modulo $p$ componentwise and apply Perfection.ext to get $gu=v$. Then take Teichmüller lifts. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=145#L131)

### L149 Lift.KummerChart

Add a subgroup $\Gamma'$ to the chart, of index prime to $p$. Its image fixes the Witt constants and $\theta(z)$ and contains every element of $G_p$ fixing both. Require all near-identity elements to lie in $\Gamma'$, and for every $l\ge0$ require some $g$ there with $j(g)z=[\epsilon]^l z$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=154#L149)

### L156 Lift.KummerChart.thetaPhiInv_phi_pow

Induct on $a$. At zero the identity is $\theta\varphi^0=\theta$. In the successor step identify the added $\varphi$ with frobEnd, use thetaPhiInv_succ to cancel one forward and inverse Frobenius, then apply induction. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=157#L156)

### L162 Lift.KummerChart.differentExp

For ramification index $e=1$ use $0$, and otherwise use $v_p(e)+1$. These are the two branches of differentExp. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L162)

### L165 Lift.KummerChart.IsUnramified

Require $E=z+p$, $e=1$, and differentExp equal to zero. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L165)

### L167 Lift.KummerChart.chart_isChartOf

An element fixing the Witt constants and $\theta(z)$ lies in $j(\Gamma')$ by the isChartOf condition of $k$. Include its preimage from $\Gamma'$ into $\Gamma$ to see it lies in $j(\Gamma)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=168#L167)

### L173 Lift.exists_kummer_chart

Put $H=j(\Gamma)$ and $K=\overline{\mathbb Q}_p^H$. Since $H$ is open, IsLocalGalois.of_finite gives the local-field data of $K$, including ramification index $e$, positive residue degree $f$, the equality $ef=[G_p:H]$, and residue cardinality $p^f$. Choose a Frobenius lift $\phi\in H$ whose nonnegative powers times inertia are dense in $H$. Take a uniformizer $\pi$ in the discrete valuation ring. The valuation formula gives $\pi^e v=-p$ with $v$ a unit. If $e=1$, replace $\pi$ by $-p$, so $v=1$.

By apply_eq_pow_of_isFrob, a power of $\phi$ times an inertia element acts on roots of unity of order dividing $q=p^f-1$ as the $p^{fn}$ power map, with $n$ the power exponent. Since $p^{fn}\equiv1\bmod q$, these elements fix all such roots. The fixedness condition is closed, so every element of $H$ fixes them. By fixes_roots_iff_fixesLambda, $H$ fixes the Witt constants. Their images under wittToQpBar thus lie in $K$, and are integral because their images in $\mathbb C_p$ are integral.

Let $\kappa:\mathcal O_K\hookrightarrow\mathcal O_C$. The chart evaluation lemma gives a map $W(\mathbb F_{p^f})[[X]]\to A_{\inf}$ with $X$ mapping to $\kappa(\pi)$ under $\theta$. Every unit series mapping to $\kappa(v)$ gives the required chart. From $\pi^e v=-p$, divisibility by all powers of $\pi$ in $\mathcal O_C$ implies divisibility by all powers of $p$, so the $\pi$-adic topology is separated. In the residue field of $\mathcal O_K$ modulo $\pi$, each class is represented by a Teichmüller constant. Thus each integer is such a constant plus $\pi$ times another integer. Apply successive approximation using $X$-adic completeness of the source and $\pi$-adic separatedness of the target, choosing a series lift $V(x)$ for each $x\in\mathcal O_K$. [Constructing the chart from a uniformizer and unit](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l125-liftexists_chart_of_pow_mul_eq_neg) · [Successive approximation from a complete ring](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l26-mem_range_of_approx)

Take $A=V(v)-V(1)+1$. It lifts $v$ and equals $1$ if $v=1$. The product $A V(v^{-1})$ evaluates under $\theta$ to $1$, so its difference from $1$ evaluates to zero and is a nonunit. In the local power series ring, isUnit_of_mem_nonunits_one_sub_self makes the product a unit. Thus $A$ is a unit, and the evaluation lemma gives the chart with $\theta(z)=\kappa(\pi)$ and $E=z^e A+p$.

The group $H$ fixes the constants and $\theta(z)$. Conversely, a $\sigma$ fixing both fixes $\theta(S)$ by Chart.smul_theta_of_fixesThetaZ. Each nonzero element of $K$ or its inverse is integral and hence the value under $\theta$ of a series. Thus $\sigma$ fixes $K$ and belongs to the closed subgroup $H$. Take $\Gamma'=\Gamma$, whose index is $1$ and which contains the near-identity elements. Local inertia is transitive on roots of the uniformizer of every degree, so apply the Teichmüller conjugacy lemma to the chart's tilt coordinate $\varpi$ and $\epsilon^l\varpi$, both with untilt $\pi$. Take a preimage in $\Gamma$ of the resulting element of $H$ to get $j(g)z=[\epsilon]^l z$. [Transitivity of inertia on roots of a uniformizer](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean#l66-islocalgaloisexists_inertia_smul_eq_of_pow_eq)

Finally, if $H$ contains absolute inertia, the local ramification index is $1$. The normalization above gives $A=1$, so $E=z+p$ and differentExp is zero. The initial $\phi$ is the required $p^f$-Frobenius. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=211#L173)
