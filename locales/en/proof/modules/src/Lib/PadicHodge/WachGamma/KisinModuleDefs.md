# Diagonal tensor actions and the definition of Kisin modules

### L30 Lift.DiagTensor

For a representation $T$, take $W(C^\flat)\otimes_{\mathbf Z_p}T$ with the abelian group structure of the tensor product. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L30)

### L34 Lift.DiagTensor.Typeclass instance L34

Extend the action of $R$ on the first factor to the tensor product by $r(a\otimes t)=(ra)\otimes t$. Since the $R$-action commutes with the $\mathbf Z_p$-action, the formula respects the balancing relations and defines TensorProduct.leftModule. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L34)

### L36 Lift.DiagTensor.Derived instance L36

On $W(C^\flat)\otimes_{\mathbb Z_p}T$, both $R$ and $R'$ act through the first factor. Each action commutes with $\mathbb Z_p$-scalars, so both respect the tensor balancing relations. On pure tensors one has
$(r\cdot s)\cdot(w\otimes t)=((r\cdot s)\cdot w)\otimes t=(r\cdot(s\cdot w))\otimes t=r\cdot(s\cdot(w\otimes t))$。
The middle equality is the given scalar tower law on the Witt ring. Additivity extends it to the tensor product. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L36)

### L38 Lift.DiagTensor.Typeclass instance L38

Tensor the Frobenius–Galois representation on $W(C^\flat)$ with the representation on $T$ pulled back through the second projection. Thus $(n,g)$ acts on the two factors by $\varphi^n g$ and $\rho(g)$, respectively. The two representation laws give the multiplication law for the diagonal action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=39#L38)

### L41 Lift.DiagTensor.Typeclass instance L41

Each Frobenius–Galois element acts by the tensor product of two $\mathbf Z_p$-linear maps, hence commutes with $\mathbf Z_p$-scalars. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L41)

### L44 Lift.DiagTensor.map

Extend $f$ by LinearMap.baseChange to get $a\otimes t\mapsto a\otimes f(t)$ on pure tensors. The balancing relations follow from $\mathbf Z_p$-linearity of $f$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L44)

### L48 Lift.DiagTensor.pair

Extend $b$ by baseChangePairing. The pairing of two pure tensors is $aa'\otimes b(t,t')$, and bilinearity of $b$ gives the balancing relations over the base ring. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=49#L48)

### L52 Lift.DiagTensor.mk

Take the canonical tensor pairing $(a,t)\mapsto a\otimes t$. It is $W(C^\flat)$-linear in its left variable and $\mathbf Z_p$-linear in its right variable. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L52)

### L54 Lift.diagTensor_induction

Use TensorProduct.induction_on. Zero can be written as $0\otimes t$, so the hypothesis on pure tensors includes that case. The given additivity condition proves the induction step. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=56#L54)

### L58 Lift.DiagTensor.smul_mk

By definition of the diagonal action, $m$ acts on the second factor through $\mathrm{snd}(m)$ and on the first by the given action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L58)

### L60 Lift.DiagTensor.Typeclass instance L60

Fix $m,r$. Both sides are additive in the tensor, so it suffices to check pure tensors. On the first factor $m(ra)=(mr)(ma)$, and both sides have second factor $\rho(\mathrm{snd}(m))t$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=62#L60)

### L64 Lift.DiagTensor.map_mk

The pure-tensor formula for scalar extension is $\mathrm{map}(f)(a\otimes t)=a\otimes f(t)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L64)

### L66 Lift.DiagTensor.pair_mk

Expand the pure-tensor formula for baseChangePairing. Multiply the two Witt coefficients and take the pairing $b(t,t')$ on the right factors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=67#L66)

### L82 Lift.smallPart

In $M=W(C^\flat)\otimes_{\mathbf Z_p}\mathbf Z_p/(p^m)(1)$ take the image of $W(\mathfrak m^\flat)$ under $a\mapsto a(1\otimes 1)$. This map is $A_{\mathrm{inf}}$-linear, so its image is the required submodule. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=83#L82)

### L85 Lift.FrobGroup.snd_inr

Since $\mathrm{inr}(g)=(0,g)$, the second projection gives $g$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L85)

### L87 Lift.FrobGroup.snd_φ

Since $\varphi=(1,1_\Gamma)$, its second projection is the group identity. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L87)

### L89 Lift.FrobGroup.phi_mul_comm

Use commutativity in the first factor $\mathbf Z$ and the identity $1_\Gamma g=g1_\Gamma$ in the second factor $\Gamma$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L89)

### L91 Lift.smul_mem_smallPart

Write $x=a\otimes1$ with $a\in W(\mathfrak m^\flat)$. The action of $g$ on Witt coordinates is by automorphisms that preserve nonunits, so $g(a)$ is still in the ideal. The diagonal action gives $g(a)\otimes\chi(g)=\chi(g)g(a)\otimes1$, whose coefficient remains in the ideal. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=93#L91)

### L100 Lift.TateTwist.smallPart_spec

Write $W=W(C^\flat)$ and $I=\ker(A_{\mathrm{inf}}\to W(k^\flat))$ with $k^\flat=\mathcal O^\flat/\mathfrak m^\flat$. Let $q(x)=x\otimes1\in M=W\otimes_{\mathbf Z_p}\mathbf Z_p/(p^m)(1)$. By tensorQuotEquivQuotSMul, $q$ is surjective, and $q(x)\in S$ exactly when there is $a\in I$ with $p^m\mid x-a$ in $W$. This also gives $p^m M=0$. As $\varphi$ acts trivially on the twist factor, $\varphi q(x)=q(\varphi x)$. By artin_schreier_witt, solve $\varphi y-y=x$ in $W$, giving $q(x)=\varphi q(y)-q(y)$.

Suppose $\varphi q(x)-q(x)\in S$. Write $\varphi x-x=a+p^m w$ with $a\in I$. At exponent $0$, Ainf.exists_frobEnd_sub_xi_pow_mul_eq gives $e\in A_{\mathrm{inf}}$ with $\varphi e-e=a$. By artin_schreier_witt take $y\in W$ with $\varphi y-y=w$. The Witt residue of $e$ is Frobenius-fixed. By exists_algebraMap_eq_of_frobenius_eq it comes from $c\in\mathbf Z_p$, so $e-c\in I$. Now $x-(p^m y+(e-c))$ is Frobenius-fixed. The same lemma identifies it with the image of $c'\in\mathbf Z_p$ in $W$. Take $k$ to be the class of $c'$ modulo $p^m$. Then $q(x)-1\otimes k\in S$.

If $1\otimes k\in S$, lift $k$ to $c\in\mathbf Z_p$. There is $a\in I$ with $p^m\mid c-a$. By pow_dvd_sub_iff_coeff_eq, the first $m$ Witt coordinates of $c$ and $a$ agree. Those of $a$ have zero residue. Those of $c$ come from $\mathbf F_p$ and vanish by injectivity of $\mathbf F_p$ into the residue field. Thus $p^m\mid c$, which is $k=0$.

Finally use diagTensor_induction on $v$. If $v=x\otimes t$, write $L(1\otimes t)=q(d)$, giving $L(a\otimes t)=q(ad)$. By hypothesis $g$ near $1$ satisfies $\rho(g)t-t=p^m w_g$. The target is killed by $p^m$, so $L(gv-v)=q((g(x)-x)d)$ there. By WittCFlat.eventually_smul_sub_mem, on pulling back to the neighborhood filter of the identity in $\Gamma$, $(g(x)-x)d$ is eventually congruent modulo $p^m$ to an element of $I$. Its image therefore belongs to $S$. For the addition step intersect the two eventual conditions and use additivity of $S$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=127#L100)

### L135 Lift.Typeclass instance L135

The actions of $\mathbf Z_p$ and $A_{\mathrm{inf}}$ are both multiplication in the commutative ring $W(C^\flat)$ and commute by the existing instance. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L135)

### L139 Lift.saturateBy

In $X/P$ take the torsion submodule of elements killed by some $m\in M$ and pull back along the quotient map. By Quotient.mk_smul, $m$ kills $x+P$ exactly when $mx\in P$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=140#L139)

### L142 Lift.le_saturateBy

For $x\in Q$, take $1\in M$ as the multiplier witnessing saturation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L142)

### L144 Lift.mem_saturateBy_of_smul

Suppose $a\in M$ and $a(rx)\in Q$ and write $s=rc$. Then $as\in M$ and $(as)x=c(a(rx))\in Q$, so $x$ belongs to the saturation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=145#L144)

### L147 Lift.saturateBy_induction

Take $r$ in the submonoid generated by $f(a)$ with $rx\in Q$. Apply Submonoid.closure_induction_right to $r$. For $r=1$ use $h_0$. If $r=r'f(a)$, the induction hypothesis on $f(a)x$ gives $C(f(a)x)$, and $h_1$ gives the claim. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=150#L147)

### L156 Lift.KummerChart.Letter

Take the units of the finite subfield of the tilt's ring of integers of order $p^f$. Its multiplicative group is commutative, finite, and cyclic. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L156)

### L158 Lift.KummerChart.Typeclass instance L158

Use Fintype.ofFinite to enumerate Letter from its Finite instance. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L158)

### L160 Lift.KummerChart.Typeclass instance L160

By Nat.card_units the number of letters is $p^f-1$. Its image modulo $p$ is a unit since $f>0$. Apply IsUnit.of_map for PadicInt.toZMod to lift this to a unit of $\mathbf Z_p$, then IsUnit.invertible for the invertibility structure. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=161#L160)

### L164 Lift.KummerChart.letterFrob

Frobenius $x\mapsto x^p$ is an automorphism of the finite field. Its restriction to units by Units.mapEquiv is the permutation of letters. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L164)

### L168 Lift.KummerChart.letterTeich

View the letter as an element of the finite field, take its Teichmüller lift, and map it to $k.S$ by the Witt ring structure map. Every step preserves multiplication and the unit. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L168)

### L171 Lift.KummerChart.LetterRoot

Take the subtype of elements of the monoid satisfying $\zeta^{\#\mathrm{Letter}}=1$, with a witness of the equality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L171)

### L175 Lift.KummerChart.Coeffs

The coefficient data consist of the commutative ring $O$, its PadicIntegerRing structure, and $\zeta\in O$ with a witness of $\zeta^{\#\mathrm{Letter}}=1$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=176#L175)

### L180 Lift.KummerChart.Typeclass instance L180

Use the underlying ring $O$ of Coeffs as its carrier type. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L180)

### L184 Lift.KummerChart.JumpLattice

Besides the Galois lattice $L$ over $O$, choose a set $U_i$ for each letter and a set of jumps for each embedding. The inClass condition specifies the crystalline representation conditions after restriction to $\Gamma'$ and the jump condition. For every embedding $g$ with $g(\zeta)=\theta(\omega(i))$ its jumps must belong to $U_i$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=189#L184)

### L195 Lift.KummerChart.Letter.stepBack

Take the inverse of the $a$-th power of the Frobenius permutation of letters and apply it to $i$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L195)

### L198 Lift.KummerChart.stdExponent

Use exponent $0$ if $a<l$, and $-u$ otherwise. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L198)

### L203 Lift.KummerChart.JumpLattice.Ambient

Restrict the lattice scalars from $O$ to $\mathbf Z_p$ and form the diagonal tensor product $W(C^\flat)\otimes_{\mathbf Z_p}L$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L203)

### L207 Lift.KummerChart.JumpLattice.wittMap

View $F$ as $\mathbf Z_p$-linear and extend scalars by DiagTensor.map to obtain $1\otimes F$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=208#L207)

### L211 Lift.KummerChart.JumpLattice.ainfLattice

In $L.\mathrm{Ambient}$ take the $A_{\mathrm{inf}}$-linear span of all $1\otimes t$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L211)

### L214 Lift.KummerChart.JumpLattice.Functional

Take the space of $A_{\mathrm{inf}}$-linear maps from $W(C^\flat)\otimes_{\mathbf Z_p}L$ to $B_{\mathrm{dR}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L214)

### L218 Lift.KummerChart.JumpLattice.forms

Retain the linear maps satisfying $\mu(1\otimes\rho(g)t)=g\mu(1\otimes t)$ for all $t\in L$ and $g\in\Gamma'$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L218)

### L220 Lift.KummerChart.JumpLattice.frobGroup_smul_smul

Use smul_distrib_smul for DiagTensor with $m,r,x$ to get $m(rx)=(mr)(mx)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=221#L220)

### L225 Lift.KummerChart.JumpLattice.semilinearAct

Take $x\mapsto mx$. The lemma smul_add gives additivity and frobGroup_smul_smul gives semilinearity along $r\mapsto mr$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=226#L225)

### L230 Lift.KummerChart.JumpLattice.kisinAinf

First saturate the $A_{\mathrm{inf}}$-lattice by powers of $\tau$. The other condition requires $\mu(\varphi^n x)\in\operatorname{Fil}^0 B_{\mathrm{dR}}$ for all $n\ge1$ and $\mu\in\mathrm{forms}$. It is closed under zero and addition. When multiplying $x$ by $r\in A_{\mathrm{inf}}$, $\varphi^n$ transforms the scalar to $\varphi^n(r)\in A_{\mathrm{inf}}$. Apply linearity of $\mu$ and scalar stability of the filtration submodule. The intersection of these two submodules is kisinAinf. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=231#L230)

### L235 Lift.KummerChart.JumpLattice.crysForms

In forms retain the maps whose restriction to $1\otimes L$ is $\ell$ followed by $B_{\mathrm{cris}}\to B_{\mathrm{dR}}$, for $\mathbf Z_p$-linear $\ell:L\to B_{\mathrm{cris}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L235)

### L239 Lift.KummerChart.JumpLattice.valueFieldPoints

Take the elements of $Q$ sent into $\mathcal K_0$ by every $\mu\in\mathrm{forms}$. Zero and addition follow from closure of $Q$ and $\mathcal K_0$. For $s\in k.S$, linearity writes $\mu(sx)$ as the image of $s$ under the structure map times $\mu(x)$. By phiInvToBdR_mem_valueField at exponent $0$, that scalar belongs to $\mathcal K_0$, so the condition is preserved. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=241#L239)

### L245 Lift.KummerChart.JumpLattice.kisinModule

Take $Q=L.\mathrm{kisinAinf}$ in valueFieldPoints to obtain the $k.S$-submodule satisfying the Kisin filtration condition and taking values in $\mathcal K_0$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L245)

### L249 Lift.KummerChart.JumpLattice.frobKisinAinf

Take the inverse image of kisinAinf under the semilinear map $\varphi^{-l}$. Since $\varphi^{-l}$ is invertible, the inverse image is $\varphi^l(L.\mathrm{kisinAinf})$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L249)

### L253 Lift.KummerChart.JumpLattice.kisinLocAinf

Saturate kisinAinf by the multiplicative submonoid generated by all $\varphi^a E$. Membership of $x$ is equivalent to some finite product of these generators carrying $x$ into kisinAinf. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L253)

### L257 Lift.KummerChart.JumpLattice.kisinLoc

Apply valueFieldPoints to kisinLocAinf, requiring in addition that each $\mu\in\mathrm{forms}$ take a value in $\mathcal K_0$ at $x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L257)

### L260 Lift.KummerChart.JumpLattice.Hom

Take the $O$-linear maps intertwining the two representations, namely those satisfying $F\rho(g)=\rho'(g)F$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L260)

### L264 Lift.KummerChart.JumpLattice.Hom.wittMap

Take the underlying linear map of the intertwiner $F$ and extend scalars along $L.\mathrm{wittMap}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L264)

### L268 Lift.KummerChart.JumpLattice.mulZeta

Take $t\mapsto\zeta t$. Commutativity of the coefficient ring gives $O$-linearity. Each $\rho(g)$ is $O$-linear as well, so $\rho(g)(\zeta t)=\zeta\rho(g)t$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L268)

### L272 Lift.KummerChart.JumpLattice.letterOp

Extend multiplication by $\zeta$ on the second factor to Witt scalars, then multiply the operator by $\omega(i^{-1})=\omega(i)^{-1}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L272)

### L276 Lift.KummerChart.JumpLattice.letterPart

Take the kernel of $\mathrm{letterOp}(i)-1$ and restrict scalars to $A_{\mathrm{inf}}$. An element $x$ satisfies $\mathrm{letterOp}(i)x=x$ exactly when $\zeta x=\omega(i)x$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L276)

### L280 Lift.KummerChart.JumpLattice.letterProj

Let $q=\#\mathrm{Letter}$. Sum the powers of $\mathrm{letterOp}(i)$ from zero to $q-1$ and multiply by the inverse of $q$ in $\mathbf Z_p$ to obtain the averaging operator. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L280)

### L284 Lift.KummerChart.JumpLattice.formsOfType

Among the equivariant forms take those satisfying $\mu(\mathrm{letterProj}(i)(1\otimes t))\in\operatorname{Fil}^{-u}B_{\mathrm{dR}}$ for all $t$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L284)

### L288 Lift.KummerChart.JumpLattice.jumpMultiplicity

Sum $\mathrm{jump}(\rho,\gamma,u)$ over the embeddings satisfying $\gamma(\zeta)=\theta(\omega(i))$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L288)

### L292 Lift.KummerChart.JumpLattice.fracSpan

Saturate the $A_{\mathrm{inf}}$-lattice by the multiplicative submonoid of non-zero-divisors of $A_{\mathrm{inf}}$. An element belongs exactly when some non-zero-divisor sends it into the lattice. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L292)

### L296 Lift.KummerChart.JumpLattice.jumpBound

Restrict the representation to $\Gamma'$ and read the jumps over $\mathbf Z_p$. Take the infimum of natural numbers $a$ for which every jump $u$ of nonzero multiplicity satisfies $-a\le u\le a$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=297#L296)

### L301 Lift.KummerChart.JumpLattice.valueAt

Take $\mu\circ\varphi^{-a}$, which is additive. For $r\in A_{\mathrm{inf}}$, semilinearity of $\varphi^{-a}$ and linearity of $\mu$ mean that multiplying by $r$ in the source multiplies the target by $\mathrm{phiInvToBdR}(a)(r)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=302#L301)
