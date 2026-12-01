# Tamely ramified local characters and the stabilizer of an isotropic line

### L29 SplitTameChar

Record a character $\nu$ of $[U(1)]$, its weight $e$ and tame part $\psi$, and a nonempty finite set $S$. The set $S$ is disjoint from its conjugate, $\psi_w$ is nontrivial exactly when $w\in S$, and the weight $e(v)$ is positive at each infinite place. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=35#L29)

### L44 ReadsAt

Saying that $\pi$ reads the components at $A$ requires three conditions. The set $A$ is disjoint from its conjugate. The element $\pi(x)$ is integral exactly when $1_Ax$ is an integral finite adele. The map $\pi$ is continuous and has a continuous additive section $\sigma$ satisfying $\pi\sigma=\mathrm{id}$ and $\sigma\pi(x)=1_Ax$. Here $1_A$ is the idempotent equal to $1$ on $A$ and $0$ elsewhere. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=49#L44)

### L53 localChar

On the units of the product of local fields, embed each component $t_i$ of $t$ as the finite idele that is the identity away from $i$. Take the product of $\xi_{\rm fin}(\operatorname{locIdele}_i(t_i))\,(\sqrt{\|t_i\|})^k$ over all $i\in P$. Each component is nonzero, so the square root of its norm is positive. Multiplicativity of the norm gives a homomorphism on the units. By `MulChar.ofUnitHom` extend it by zero at nonunits. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=54#L53)

### L61 ReadsAt.star

Let $\sigma$ be the given section of $\pi$. Conjugation is an involution, so the conjugate set of places is still disjoint from its own conjugate. By `v_star_apply`, $\overline x$ is integral at all places of $A$ exactly when $x$ is integral at all conjugate places. This gives the integrality condition for $\pi\circ\mathrm{star}$. This map is continuous by composition. The new section $\sigma'(y)=\overline{\sigma(y)}$ is continuous and additive. Two conjugations cancel, so $(\pi\circ\mathrm{star})\sigma'=\mathrm{id}$. Finally `star_idem` gives $\sigma'(\pi(\overline x))=\overline{1_A\overline x}=1_{\mathrm{star}^{-1}(A)}x$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=64#L61)

### L67 SplitTameChar.readsAt

The condition `star_notMem` on $\mathfrak c$ gives that its finite set $S$ is disjoint from the conjugate set. Take the continuous projection $\operatorname{evalPlaces}_S$ and the continuous additive section $\operatorname{adeleOfLocal}_S$ that extends by zero. Projecting after extension recovers the original components at $S$ by `evalPlaces_adeleOfLocal`. Extending after projection gives $1_Sx$ by `adeleOfLocal_evalPlaces`. Integrality in the product of local fields is checked componentwise and is equivalent to global integrality of $1_Sx$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=69#L67)

### L75 residueAt

First project onto the component at $i$. Every component of an integral tuple belongs to its local ring of integers, so the projection takes values in $\mathcal O_i$. Compose with the residue map $\mathcal O_i\to k_i$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=77#L75)

### L81 namedVector

Write the finite adelic vector in matrix form, apply $\pi$ to each entry, and evaluate $\Psi$. Use the resulting function in the Schrödinger model at $A$ to apply the naming operator to the vacuum and obtain a Schwartz vector. The structure `ReadsAt` records which components $\pi$ reads. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L81)

### L85 localDatum

Use `integrated` to combine the archimedean vacuum-model vector $v$ with the finite-place vector supplied by `namedVector`. At $A$, the finite part is specified by $\Psi$ and $\pi$. At every other finite place, use the vacuum. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L85)

### L88 thetaIntegral

For a fixed $g\in U(S)(\mathbb A)$, integrate the two-variable theta kernel $h\mapsto\theta_{a,b,f}(g,h)$ determined by $a,b,f$ over $[U(T)]$ against the quotient measure for $T$. The result defines the function at $g$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L88)

### L92 evalPlaces_mem_O

If $x$ is an integral finite adele, its component $x_w$ is integral at every finite place. Projecting to $P$ retains componentwise integrality, so the image lies in the ring of integers of the product. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L92)

### L94 isUnit_iff_residueAt_ne_zero

An element of $\mathcal O=\prod_{i\in P}\mathcal O_i$ is a unit exactly when each component is a unit, since the component inverses give a global inverse. In a local ring, the units are the elements outside the maximal ideal, which are precisely the elements with nonzero residue. Apply this at each component. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=95#L94)

### L97 residueAt_eq_zero

By `residue_eq_iff_valuation_sub_lt_one`, $u_i$ and $0$ have the same residue exactly when $v_i(u_i-0)<1$. Simplify the difference. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=98#L97)

### L100 isIntegralUnit_iff_v_eq_one

If $t$ is an integral unit, each component has valuation at most $1$. By `isUnit_iff_residueAt_ne_zero` and `residueAt_eq_zero`, each value is also at least $1$, hence equal to $1$. Conversely, if every value is $1$, then $t$ is integral with all residues nonzero. By `isUnit_iff_residueAt_ne_zero`, $t$ is a unit of the integral ring. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=102#L100)

### L108 SplitTameChar.χ

Use the base-change character of $\nu$ as input to `localChar`, with $k=0$ and $P=S$. On units the value is $\nu(t/\overline t)$, with $t$ viewed as an idele supported at $S$. The construction assigns zero to nonunits. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L108)

### L110 SplitTameChar.localChar_apply_of_isUnit

By `isIntegralUnit_iff_v_eq_one`, each component of the integral unit $u$ has valuation $1$, so its local absolute value is $1$ and the norm-power factor is the identity. For $i\in S$, the conjugate place is outside $S$. In particular the place is split and the conjugate tame character is trivial. By `HasWeight.baseChange_finPart_locIdele`, the value of the $i$th base-change factor on the component at $i$ is $\psi_i(\operatorname{res}_i u)$. Multiply over the selected places. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=115#L110)

### L117 SplitTameChar.nu_apply_of_integral

For a norm-one adele $u$ with integral finite part, `HasWeight` expresses $\nu(u)$ as a product of the infinite-place weight factor and the product of finite residue characters. By `finprod_tame_eq_prod_reduceU1`, only the places of $S$ contribute because the other tame characters are trivial on the unit residues. By `isUnit_reduceAt_unitary`, the residue of $u$ at each of the places in $S$ is invertible, so by L94 its components at $S$ form an integral unit. Using `localChar_apply_of_isUnit` with $k=0$, the product over $S$ is $\chi(\operatorname{evalPlaces}_S u_{\rm fin})$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=120#L117)

### L123 SplitTameChar.tameLocalChar

Take the finite residue ring $\prod_{i\in S} k_i$, componentwise reduction, and the residue character $\eta(r)=\prod_{i\in S}\psi_i^{-1}(r_i)$. Each factor preserves multiplication and $1$. A nonunit has a zero component, so $\eta$ vanishes on it. Reduction is componentwise surjective. Its kernel consists of the tuples with every component in its maximal ideal and equals $\varpi\mathcal O$, where each component of $\varpi$ is a uniformizer.

To prove primitivity of $\eta$, take any nonzero $a$ and a component $a_i\ne0$. Since $\psi_i$ is nontrivial, choose $x\in k_i^\times$ with $\psi_i(x)\ne1$. Put $y_i=(x-1)/a_i$ and $y_j=0$ at the other places. Then $1+ay$ has component $x$ at the $i$th place and $1$ elsewhere. Hence $\eta(1+ay)=\psi_i^{-1}(x)\ne1$. Write $\chi_k$ for the local character formed from the base change of $\nu$ with exponent $k$. For an integral unit $u$, invert the formula in `localChar_apply_of_isUnit` to obtain $\operatorname{invOnUnits}(\chi_k)(u)=\eta(\operatorname{res}(u))$. If $u$ is an integral nonunit, at least one residue is zero and both sides vanish. This proves the remaining conditions for `TameLocalChar`. [Proof of the local character formula on integral units](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean#l110-splittamecharlocalchar_apply_of_isunit) · [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=129#L123)

### L140 componentsAt

Take the finite part of an adele, then project with `evalPlaces` onto $\mathfrak c.S$. Composing the two ring homomorphisms gives the component map. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L140)

### L143 atPlaces

Regard a finite adelic unitary element as an invertible matrix over the finite adeles, then apply the ring homomorphism $\operatorname{evalPlaces}_P$ entrywise. This preserves multiplication and inverses, giving the stated group homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=145#L143)

### L150 IsEquivariantLift

The conditions require the functions in $M$ to be Schwartz–Bruhat functions supported on matrices admitting a left inverse, and require $\mathcal D$ to send them to automorphic functions on $X$. For $g$ supported on $S$, let $\Phi$ be the function obtained from $\Psi$ by left multiplication of its matrix argument by $\operatorname{atPlaces}_S(g)$. Require the resulting function to belong to $M$ and $\mathcal D\Phi(xg)=\rho(\det\operatorname{atPlaces}_S(g))\,\mathcal D\Psi(x)$. For $k$ in the standard level and trivial at $S$, require $\mathcal D\Psi(x(1,k))=\mathcal D\Psi(x)$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=156#L150)

### L163 atRealPlace

Take the complex coordinate at $v$ of the infinite part of each adelic entry to obtain a complex matrix with the same row and column indices. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L163)

### L167 RepresentedBy

At each infinite place $v$, require a complex square matrix $c$ such that $c^\ast\operatorname{diag}(t)c$ equals the component of $T$ there. The witness $c$ may depend on $v$, and the condition requires existence of this representation by congruence. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source#L167)

### L171 gram_map_real

Taking the component at an infinite place preserves the ring operations and conjugation, so entrywise evaluation commutes with matrix multiplication and conjugate transpose. The component of `stdForm` at that place is $\operatorname{signMatrix}(s)$. Evaluating $x^\ast\operatorname{stdForm}(s)x$ entrywise then gives the left-hand side. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=172#L171)

### L179 lineRadical

Given $q=(c,b)$, use the adelic frame to turn $c$ into $V.x^{-1}c$, and take $2b$ in the second coordinate. Insert these into the construction `radicalElt` of the unipotent radical element associated with the splitting $D$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=180#L179)

### L184 lineLevi

The first homomorphism sends the idele $a$ to the scalar matrix $a^{-1}$, and the second is the identity on $U(V)(\mathbb A)$. Take their product and compose with the Levi map for $D$. This gives a homomorphism acting by $a^{-1}$ on the line and by the given unitary element on $V$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean&view=source&end=185#L184)
