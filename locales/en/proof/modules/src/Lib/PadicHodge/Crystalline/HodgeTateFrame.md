# Crystalline admissibility, Tate twists, and Hodge–Tate bases

### L16 Lift.instLinearOrderIdealOb

The ring $\mathcal O_{\mathrm{Flat}}$ is a valuation ring, so its ideals are totally ordered by inclusion. Use the existing linear order instance for its ideals. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L16)

### L20 Lift.baseChangePairing

Extend $b(t,-)$ along $A/\mathbb Z_p$ to an $A$-linear map in the second argument. Then extend scalars in the linear dependence on $t$ to make an $A$-bilinear pairing. On pure tensors it sends $(a\otimes t,a'\otimes t')\mapsto aa'\otimes b(t,t')$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L20)

### L22 Lift.baseChangePairing_map

Induct on the tensor product in each argument. The zero and addition steps follow by linearity. For $x=a\otimes t$ and $y=b_0\otimes t'$, the left side is $\psi(a)\psi(b_0)\otimes b(f(t),f'(t'))$, and the right side is $\psi(ab_0)\otimes f''(b(t,t'))$. Multiplicativity of $\psi$ and compatibility with the pairing give equality. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=25#L22)

### L39 overZp

Restrict the scalars of $T$ from $R$ to $\mathbb Z_p$. Each $\rho(g)$ remains $\mathbb Z_p$-linear, and the multiplication and identity laws persist under scalar restriction. Use actionRep to form the representation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L39)

### L41 Typeclass instance at L41

Use AlgebraTensorModule.cancelBaseChange to identify $B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ with $B_{\mathrm{cris}}\otimes_{\mathbb Q_p}(\mathbb Q_p\otimes_{\mathbb Z_p}T)$. The inner tensor product is a vector space over a field. Freeness persists after base change and transfers across the isomorphism. Since $B_{\mathrm{cris}}$ is a domain, this free module is torsion-free. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=42#L41)

### L46 periodTensorMap

Tensor the structural linear map $B\to B'$ with $f$. This gives the $B$-linear map from $B\otimes_{\mathbb Z_p}T$ to $B'\otimes_{\mathbb Z_p}T'$, sending $b\otimes x\mapsto b\otimes f(x)$ with $b$ on the right interpreted as its image in $B'$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L46)

### L48 baseChange_eq_periodTensorMap

When $B'=B$, the structural map used by periodTensorMap is the identity on the first factor. Its tensor map is precisely the base change of $f$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L48)

### L54 tensorAction_smul

Induct on $x$ in the tensor product. For a pure tensor $a\otimes t$, the left side is $(m\cdot(ba))\otimes g(t)$. Because $m$ acts multiplicatively on the ring, this equals $(m\cdot b)$ times $(m\cdot a)\otimes g(t)$. Linearity gives the zero and addition steps. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=55#L54)

### L58 tensorAction_periodTensorMap

Compare the composites by tensor-product induction. Additivity gives the zero and addition steps. For $a\otimes t$, the first factors agree by compatibility of $B\to B'$ with the action of $m$, and the second factors agree by $f(g(t))=g'(f(t))$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=60#L58)

### L62 tensorAction_tensorAction

On pure tensors, applying $(n,k)$ followed by $(m,g)$ gives $(mn)\cdot b$ in the first factor and $(gk)(x)$ in the second. Additivity and tensor induction give the equality on the entire product. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=63#L62)

### L67 isAdmissible_of_one_tmul_mem_span

By baseChange_eq_span, $B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ is generated over $B_{\mathrm{cris}}$ by $1\otimes x$ for $x\in T$. By hypothesis every generator is in the span of fixed periods. That span is the entire space, giving admissibility. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=69#L67)

### L72 fixedPeriods.map

Intersect the fixedness condition for $x$ and the intertwining hypothesis $h_f$ for $f$ along $F$. For $g$ in the intersection, tensorAction_periodTensorMap says that the tensor map commutes with the action. As $g$ fixes $x$, it fixes the image of $x$. The image belongs to fixedPeriods for the target representation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=75#L72)

### L78 exists_tate_twist_unit

Take a Tate period $\tau\in A_{\max}$ associated to $\mu p$, with $\varphi(\tau)=p\tau$ and $j(g)(\tau)=\chi(g)\tau$. Since $p,\mu$ are units in $B_{\mathrm{cris}}$, the image of $\tau$ gives a unit $u$. Let $P$ be the unit corresponding to $p$ and take $t=u^{-c}$. Frobenius and the Galois action commute and fix $p$, giving $(\varphi^n,j(g))(u)=p^n\chi(g)u$. Taking the integer power gives the transformation factor $p^{-nc}\chi(g)^{-c}$ for $t$. [Existence and transformation laws of a Tate period](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean#l96-exists_tperiod)

On pure tensors, the extra scalar in $\sigma(g)=\chi(g)^c\rho(g)$ moves from the second factor to the first and cancels $\chi(g)^{-c}$. This leaves $tP^{-nc}$ times the tensor action for $\rho$. Tensor induction handles zero and addition, proving the equality for arbitrary $y$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=86#L78)

### L91 IsAdmissible.tate_twist

Set $n=0$ in exists_tate_twist_unit. If $y$ is a fixed period for $\rho$ along $F$, then the unit $t$ times $y$ is a fixed period for $\sigma$ along the same filter. Inverting $t$ shows $y$ belongs to the span of the new fixed periods. The original periods span the entire space, so the new ones do too. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=93#L91)

### L97 IsAdmissible.mono

If $F'\le F$, an identity holding eventually along $F$ also holds eventually along $F'$. The original fixed periods are included among the new ones, and their $B_{\mathrm{cris}}$-span was already the whole space. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=98#L97)

### L100 IsAdmissible.baseChange_mem_span_fixedPeriods

Admissibility puts $x$ in the span of the fixed periods for $\rho$. The lemma fixedPeriods.map sends each generator to a fixed period for $\rho'$, and periodTensorMap is $B_{\mathrm{cris}}$-linear. Thus it sends $x$ into the target span. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=102#L100)

### L104 IsCrystalline.isPotCrys

Crystallinity is admissibility along the top filter $\top$. Since nearOne is below $\top$, IsAdmissible.mono gives admissibility along nearOne. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L104)

### L106 isAdmissible_of_cyclotomicGp_zpow

For the trivial representation, every $1\otimes x$ is fixed because the period-ring action fixes $1$. The span criterion makes the trivial representation admissible along $F$. Apply IsAdmissible.tate_twist with the specified $\chi^c$ action to obtain admissibility of $\rho$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=108#L106)

### L112 isAdmissible_comp_iff

On $\Gamma'$ the action uses $j\circ\phi$ and $\rho\circ\phi$. By definition of the image filter, the eventual identity along $F$ for a fixed period is exactly the eventual identity along $\phi_* F$ for the original action. Both sides use the same fixed generators and hence the same span. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=113#L112)

### L115 map_nearOne

Write $j=\mathcal J.\mathrm{toGp}$ and $j'=j\circ\phi$. Let $\mathcal N$ be the neighborhood filter of $1$ in $G_p$. The image of $j'$ is an open subgroup containing $1$, so map_comap_of_mem gives $j'_*j'^*\mathcal N=\mathcal N$. Thus $j$ pushes $\phi_*j'^*\mathcal N$ forward to $\mathcal N$. Pull back along the injective $j$ using comap_map to get $\phi_*j'^*\mathcal N=j^*\mathcal N$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=116#L115)

### L120 IsPotCrys.comp

The two nearOne filters are pullbacks of the same neighborhood filter along $j$ and $j\circ\phi$. By map_comap_le, the pushforward of the latter by $\phi$ is below the former. IsAdmissible.mono gives admissibility along the image filter, and isAdmissible_comp_iff identifies this with admissibility of the composite representation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=121#L120)

### L129 inv_mul_apply_of_isHodgeTateFrame

Write the frame identity as $N\,g(P)\,D=P$ with $D_{ii}=\chi(g)^{k_i}$. Multiply on the left by $P^{-1}$ and on the right by $D^{-1}$ followed by $g(P)^{-1}=g(P^{-1})$. This gives $P^{-1}N=D^{-1}g(P^{-1})$. Take the $(i,\ell)$ entry. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=131#L129)

### L136 hasJumps_of_rows

Evaluation on the basis $e$ identifies the space of $\gamma$-semilinear forms linearly with $\mathbb C_p^\iota$. Replace the standard row basis by the rows of the invertible matrix $Q$ and pull them back through evaluation to get a basis $b$ with $b_i(e_\ell)=Q_{i\ell}$. In column $\ell$, the matrix identity reads $b_i(\rho(g)e_\ell)=\chi(g)^{-k_i}j(g)(b_i(e_\ell))$. The weight criterion on generators extends this eventual identity to the whole module, giving $b_i\in\mathrm{hodgeTateMaps}(\rho,\gamma,k_i)$. The jump criterion for a weight basis gives the multiset of the $k_i$, counting each index. [Checking Hodge–Tate weights on generators](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l39-mem_hodgetatemaps_of_span) · [Reading jump multiplicities from a weight basis](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l68-hasjumps_of_basis) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=143#L136)

### L148 IsPotCrys.top_le_span_fixed

Define a $B_{\mathrm{cris}}$-linear coordinate map by using the basis $e$ of $T$, applying $\delta$ and then $\overline{\mathbb Q}_p\to B_{\mathrm{dR}}$ to the coordinates, and extending by scalar multiplication to land in $B_{\mathrm{dR}}^\iota$. On a pure tensor $b\otimes x$, the finitely many $\delta(e^\ast(x)_i)$ are eventually fixed by $j(g)$ along nearOne, by eventually_nearOne_apply_eq. With this condition, $\rho(g)$ acts in coordinates by multiplying by the matrix $\delta(\rho(g))$, and the first tensor factor is acted on by $j(g)$. Tensor induction extends the compatibility to every tensor.

Thus fixed periods map to the specified set of eventually fixed coordinate vectors. By admissibility, each $1\otimes e_\ell$ lies in the $B_{\mathrm{cris}}$-span of fixed periods. It maps to the standard coordinate vector at $\ell$. The $B_{\mathrm{dR}}$-span of the target fixed vectors therefore contains the entire standard basis. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=158#L148)

### L163 IsPotCrys.exists_isHodgeTateFrame

Lift $\gamma$ to $\delta\colon R\to\overline{\mathbb Q}_p$ so its composite with the embedding into $\mathbb C_p$ is $\gamma$. By IsPotCrys.top_le_span_fixed the eventually fixed vectors span $B_{\mathrm{dR}}^\iota$. Choose a basis from them as the columns of an invertible matrix $U$. The index set is finite, so the eventual fixedness identities combine into the matrix identity for $U$. The Hodge frame lemma changes the columns to write $U$ in the form $W\operatorname{diag}(t^{k_i})$, with $W$ invertible over $B_{\mathrm{dR}}^+$ and the resulting matrix satisfying the same eventual identity. [Obtaining a Hodge frame from the period matrix](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l327-exists_hodge_frame)

Put $P=\theta_{\mathrm{dR}}(W)$, which remains invertible. The lemma isHodgeTateFrame_of_hodgeMatrix converts the eventual invariant matrix relation to the frame relation for $P$, using that $\delta$ lifts $\gamma$ on coefficients. Apply inv_mul_apply_of_isHodgeTateFrame to get the row identities of $P^{-1}$. Then hasJumps_of_rows gives both the jump multiset and the desired basis of semilinear forms. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=170#L163)

### L178 IsPotCrys.exists_hasJumps

Since $\gamma$ maps into a nontrivial field, $R$ is nontrivial. Choose finBasis for the finite free module, indexed by $\operatorname{Fin}(\operatorname{finrank}_R T)$. Apply IsPotCrys.exists_isHodgeTateFrame and use its multiset. It has one value for each index, with repetitions retained, so its cardinality is $\operatorname{finrank}_R T$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=180#L178)
