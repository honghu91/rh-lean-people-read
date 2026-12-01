# Decomposition groups, completions, and ramification in towers

### L13 EmbeddedNumberField

This class collects a number field and its specified embedding $K\to\Omega$. The embedding is given by the algebra map, which is injective as a field homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source#L13)

### L15 Typeclass instance L15

Use the given `NumberField K` and `Algebra K Ω` as the parent fields of `EmbeddedNumberField K`. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source#L15)

### L23 IsPadicAt

Write $i:K_v\to\overline{\mathbb Q}_p$ for the given algebra map. The data assert continuity of $i$, the identities $i^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=\mathcal O_v$ and $j^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=A$, and agreement of $j$ with $i$ on the images of $K$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=27#L23)

### L31 IsCompletionEmb

In addition to `IsPadicAt`, record the ring action of the decomposition group $D_A$ on $\overline{\mathbb Q}_p$ and its `IsLocalGalois` structure relative to $K_v$ and $\mathcal O_{\overline{\mathbb Q}_p}$. Require $j(gx)=g\,j(x)$ for every $g\in D_A$ and $x\in\Omega$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=33#L31)

### L37 isPlaceOver_placeOfEmb

For every $x\in\mathcal O_K$, `val_comap_lt_one` identifies value of $x$ below $1$ under the pullback valuation with value below $1$ of the image in $\overline{\mathbb Q}_p$. The latter is exactly membership of $x$ in the prime ideal defining `placeOfEmb`. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=38#L37)

### L42 exists_comap_intQpBar_eq

By `exists_rat_place_of_prime` take the finite place $v_p$ of $\mathbb Q$ corresponding to $p$. Choose an embedding $\iota:\Omega\to\overline{\mathbb Q}_p$. By `valuation_comap_intQpBar_lt_one`, its pullback valuation assigns $p$ a value below $1$, so its valuation ring and $A$ both lie above $v_p$. By `IsPlaceOver.exists_smul` choose $g\in\operatorname{Gal}(\Omega/\mathbb Q)$ taking the valuation ring pulled back by $\iota$ to $A$. By `smul_eq_comap` this action is pullback along $g^{-1}$. Hence $e=\iota\circ g^{-1}$ pulls the integer ring back to $A$. [The rational finite place for a prime](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l97-exists_rat_place_of_prime) · [Galois transitivity on places above a given place](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l142-isplaceoverexists_smul) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=44#L42)

### L49 nonempty_isCompletionEmb_of_isPadicAt

Let $i:K_v\to\overline{\mathbb Q}_p$ be the given continuous embedding and put $C=i(K_v)$. By `continuousSMul_of_algebraMap` the $K_v$-scalar action on the target field is continuous. The finite-dimensional $K_v$-subspace $C$ is closed because $K_v$ is complete. By `padic_mem_topologicalClosure`, $C$ contains $\mathbb Q_p$. The Galois property of $\overline{\mathbb Q}_p/\mathbb Q_p$ implies that of $\overline{\mathbb Q}_p/C$, hence of the extension over $K_v$ via $i$.

From $j^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=A$ and `exists_inducesPlace` obtain an open embedding $J:D_A\to G_p$ with image the automorphisms fixing $j(K)$ and with $J(g)(j(x))=j(gx)$. Pull the action back along $J$. The lemma `isLocalGalois_localFieldOf` gives the local Galois structure for the open image subgroup. Each $J(g)$ fixes $i(K)$ by compatibility of $j$ and $i$ on $K$ and because $D_A$ fixes $K$. Density of $K$ in $K_v$ and continuity of $i,J(g)\circ i$ show that $J(g)$ fixes $C$. Conversely, every element of $G_p$ fixing $C$ fixes $j(K)$ and hence is in the image of $J$. By `fixedFieldOf_fixingSubgroup` their common fixed field is exactly $C$.

The action fixes $C$, so it commutes with $K_v$-scalar multiplication. The valuation ring pulled back by $i$ is $\mathcal O_v$, a discrete valuation ring with finite residue field. The open embedding gives the group topology and stability of the valuation ring. The fixed-field identity and equivariance complete `IsCompletionEmb`. [The local open embedding of the decomposition group](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l125-exists_inducesplace) · [Local Galois structure on the fixed field of an open subgroup](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l105-islocalgalois_localfieldof) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=61#L49)

### L63 IsPadicAt.residueCard_eq

Unfold `residueCard` and use $i^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=\mathcal O_v$ to identify the residue field with that of $\mathcal O_v$. The formula `card_ResField` gives the cardinality $v.q$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=64#L63)

### L66 IsPadicAt.isUniformiser_iff

The valuations induce the same valuation ring, so `isEquiv_iff_valuationSubring` gives equivalence of the pullback valuation and the standard valuation on $K_v$. For the latter, `v_uniformizer` gives an element of value $\exp(-1)$. Then `isUniformiser_iff_of_isEquiv` shows that $\pi$ is a uniformizer exactly when it has standard value $\exp(-1)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=68#L66)

### L73 IsPlaceOver.exists_isCompletionEmb

By `exists_prime_and_absNorm_eq_pow` choose a rational prime $p$ in the prime ideal of $v$. Since $A$ lies above $v$, we have $A(p)<1$. By `exists_comap_intQpBar_eq` choose $j:\Omega\to\overline{\mathbb Q}_p$ inducing $A$. The lemma `isPlaceOver_placeOfEmb` puts $A$ above the place defined by $j|_K$ as well. By `IsPlaceOver.unique` this place is $v$.

By `exists_placeOfEmb_extension`, $j|_K$ extends to a continuous field homomorphism $i:K_v\to\overline{\mathbb Q}_p$. Its pullback valuation is equivalent to the standard valuation on $K_v$. Comparing values at most $1$ identifies the ring pulled back by $i$ with $\mathcal O_v$. The algebra structure from $i$, its continuity, the pullback identity for $j$, and compatibility on $K$ give `IsPadicAt`. Apply `nonempty_isCompletionEmb_of_isPadicAt`. [Extending the embedding to the completion](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l63-exists_placeofemb_extension) · [Decomposition group action from the completion embedding](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l49-nonempty_iscompletionemb_of_ispadicat) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=80#L73)

### L86 cocycleKer

Set $H=\{g:x(g)=0\}$. Since $a(1)=1$, the cocycle identity gives $x(1)=x(1)+x(1)$ and thus $1\in H$. If $g,k\in H$, apply it to $g=(gk^{-1})k$ to get $0=x(g)=x(gk^{-1})+a(gk^{-1})x(k)=x(gk^{-1})$. The subgroup test `Subgroup.ofDiv` shows that $H$ is a subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=88#L86)

### L95 sah

Let $t=(\gamma g)^{-1}(g\gamma)$ with $x(t)=0$. The identity $g\gamma=(\gamma g)t$ and the cocycle formula give $x(g\gamma)=x(\gamma g)$. Expanding gives $x(g)+a(g)x(\gamma)=x(\gamma)+a(\gamma)x(g)$. Rearranging yields $(a(\gamma)-1)x(g)=(a(g)-1)x(\gamma)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=96#L95)

### L100 cocycle_conj_eq_smul

Let $y=x(\gamma^{-1})$ and assume $a(g)y=y$. Then $x(g\gamma^{-1})=x(g)+y$. Apply the cocycle formula to $(1,g\gamma^{-1})$ and $(1,\gamma^{-1})$. Subtract and use additivity of the scalar action to obtain $x(g)=a(1)x(g)$. Apply the same formula to $(1,g)$ and cancel $x(g)$ to get $x(1)=0$. It follows that $x(\gamma)+a(\gamma)y=x(\gamma\gamma^{-1})=0$. Finally expand
$$
x(\gamma g\gamma^{-1})=x(\gamma)+a(\gamma)\bigl(x(g)+y\bigr)=a(\gamma)x(g).
$$

[Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=101#L100)

### L116 IsPlaceOver.decompGroup_spec

Put $D=\operatorname{Dec}_\Gamma(A)$ and $F=\Omega^D$. By `IsPlaceOver.exists_isCompletionEmb` choose the equivariant embedding $j:\Omega\to\overline{\mathbb Q}_p$ and the embedding $i:K_v\to\overline{\mathbb Q}_p$. The image $j(F)$ is fixed by $D$, so `ringEquivFixedPoints` gives $\phi:F\to K_v$ with $i\circ\phi=j|_F$. For $x\in K$, compatibility gives $i(\phi(x))=i(x)$. Injectivity of $i$ makes $\phi|_K$ the completion map.

The valuation-ring pullback identities for $j$ and $i$ give $A\cap F=\phi^{-1}(\mathcal O_v)$, the ring of the standard valuation of $K_v$ pulled back along $\phi$. An element of $K$ has value $\exp(-1)$ at $v$, making the pullback valuation nontrivial. Its value group is a nontrivial subgroup of a discrete cyclic group, so its ring is a discrete valuation ring. The composite $A\cap F\xrightarrow{\phi}\mathcal O_v\to k_v$ is onto because by `algebraMap_ResField_surjective` the elements of $\mathcal O_K$ already give all classes of $k_v$. The kernel is the maximal ideal of the source. By `quotientKerEquivOfSurjective` the residue fields are isomorphic, giving cardinality $v.q$. The closed decomposition group $D$ is the absolute Galois group over $F$ and preserves $A$. Together with discreteness and the finite residue field, this gives `IsLocalGalois`.

Finally, let $\pi\in K^\times$ be a uniformizer of $A\cap K$. By `IsPlaceOver.isUniformiser_iff` the value of $\pi$ at $v$ is $\exp(-1)$. Since $\phi$ agrees with the completion map on $K$, the pullback valuation has the same value on the image of $\pi$. Comparing the equivalent valuations on this ring by `isUniformiser_iff_of_isEquiv` gives that it remains a uniformizer of $A\cap F$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=132#L116)

### L134 IsPlaceOver.exists_uniformiser

Use `valuation_exists_uniformizer` to take $x\in K$ of value $\exp(-1)$ at $v$. The value is nonzero, so take the multiplicative unit $\pi=x$. By `IsPlaceOver.isUniformiser_iff` it is a uniformizer, and the third conclusion of `decompGroup_spec` keeps it a uniformizer in the decomposition field. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=136#L134)

### L138 IsPlaceOver.ordRat_fixedFieldOf_decompGroup

The definition `ordRat` chooses a homomorphism from a predicate. For every uniformizer $\pi$, the identity $A(x)^n=A(\pi)^a$ must be equivalent to $n\,\operatorname{ord}(x)=a$. The predicates for $K$ and the decomposition field $F$ agree. The condition for uniformizers of $F$ implies the condition for those of $K$ by preservation of uniformizers in `decompGroup_spec`. Conversely, take the uniformizer $\pi_0$ of $K$ from `exists_uniformiser`, still a uniformizer in $F$. Every uniformizer $\pi$ of $F$ has the same value as $\pi_0$. Both values are below $1$, so each uniformizer condition applied to the other gives one of the two opposite inequalities. Thus the identity for $\pi_0$ also holds for every $\pi$. The predicates agree, so the chosen homomorphisms coincide. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=141#L138)

### L143 IsPlaceOver.exists_isFrob

Apply `frobenius_spec` to the `IsLocalGalois` structure of the decomposition field to take an arithmetic Frobenius in $D$. By `decompGroup_spec` its residue field has cardinality $v.q$. Substitute this value and view the Frobenius in $\Gamma$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=144#L143)

### L146 IsPlaceOver.ordRat_eq_zero_iff

By `ordRat_fixedFieldOf_decompGroup` replace $\operatorname{ord}_K$ by the order relative to the decomposition field. The local Galois lemma `IsLocalGalois.ordRat_eq_zero` then gives equivalence of order zero and multiplicative value $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=147#L146)

### L149 IsPlaceOver.ordRat_nonneg_iff

For $x\in\Omega^\times$ write $\operatorname{ord}_K(x)=a/d$ with $d>0$. Take the uniformizer $\pi$ of the decomposition field from `exists_uniformiser`. By `val_pow_eq_iff_mul_ordRat` and equality of the two normalized orders, $A(x)^d=A(\pi)^a$. As $0<A(\pi)<1$, the right side is at most $1$ exactly when $a\ge0$, or $\operatorname{ord}_K(x)\ge0$. Since $d>0$, the left side is at most $1$ exactly when $A(x)\le1$, or $x\in A$. [Power identity for the valuation and rational order](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l54-isuniformiserval_pow_eq_iff_mul_ordrat) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=152#L149)

### L156 IsPlaceOver.ordRat_ofBase

Let $\pi$ be the uniformizer from `exists_uniformiser` and set $a=-\log(v(x))\in\mathbb Z$. Since $x\ne0$ and $v(\pi)=\exp(-1)$, we have $v(\pi^a)=\exp(-a)=v(x)$. The valuation equivalence `IsPlaceOver.isEquiv` carries this equality to $A$, so the images of $x$ and $\pi^a$ in $\Omega$ have equal value. Apply `val_pow_eq_iff_mul_ordRat` over the decomposition field with left exponent $1$ to get order $a$ for the image of $x$. Then `ordRat_fixedFieldOf_decompGroup` gives the normalization over $K$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=159#L156)

### L163 IsPlaceOver.ordRat_smul

Take any rational $q=a/d$ with $d>0$ and a uniformizer $\pi$ of $K$. By `ordRat_ofBase` the normalized order of $\pi$ is $1$ at both $A$ and $gA$, since $gA$ also lies over $v$. For $y=x^d/\pi^a$, the inequality $q\le \operatorname{ord}_A(x)$ is equivalent to $\operatorname{ord}_A(y)\ge0$. Since $g$ fixes $\pi$, likewise $q\le\operatorname{ord}_{gA}(gx)$ is equivalent to $\operatorname{ord}_{gA}(gy)\ge0$. By `ordRat_nonneg_iff` these two nonnegativity conditions are $y\in A$ and $gy\in gA$, equivalent by `smul_mem_pointwise_smul_iff`. Thus the two orders have the same rational lower bounds and are equal. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=167#L163)

### L169 IsPlaceOver.ordRat_int_of_inertia_fixed

First use `ordRat_fixedFieldOf_decompGroup` to normalize the order over the decomposition field. Its inertia action is the restriction of the original inertia action, so the hypothesis makes $x$ fixed by all inertia elements for the decomposition field. Apply `IsLocalGalois.exists_ordRat_eq_intCast` to the local Galois structure of `decompGroup_spec` to obtain the integer order. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=171#L169)

### L176 IsPlaceOver.ramification_in_tower

Let $U$ be an open subgroup of $\Gamma$ and $L$ its fixed field. Put $D=\operatorname{Dec}_\Gamma(A)$. Since $A$ lies over $v$ and $w$, uniqueness in `IsPlaceOver.unique` makes $w$ lie over $v$, so their ramification index and residue degree are defined. Take $V=U\cap D$, open in $D$. It is the decomposition group of $A$ relative to $L$, so its fixed field is the decomposition field over $L$. Apply `IsLocalGalois.of_finite` to the decomposition field over $K$ and to $V$. The two instances of `decompGroup_spec` and `ordRat_fixedFieldOf_decompGroup` identify the residue cardinalities and normalized orders. We obtain natural numbers $e',f'$ with
$$
[D:V]=e'f',\qquad q_w=q_v^{f'},\qquad \operatorname{ord}_L=e'\operatorname{ord}_K,
$$
If the inertia group is contained in $V$, then $e'=1$.

By `absNorm_pow_inertiaDeg`, $q_w=q_v^f$, where $f$ is the residue degree of $w/v$. Since $q_v>1$, this gives $f'=f$. Take a uniformizer $\pi$ in $K$ of value $\exp(-1)$ at $v$. Its images along $K\to\Omega$ and $K\to L\to\Omega$ agree. By `ordRat_ofBase` its order normalized on $K$ is $1$, so the same image has order $e'$ when normalized on $L$. The formula `valuation_liesOver` gives its value at $w$ as $\exp(-e)$ with $e$ the ramification index. Applying `ordRat_ofBase` again gives order $e$, so $e'=e$.

The relative index is $\operatorname{relIndex}_D(U)=[D:U\cap D]=ef$. If $U$ contains the inertia group, then it lies in $D$ as well and hence in $V$, giving $e=1$. If $U$ contains $D$, then $V=D$. The equality $ef=1$ forces $e=f=1$, giving $q_w=q_v$ and $\operatorname{ord}_L=\operatorname{ord}_K$. [Ramification and residue degrees in finite local extensions](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean#l19-islocalgaloisof_finite) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=191#L176)

### L193 IsPlaceOver.decompGroup_le

By `IsFrob` the element $\phi$ lies in $D=\operatorname{Dec}_\Gamma(A)$. By `decompGroup_spec` it is an arithmetic Frobenius for the residue cardinality $v.q$ of the decomposition field. Thus `frobenius_spec` makes the products $\phi^n i$, with $n\in\mathbb N$ and $i$ in inertia, dense in $D$. Since $\phi\in U$ and inertia is contained in $U$, all the products belong to $D\cap U$. The open subgroup $U$ is also closed, so $D\cap U$ is closed in $D$ and contains the dense subset. Therefore it contains all of $D$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=196#L193)
