# Mathematical notes on `Partitions.lean`

Source file `src/Lib/Cohomology/Etale/Partitions.lean`

Declarations identified: 19.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Dense subfunctors form a Grothendieck topology; Mayer–Vietoris short exact sequence.
> Composition of pull-backs; an equivalence can be checked over a dense subfunctor. Idempotent
> partitions and Zariski-local subfunctors are dense for additive coefficients on comparable rings.

## `mono_of_app_injective`

**Lemma**

if (For any parameter $A$, $\mathord{\text{Function.Injective}}\left(g\left(A\right)\right)$ holds), then $\mathord{\text{Mono}}\left(g\right)$ holds.

$$
\begin{gathered}
\left(\forall\, A,\quad \mathord{\text{Function.Injective}}\left(g\left(A\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{Mono}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma mono_of_app_injective : (∀ A, Function.Injective (g A)) → Mono g
```

## `mayer_vietoris_shortExact`

> Mayer–Vietoris: for subfunctors U, V of Y, the sequence 0 → Z[U∩V] → Z[U] ⊕ Z[V] → Z[U∪V] →
> 0, with maps x ↦ (x,−x) and (x,y) ↦ x+y, is short exact.

**Lemma**

There exists parameter $w$ such that $\mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{lift}}\left(\mathord{\text{freeAb.map}}\left(\left(U \sqcap V\right).\mathord{\text{homOfLe}}\left(\mathord{\text{inf\_le\_left}}\right)\right), -\mathord{\text{freeAb.map}}\left(\mathord{\text{homOfLe}}\left(\mathord{\text{inf\_le\_right}}\right)\right)\right), \mathord{\text{desc}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{homOfLe}}\left(\mathord{\text{le\_sup\_left}}\right)\right), \mathord{\text{freeAb.map}}\left(\mathord{\text{homOfLe}}\left(\mathord{\text{le\_sup\_right}}\right)\right)\right), w \right\rangle\right)$ holds.

$$
\exists\, w,\quad \mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{lift}}\left(\mathord{\text{freeAb.map}}\left(\left(U \sqcap V\right).\mathord{\text{homOfLe}}\left(\mathord{\text{inf\_le\_left}}\right)\right), -\mathord{\text{freeAb.map}}\left(\mathord{\text{homOfLe}}\left(\mathord{\text{inf\_le\_right}}\right)\right)\right), \mathord{\text{desc}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{homOfLe}}\left(\mathord{\text{le\_sup\_left}}\right)\right), \mathord{\text{freeAb.map}}\left(\mathord{\text{homOfLe}}\left(\mathord{\text{le\_sup\_right}}\right)\right)\right), w \right\rangle\right)
$$

**Lean declaration (line 19)**

```lean
lemma mayer_vietoris_shortExact : ∃ w,
  ShortExact ⟨lift (freeAb.map ((U ⊓ V).homOfLe inf_le_left)) (-freeAb.map (homOfLe inf_le_right)),
  desc (freeAb.map (homOfLe le_sup_left)) (freeAb.map (homOfLe le_sup_right)), w⟩
```

## `isCohomEquiv_iff_range`

**Lemma**

assuming an instance of $\mathord{\text{Mono}}\left(g\right)$ is available, if $\mathord{\text{range}}\left(g\right)$ equals $U$, then $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(g\right)\right)$ holds if and only if $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{hg}} : \mathord{\text{Mono}}\left(g\right)\right], \\
\mathord{\text{range}}\left(g\right) = U\;\Longrightarrow \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(g\right)\right) \iff \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma isCohomEquiv_iff_range [hg : Mono g] : range g = U → (IsCohomEquiv F (freeAb.map g) ↔
  IsCohomEquiv F (freeAb.map U.ι))
```

## `isCohomEquiv`

> If the subfunctor U of Y is dense for F, then the inclusion U → Y is an equivalence: it
> induces bijections H^n(Y,F) → H^n(U,F) for all n.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, U\right)$ $h$, $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, U\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma isCohomEquiv (h : IsCohomDense F U) : IsCohomEquiv F (freeAb.map U.ι)
```

## `preimage`

> If the subfunctor U of Y is dense for F, then its preimage under any map p: E → Y is a dense
> subfunctor of E for F.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, U\right)$ $h$, parameter $p$, $\mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, E, F, \mathord{\text{U.preimage}}\left(p\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, U\right),\; p, \\
\mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, E, F, \mathord{\text{U.preimage}}\left(p\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma preimage (h : IsCohomDense F U) p : @IsCohomDense C _ E F (U.preimage p)
```

## `of_top_le`

> A subfunctor U of Y that is all of Y is dense for F.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 44)**

```lean
lemma of_top_le (h : ⊤ ≤ U := by tauto) : IsCohomDense F U := top_unique h ▸ fun _ _ ↦
  of_isIso (freeAb.map (ι ⊤))
```

## `trans`

> Let U, V be subfunctors of Y. If V is dense in Y for F and U ∩ V, the preimage of U in V, is
> dense in V, then U is dense in Y.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, V\right)$ $h$, parameter of type $\mathord{\text{IsCohomDense}}\left(F, \mathord{\text{U.preimage}}\left(\mathord{\text{V.ι}}\right)\right)$ $k$, $\mathord{\text{IsCohomDense}}\left(F, U\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, V\right),\; k : \mathord{\text{IsCohomDense}}\left(F, \mathord{\text{U.preimage}}\left(\mathord{\text{V.ι}}\right)\right), \\
\mathord{\text{IsCohomDense}}\left(F, U\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma trans (h : IsCohomDense F V) (k : IsCohomDense F (U.preimage V.ι)) : IsCohomDense F U
```

## `mono`

> If the subfunctor U of Y is dense for F and V is a subfunctor of Y containing U, then V is
> dense for F.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, U\right)$ $h$, assuming $U$ is less than or equal to $V$ (denoted by $\mathord{\text{hU}}$), $\mathord{\text{IsCohomDense}}\left(F, V\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, U\right),\; \mathord{\text{hU}} : U \le V, \\
\mathord{\text{IsCohomDense}}\left(F, V\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma mono (h : IsCohomDense F U) (hU : U ≤ V) : IsCohomDense F V
```

## `of_preimage_le`

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, U\right)$ $h$, parameter $p$, parameter $W$, if $\mathord{\text{U.preimage}}\left(p\right)$ is less than or equal to $W$, then $\mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, E, F, W\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, U\right),\; p,\; W, \\
\mathord{\text{U.preimage}}\left(p\right) \le W\;\Longrightarrow \\
\mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, E, F, W\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma of_preimage_le (h : IsCohomDense F U) p {W} : U.preimage p ≤ W → @IsCohomDense C _ E F W
```

## `inf`

> If the subfunctors U and V of Y are both dense for F, then so is their intersection U ∩ V.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, U\right)$ $h$, parameter of type $\mathord{\text{IsCohomDense}}\left(F, V\right)$ $k$, $\mathord{\text{IsCohomDense}}\left(F, U \sqcap V\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, U\right),\; k : \mathord{\text{IsCohomDense}}\left(F, V\right), \\
\mathord{\text{IsCohomDense}}\left(F, U \sqcap V\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma inf (h : IsCohomDense F U) (k : IsCohomDense F V) : IsCohomDense F (U ⊓ V)
```

## `H.map_map`

**Lemma**

For any parameter of type $X \longrightarrow Y$ $u$, parameter of type $Y \longrightarrow K$ $v$, parameter $x$, $\mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(u\right), n, \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(v\right), n, x\right)\right)$ equals $\mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(u \gg v\right), n, x\right)$.

$$
\begin{gathered}
\forall\, u : X \longrightarrow Y,\; v : Y \longrightarrow K,\; x, \\
\mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(u\right), n, \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(v\right), n, x\right)\right) = \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(u \gg v\right), n, x\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma H.map_map (u : X ⟶ Y) (v : Y ⟶ K) x : map F (freeAb.map u) n (map F (freeAb.map v) n x) =
  map F (freeAb.map (u ≫ v)) n x
```

## `IsCohomDense.isCohomEquiv_of_fromPreimage`

**Lemma**

For any parameter of type $X \longrightarrow Y$ $u$, parameter of type $\mathord{\text{IsCohomDense}}\left(F, W\right)$ $d$, parameter of type $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{W.fromPreimage}}\left(u\right)\right)\right)$ $h$, $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, u : X \longrightarrow Y,\; d : \mathord{\text{IsCohomDense}}\left(F, W\right),\; h : \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{W.fromPreimage}}\left(u\right)\right)\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma IsCohomDense.isCohomEquiv_of_fromPreimage {u : X ⟶ Y} (d : IsCohomDense F W) (h :
  IsCohomEquiv F (freeAb.map (W.fromPreimage u))) : IsCohomEquiv F (freeAb.map u)
```

## `H.push_bijective_of_points`

> If β: F → G is bijective at every object A with Y(A) nonempty, then H^n(Y,F) → H^n(Y,G) is
> bijective for every n.

**Lemma**

For any parameter $G$, parameter $\beta$, parameter of type $\forall\, A,\quad Y\left(A\right) \Longrightarrow \mathord{\text{Bijective}}\left(\beta\left(A\right)\right)$ $h$, parameter $n$, $\mathord{\text{Bijective}}\left(\mathord{@}\mathord{\text{push}}\left(C, \mathord{\text{\_}}, \mathord{\text{freeAb}}\left(Y\right), F, G, \beta, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, G,\; \beta,\; h : \forall\, A,\quad Y\left(A\right) \Longrightarrow \mathord{\text{Bijective}}\left(\beta\left(A\right)\right),\; n, \\
\mathord{\text{Bijective}}\left(\mathord{@}\mathord{\text{push}}\left(C, \mathord{\text{\_}}, \mathord{\text{freeAb}}\left(Y\right), F, G, \beta, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma H.push_bijective_of_points {G} β (h : ∀ A, Y A → Bijective (β A)) n : Bijective (@push C _
    (freeAb Y) F G β n)
```

## `pointMap_bijective_of_existsUnique`

> Let U be a subfunctor of Hom(X,−) and z: X → L a member of U. If every member of U factors
> uniquely through z, then z represents U: the map Hom(L,D) → U(D) is bijective for every D.

**Lemma**

For any parameter $L$, parameter of type $\mathord{\text{Subfunctor}}\left(\mathord{\text{reprBy}}\left(A\right)\right)$ $U$, parameter of type $\mathord{\text{U.toFunctor}}\left(L\right)$ $z$, assuming For any parameter $D$, $y$, if $\mathord{\text{.up}}\left(y\right)$ belongs to $U\left(D\right)$, then There is a unique parameter $a$ such that $\mathord{\text{z.1.1}} \gg a$ equals $y$ (denoted by $h$), $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(z, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, L,\; U : \mathord{\text{Subfunctor}}\left(\mathord{\text{reprBy}}\left(A\right)\right),\; z : \mathord{\text{U.toFunctor}}\left(L\right),\; h : \forall\, D, y,\quad \mathord{\text{.up}}\left(y\right) \in U\left(D\right) \Longrightarrow \left(\exists!\, a,\quad \mathord{\text{z.1.1}} \gg a = y\right), \\
\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(z, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma pointMap_bijective_of_existsUnique {L} (U : Subfunctor (reprBy A)) (z : U.toFunctor L) (h :
  ∀ D y, .up y ∈
  U D → ∃! a, z.1.1 ≫ a = y) : AllBijective (pointMap z ·)
```

## `exists_idempotent_dvd_of_notMem`

> Let f: E → B be a map to a commutative ring with `IsComparableRing` f, and g an element
> outside a maximal ideal m of B. Then some idempotent e of E has f(e) ∉ m and g ∣ f(e).

**Lemma**

For any parameter $E$, $B$, parameter of type $E \to B$ $f$, parameter of type $\mathord{\text{IsComparableRing}}\left(f\right)$ $c$, parameter $m$, $g$, parameter of type $\mathord{\text{IsMaximal}}\left(m\right)$ $M$, assuming an instance of $\mathord{\text{Mul}}\left(E\right)$ is available and $B$ is a commutative ring and $g$ does not belong to $m$ (denoted by $N$), There exists parameter $e$ such that $f\left(e\right)$ does not belong to $m$ and ($\mathord{\text{IsIdempotentElem}}\left(e\right)$ holds and $g$ divides $f\left(e\right)$).

$$
\begin{gathered}
\forall\, E, B,\; \left[\mathord{\text{Mul}}\left(E\right)\right],\; \left[\mathord{\text{CommRing}}\left(B\right)\right],\; f : E \to B,\; c : \mathord{\text{IsComparableRing}}\left(f\right),\; m, g,\; M : \mathord{\text{IsMaximal}}\left(m\right),\; N : g \notin m, \\
\exists\, e,\quad f\left(e\right) \notin m \land \mathord{\text{IsIdempotentElem}}\left(e\right) \land g \mid f\left(e\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma exists_idempotent_dvd_of_notMem {E B} [Mul E] [CommRing B] {f : E → B} (c :
  IsComparableRing f) {m g} (M : IsMaximal m)
  (N : g ∉ m) : ∃ e, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e
```

## `elemKillingMaps`

> For a functor ι from C to commutative rings and e in ι(A), the subfunctor of h_A of
> morphisms f: A → B with ι(f)(e) = 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 107)**

```lean
abbrev elemKillingMaps : Subfunctor (reprBy A) :=
  ⟨fun _ ↦ {f | ι.map f.1 e = 0}, by delta reprBy reprFunctor; simp_all⟩
```

## `HasPartitions.eq_zero_of_zero_ring`

> Let F satisfy `HasPartitions` for the rings ι(A). If ι(B) is the zero ring whenever Y(B)
> is non-empty, then H^n(Y,F) = 0 for all n.

**Lemma**

For any parameter $n$, parameter of type $H\left(\mathord{\text{freeAb}}\left(Y\right), F, n\right)$ $x$, assuming For any parameter $B$, if $Y\left(B\right)$ holds, then $\left(0 : \iota\left(B\right)\right)$ equals $1$ (denoted by $h$), $x$ equals $0$.

$$
\begin{gathered}
\forall\, h : \forall\, B,\quad Y\left(B\right) \Longrightarrow \left(0 : \iota\left(B\right)\right) = 1,\; n,\; x : H\left(\mathord{\text{freeAb}}\left(Y\right), F, n\right), \\
x = 0
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma HasPartitions.eq_zero_of_zero_ring (h : ∀ B, Y B → (0 : ι B) = 1) n (x : H (freeAb Y) F n) :
  x = 0
```

## `HasPartitions.isCohomDense_partition`

> Let F satisfy `HasPartitions` for the rings ι(A). For an idempotent e of ι(A), the maps
> out of A that kill e or kill 1 − e form a dense subfunctor of h_A for F.

**Lemma**

For any parameter of type $\mathord{\text{IsIdempotentElem}}\left(e\right)$ $\mathord{\text{he}}$, $\mathord{\text{IsCohomDense}}\left(F, \mathord{\text{elemKillingMaps}}\left(e\right) \sqcup \mathord{\text{elemKillingMaps}}\left(1 - e\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{he}} : \mathord{\text{IsIdempotentElem}}\left(e\right), \\
\mathord{\text{IsCohomDense}}\left(F, \mathord{\text{elemKillingMaps}}\left(e\right) \sqcup \mathord{\text{elemKillingMaps}}\left(1 - e\right)\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma HasPartitions.isCohomDense_partition (he : IsIdempotentElem e) :
  IsCohomDense F (elemKillingMaps e ⊔ elemKillingMaps (1 - e))
```

## `HasPartitions.hasZariskiDescent`

> Let F satisfy `HasPartitions` for ι and let η: ι → κ be injective. If any a, b ∈ κ(A) have
> an idempotent e ∈ ι(A) with a ∣ η(e)b and b ∣ (1 − η(e))a, then F satisfies Zariski descent
> `HasZariskiDescent` for κ.

**Lemma**

For any parameter $\kappa$, parameter of type $\iota \longrightarrow \kappa$ $\eta$, parameter of type $\forall\, A,\quad \mathord{\text{IsComparableRing}}\left(\eta\left(A\right)\right)$ $c$, assuming For any parameter $A$, $x$, if $\eta\left(A, x\right)$ equals $0$, then $x$ equals $0$ (denoted by $z$), $\mathord{\text{HasZariskiDescent}}\left(\kappa, F\right)$ holds.

$$
\begin{gathered}
\forall\, \kappa,\; \eta : \iota \longrightarrow \kappa,\; z : \forall\, A, x,\quad \eta\left(A, x\right) = 0 \Longrightarrow x = 0,\; c : \forall\, A,\quad \mathord{\text{IsComparableRing}}\left(\eta\left(A\right)\right), \\
\mathord{\text{HasZariskiDescent}}\left(\kappa, F\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma HasPartitions.hasZariskiDescent {κ} (η : ι ⟶ κ) (z : ∀ A x, η A x = 0 → x = 0) (c : ∀ A,
  IsComparableRing (η A)) : HasZariskiDescent κ F
```

## Lean context

```lean
open CategoryTheory Limits Subfunctor IsCohomEquiv Comparison Types biprod ShortComplex IsPushout

variable {C} [Category C] {F} {Y E : C ⥤ Type 1} {U V : Subfunctor Y} {g : E ⟶ Y}

namespace IsCohomDense

attribute [local simp] toFunctor fibreProd fibreProd.snd

end IsCohomDense

variable {C : _} [Category C] {F : AbFunctor C} {Y : _} {n X K W}

open Function Ideal IsCohomDense RingHom H

attribute [local simp] bijective_iff_existsUnique ExistsUnique subsingleton_of_zero_eq_one

variable {C : _} [Category C] {Y : _} {ι} {F : _} {A} (hF : @HasPartitions C _ ι F) (e : ι A)

include hF
```
