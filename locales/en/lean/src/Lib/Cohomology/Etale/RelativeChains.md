# Mathematical notes on `RelativeChains.lean`

Source file `src/Lib/Cohomology/Etale/RelativeChains.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Relative cohomology of pairs of functors; locally zero sections, excision, transfer.

## `relFreeAb.shortExact`

**Lemma**

There exists parameter $w$ such that $\mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right), \pi\left(U\right), w \right\rangle\right)$ holds.

$$
\exists\, w,\quad \mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right), \pi\left(U\right), w \right\rangle\right)
$$

**Lean declaration (line 19)**

```lean
lemma relFreeAb.shortExact : ∃ w, ShortExact ⟨freeAb.map U.ι, π U, w⟩
```

## `relFreeAb.isCohomEquiv_iff_subsingleton`

**Lemma**

$\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)$ holds if and only if (For any parameter $n$, $\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(U\right), F, n\right)\right)$ holds).

$$
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right) \iff \left(\forall\, n,\quad \mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(U\right), F, n\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
lemma relFreeAb.isCohomEquiv_iff_subsingleton : IsCohomEquiv F (freeAb.map U.ι) ↔ ∀ n,
  Subsingleton (H (relFreeAb U) F n)
```

## `relFreeAb.mk_eq_zero`

**Lemma**

For any parameter $A$, $x$, if $x$ belongs to $U\left(A\right)$, then $\mathord{\text{mk}}\left(U, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, A, x, \\
x \in U\left(A\right)\;\Longrightarrow \\
\mathord{\text{mk}}\left(U, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma relFreeAb.mk_eq_zero {A x} : x ∈ U A → mk U x = 0
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{HasFlatValues}}\left(\mathord{\text{freeAb}}\left(V\right)\right)$.

$$
\mathord{\text{HasFlatValues}}\left(\mathord{\text{freeAb}}\left(V\right)\right)
$$

**Lean declaration (line 29)**

```lean
instance : HasFlatValues (freeAb V)
```

## `relFreeAb.mem_of_mk_mem`

**Lemma**

For any parameter $A$, parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{relFreeAb}}\left(U, A\right)\right)$ $S$, assuming For any parameter $y$, $\mathord{\text{mk}}\left(U, y\right)$ belongs to $S$ (denoted by $h$), For any parameter $s$, $s$ belongs to $S$.

$$
\begin{gathered}
\forall\, A,\; S : \mathord{\text{AddSubgroup}}\left(\mathord{\text{relFreeAb}}\left(U, A\right)\right),\; h : \forall\, y,\quad \mathord{\text{mk}}\left(U, y\right) \in S, \\
\forall\, s, \\
s \in S
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma relFreeAb.mem_of_mk_mem {A} (S : AddSubgroup (relFreeAb U A)) (h : ∀ y, mk U y ∈ S) :
    ∀ s, s ∈ S
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{HasFlatValues}}\left(\mathord{\text{relFreeAb}}\left(U\right)\right)$.

$$
\mathord{\text{HasFlatValues}}\left(\mathord{\text{relFreeAb}}\left(U\right)\right)
$$

**Lean declaration (line 34)**

```lean
instance : HasFlatValues (relFreeAb U)
```

## `freeAb.prod`

> For set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y] sending [(x, y)] to [x] ⊗ [y].

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 39)**

```lean
def freeAb.prod X Y : freeAb (X ⊗ Y : C ⥤ _) ⟶ abTensor (freeAb X) (freeAb Y) :=
  desc (fun _ x ↦ of x.1 ⊗ₜ of x.2) (by tauto)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsIso}}\left(\mathord{\text{freeAb.prod}}\left(V, V'\right)\right)$.

$$
\mathord{\text{IsIso}}\left(\mathord{\text{freeAb.prod}}\left(V, V'\right)\right)
$$

**Lean declaration (line 42)**

```lean
instance : IsIso (freeAb.prod V V')
```

## `relFreeAb.mem_of_map_eq_zero`

> Let u: V' → V, φ: ℤ[V'] → N and S ⊂ N(A) a subgroup containing φ[x] − φ[y] when u(x) = u(y)
> and φ[x] when u(x) ∈ U(A). Then φ maps the kernel of ℤ[V'(A)] → ℤ[V(A)]/ℤ[U(A)] into S.

**Lemma**

For any parameter of type $\mathord{\text{freeAb}}\left(V'\right) \longrightarrow N$ $\varphi$, parameter $A$, parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{\_}}\right)$ $S$, parameter $t$, assuming For any parameter $x$, $y$, if $u\left(A, x\right)$ equals $u\left(A, y\right)$, then $\varphi\left(A, \mathord{\text{of}}\left(x\right)\right) - \varphi\left(A, \mathord{\text{of}}\left(y\right)\right)$ belongs to $S$ (denoted by $h$) and For any parameter $x$, if $u\left(A, x\right)$ belongs to $U\left(A\right)$, then $\varphi\left(A, \mathord{\text{of}}\left(x\right)\right)$ belongs to $S$ (denoted by $k$) and $\left(\mathord{\text{freeAb.map}}\left(u\right) \gg \pi\left(U\right)\right)\left(A, t\right)$ equals $0$ (denoted by $e$), $\varphi\left(A, t\right)$ belongs to $S$.

$$
\begin{gathered}
\forall\, \varphi : \mathord{\text{freeAb}}\left(V'\right) \longrightarrow N,\; A,\; S : \mathord{\text{AddSubgroup}}\left(\mathord{\text{\_}}\right),\; h : \forall\, x, y,\quad u\left(A, x\right) = u\left(A, y\right) \Longrightarrow \varphi\left(A, \mathord{\text{of}}\left(x\right)\right) - \varphi\left(A, \mathord{\text{of}}\left(y\right)\right) \in S,\; k : \forall\, x,\quad u\left(A, x\right) \in U\left(A\right) \Longrightarrow \varphi\left(A, \mathord{\text{of}}\left(x\right)\right) \in S,\; t,\; e : \left(\mathord{\text{freeAb.map}}\left(u\right) \gg \pi\left(U\right)\right)\left(A, t\right) = 0, \\
\varphi\left(A, t\right) \in S
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma relFreeAb.mem_of_map_eq_zero (φ : freeAb V' ⟶ N) {A} (S : AddSubgroup _) (h : ∀ x y, u A x =
  u A y → φ A (of x) - φ A (of y) ∈ S) (k : ∀ x, u A x ∈ U A → φ A (of x) ∈ S) t (e :
  (freeAb.map u ≫ π U) A t = 0) : φ A t ∈ S
```

## `zeroSection`

> The zero section of N: the subfunctor c ↦ {0} of the set-valued functor underlying N.

**Definition**

Given parameter $N$, define $\mathord{\text{zeroSection}}\left(N\right)$ as $\left\langle \mathord{\text{\_}} \mapsto \left\{ 0 \right\}, \mathord{\text{\_}} \mapsto \mathord{\text{OrderBot.bot\_le}}\left(\mathord{\text{ker}}\left(\mathord{\text{\_}}\right)\right) \right\rangle$ with values of type $\mathord{@}\mathord{\text{Subfunctor}}\left(C, \mathord{\text{\_}}, N \mathbin{\text{⋙}} \mathord{\text{forget}}\left(\mathord{\text{Ab}}\right)\right)$.

$$
\mathord{\text{zeroSection}}\left(N\right) = \left\langle \mathord{\text{\_}} \mapsto \left\{ 0 \right\}, \mathord{\text{\_}} \mapsto \mathord{\text{OrderBot.bot\_le}}\left(\mathord{\text{ker}}\left(\mathord{\text{\_}}\right)\right) \right\rangle
$$

**Lean declaration (line 56)**

```lean
def zeroSection N : @Subfunctor C _ (N ⋙ forget Ab) :=
  ⟨fun _ ↦ {0}, fun _ ↦ OrderBot.bot_le (ker _)⟩
```

## `locallyZero`

> The subgroup of locally zero elements of N(A): the s such that the maps A → B killing s form
> a subfunctor of h_A that is dense for F.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 61)**

```lean
def locallyZero (F N : AbFunctor C) A : AddSubgroup (N A) :=
  .ofSub {s | IsCohomDense F ((zeroSection N).preimage (pointMap s))} ⟨0, .of_top_le fun _ _ _ ↦
  (ker _).zero_mem⟩ fun _ h _ k ↦ (h.inf k).mono fun _ _ ↦ ((ker _).add_mem ·.1 (by aesop))
```

## `cohomology_eq_zero_of_locallyZero`

> If every section of N is locally zero for F (`locallyZero`), then Ext^n(N, F) = 0 for all n.

**Lemma**

For any parameter $N$, parameter $n$, parameter of type $H\left(N, F, n\right)$ $x$, assuming For any parameter $A$, $s$, $s$ belongs to $\mathord{\text{locallyZero}}\left(F, N, A\right)$ (denoted by $h$), $x$ equals $0$.

$$
\begin{gathered}
\forall\, N,\; h : \forall\, A, s,\quad s \in \mathord{\text{locallyZero}}\left(F, N, A\right),\; n,\; x : H\left(N, F, n\right), \\
x = 0
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma cohomology_eq_zero_of_locallyZero {N} (h : ∀ A s, s ∈ locallyZero F N A) n (x : H N F n) :
  x = 0
```

## `LocalIso.isCohomEquiv`

> If every section of the kernel and of the cokernel of α: M → N is killed by a sieve that is
> dense for F (`locallyZero`), then α induces bijections on all Ext^n(−, F).

**Lemma**

assuming (For any parameter $c$, $s$, if $\alpha\left(c, s\right)$ equals $0$, then $s$ belongs to $\mathord{\text{locallyZero}}\left(F, M, c\right)$) and (For any parameter $c$, $t$, $\mathord{\text{abCoker.π}}\left(\alpha, c, t\right)$ belongs to $\mathord{\text{locallyZero}}\left(F, \mathord{\text{\_}}, c\right)$) (denoted by $h$), $\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)$ holds.

$$
\begin{gathered}
\forall\, h : \left(\forall\, c, s,\quad \alpha\left(c, s\right) = 0 \Longrightarrow s \in \mathord{\text{locallyZero}}\left(F, M, c\right)\right) \land \left(\forall\, c, t,\quad \mathord{\text{abCoker.π}}\left(\alpha, c, t\right) \in \mathord{\text{locallyZero}}\left(F, \mathord{\text{\_}}, c\right)\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma LocalIso.isCohomEquiv (h : (∀ c s, α c s = 0 → s ∈ locallyZero F M c) ∧ ∀ c t,
  abCoker.π α c t ∈ locallyZero F _ c) : IsCohomEquiv F α
```

## `exists_transfer_map`

> Transfer. If p'f_i = p for finitely many f_i, then ℤ[p] = lm, ∑ ℤ[f_i] = νm, ℤ[p']ν = |ι|·l
> for some m, l, ν; l is an equivalence when the image of p, and the pairs in V' ×_V V' whose
> tuples (f_i w) agree up to order, are dense.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 89)**

```lean
lemma exists_transfer_map {ι} [Fintype ι] {f : ι → (V' ⟶ V'')} {p : _ ⟶ V} {p'} (h : ∀ i, f i ≫ p' =
  p) : let P : Subfunctor (cech p 1) := ⟨({x | ∃ e : ι ≃ ι, ∀ i, f i · (x.1 1) = f (e i) _ (x.1
  0)}), by delta cech; aesop⟩; ∃ Q m l ν, m ≫ l = freeAb.map p ∧ m ≫ ν = ∑ i, freeAb.map (f i) ∧
    ν ≫ freeAb.map p' = card ι • l ∧ ∀ F, IsCohomDense F (.range p) → IsCohomDense F P →
    IsCohomEquiv F (N' := Q) l := by
  intro P
  exact let d j := freeAb.map (P.ι ≫ cech.proj p 1 j); ⟨_, abCoker.π (d 0 - d 1),
      abCoker.desc (freeAb.map p) (freeAb.hom_ext fun _ ↦ (sub_eq_zero.2 congr(of $(·.1.2 ..)))),
      abCoker.desc _ (freeAb.hom_ext fun _ ⟨_, e, h⟩ ↦ (sub_mem_ker_iff _).2
      (sum_app_apply.trans (sum_app_apply.trans (sum_equiv e _ _ (congrArg of ∘' h))).symm)),
  rfl, rfl, (cancel_epi (abCoker.π _)).1 ((Preadditive.sum_comp _ _ (freeAb.map p')).trans (by
  simp [← freeAb.map_comp, h]; rfl)), fun _ k o ↦
    LocalIso.isCohomEquiv ⟨fun _ ↦ Quot.ind (relFreeAb.mem_of_map_eq_zero (U := ⊥) p (abCoker.π _)
  (locallyZero ..) (fun x y _ ↦ o.of_preimage_le (pointMap ⟨![x, y], by simp_all⟩) fun _ _ ↦
      ((eq_zero_iff _).2 ⟨of ⟨_, ·⟩, rfl⟩)) (by simp) · <| congrArg _ ·), fun _ ↦
      (·.induction_on (zero_mem _) (fun _ ↦ k.of_preimage_le (pointMap _)
  fun _ _ ⟨x, e⟩ ↦ (eq_zero_iff _).2 ⟨⟦of x⟧, congr(of $e)⟩) (fun _ ↦ neg_mem) fun _ _ ↦ add_mem)⟩⟩
```

## `map`

> For u:V'→V carrying U' into U, the induced morphism Z[V']/Z[U']→Z[V]/Z[U].

**Definition**

define $\mathord{\text{map}}$ as $\mathord{\text{abCoker.desc}}\left(\mathord{\text{freeAb.map}}\left(u\right) \gg \pi\left(U\right), \left(\mathord{\text{freeAb.hom\_ext}}\left(\left(\mathord{\text{mk\_eq\_zero}}\left(\left(U := U\right)\right) \mathbin{<\!|} h'\left(\mathord{\cdot}, \mathord{\cdot}.2\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{relFreeAb}}\left(U'\right) \longrightarrow \mathord{\text{relFreeAb}}\left(U\right)$.

$$
\mathord{\text{map}} = \mathord{\text{abCoker.desc}}\left(\mathord{\text{freeAb.map}}\left(u\right) \gg \pi\left(U\right), \left(\mathord{\text{freeAb.hom\_ext}}\left(\left(\mathord{\text{mk\_eq\_zero}}\left(\left(U := U\right)\right) \mathbin{<\!|} h'\left(\mathord{\cdot}, \mathord{\cdot}.2\right)\right)\right)\right)\right)
$$

**Lean declaration (line 110)**

```lean
def map : relFreeAb U' ⟶ relFreeAb U :=
  abCoker.desc (freeAb.map u ≫ π U) (freeAb.hom_ext (mk_eq_zero (U := U) <| h' · ·.2))
```

## `π_map`

**Lemma**

$\pi\left(\mathord{\text{\_}}\right) \gg \mathord{\text{map}}\left(u, h'\right)$ equals $\mathord{\text{freeAb.map}}\left(u\right) \gg \pi\left(U\right)$.

$$
\pi\left(\mathord{\text{\_}}\right) \gg \mathord{\text{map}}\left(u, h'\right) = \mathord{\text{freeAb.map}}\left(u\right) \gg \pi\left(U\right)
$$

**Lean declaration (line 113)**

```lean
lemma π_map : π _ ≫ map u h' = freeAb.map u ≫ π U
```

## `map_comp`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 115)**

```lean
@[simp] lemma map_comp : map v h ≫ map u h' = map (v ≫ u) (by tauto) := hom_ext
```

## `shortExact_triple`

> For a monomorphism u: V' → V and a subfunctor U ⊂ V, the natural maps form a short exact
> sequence 0 → ℤ[V']/ℤ[u⁻¹U] → ℤ[V]/ℤ[U] → ℤ[V]/ℤ[u(V') ∪ U] → 0 of functors to abelian
> groups.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 120)**

```lean
lemma shortExact_triple U [Mono u] : ∃ w, ShortExact ⟨map u le_rfl,
  map (𝟙 V) (U := .range u ⊔ U) le_sup_right, w⟩ := shortExact_of_app (fun A ↦ .of_ker _ (Quot.ind
  (mem_of_map_eq_zero u _ ⊥ (by simp [(injective_of_mono (u A)).eq_iff]) fun _ ↦ (mk_eq_zero ·))))
  (fun _ ↦ exact_of_comp_of_mem_range (ext (mem_of_mk_mem (ker _) (mk_eq_zero <| .inl ⟨·, rfl⟩)))
  (Quot.ind (mem_of_map_eq_zero _ (π U) _ (by bound) fun _ ↦ Or.rec (.imp' (mk _) (by bound)) (⟨0,
  mk_eq_zero · |>.symm⟩)))) fun _ ↦ mem_of_mk_mem (range _) (⟨⟦of ·⟧, rfl⟩)
```

## `isCohomEquiv_of_le`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 127)**

```lean
lemma isCohomEquiv_of_le {U' U} (h : U' ≤ U) (h' : IsCohomDense F (U'.preimage U.ι)) :
  IsCohomEquiv F (map (𝟙 V) h) := by
  convert isCohomEquiv_quotient_of_acyclic (shortExact_triple ..).2
    ((isCohomEquiv_iff_subsingleton _).1 h'.isCohomEquiv · |>.1 · 0) <;> congr <;> simp_all
```

## `excision`

> Excision: if u: V' → V is a monomorphism and u(V') ∪ U is dense in V for the coefficient F,
> then ℤ[V']/ℤ[u⁻¹U] → ℤ[V]/ℤ[U] induces bijections on Ext^n(·, F) for all n.

**Lemma**

For any parameter of type $\mathord{\text{IsCohomDense}}\left(F, \mathord{\text{.range}}\left(u\right) \sqcup U\right)$ $h$, assuming an instance of $\mathord{\text{Mono}}\left(u\right)$ is available and $U'$ equals $\mathord{\text{U.preimage}}\left(u\right)$ (denoted by $e$), $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{map}}\left(u, \mathord{\text{e.le}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomDense}}\left(F, \mathord{\text{.range}}\left(u\right) \sqcup U\right),\; \left[m : \mathord{\text{Mono}}\left(u\right)\right],\; e : U' = \mathord{\text{U.preimage}}\left(u\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{map}}\left(u, \mathord{\text{e.le}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma excision (h : IsCohomDense F (.range u ⊔ U)) [m : Mono u] (e : U' = U.preimage u) :
    IsCohomEquiv F (map u e.le)
```

## Lean context

```lean
open CategoryTheory ShortComplex Function MonoidalCategory AddCommGrpCat QuotientAddGroup
  AddMonoidHom FreeAbelianGroup Fintype

variable {C} [Category C] {V V' V'' : C ⥤ Type 1} {F M N : AbFunctor C} (U : Subfunctor V)
  {U' : Subfunctor V'} {U'' : Subfunctor V''} {α : M ⟶ N}

variable {U} (v u) (h : U'' ≤ U'.preimage v) (h' : U' ≤ U.preimage u)

namespace relFreeAb
```
