# Mathematical notes on `WitnessCocycles.lean`

Source file `src/Lib/Cohomology/Hodge/WitnessCocycles.lean`

Declarations identified: 30.
Declarations shown in the original Lean: 13.

See the Lean context at the end for file-level parameters and notation.

> Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
> symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).

## `freeAb.desc`

> For maps s_A: Y(A) → F(A) natural in A, the morphism Z[Y] → F sending [y] to s_A(y).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 17)**

```lean
def freeAb.desc (s : ∀ A, _ → F A) (h : ∀ A B f y, s B (Y.map f y) = F.map f (s A y)) :
    freeAb Y ⟶ F := ⟨(ofHom <| lift <| s ·), by delta freeAb free; aesop⟩
```

## `freeAb.desc_of`

**Lemma**

For any parameter $s$, $h$, $A$, $y$, $\mathord{@}\mathord{\text{desc}}\left(C, \mathord{\text{\_}}, F, Y, s, h, A, \mathord{\text{of}}\left(y\right)\right)$ equals $s\left(A, y\right)$.

$$
\begin{gathered}
\forall\, s, h, A, y, \\
\mathord{@}\mathord{\text{desc}}\left(C, \mathord{\text{\_}}, F, Y, s, h, A, \mathord{\text{of}}\left(y\right)\right) = s\left(A, y\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
@[simp] lemma freeAb.desc_of s h A y : @desc C _ F Y s h A (of y) = s A y
```

## `freeAb.hom_ext`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 22)**

```lean
lemma freeAb.hom_ext {z z' : freeAb Y ⟶ F} (h : ∀ A y, z A (of y) = z' A (of y) := by tauto) :
    z = z' := by ext; apply_rules [lift_ext]
```

## `freeAb.map_of`

**Lemma**

For any parameter $E$, parameter of type $E \longrightarrow Y$ $u$, parameter $A$, $y$, $\mathord{\text{freeAb.map}}\left(u, A, \mathord{\text{of}}\left(y\right)\right)$ equals $\mathord{\text{of}}\left(u\left(A, y\right)\right)$.

$$
\begin{gathered}
\forall\, E,\; u : E \longrightarrow Y,\; A, y, \\
\mathord{\text{freeAb.map}}\left(u, A, \mathord{\text{of}}\left(y\right)\right) = \mathord{\text{of}}\left(u\left(A, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma freeAb.map_of {E} (u : E ⟶ Y) A y : freeAb.map u A (of y) = of (u A y)
```

## `freeAb.homEquiv`

> The universal property of Z[Y]: the bijection between maps Z[Y] → F of functors to abelian
> groups and maps Y → F of functors to sets.

**Abbreviation**

define $\mathord{\text{freeAb.homEquiv}}$ as $\mathord{\text{adj.whiskerRight}}\left(C\right).\mathord{\text{homEquiv}}$.

$$
\mathord{\text{freeAb.homEquiv}} = \mathord{\text{adj.whiskerRight}}\left(C\right).\mathord{\text{homEquiv}}
$$

**Lean declaration (line 29)**

```lean
abbrev freeAb.homEquiv := (adj.whiskerRight C).homEquiv
```

## `homReprEquiv`

> The Yoneda isomorphism of abelian groups Hom(Z[h_A],F) ≅ F(A).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 32)**

```lean
def homReprEquiv F : (freeAb (reprBy A) ⟶ F) ≃+ F A :=
  ⟨(freeAb.homEquiv ..).trans uliftCoyonedaEquiv, by tauto⟩
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Projective}}\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(A\right)\right)\right)$.

$$
\mathord{\text{Projective}}\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(A\right)\right)\right)
$$

**Lean declaration (line 35)**

```lean
instance : Projective (freeAb (reprBy A))
```

## `sum_app_apply`

**Lemma**

For any parameter $\iota$, $A$, $x$, parameter of type $\iota \to \left(N \longrightarrow F\right)$ $g$, assuming $\iota$ is a finite type, $\left(\sum_{i} g\left(i\right)\right)\left(A, x\right)$ equals $\sum_{i} g\left(i, A, x\right)$.

$$
\begin{gathered}
\forall\, \iota, A, x,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; g : \iota \to \left(N \longrightarrow F\right), \\
\left(\sum_{i} g\left(i\right)\right)\left(A, x\right) = \sum_{i} g\left(i, A, x\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma sum_app_apply {ι A x} [Fintype ι] {g : ι → (N ⟶ F)} : (∑ i, g i) A x = ∑ i, g i A x
```

## `abCoker`

> The cokernel of a map α: M → N of functors to abelian groups, formed objectwise: A ↦
> N(A)/α(M(A)).

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 43)**

```lean
def abCoker : C ⥤ Ab := .mk (fun A ↦ .of (_ ⧸ (α A).hom.range))
  fun f ↦ ofHom (map _ _ (N.map f).hom (by simp [LE.le, ← naturality_apply]))
```

## `abCoker.π`

> The quotient map N → coker α, sending an element of N(A) to its class modulo α(M(A)).

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 47)**

```lean
def abCoker.π : N ⟶ abCoker α where app _ := ofHom (mk' _)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Epi}}\left(\mathord{\text{abCoker.π}}\left(\alpha\right)\right)$.

$$
\mathord{\text{Epi}}\left(\mathord{\text{abCoker.π}}\left(\alpha\right)\right)
$$

**Lean declaration (line 49)**

```lean
instance : Epi (abCoker.π α)
```

## `relFreeAb`

> For a subfunctor U of a set-valued functor V, the functor to abelian groups ℤ[V]/ℤ[U]; its
> Ext groups are the relative cohomology of (V, U).

**Definition**

define $\mathord{\text{relFreeAb}}$ as $\mathord{\text{abCoker}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)$.

$$
\mathord{\text{relFreeAb}} = \mathord{\text{abCoker}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)
$$

**Lean declaration (line 53)**

```lean
def relFreeAb := abCoker (freeAb.map U.ι)
```

## `relFreeAb.π`

> For a subfunctor U⊂V, the quotient morphism Z[V]→Z[V]/Z[U].

**Definition**

define $\mathord{\text{relFreeAb.π}}$ as $\mathord{\text{abCoker.π}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{freeAb}}\left(Y\right) \longrightarrow \mathord{\text{relFreeAb}}\left(U\right)$.

$$
\mathord{\text{relFreeAb.π}} = \mathord{\text{abCoker.π}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 56)**

```lean
def relFreeAb.π : freeAb Y ⟶ relFreeAb U := abCoker.π _
```

## `relFreeAb.mk`

> For x∈V(A), the class of the generator [x] in Z[V(A)]/Z[U(A)].

**Abbreviation**

Given parameter $A$, parameter $x$, define $\mathord{\text{relFreeAb.mk}}\left(A, x\right)$ as $\pi\left(U, A, \mathord{\text{.of}}\left(x\right)\right)$.

$$
\mathord{\text{relFreeAb.mk}}\left(A, x\right) = \pi\left(U, A, \mathord{\text{.of}}\left(x\right)\right)
$$

**Lean declaration (line 59)**

```lean
abbrev relFreeAb.mk {A} x := π U A (.of x)
```

## `exact_of_app`

**Lemma**

For any parameter of type $\forall\, A,\quad \mathord{\text{Exact}}\left(\alpha\left(A\right), g\left(A\right)\right)$ $h$, There exists parameter $w$ such that $\mathord{\text{Exact}}\left(\left\langle \alpha, g, w \right\rangle\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, A,\quad \mathord{\text{Exact}}\left(\alpha\left(A\right), g\left(A\right)\right), \\
\exists\, w,\quad \mathord{\text{Exact}}\left(\left\langle \alpha, g, w \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma exact_of_app (h : ∀ A, Exact (α A) (g A)) : ∃ w, Exact ⟨α, g, w⟩
```

## `shortExact_of_app`

> A three-term complex of functors C → Ab is short exact if, at every object A, the first map
> is injective, the sequence is exact in the middle, and the second map is surjective.

**Lemma**

For any parameter of type $\forall\, A,\quad \mathord{\text{Injective}}\left(\alpha\left(A\right)\right)$ $i$, parameter of type $\forall\, A,\quad \mathord{\text{Exact}}\left(\alpha\left(A\right), g\left(A\right)\right)$ $e$, parameter of type $\forall\, A,\quad \mathord{\text{Surjective}}\left(g\left(A\right)\right)$ $s$, There exists parameter $w$ such that $\mathord{\text{ShortExact}}\left(\left\langle \alpha, g, w \right\rangle\right)$ holds.

$$
\begin{gathered}
\forall\, i : \forall\, A,\quad \mathord{\text{Injective}}\left(\alpha\left(A\right)\right),\; e : \forall\, A,\quad \mathord{\text{Exact}}\left(\alpha\left(A\right), g\left(A\right)\right),\; s : \forall\, A,\quad \mathord{\text{Surjective}}\left(g\left(A\right)\right), \\
\exists\, w,\quad \mathord{\text{ShortExact}}\left(\left\langle \alpha, g, w \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma shortExact_of_app (i : ∀ A, Injective (α A)) (e : ∀ A, Exact (α A) (g A)) (s : ∀ A, Surjective
    (g A)) : ∃ w, ShortExact ⟨α, g, w⟩
```

## `abCoker.desc`

> For f:N→F with f∘α=0, the induced morphism coker α→F through which f factors.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 74)**

```lean
def abCoker.desc (f : N ⟶ F) (h : α ≫ f = 0) : abCoker α ⟶ F := ⟨fun A ↦ ofHom (lift _ (f A).hom
  (by simp [LE.le, ← comp_app_apply, h])), by delta abCoker; aesop⟩
```

## `relFreeAb.hom_ext`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 77)**

```lean
lemma relFreeAb.hom_ext {f g : _ ⟶ F} (h : ∀ A x, f A (mk U x) = g A (mk U x) := by tauto) :
    f = g := (cancel_epi (abCoker.π _)).1 freeAb.hom_ext
```

## `witnessed`

> For R ⊂ V × L, the functor of points with m witnesses: tuples (x, l_1, …, l_m) with every
> (x, l_i) in R.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 92)**

```lean
def witnessed (m : ℕ) : C ⥤ Type _ := .mk ({t : _ × (Fin m → _) // ∀ i, (t.1, t.2 i) ∈ R ·})
  fun f ↦ ↾fun t ↦ ⟨(V.map f t.1.1, _), (R.map f <| t.2 ·)⟩
```

## `reindexWitness`

> For g: Fin m → Fin n, the natural map (x, l) ↦ (x, l∘g) from points with n witnesses to
> points with m witnesses.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 99)**

```lean
def reindexWitness (g : Fin m → Fin n) :
  witnessed R n ⟶ witnessed R m where app _ := ↾(⟨(_, _ ∘ g), ·.2 ∘' g⟩)
```

## `boundary`

> The boundary map from the free abelian group on points with m + 1 witnesses to that on
> points with m: the alternating sum of omissions of one witness.

**Definition**

Given parameter $m$, define $\mathord{\text{boundary}}\left(m\right)$ as $\sum_{j} \left(-1\right)^{\mathord{\text{j.1}}} \cdot \mathord{\text{freeAb.map}}\left(\mathord{\text{reindexWitness}}\left(R, \mathord{@}\mathord{\text{succAbove}}\left(m, j\right)\right)\right)$.

$$
\mathord{\text{boundary}}\left(m\right) = \sum_{j} \left(-1\right)^{\mathord{\text{j.1}}} \cdot \mathord{\text{freeAb.map}}\left(\mathord{\text{reindexWitness}}\left(R, \mathord{@}\mathord{\text{succAbove}}\left(m, j\right)\right)\right)
$$

**Lean declaration (line 104)**

```lean
def boundary m := ∑ j, (-1) ^ j.1 • freeAb.map (reindexWitness R (@succAbove m j))
```

## `cokerBoundary`

> The map induced by the boundary, from chains with m + 1 witnesses modulo boundaries to
> chains with m witnesses.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 108)**

```lean
def cokerBoundary m := desc (α :=
  boundary ..) (boundary R m) (m.casesOn (by simpa [boundary, add_neg_eq_zero] using freeAb.hom_ext)
  (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (.mk _ (reindexWitness R ·.1) ⋙ freeAb)))
```

## `noWitness`

> The natural isomorphism from the functor of points with zero witnesses for R to V that
> forgets the empty tuple of witnesses.

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 114)**

```lean
def noWitness : witnessed R 0 ≅ V := NatIso.ofComponents fun _ ↦ Equiv.toIso
  (.trans (.subtypeUnivEquiv nofun) (.prodUnique ..))
```

## `proj_boundary_of_eq_zero`

**Lemma**

For any parameter $A$, $t$, if (There exists parameter $l$ such that $\left(\mathord{\text{t.1.1}}, l\right)$ belongs to $R\left(A\right)$), then $\pi\left(\mathord{\text{boundary}}\left(R, 0\right), A, \mathord{\text{of}}\left(t\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, A, t, \\
\left(\exists\, l,\quad \left(\mathord{\text{t.1.1}}, l\right) \in R\left(A\right)\right)\;\Longrightarrow \\
\pi\left(\mathord{\text{boundary}}\left(R, 0\right), A, \mathord{\text{of}}\left(t\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma proj_boundary_of_eq_zero {A t} : (∃ l, (t.1.1, l) ∈ R A) → π (boundary R 0) A (of t) = 0
```

## `shortExact_cokerBoundary`

> Write C_m for the functor of free abelian groups on points with m witnesses for R, and ∂ for
> the alternating sum of omissions. Then 0 → C_{m+1}/∂C_{m+2} → C_m → C_m/∂C_{m+1} → 0, with
> maps ∂ and the projection, is exact.

**Lemma**

There exists parameter $w$ such that $\mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{cokerBoundary}}\left(R, m\right), \pi\left(\mathord{\text{boundary}}\,\ldots\right), w \right\rangle\right)$ holds.

$$
\exists\, w,\quad \mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{cokerBoundary}}\left(R, m\right), \pi\left(\mathord{\text{boundary}}\,\ldots\right), w \right\rangle\right)
$$

**Lean declaration (line 126)**

```lean
lemma shortExact_cokerBoundary : ∃ w, ShortExact ⟨cokerBoundary R m, π (boundary ..), w⟩
```

## `fromRel`

> If every point of U ⊂ V has a witness, the map x ↦ [x] from ℤ[V]/ℤ[U] to chains with no
> witness modulo boundaries.

**Definition**

define $\mathord{\text{fromRel}}$ as $\mathord{\text{desc}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{noWitness}}\left(R\right).2\right) \gg \pi\left(\mathord{\text{\_}}\right), \left(\mathord{\text{hom\_ext}}\left(\left(\mathord{\text{proj\_boundary\_of\_eq\_zero}} \mathbin{<\!|} \mathord{\text{hU}}\left(\mathord{\cdot}, \mathord{\text{\_}}, \mathord{\cdot}.2\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{relFreeAb}}\left(U\right) \longrightarrow \mathord{\text{abCoker}}\left(\mathord{\text{boundary}}\left(R, 0\right)\right)$.

$$
\mathord{\text{fromRel}} = \mathord{\text{desc}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{noWitness}}\left(R\right).2\right) \gg \pi\left(\mathord{\text{\_}}\right), \left(\mathord{\text{hom\_ext}}\left(\left(\mathord{\text{proj\_boundary\_of\_eq\_zero}} \mathbin{<\!|} \mathord{\text{hU}}\left(\mathord{\cdot}, \mathord{\text{\_}}, \mathord{\cdot}.2\right)\right)\right)\right)\right)
$$

**Lean declaration (line 143)**

```lean
def fromRel : relFreeAb U ⟶ abCoker (boundary R 0) :=
  desc (freeAb.map (noWitness R).2 ≫ π _) (hom_ext (proj_boundary_of_eq_zero <| hU · _ ·.2))
```

## `cocycleClass`

> The additive map sending a cocycle, a map to F from chains with n witnesses modulo
> boundaries, to its class in Ext^n(ℤ[V]/ℤ[U], F).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 148)**

```lean
def cocycleClass : (abCoker (boundary R n) ⟶ F) →+ H (relFreeAb U) F n := .mk' (push _ · n
  (n.rec (mk₀ (fromRel hU)) fun _ ↦ (·.comp shortExact_cokerBoundary.2.extClass rfl)))
  (by simp [H.push, mk₀_add])
```

## `exists_map_extClass_comp`

> Let γ: S₂ → T₂, y: S₃ → T₃ be compatible maps between short exact sequences S, T, and β: T₁
> → F. Some z: S₁ → F has z(s) = β(t) whenever t and s have matching images in T₂, and
> y^*β_*[T] = z_*[S] in Ext¹(S₃, F).

**Lemma**

For any parameter $S$, $T$, parameter of type $\mathord{\text{ShortExact}}\left(S\right)$ $h$, parameter of type $\mathord{\text{ShortExact}}\left(T\right)$ $k$, parameter of type $\mathord{\text{T.X₁}} \longrightarrow F$ $\beta$, parameter $N$, parameter $x$, $\gamma$, $y$, assuming $\mathord{\text{S.g}} \gg y$ equals $\gamma \gg \mathord{\text{T.g}}$ (denoted by $e$), There exists parameter of type $\mathord{\text{\_}} \longrightarrow F$ $z$ such that (For any parameter $A$, $s$, $w$, if (There exists parameter $t$ such that $\mathord{\text{T.f}}\left(A, t\right)$ equals $\gamma\left(A, \mathord{\text{S.f}}\left(A, s\right)\right)$ and $\beta\left(A, t\right)$ equals $w$), then $w$ equals $z\left(A, s\right)$) and $\mathord{\text{push}}\left(N, y, n, x\right).\mathord{\text{comp}}\left(\mathord{\text{k.extClass.comp}}\left(\mathord{\text{mk₀}}\left(\beta\right), \mathord{\text{rfl}}\right), \mathord{\text{rfl}}\right)$ equals $\mathord{\text{push}}\left(\mathord{\text{\_}}, z, \mathord{\text{\_}}, \mathord{\text{x.comp}}\left(\mathord{\text{h.extClass}}, \mathord{\text{rfl}}\right)\right)$.

$$
\begin{gathered}
\forall\, S, T,\; h : \mathord{\text{ShortExact}}\left(S\right),\; k : \mathord{\text{ShortExact}}\left(T\right),\; \beta : \mathord{\text{T.X₁}} \longrightarrow F,\; N,\; x, \gamma, y,\; e : \mathord{\text{S.g}} \gg y = \gamma \gg \mathord{\text{T.g}}, \\
\exists\, z : \mathord{\text{\_}} \longrightarrow F,\quad \left(\forall\, A, s, w,\quad \left(\exists\, t,\quad \mathord{\text{T.f}}\left(A, t\right) = \gamma\left(A, \mathord{\text{S.f}}\left(A, s\right)\right) \land \beta\left(A, t\right) = w\right) \Longrightarrow w = z\left(A, s\right)\right) \land \mathord{\text{push}}\left(N, y, n, x\right).\mathord{\text{comp}}\left(\mathord{\text{k.extClass.comp}}\left(\mathord{\text{mk₀}}\left(\beta\right), \mathord{\text{rfl}}\right), \mathord{\text{rfl}}\right) = \mathord{\text{push}}\left(\mathord{\text{\_}}, z, \mathord{\text{\_}}, \mathord{\text{x.comp}}\left(\mathord{\text{h.extClass}}, \mathord{\text{rfl}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma exists_map_extClass_comp {S T} (h : ShortExact S) (k : ShortExact T) (β :
  T.X₁ ⟶ F) {N} x γ y (e : S.g ≫ y =
  γ ≫ T.g) : ∃ z : _ ⟶ F, (∀ A s w, (∃ t, T.f A t = γ A (S.f A s) ∧ β A t = w) → w = z A s) ∧
  (push N y n x).comp (k.extClass.comp (mk₀ β) rfl) rfl = push _ z _ (x.comp h.extClass rfl)
```

## `map_cocycleClass`

**Lemma**

For any parameter $\Phi$, parameter of type $\Phi\left(F\right) \longrightarrow F'$ $\beta$, parameter $\alpha$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \longrightarrow \Phi\left(\mathord{\text{freeAb}}\left(\mathord{\text{\_}}\right)\right)$ $q$, parameter $y$, assuming an instance of $\mathord{\text{IsExactFunctor}}\left(\Phi\right)$ is available and For any parameter $A$, $x$, $\left(\alpha \gg \mathord{\text{Φ.map}}\left(\mathord{\text{fromRel}}\left(\mathord{\text{hU}}\right)\right)\right)\left(A, \mathord{\text{relFreeAb.mk}}\left(U', x\right)\right)$ equals $\left(q\left(0\right) \gg \mathord{\text{Φ.map}}\left(\pi\left(\mathord{\text{\_}}\right)\right)\right)\left(A, \mathord{\text{of}}\left(\mathord{\text{noWitness}}\left(\mathord{\text{\_}}\right).2\left(A, x\right)\right)\right)$ (denoted by $\mathord{\text{h₀}}$) and For any parameter $m$, $n$, $g$, $\mathord{\text{freeAb.map}}\left(\mathord{\text{reindexWitness}}\left(R', g\right)\right) \gg q\left(m\right)$ equals $q\left(n\right) \gg \mathord{\text{Φ.map}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{reindexWitness}}\left(R, g\right)\right)\right)$ (denoted by $h$), There exists parameter $y'$ such that $\pi\left(\mathord{\text{\_}}\right) \gg y'$ equals $q\left(n\right) \gg \mathord{\text{Φ.map}}\left(\pi\left(\mathord{\text{\_}}\right) \gg y\right) \gg \beta$ and $\mathord{\text{.map}}\left(\mathord{\text{\_}}, \alpha, n, \mathord{\text{push}}\left(\mathord{\text{\_}}, \beta, n, \mathord{\text{cocycleClass}}\left(\mathord{\text{hU}}, y\right).\mathord{\text{mapExactFunctor}}\left(\Phi\right)\right)\right)$ equals $\mathord{\text{cocycleClass}}\left(\mathord{\text{hU'}}, y'\right)$.

$$
\begin{gathered}
\forall\, \Phi,\; \left[\mathord{\text{IsExactFunctor}}\left(\Phi\right)\right],\; \beta : \Phi\left(F\right) \longrightarrow F',\; \alpha,\; q : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \longrightarrow \Phi\left(\mathord{\text{freeAb}}\left(\mathord{\text{\_}}\right)\right),\; \mathord{\text{h₀}} : \forall\, A, x,\quad \left(\alpha \gg \mathord{\text{Φ.map}}\left(\mathord{\text{fromRel}}\left(\mathord{\text{hU}}\right)\right)\right)\left(A, \mathord{\text{relFreeAb.mk}}\left(U', x\right)\right) = \left(q\left(0\right) \gg \mathord{\text{Φ.map}}\left(\pi\left(\mathord{\text{\_}}\right)\right)\right)\left(A, \mathord{\text{of}}\left(\mathord{\text{noWitness}}\left(\mathord{\text{\_}}\right).2\left(A, x\right)\right)\right),\; h : \forall\, m, n, g,\quad \mathord{\text{freeAb.map}}\left(\mathord{\text{reindexWitness}}\left(R', g\right)\right) \gg q\left(m\right) = q\left(n\right) \gg \mathord{\text{Φ.map}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{reindexWitness}}\left(R, g\right)\right)\right),\; y, \\
\exists\, y',\quad \pi\left(\mathord{\text{\_}}\right) \gg y' = q\left(n\right) \gg \mathord{\text{Φ.map}}\left(\pi\left(\mathord{\text{\_}}\right) \gg y\right) \gg \beta \land \mathord{\text{.map}}\left(\mathord{\text{\_}}, \alpha, n, \mathord{\text{push}}\left(\mathord{\text{\_}}, \beta, n, \mathord{\text{cocycleClass}}\left(\mathord{\text{hU}}, y\right).\mathord{\text{mapExactFunctor}}\left(\Phi\right)\right)\right) = \mathord{\text{cocycleClass}}\left(\mathord{\text{hU'}}, y'\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma map_cocycleClass Φ [IsExactFunctor Φ] (β : Φ F ⟶ F') {α} (q : ∀ _, _ ⟶ Φ (freeAb _)) (h₀ :
  ∀ A x, (α ≫ Φ.map (fromRel hU)) A (relFreeAb.mk U' x) = (q 0 ≫ Φ.map (π _)) A
  (of ((noWitness _).2 A x))) (h : ∀ m n g, freeAb.map (reindexWitness R' g) ≫ q m =
  q n ≫ Φ.map (freeAb.map (reindexWitness R g))) y : ∃ y', π _ ≫ y' = q n ≫ Φ.map (π _ ≫ y) ≫ β ∧
  .map _ α n (push _ β n ((cocycleClass hU y).mapExactFunctor Φ)) = cocycleClass hU' y'
```

## `pull_cocycleClass`

This declaration is shown in the original Lean. Unsupported term '.

**Lean declaration (line 181)**

```lean
lemma pull_cocycleClass (c : Comparison F F') (u : _ ⟶ _ ⋙ V) (v : _ ⟶ _ ⋙ L) (h : ∀ A, ∀ x ∈ R' A,
  (u A x.1, v A x) ∈ R _) {y : _ ⟶ F} {y'} (e : ∀ A t, c.coeffHom A ((π _ ≫ y) _ (of ⟨(u A t.1.1,
  _), h A _ ∘' t.2⟩)) = (π _ ≫ y') A (of t)) {α} (hα : ∀ A x, α A (relFreeAb.mk U' x) = relFreeAb.mk
  U (u A x)) : c.pull α n (cocycleClass hU y) = cocycleClass hU' y' := have ⟨_, a, b⟩ :=
    (map_cocycleClass hU hU' (restrictAlong _) c.coeffHom (fun _ ↦ freeAbMap ⟨fun A ↦ ↾fun t ↦ ⟨(u A
    t.1.1, _), h A _ ∘' t.2⟩, by intros; ext; congrm ⟨($(u.2 _) _, fun _ ↦ $(v.2 _) (_, _)), _⟩⟩)
    (hα · · |> congrArg _ |>.trans congr(⟦of ⟨⟨_, $(funext nofun)⟩, _⟩⟧)) (fun _ _ _ ↦ hom_ext) y)
  (cancel_epi _).1 (a.trans hom_ext) ▸ b
```

## Lean context

```lean
noncomputable section

section

open CategoryTheory NatTrans Function FreeAbelianGroup AddCommGrpCat ShortComplex QuotientAddGroup

variable {C} [Category C] {F M N : C ⥤ Ab} {Y : C ⥤ Type 1} (A : C) (α : M ⟶ N) (U : Subfunctor Y)

variable {U α} {g : N ⟶ F}

end

attribute [-simp] zsmul_eq_mul Even.neg_pow map_smul

open CategoryTheory MonoidalCategory Abelian.Ext FreeAbelianGroup QuotientAddGroup Fin ShortComplex
  abCoker H freeAb

variable {C} [Category C] {m n} {V L : C ⥤ _} (R : Subfunctor (V ⊗ L))

set_option backward.isDefEq.respectTransparency false

namespace witnessed

variable {R}

variable {U : Subfunctor V} (hU : ∀ A, ∀ x ∈ U A, ∃ l, (x, l) ∈ R _) {F : AbFunctor C} {C'}
  [Category C'] {F' : AbFunctor C'} {V' L' : C' ⥤ _} {R' : Subfunctor (V' ⊗ L')} {U'} (hU')

attribute [local simp] cocycleClass H.map H.push
```
