# Mathematical notes on `VDescent.lean`

Source file `src/Lib/PadicComparison/Descent/VDescent.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
> Lib.PadicComparison.Descent.AlmostAcyclic).
> 
> This file: v-covers of perfect rings descend: follow a class by Zorn to a valuation ring.

## `MaxIdealTensor.isTorsionFree_of_isReduced`

> 𝔪 ⊗ S is torsion-free, so flat, for reduced S

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 28)**

```lean
instance MaxIdealTensor.isTorsionFree_of_isReduced [IsReduced S] : IsTorsionFree OFlat (MaxIdealFlat
  ⊗[OFlat] S) := ⟨fun t k ↦ congr(⇑$(lTensor_smul_action ..)).subst ((injective_iff_eq_zero_of_exact
  (lTensor_exact _ (lsmul _ _ t).exact_subtype_ker_map)).2 (ext' fun m ⟨x, h⟩ ↦ by
    obtain ⟨s, k, rfl, n, d, e⟩ := m.exists_smul_eq k.ne_zero
    simp at h
    simp [smul_tmul, IsReduced.eq_zero (s • x) ⟨n + 1, by grind [smul_pow, Algebra.smul_def]⟩]))⟩
```

## `exists_faithfullyFlat_padicTest`

> Let V be a perfect valuation ring over O^♭ in which π is a non-zero non-unit. There are a
> p-adic test c and an O^♭-algebra map φ: V → c^♭ with kernel inside πV such that V/ker φ →
> c^♭ is faithfully flat.

**Lemma**

For any parameter of type $\mathord{\text{CommAlg}}\left(\mathord{\text{OFlat}}\right)$ $V$, parameter of type $\mathord{\text{IsSMulRegular}}\left(V, \mathord{\text{pFlat}}\right)$ $h$, assuming an instance of $\mathord{\text{IsDomain}}\left(V\right)$ is available and an instance of $\mathord{\text{ValuationRing}}\left(V\right)$ is available and an instance of $\mathord{\text{PerfectRing}}\left(V, p\right)$ is available and it is not the case that $\mathord{\text{IsUnit}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, V, \mathord{\text{pFlat}}\right)\right)$ holds (denoted by $u$), There exists parameter of type $\mathord{\text{PadicTest}}$ $c$, parameter of type $V \mathbin{\text{→ₐ}_{\mathord{\text{OFlat}}}} \mathord{\text{c.TiltRing}}$ $\varphi$ such that $\mathord{\text{φ.kerLift.FaithfullyFlat}}$ holds and (For any parameter $y$, if $\varphi\left(y\right)$ equals $0$, then $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, V, \mathord{\text{pFlat}}\right)$ divides $y$).

$$
\begin{gathered}
\forall\, V : \mathord{\text{CommAlg}}\left(\mathord{\text{OFlat}}\right),\; \left[\mathord{\text{IsDomain}}\left(V\right)\right],\; \left[\mathord{\text{ValuationRing}}\left(V\right)\right],\; \left[\mathord{\text{PerfectRing}}\left(V, p\right)\right],\; h : \mathord{\text{IsSMulRegular}}\left(V, \mathord{\text{pFlat}}\right),\; u : \neg \mathord{\text{IsUnit}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, V, \mathord{\text{pFlat}}\right)\right), \\
\exists\, c : \mathord{\text{PadicTest}},\;\varphi : V \mathbin{\text{→ₐ}_{\mathord{\text{OFlat}}}} \mathord{\text{c.TiltRing}},\quad \mathord{\text{φ.kerLift.FaithfullyFlat}} \land \left(\forall\, y,\quad \varphi\left(y\right) = 0 \Longrightarrow \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, V, \mathord{\text{pFlat}}\right) \mid y\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma exists_faithfullyFlat_padicTest (V : CommAlg OFlat) [IsDomain V] [ValuationRing V]
  [PerfectRing V p] (h : IsSMulRegular V pFlat) (u : ¬IsUnit (algebraMap _ V pFlat)) : ∃ (c :
  PadicTest) (φ : V →ₐ[OFlat] c.TiltRing), φ.kerLift.FaithfullyFlat ∧ ∀ y, φ y = 0 → algebraMap _ V
  pFlat ∣ y
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsScalarTower}}\left(S, S, M\right)$.

$$
\mathord{\text{IsScalarTower}}\left(S, S, M\right)
$$

**Lean declaration (line 62)**

```lean
local instance : IsScalarTower S S M
```

## `tensorPush`

> For an S-linear map f: M → M' and a functor Φ to S-modules, the induced homomorphism H^n(K,
> M ⊗ Φ) → H^n(K, M' ⊗ Φ).

This declaration is shown in the original Lean. Unsupported term ↟.

**Lean declaration (line 66)**

```lean
def tensorPush := (pushHom K _ _ n).comp (.mk' (fun f ↦ coeffMap (Φ.whiskerLeft
  ((curriedTensor _).map (↟f)) : Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M')) (by aesop))
```

## `tensorPush_comp`

**Lemma**

$\mathord{\text{tensorPush}}\left(g \circ \mathord{\text{ₗ}}\left(f\right), z\right)$ equals $\mathord{\text{tensorPush}}\left(g, \mathord{\text{tensorPush}}\left(f, z\right)\right)$.

$$
\mathord{\text{tensorPush}}\left(g \circ \mathord{\text{ₗ}}\left(f\right), z\right) = \mathord{\text{tensorPush}}\left(g, \mathord{\text{tensorPush}}\left(f, z\right)\right)
$$

**Lean declaration (line 69)**

```lean
@[simp] lemma tensorPush_comp : tensorPush (g ∘ₗ f) z =
  tensorPush g (tensorPush f z)
```

## `eq_of_tensorPush_eq`

> Let M → M' → M'' → 0 be exact via f, g, with f ⊗ Φ(A) injective for all A. If H^m(K, M'' ⊗
> Φ) = 0 for all m < n, then a class in H^n(K, M ⊗ Φ) killed by f is zero.

**Lemma**

For any parameter $y$, parameter of type $\mathord{\text{Exact}}\left(f, g\right)$ $e$, parameter of type $\mathord{\text{Surjective}}\left(g\right)$ $s$, parameter of type $\forall\, A,\quad \mathord{\text{Injective}}\left(\mathord{\text{f.rTensor}}\left(\Phi\left(A\right)\right)\right)$ $i$, parameter of type $\forall\, m,\quad m < n \Longrightarrow \mathord{\text{Subsingleton}}\left(H\left(K, \mathord{\text{moduleCoeff}}\left(\Phi \mathbin{\text{⋙}} \mathord{\text{tensorWith}}\left(S, M''\right)\right), m\right)\right)$ $h$, if $\mathord{\text{tensorPush}}\left(f, z\right)$ equals $\mathord{\text{tensorPush}}\left(f, y\right)$, then $z$ equals $y$.

$$
\begin{gathered}
\forall\, y,\; e : \mathord{\text{Exact}}\left(f, g\right),\; s : \mathord{\text{Surjective}}\left(g\right),\; i : \forall\, A,\quad \mathord{\text{Injective}}\left(\mathord{\text{f.rTensor}}\left(\Phi\left(A\right)\right)\right),\; h : \forall\, m,\quad m < n \Longrightarrow \mathord{\text{Subsingleton}}\left(H\left(K, \mathord{\text{moduleCoeff}}\left(\Phi \mathbin{\text{⋙}} \mathord{\text{tensorWith}}\left(S, M''\right)\right), m\right)\right), \\
\mathord{\text{tensorPush}}\left(f, z\right) = \mathord{\text{tensorPush}}\left(f, y\right)\;\Longrightarrow \\
z = y
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma eq_of_tensorPush_eq {y} (e : Exact f g) (s : Surjective g) (i : ∀ A, Injective
  (f.rTensor (Φ A))) (h : ∀ m < n, Subsingleton (H K (moduleCoeff (Φ ⋙ tensorWith S M'')) m)) :
  tensorPush f z = tensorPush f y → z = y
```

## `exists_repr_cech`

> Let S be an O^♭-algebra and φ: b → d a map of perfect S-algebras. On perfect S-algebras, the
> (m+1)-fold fibre power of h_d over h_b is representable.

**Lemma**

For any parameter $m$, There exists parameter $D$, $z$ such that $\mathord{\text{AllBijective}}\left(\left(\mathord{@}\mathord{\text{pointMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{cech}}\left(\mathord{\text{reprMap}}\left(\varphi\right), m\right), D, z, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, m, \\
\exists\, D, z,\quad \mathord{\text{AllBijective}}\left(\left(\mathord{@}\mathord{\text{pointMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{cech}}\left(\mathord{\text{reprMap}}\left(\varphi\right), m\right), D, z, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma exists_repr_cech m : ∃ D z, AllBijective (@pointMap _ _ (cech (reprMap φ) m) D z ·)
```

## `relFreeAbOfHom`

> For a map φ: b → d of perfect S-algebras, the functor D ↦ ℤ[Hom(b,D)]/ℤ[maps that factor
> through φ] from perfect S-algebras to abelian groups.

**Abbreviation**

define $\mathord{\text{relFreeAbOfHom}}$ as $\mathord{\text{\_root\_.relFreeAb}}\left(\mathord{\text{.range}}\left(\mathord{\text{reprMap}}\left(\varphi\right)\right)\right)$.

$$
\mathord{\text{relFreeAbOfHom}} = \mathord{\text{\_root\_.relFreeAb}}\left(\mathord{\text{.range}}\left(\mathord{\text{reprMap}}\left(\varphi\right)\right)\right)
$$

**Lean declaration (line 93)**

```lean
abbrev relFreeAbOfHom := _root_.relFreeAb (.range (reprMap φ))
```

## `one_tmul_eq_zero_of_tensorPush`

> Flat base change. Let S be an O^♭-algebra, φ: b → d perfect S-algebras, Q = ℤ[h_b]/ℤ[im h_d],
> V → A a flat map of S-algebras. If x in H^n(Q, V⊗Φ) dies in H^n(Q, A⊗Φ), then 1⊗x = 0 in A ⊗_V
> H^n(Q, V⊗Φ).

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 98)**

```lean
lemma one_tmul_eq_zero_of_tensorPush {Φ : _ ⥤ ModuleCat S} [Algebra S V] [Algebra V A] [Algebra S A]
  [IsScalarTower S V A] [Flat V A] (x : H (relFreeAbOfHom φ) (moduleCoeff (Φ ⋙ tensorWith V V)) n)
  (e : tensorPush (algHom S V A).toLinearMap x = 0) :
  (1 : A) ⊗ₜ[V] x = 0 := let r D := (cancelBaseChange S V V A (Φ D)).symm.1
  (map_eq_zero_iff _ ((Ten.devissage.isClosedClass.2 _ (relFreeAb.shortExact _).2
    (Ten.devissage.bijective_range_of_cech _ fun _ ↦ Ten.devissage.isClosedClass.of_bijective _
    (exists_repr_cech ..).choose_spec.choose_spec (Ten.freeAb_reprBy _))).1 (Ten.freeAb_reprBy _)
    n).1).1 ((congrArg (x.push _ · n) (by
    ext D; congrm ⟨$(show mk _ _ _ 1 = r D ∘ₗ rTensor _ _ (Algebra.linearMap ..) by aesop)
    _⟩)).trans ((push_comp _ (coeffMap (⟨fun D ↦ ↟(r D), by delta tensorWith; aesop⟩ :
    Φ ⋙ tensorWith V A ⟶ _)) _).trans ((congrArg _ e).trans (map_zero _))))
```

## `Instance 2`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 110)**

```lean
instance (priority := low) [Algebra V S] : Algebra V a.1 := .compHom _ (algebraMap V S)
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{Algebra}}\left(V, S\right)$ is available, provide an instance of $\mathord{\text{IsScalarTower}}\left(V, S, \mathord{\text{a.1}}\right)$.

$$
\mathord{\text{IsScalarTower}}\left(V, S, \mathord{\text{a.1}}\right)
$$

**Lean declaration (line 112)**

```lean
instance [Algebra V S] : IsScalarTower V S a.1
```

## `perfectAlmostCoeff`

> The functor sending a perfect S-algebra D to D ⊗ N ⊗ 𝔪, tensor products over O^♭ with 𝔪 its
> maximal ideal, regarded as an S-module.

This declaration is shown in the original Lean. Unsupported term ↟.

**Lean declaration (line 116)**

```lean
def perfectAlmostCoeff : PerfectAlg S ⥤ ModuleCat S :=
  .mk _ fun f ↦ ↟(rTensor OFlat (N ⊗[OFlat] MaxIdealFlat) f.1.1.toLinearMap)
```

## `exists_maximal_tensorPush_ne_zero`

> Let φ: b → d and a be perfect S-algebras, 0 ≠ z ∈ H^n(ℤ[h_b]/ℤ[im h_d], D ↦ a ⊗_S D ⊗ N ⊗
> 𝔪). Among maps ψ from a to perfect S-algebras keeping z non-zero, one has maximal relation
> {(f, g) : ψ(f) ∣ ψ(g)}.

**Lemma**

assuming $z$ does not equal $0$ (denoted by $\mathord{\text{hz}}$), There exists parameter $m$ such that $\mathord{\text{Maximal}}\left(\left(s \mapsto \exists\, B : \mathord{\text{PerfectAlg}}\left(S\right),\;\psi : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{B.1}},\quad \mathord{\text{tensorPush}}\left(\mathord{\text{ψ.toLinearMap}}, z\right) \ne 0 \land s = \left(\psi\left(\mathord{\cdot}\right) \mid \psi\left(\mathord{\cdot}\right)\right)\right), m\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hz}} : z \ne 0, \\
\exists\, m,\quad \mathord{\text{Maximal}}\left(\left(s \mapsto \exists\, B : \mathord{\text{PerfectAlg}}\left(S\right),\;\psi : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{B.1}},\quad \mathord{\text{tensorPush}}\left(\mathord{\text{ψ.toLinearMap}}, z\right) \ne 0 \land s = \left(\psi\left(\mathord{\cdot}\right) \mid \psi\left(\mathord{\cdot}\right)\right)\right), m\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma exists_maximal_tensorPush_ne_zero (hz : z ≠ 0) : ∃ m, Maximal (fun s ↦
  ∃ (B : PerfectAlg S) (ψ : _ →ₐ[S] B.1), tensorPush ψ.toLinearMap z ≠ 0 ∧ s = (ψ · ∣ ψ ·)) m
```

## `exists_perfect_valuationRing_factor`

> Let S be an O^♭-algebra, ψ: a → d and k: d → b maps of perfect S-algebras, k ≠ 0, each image
> totally preordered by divisibility in the target. Then kψ factors, by S-linear maps, through
> a perfect S-algebra that is a valuation domain.

**Lemma**

For any parameter of type $\mathord{\text{a.1}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{d.1}}$ $\psi$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{b.1}}$ $k$, assuming $\mathord{\text{k.toLinearMap}}$ does not equal $0$ (denoted by $q$) and For any parameter $x$, $y$, $\psi\left(x\right)$ divides $\psi\left(y\right)$ or $\psi\left(y\right)$ divides $\psi\left(x\right)$ (denoted by $T$) and For any parameter $x$, $y$, $k\left(x\right)$ divides $k\left(y\right)$ or $k\left(y\right)$ divides $k\left(x\right)$ (denoted by $T'$), There exists parameter of type $\mathord{\text{PerfectAlg}}\left(S\right)$ $V$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{S}} \mathord{\text{V.1}}$ $\alpha$ such that There exists parameter $\beta$ such that $\mathord{\text{k.comp}}\left(\psi\right).\mathord{\text{toLinearMap}}$ equals $\beta \circ \mathord{\text{ₗ}}\left(\alpha\right)$ and (There exists parameter of type $\mathord{\text{IsDomain}}\left(\mathord{\text{V.1}}\right)$ $\mathord{\text{\_}}$ such that $\mathord{\text{ValuationRing}}\left(\mathord{\text{V.1}}\right)$ holds).

$$
\begin{gathered}
\forall\, \psi : \mathord{\text{a.1}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{d.1}},\; k : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{b.1}},\; q : \mathord{\text{k.toLinearMap}} \ne 0,\; T : \forall\, x, y,\quad \psi\left(x\right) \mid \psi\left(y\right) \lor \psi\left(y\right) \mid \psi\left(x\right),\; T' : \forall\, x, y,\quad k\left(x\right) \mid k\left(y\right) \lor k\left(y\right) \mid k\left(x\right), \\
\exists\, V : \mathord{\text{PerfectAlg}}\left(S\right),\;\alpha : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{S}} \mathord{\text{V.1}},\quad \exists\, \beta,\quad \mathord{\text{k.comp}}\left(\psi\right).\mathord{\text{toLinearMap}} = \beta \circ \mathord{\text{ₗ}}\left(\alpha\right) \land \left(\exists\, \mathord{\text{\_}} : \mathord{\text{IsDomain}}\left(\mathord{\text{V.1}}\right),\quad \mathord{\text{ValuationRing}}\left(\mathord{\text{V.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma exists_perfect_valuationRing_factor {ψ : a.1 →ₐ[S] d.1} {k : _ →ₐ[S] b.1} (q :
  k.toLinearMap ≠ 0) (T : ∀ x y, ψ x ∣ ψ y ∨ ψ y ∣ ψ x) (T' : ∀ x y, k x ∣ k y ∨ k y ∣ k x) : ∃ (V :
  PerfectAlg S) (α : _ →ₗ[S] V.1),
  ∃ β, (k.comp ψ).toLinearMap = β ∘ₗ α ∧ ∃ _ : IsDomain V.1, ValuationRing V.1
```

## `tensorPush_quotient_ne_zero`

> Let π kill N, φ: b → d and a be perfect S-algebras, I an ideal of a, with I ⊂ πa or πa
> radical. A non-zero class in H^n(ℤ[h_b]/ℤ[im h_d], D ↦ a ⊗_S D ⊗ N ⊗ 𝔪) stays non-zero over
> a/I.

**Lemma**

For any parameter of type $\mathord{\text{Ideal}}\left(\mathord{\text{a.1}}\right)$ $I$, assuming For any parameter of type $N$ $x$, $\mathord{\text{pFlat}} \cdot x$ equals $0$ (denoted by $\mathord{\text{hN}}$) and $z$ does not equal $0$ (denoted by $q$) and (For any parameter $y$, if $y$ belongs to $I$, then $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{pFlat}}\right)$ divides $y$) or $\mathord{\text{IsRadical}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{a.1}}, \mathord{\text{pFlat}}\right)\right)$ holds (denoted by $\mathord{\text{hI}}$), $\mathord{\text{tensorPush}}\left(\mathord{\text{mkₐ}}\left(S, I\right).\mathord{\text{toLinearMap}}, z\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hN}} : \forall\, x : N,\quad \mathord{\text{pFlat}} \cdot x = 0,\; q : z \ne 0,\; I : \mathord{\text{Ideal}}\left(\mathord{\text{a.1}}\right),\; \mathord{\text{hI}} : \left(\forall\, y,\quad y \in I \Longrightarrow \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{pFlat}}\right) \mid y\right) \lor \mathord{\text{IsRadical}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{a.1}}, \mathord{\text{pFlat}}\right)\right), \\
\mathord{\text{tensorPush}}\left(\mathord{\text{mkₐ}}\left(S, I\right).\mathord{\text{toLinearMap}}, z\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma tensorPush_quotient_ne_zero (hN : ∀ x : N, pFlat • x = 0) (q : z ≠ 0) (I : Ideal a.1) (hI :
  (∀ y ∈ I, algebraMap _
  _ pFlat ∣ y) ∨ IsRadical (algebraMap _ a.1 pFlat)) : tensorPush (mkₐ S I).toLinearMap z ≠ 0
```

## `faithfullyFlat_descent`

> Let S be a perfect O^♭-algebra with p = 0, S → d → a maps of perfect S-algebras, a
> faithfully flat over the S-algebra V, N an O^♭-module. Then H^n(ℤ[h_S]/ℤ[im h_d], D ↦ V ⊗_S
> D ⊗ N ⊗ 𝔪) = 0.

This declaration is shown in the original Lean. Unsupported term ‹.

**Lean declaration (line 185)**

```lean
lemma faithfullyFlat_descent [PerfectRing S p] [Algebra S V] (ρ : V →ₐ[S] a.1) (F :
  ρ.FaithfullyFlat) (i : ⟨.of _ S, ‹_›⟩ ⟶ d) (k : d ⟶ a) (x :
  H (relFreeAbOfHom i) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith V V)) n) : x = 0 := by
  algebraize [ρ.1]; exact let E : PerfectAlg _ ⥤ PerfectAlg _ := lift _ (ι _ ⋙ tensorLeft a.1)
                            (perfectRing_tensor p_eq_zero_of_algebra_oFlat a)
    let η : 𝟭 _ ⟶ E := .mk fun _ ↦ ⟨ofHom TensorProduct.includeRight⟩
    let r (D : PerfectAlg S) := liftBaseChange V (assoc OFlat S S a.1 D.1 _).1
    have y {K F G x γ} β (z : whiskerRight η K = 0) (e : γ = whiskerRight η F ≫ β) : @push _ _ K F G
      γ n x = 0 := by erw [e, ← pull_id_eq_push, pull_whiskerRight, z]; simp [pull, H.map]
    (F.one_tmul_eq_zero_iff ..).1 (one_tmul_eq_zero_of_tensorPush i x (y (coeffMap (⟨fun D ↦ ↟(r D),
      fun _ _ _ ↦ hom_ext (by ext; rfl : r _ ∘ₗ _ = _ ∘ₗ r _)⟩ : E ⋙ perfectAlmostCoeff N ⋙
      tensorWith V V ⟶ perfectAlmostCoeff N ⋙ tensorWith V a.1)) (relFreeAb.hom_ext fun _ _ ↦
      relFreeAb.mk_eq_zero ⟨⟨k ≫ ⟨ofHom TensorProduct.includeLeft⟩⟩, congr(⟨⟨$(by ext)⟩⟩)⟩)
      (by ext D ⟨x⟩; exact congrArg _ (LinearMap.congr_fun (show rTensor _ _
      (Algebra.linearMap ..) = r D ∘ₗ lTensor _ _ (rTensor _ _ (mk _ _ _ 1)) by ext; simp [r]) x))))
```

## `perfectAlgAlong`

> For a map φ: b → d of perfect S-algebras, the ring d regarded as a perfect b-algebra through
> φ.

**Definition**

define $\mathord{\text{perfectAlgAlong}}$ as $\left\langle \mathord{@}\mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{φ.1.1.toAlgebra}}\right), \mathord{\text{d.2}} \right\rangle$ with values of type $\mathord{\text{PerfectAlg}}\left(\mathord{\text{b.1}}\right)$.

$$
\mathord{\text{perfectAlgAlong}} = \left\langle \mathord{@}\mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{φ.1.1.toAlgebra}}\right), \mathord{\text{d.2}} \right\rangle
$$

**Lean declaration (line 203)**

```lean
def perfectAlgAlong : PerfectAlg b.1 := ⟨@.of _ _ _ _ φ.1.1.toAlgebra, d.2⟩
```

## `isCover_of_points`

> Almost v-descent: let π kill N. If y: b → b' of perfect O^♭-algebras makes Hom(b', S^♭) →
> Hom(b, S^♭) onto for all p-adic tests S, then on perfect D, h_b and the image of h_{b'} have
> the same cohomology for D ⊗ N ⊗ 𝔪.
> 
> Known result: Almost acyclicity of the structure sheaf for the v-topology.

**Lemma**

For any parameter of type $\mathord{\text{PerfectAlg}}\left(\mathord{\text{\_}}\right)$ $b$, $b'$, parameter of type $b \longrightarrow b'$ $y$, parameter of type $\mathord{\text{IsPointwiseSurjective}}\left(\mathord{\text{PadicTest.perfectTilt.whiskerLeft}}\left(\mathord{\text{reprMap}}\left(y\right)\right)\right)$ $\mathord{\text{hy}}$, assuming For any parameter of type $N$ $x$, $\mathord{\text{pFlat}} \cdot x$ equals $0$ (denoted by $\mathord{\text{hN}}$), $\mathord{\text{IsCover}}\left(\iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{moduleCoeff}}\left(\mathord{\text{almostCoeff}}\left(N\right)\right), \mathord{\text{reprMap}}\left(y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hN}} : \forall\, x : N,\quad \mathord{\text{pFlat}} \cdot x = 0,\; b, b' : \mathord{\text{PerfectAlg}}\left(\mathord{\text{\_}}\right),\; y : b \longrightarrow b',\; \mathord{\text{hy}} : \mathord{\text{IsPointwiseSurjective}}\left(\mathord{\text{PadicTest.perfectTilt.whiskerLeft}}\left(\mathord{\text{reprMap}}\left(y\right)\right)\right), \\
\mathord{\text{IsCover}}\left(\iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{moduleCoeff}}\left(\mathord{\text{almostCoeff}}\left(N\right)\right), \mathord{\text{reprMap}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma isCover_of_points (hN : ∀ x : N, pFlat • x = 0) {b b' : PerfectAlg _} (y : b ⟶ b')
    (hy : IsPointwiseSurjective (PadicTest.perfectTilt.whiskerLeft (reprMap y))) :
  IsCover (ι _ ⋙ moduleCoeff (almostCoeff N)) (reprMap y)
```

## Lean context

```lean
noncomputable section

open RingHom hiding mk

open LinearMap hiding lTensor rTensor mk ker rTensor_tensor

open TensorProduct Ideal Quotient Function ValuationRing Module NeZero Algebra ULift IsLocalRing
  CategoryTheory Limits Functor AlgebraTensorModule ConcreteCategory ObjectProperty H Comparison Ten
  Filter Localization MonoidalCategory Flat WittVector AlgHom

open ModuleCat hiding ofHom

variable {p} [ThePrime p] {S M M' M'' V A} [CommRing S] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup M''] [CommRing V] [CommRing A] (N : Type) [AddCommGroup N] [Module OFlat N]
  [Algebra OFlat S] [Module S M] [Module S M'] [Module S M''] {a b d : PerfectAlg S} (φ :
  b ⟶ d) {C} [Category C] {K n} {Φ : C ⥤ ModuleCat S} {z :
  H K (moduleCoeff (Φ ⋙ tensorWith S M)) n} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

open WidePushout in

variable {N} {z : H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S a.1)) n}
```
