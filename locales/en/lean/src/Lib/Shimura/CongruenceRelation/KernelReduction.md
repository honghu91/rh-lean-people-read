# Mathematical notes on `KernelReduction.lean`

Source file `src/Lib/Shimura/CongruenceRelation/KernelReduction.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
> (known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Cartier's theorem; finite flat kernel is closure of its generic points. Arithmetic
> consequences of a good prime: characteristic, uniformiser, coprimality. Reduced isogeny kernels on
> one-dimensional torsion are cut by powers of one parameter.

## `cartier`

> Cartier's theorem: let V embed in an algebraically closed field K of characteristic 0, and
> Spec S, finite flat over V, be a subobject of a commutative group V-scheme stable under x −
> y + z. Then V-algebra maps S → K detect non-zero elements.

**Lemma**

For any parameter $K$, parameter $S$, parameter of type $\mathord{\text{specOver}}\left(V, S\right) \longrightarrow A$ $\iota$, parameter of type $\mathord{\text{Mono}}\left(\iota\right)$ $\mathord{\text{\_}}$, parameter $s$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(K\right)$ is available and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(K\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(V, K\right)$ is available and an instance of $\mathord{\text{FaithfulSMul}}\left(V, K\right)$ is available and $S$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(V, S\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(V, S\right)$ is available and an instance of $\mathord{\text{Flat}}\left(V, S\right)$ is available and For any parameter $T$, parameter of type $T \longrightarrow \mathord{\text{\_}}$ $x$, $y$, $z$, There exists parameter $w$ such that $w \gg \iota$ equals $x \gg \iota - y \gg \iota + z \gg \iota$ (denoted by $h$) and $s$ does not equal $0$ (denoted by $n$), There exists parameter of type $S \mathbin{\text{→ₐ}_{V}} K$ $o$ such that $o\left(s\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}.\{\text{0}\}\left(K\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\; \left[\mathord{\text{CharZero}}\left(K\right)\right],\; \left[\mathord{\text{Algebra}}\left(V, K\right)\right],\; \left[\mathord{\text{FaithfulSMul}}\left(V, K\right)\right],\; S,\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; \left[\mathord{\text{Algebra}}\left(V, S\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(V, S\right)\right],\; \left[\mathord{\text{Flat}}\left(V, S\right)\right],\; \iota : \mathord{\text{specOver}}\left(V, S\right) \longrightarrow A,\; \mathord{\text{\_}} : \mathord{\text{Mono}}\left(\iota\right),\; h : \forall\, T,\;x, y, z : T \longrightarrow \mathord{\text{\_}},\quad \exists\, w,\quad w \gg \iota = x \gg \iota - y \gg \iota + z \gg \iota,\; s,\; n : s \ne 0, \\
\exists\, o : S \mathbin{\text{→ₐ}_{V}} K,\quad o\left(s\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma cartier K [Field.{0} K] [IsAlgClosed K] [CharZero K] [Algebra V K] [FaithfulSMul V K] {S}
  [CommRing S] [Algebra V S] [Module.Finite V S] [Flat V S] {ι : specOver V S ⟶ A} (_ : Mono ι)
  (h : ∀ {T} (x y z : T ⟶ _), ∃ w, w ≫ ι = x ≫ ι - y ≫ ι + z ≫ ι) {s} (n : s ≠ 0) :
  ∃ o : S →ₐ[V] K, o s ≠ 0
```

## `ker_factors_of_points`

> Let V be a valuation ring with fraction field ℂ, ψ: A → B a finite flat homomorphism over V,
> B separated. If r: A → Y maps every torsion ℂ-point of ker ψ into a closed subscheme Z, it
> maps every T-point of ker ψ into Z.

**Lemma**

For any parameter of type $A \longrightarrow B$ $\psi$, parameter $Y$, $Z$, $j$, parameter $r$, parameter $T$, parameter of type $T \longrightarrow A$ $z$, assuming an instance of $\mathord{\text{ValuativeArc}}\left(V\right)$ is available and an instance of $\mathord{\text{IsSeparated}}\left(\mathord{\text{B.hom}}\right)$ is available and an instance of $\mathord{\text{IsAdditive}}\left(\psi\right)$ is available and an instance of $\mathord{\text{IsFinite}}\left(\mathord{\text{ψ.1}}\right)$ is available and an instance of $\mathord{\text{Flat}}\left(\mathord{\text{ψ.1}}\right)$ is available and an instance of $\mathord{@}\mathord{\text{IsClosedImmersion}}\left(Z, Y, j\right)$ is available and For any parameter of type $\mathord{\text{specOver}}\left(V, \mathbb{C}\right) \longrightarrow A$ $s$, if $\mathord{\text{IsOfFinAddOrder}}\left(s\right)$ holds and $s \gg \psi$ equals $0$, then There exists parameter $l$ such that $l \gg j$ equals $\mathord{\text{s.1}} \gg r$ (denoted by $\mathord{\text{hr}}$) and $z \gg \psi$ equals $0$ (denoted by $o$), There exists parameter $l$ such that $l \gg j$ equals $\mathord{\text{z.1}} \gg r$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ValuativeArc}}\left(V\right)\right],\; \left[\mathord{\text{IsSeparated}}\left(\mathord{\text{B.hom}}\right)\right],\; \psi : A \longrightarrow B,\; \left[\mathord{\text{IsAdditive}}\left(\psi\right)\right],\; \left[\mathord{\text{IsFinite}}\left(\mathord{\text{ψ.1}}\right)\right],\; \left[\mathord{\text{Flat}}\left(\mathord{\text{ψ.1}}\right)\right],\; Y, Z, j,\; \left[\mathord{@}\mathord{\text{IsClosedImmersion}}\left(Z, Y, j\right)\right],\; r,\; \mathord{\text{hr}} : \forall\, s : \mathord{\text{specOver}}\left(V, \mathbb{C}\right) \longrightarrow A,\quad \mathord{\text{IsOfFinAddOrder}}\left(s\right) \Longrightarrow s \gg \psi = 0 \Longrightarrow \left(\exists\, l,\quad l \gg j = \mathord{\text{s.1}} \gg r\right),\; T,\; z : T \longrightarrow A,\; o : z \gg \psi = 0, \\
\exists\, l,\quad l \gg j = \mathord{\text{z.1}} \gg r
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma ker_factors_of_points [ValuativeArc V] [IsSeparated B.hom] (ψ : A ⟶ B) [IsAdditive ψ]
  [IsFinite ψ.1] [Flat ψ.1] {Y Z j} [@IsClosedImmersion Z Y j] r (hr : ∀ s : specOver V ℂ ⟶ A,
  IsOfFinAddOrder s → s ≫ ψ = 0 → ∃ l, l ≫ j = s.1 ≫ r) ⦃T⦄ (z : T ⟶ A) (o : z ≫ ψ = 0) : ∃ l,
  l ≫ j = z.1 ≫ r
```

## `isGoodAt_ker_spec`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 59)**

```lean
lemma isGoodAt_ker_spec {E} [Field E] [CMBase E] {D : PEL E} {k} [Field k] {ρ : _ →+* k} (h :
  D.IsGoodAt (ker ρ)) : Fact (ringChar k).Prime ∧ (ker ρ ≠ ⊥ ∧ ∃ c, ρ c = 0 ∧ c ≠ 0 ∧ ∃ t,
  t - 1 ∈ ker ρ ∧ t • ker ρ ≤ Ideal.span {c}) ∧ ∃ b : ℤ, ρ (D.β - b) = 0 ∧
  IsCoprime (D.β - b) (Star.star D.β - b) ∧ Ideal.span {D.𝔑} ⊔ ker ρ * Ideal.span {↑(ringChar k),
  Star.star D.β - b} = ⊤ := .imp_right (.imp_left fun h ↦ ⟨h, (IsDedekindDomain.exists_sup_span_eq
  (ker ρ).smul_le_right (mul_ne_zero h h)).imp fun _ e ↦ ⟨e.le (Ideal.mem_sup_right (by simp)),
  fun _ ↦ by simp_all [ker_ne_top], Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
  .of_finite le_rfl (by order)⟩⟩) (by grind [PEL.IsGoodAt, Fact, ringChar_of_prime_eq_zero,
  mem_ker, map_natCast, Ideal.mem_bot, Nat.cast_eq_zero, Nat.not_prime_zero])
```

## `placeTorsion`

> For an object x over a field k and a k-algebra C, the O_E-module of C-points of its abelian
> scheme killed by the kernel of O_E → k.

**Abbreviation**

define $\mathord{\text{placeTorsion}}$ as $\mathord{\text{torsionBySet}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{specOver}}\left(k, C\right) \longrightarrow \mathord{\text{x.groupScheme}}, \mathord{\text{ker}}\left(\mathord{\text{x.baseHom}}\right)\right)$.

$$
\mathord{\text{placeTorsion}} = \mathord{\text{torsionBySet}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{specOver}}\left(k, C\right) \longrightarrow \mathord{\text{x.groupScheme}}, \mathord{\text{ker}}\left(\mathord{\text{x.baseHom}}\right)\right)
$$

**Lean declaration (line 77)**

```lean
noncomputable abbrev placeTorsion :=
  torsionBySet (𝓞 E) (specOver k C ⟶ x.groupScheme) (ker x.baseHom)
```

## `placeTorsionMap`

> For a k-algebra map G: C → C', the induced O_E-linear map from C-points to C'-points of the
> abelian scheme killed by the kernel of O_E → k.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 82)**

```lean
noncomputable def placeTorsionMap : placeTorsion x C →ₗ[𝓞 E] placeTorsion x C' :=
  ⟨⟨fun ⟨y, _⟩ ↦ ⟨specOver.map G ≫ y, by simp_all [← ModuleObj.comp_smul]⟩, by simp⟩, by simp⟩
```

## `placeTorsionMap_comp`

**Lemma**

For any parameter $C''$, parameter $\psi$, parameter of type $\mathord{\text{placeTorsion}}\left(x, C''\right)$ $y$, assuming $C''$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, C''\right)$ is available, $\mathord{\text{placeTorsionMap}}\left(\mathord{\text{G.comp}}\left(\psi\right), y\right)$ equals $\mathord{\text{placeTorsionMap}}\left(G, \mathord{\text{placeTorsionMap}}\left(\psi, y\right)\right)$.

$$
\begin{gathered}
\forall\, C'',\; \left[\mathord{\text{CommRing}}\left(C''\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, C''\right)\right],\; \psi,\; y : \mathord{\text{placeTorsion}}\left(x, C''\right), \\
\mathord{\text{placeTorsionMap}}\left(\mathord{\text{G.comp}}\left(\psi\right), y\right) = \mathord{\text{placeTorsionMap}}\left(G, \mathord{\text{placeTorsionMap}}\left(\psi, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
@[simp] lemma placeTorsionMap_comp {C''} [CommRing C''] [Algebra k C''] ψ (y : placeTorsion x C'') :
    placeTorsionMap (G.comp ψ) y = placeTorsionMap G (placeTorsionMap ψ y)
```

## `ker_factors_of_torsionPoint`

> Let y be a full object over a valuation subring V of ℂ and ψ an isogeny from A_y to an
> abelian scheme. If r: A_y → Y maps every torsion section of the full structure killed by ψ
> into a closed subscheme Z, then it maps every point of ker ψ into Z.

**Lemma**

For any parameter $B$, parameter of type $\mathord{\text{y.groupScheme}} \longrightarrow B$ $\psi$, parameter $Y$, $Z$, $j$, parameter of type $\mathord{\text{y.groupScheme}} \longrightarrow Y$ $r$, assuming an instance of $\mathord{\text{IsAbelianScheme}}\left(B\right)$ is available and an instance of $\mathord{\text{IsIsogeny}}\left(\psi\right)$ is available and an instance of $\mathord{@}\mathord{\text{IsClosedImmersion}}\left(Z, \mathord{\text{\_}}, j\right)$ is available and For any parameter $s$, if $\mathord{\text{e.torsionPoint}}\left(s\right) \gg \psi$ equals $0$, then There exists parameter $l$ such that $l \gg j$ equals $\left(\mathord{\text{e.torsionPoint}}\left(s\right) \gg r\right).\mathord{\text{left}}$ (denoted by $\mathord{\text{hr}}$), For any parameter $T$, parameter of type $T \longrightarrow \mathord{\text{y.groupScheme}}$ $z$, if $z \gg \psi$ equals $0$, then There exists parameter $l$ such that $l \gg j$ equals $\left(z \gg r\right).\mathord{\text{left}}$.

$$
\begin{gathered}
\forall\, B,\; \left[\mathord{\text{IsAbelianScheme}}\left(B\right)\right],\; \psi : \mathord{\text{y.groupScheme}} \longrightarrow B,\; \left[\mathord{\text{IsIsogeny}}\left(\psi\right)\right],\; Y, Z, j,\; r : \mathord{\text{y.groupScheme}} \longrightarrow Y,\; \left[\mathord{@}\mathord{\text{IsClosedImmersion}}\left(Z, \mathord{\text{\_}}, j\right)\right],\; \mathord{\text{hr}} : \forall\, s,\quad \mathord{\text{e.torsionPoint}}\left(s\right) \gg \psi = 0 \Longrightarrow \left(\exists\, l,\quad l \gg j = \left(\mathord{\text{e.torsionPoint}}\left(s\right) \gg r\right).\mathord{\text{left}}\right), \\
\forall\, T,\; z : T \longrightarrow \mathord{\text{y.groupScheme}}, \\
z \gg \psi = 0\;\Longrightarrow \\
\exists\, l,\quad l \gg j = \left(z \gg r\right).\mathord{\text{left}}
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma ker_factors_of_torsionPoint {B} [IsAbelianScheme B] (ψ : y.groupScheme ⟶ B) [IsIsogeny ψ]
  {Y Z j} (r : y.groupScheme ⟶ Y) [@IsClosedImmersion Z _ j] (hr : ∀ s, e.torsionPoint s ≫ ψ = 0 →
  ∃ l, l ≫ j = (e.torsionPoint s ≫ r).left) : ∀ ⦃T⦄ (z : T ⟶ y.groupScheme), z ≫ ψ = 0 → ∃ l,
  l ≫ j = (z ≫ r).left
```

## `exists_lie_line`

> Let x be an object over a local ring R, and ρ: O_E → R → k kill β − b. The tangent vectors
> at 0 of A_x over k contain a line on which O_E acts through ρ, and β̄ − b maps all tangent
> vectors into it.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 112)**

```lean
lemma exists_lie_line {R} [CommRing R] [IsLocalRing R] [Algebra R k] (x : ThetaObject X _) {ρ} (hρ :
    ρ = (algebraMap R k).comp x.baseHom) {b : ℤ} (hb :
  ρ (D.β - b) = 0) : let r := specOver.map (fstHom R k k)
  ∃ Z : k →+ (_ ⟶ x.groupScheme), Z 1 ≠ 0 ∧ (∀ m, r ≫ Z m = 0) ∧ (∀ a m, a • Z m = Z (ρ a * m)) ∧
    (∀ m, specOver.map ((TrivSqZeroExt.map (m • .id)).restrictScalars R) ≫ Z 1 = Z m) ∧ ∀ v,
    r ≫ v = 0 → ∃ m,
    (star D.β - b) • v = Z m := (X.signature b x).rec fun V ⟨z, m, ⟨J, M⟩, Y, ξ, l, u, E₁, E₂⟩ ↦ by
  intro r
  let p := x.isGroupBaseChange.pointEquiv (T := specOver R k[ε])
  have T {v} : IsInfinitesimal (ofHom (fstHom k k k).1) (p v) ↔ r ≫ v = 0 := .trans
    (x.isGroupBaseChange.pointEquiv.map_eq_zero_iff : _ ↔ IsInfinitesimal _ v)
    (eq_zero_iff_factors_zero_section.trans (.symm eq_zero_iff_factors_zero_section))
  let ⟨i, M⟩ := (M (φ := ofHom (algebraMap R k[ε])) rfl).imp_right (@· _ _ isSqZeroExt_fstHom)
  choose Z N e Q using by simpa [↓T, ExistsUnique, funext_iff, and_assoc] using fun a ↦
    p.bijective.existsUnique_iff.1 (J.existsUnique_tangentCoords_eq i isSqZeroExt_fstHom
    (Y · • inr a) (by simp))
  use .mk' Z fun a c ↦ by rw [← Q] <;> simp [*, ↓T],
    ne_of_apply_ne ((tangentCoords z · l) ∘ p) (by simp [e, u]), N, fun c a ↦ by
    apply Q; simp [*]
    simpa [*, -Q, ↓T, smul_smul, sum_smul, map_smul, mul_comm (Y _)] using! (congr($(E₁
      c) · • a)), fun a ↦ Q _ _ ((map_comp_assoc ..).trans (by convert N 1 <;> ext <;> simp))
    (by erw [J.tangentCoords_comp i (T.2 (N 1)) ((Over.map x).map (specOver.map _)) rfl]; simp [e]),
    fun v h ↦ ⟨∑ j, ξ j • snd (tangentCoords z (p v) j), by apply Q <;> simp [M, h, ↓T, map_smul,
    apply_ite, smul_sum, by simpa using J.map_tangentCoords_eq_zero i (T.2 h),
    eq_add_of_sub_eq E₂, by simpa [hρ, ThetaObject.baseHom] using hb]⟩
```

## `exists_ker_parameter`

> Let y be full over V, reducing along V → k above a prime w ∋ β − b with β − b coprime to β̄
> − b, and z a (β − b)^M-torsion point over a local k-algebra B with k-point π. One τ in ker π
> serves all isogenies ψ from A_y to abelian schemes, injective families c of w-torsion
> sections and ring maps G: B → B', with e the number of c_i through π(z): if υu = z, υ times
> each torsion section in ker ψ is a c_i, and ψ(u) vanishes along G, then G(τ)^e = 0; if all
> c_i lie in ker ψ and G(τ)^e = 0, then ψ(z) vanishes along G.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 147)**

```lean
lemma exists_ker_parameter {b : ℤ} (hb : x.baseHom (D.β - b) = 0) (co : IsCoprime (D.β - b) (star
  D.β - b)) M {B} [CommRing B] [IsLocalRing B] [Algebra k B] (z : _ ⟶ y.groupScheme) (hz : (D.β -
  b) ^ M • z = 0) (π : B →ₐ[k] k) : ∃ τ, π τ = 0 ∧ ∀ ⦃A⦄ [IsAbelianScheme A] (ψ : y.groupScheme ⟶ A)
  [IsIsogeny ψ] ⦃C : Type⦄ (c : C ↪ torsionBySet (𝓞 E) _ (ker x.baseHom)) ⦃B'⦄ [CommRing B']
    (G : B →+* B') ⦃s :
  Spec ⟨B'⟩ ⟶ _⦄ (a : Over.mk s ⟶ (Over.map (specMap φ)).obj (specOver k B)),
    a.1 = specMap G → let t := G τ ^ Nat.card {s // toUnit _ ≫
    e.torsionPoint (c s).1 = (Over.map (specMap φ)).map (specOver.map π) ≫ z}; (∀ (υ : 𝓞 E) u,
    υ • u = z → (∀ s, e.torsionPoint s ≫ ψ = 0 → ∃ i, (c i).1 = υ • s) → (a ≫ u) ≫ ψ = 0 → t = 0) ∧
    ((∀ s, e.torsionPoint (c s).1 ≫ ψ = 0) → t = 0 → a ≫ z ≫ ψ = 0) := by
  algebraize [φ]; obtain ⟨F, ⟨Z, -, -, _, hs, H⟩, r, c, hc⟩ := y.finite_flat_surjective_smul
    (pow_ne_zero M.succ (co.ne_zero_or_ne_zero.rec _root_.id (by aesop))),
    exists_lie_line y ho.baseHom_eq_comp hb, co.pow_left (m := M.succ)
  choose S ι _ _ _ h₀ hι using exists_finite_kernel_ring F.2
  obtain ⟨⟨z', rfl⟩, _⟩ := hι z (by simp [mul_smul, *]), @free_of_flat_of_isLocalRing V S
  obtain ⟨γ, W, w⟩ := by simpa [Spec.map_surjective.exists] using homMk_surjective z'
  let o : S →ₐ[V] k := ⟨.comp π γ.hom, by simp [W, algebraMap_toAlgebra]⟩
  let p := specOver.map ((inlAlgHom V k k).comp o) ≫ ι
  have f T (v : T ⟶ _) := by simpa [-OverMorphism.ext_iff] using v ≫= h₀
  choose v₀ hu using specOver.map_bijective.2.exists.1 (hι (Z 1 + p) (by simp [p, *]))
  choose T K using forall_imp_iff_exists_imp.1 (@_root_.id (∀ T, (v₀ T).snd = 0))
  let τ := algebraMap k _ (o T) - γ T
  use τ, by simp +zetaDelta, fun A _ ψ _ C κ _ _ G s a ha ↦ ?_
  choose x Y using fun s ↦ by simpa using specOver.map_bijective.2.exists.1 (hι
    (toUnit (specOver V V) ≫ e.torsionPoint (κ s)) ((κ s).rec (by simp_all)))
  have hi : x.Injective := fun s t h ↦ κ.2 (Subtype.ext (e.injective (by simp [← Y, h])))
  let ϖ j a := algebraMap V S (x j a) - a
  have U a h := ((IsLocalHom.of_surjective π (⟨_, π.2 ·⟩)).1 (γ a) h).map G; let χ := G.comp γ.hom
  obtain ⟨⟨_, -, hJ⟩, _⟩ := exists_ideal_le_ker_iff_factors ζ[A].1 (ι ≫ ψ).1,
    Finite.of_injective x hi, @IsClosedImmersion.spec_of_quotient_mk ⟨S⟩
  use fun υ u hz C' h ↦ ?_, ?_ <;> simp [← Y, w, ha, ↓eq_zero_iff_factors_zero_section]
  · choose c f using fun j ↦ show ∃ a, χ (ϖ j a) ∣ if ∀ a, φ (x j a) = o a then G τ else 1
      by split; exacts [⟨T, by simp +zetaDelta [*]⟩, (not_forall.1 ‹_›).imp fun _ _ ↦
      (U _ (by simpa [ϖ, W])).dvd]
    simpa [prod_ite, Fintype.card_subtype, ← map_prod, show χ (∏ j, ϖ j (c j)) = 0 from
      le_ker_iff_factors.2 ((ker_factors_of_torsionPoint e ψ (υ • 𝟙 _) (C' · · |>.rec fun i g ↦
      ((le_ker_iff_factors (γ := x i)).1 (by simp [prod_eq_zero (mem_univ i), ϖ])).imp (by simp_all
      [← assoc, map_smul])) _ h).imp fun _ h ↦ (cancel_mono ι.1).1 (by simpa [w, ha, hz, χ] using
      h)) (Submodule.mem_span_singleton_self _)] using! univ.prod_dvd_prod_of_dvd _ _ (fun _ ↦ f ·)
  refine fun hC h0 ↦ (hJ χ).1 fun a ha ↦ zero_dvd_iff.1 (h0 ▸ univ.induction_on (motive := fun s ↦
    ∀ a, (∀ j ∈ s, x j.1 a = 0) → _ ^ #s ∣ χ a) (by simp) (fun j s n ih a h ↦ ?_) a
    fun j _ ↦ by exact (hJ _).2 (hC j) ha)
  choose ρ H u using by simpa [mem_colon, Ideal.mem_span_singleton] using
    (exists_mem_colon_of_tangent
    (o := o) (I := .span {ϖ j T}) (AlgHom.ext j.2) (by simp [ϖ]) fun v l n ↦ by
    choose a h using H (c • (specOver.map v ≫ ι - p)) (by simp [p, l])
    rw [← hs, smul_smul, mul_comm, eq_sub_of_add_eq' hc, ← add_left_inj, ← comp_add, ← hu] at h
    simp [by simpa [mul_smul, smul_sub, f, p, sub_add] using h, ϖ] at n ⊢
    tauto)
  choose b e using H a (by simp [h])
  erw [← (U ρ (by simpa)).dvd_mul_left, ← χ.map_mul, e]
  simpa [n] using mul_dvd_mul (by simp +zetaDelta [j.2, W]) (ih b fun i f ↦ by_contra
    fun hc ↦ n (j.ext (hi (by ext c; simpa [ϖ, h, f, hc, ne_zero_of_map (i.2 _ ▸ u)]
    using (map_dvd (x i) (e ▸ mul_dvd_mul_right (H (ϖ j c) (by simp [ϖ])) b)))) ▸ f :))
```

## `exists_param_pow_card_eq_zero`

> Let x over k reduce a full y, w = ker(O_E → k) good, T = (E/O_E)ⁿ[w]. Some non-zero t in T
> reduces to 0. For some additive ν: T → A_x[w](k), each z in A_x[w](B), B local, π: B → k,
> has τ in ker π with τ^{#ν⁻¹(πz)} = 0 and, if πz = 0, z ≡ 0 mod τ.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 207)**

```lean
lemma exists_param_pow_card_eq_zero : let T := torsionBySet (𝓞 E) _ (ker x.baseHom); ∃ ν :
    T →+ placeTorsion x k, (∃ t ∈ T, t ≠ 0 ∧ toUnit (Over.map (specMap φ) (specOver k k)) ≫
    e.torsionPoint t = 0) ∧ ∀ B [CommRing B] [IsLocalRing B] [Algebra k B] z (π : B →ₐ[k] k), ∃ τ,
    π τ = 0 ∧ τ ^ Nat.card {s // ν s = placeTorsionMap π z} = 0 ∧ (placeTorsionMap π z = 0 →
    ∀ C [CommRing C] [Algebra k C] (G : B →ₐ[k] C), G τ = 0 → placeTorsionMap G z = 0) := by
  obtain ⟨⟨-, ⟨-, c, hc, h0, t, ht, H⟩, b, hb, ⟨co⟩⟩, hp⟩ :=
    isGoodAt_ker_spec hw, ho.isGroupBaseChange
  obtain ⟨⟨Z, o, u, ⟨⟩⟩⟩ := exists_lie_line x rfl hb, y.finite_flat_surjective_smul h0
  use .mk' (fun ⟨s, h⟩ ↦ ⟨hp.pointEquiv.2 (toUnit _ ≫ e.torsionPoint s), by simp; simp_all
    [← ModuleObj.comp_smul]⟩) ?_ <;> simp [placeTorsionMap, hp.pointEquiv.symm_apply_eq]
  refine (iff_and_self.2 fun K ↦ o.imp_symm fun H ↦ (K _ (Z 1) (by simp_all) (fstHom ..)).rec
    fun τ ⟨_, h, K⟩ ↦ by simpa using K (u 1) _ (.id ..) (by rwa [u, Nat.card_eq_one_iff_exists.2
    ⟨⟨0, by simp⟩, by simpa [not_imp_not] using H⟩, pow_one] at h)).1 fun B _ _ _ z hz π ↦ ?_
  peel exists_ker_parameter e ho hb co 1 (hp.pointEquiv z) (by simp [*]) π with τ _ K
  use (K (c • 𝟙 _) (.refl _) (.id _) (𝟙 _) (by simp)).1 t (hp.pointEquiv z)
    (by simpa [sub_smul] using hz _ ht) (fun s hs ↦ by simpa [mul_smul] using ((Ideal.torsionOf _ _
    s).span_singleton_le_iff_mem.2 (e.injective (by simpa [map_smul] using hs)) <|
    H ⟨·, ·, mul_comm ..⟩)) (by simp [*]), fun h _ _ _ G g ↦
    hp.pointEquiv.map_eq_zero_iff.1 ((K (𝟙 _) (.punit 0) G ((Over.map _).map (specOver.map G))
    rfl).2 (by simp) (by simp [← hp.2.map_zero, IsGroupBaseChange.pointEquiv, ← h, g]))
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry TrivSqZeroExt DualNumber Algebra TensorProduct specOver Over
  Module

attribute [-simp] TensorProduct.algebraMap_apply

attribute [local simp] lift_apply_apply algebraMap_eq_inl' map_comp_assoc Commute.all

variable {V} [CommRing V] {A B : Over (Spec ⟨V⟩)} [AddObj A] [AddObj B]

open Ideal CharP RingHom Pointwise CartesianMonoidalCategory NumberField Category Submodule
  CommRingCat Finset AddMonObj Fint Matrix

variable {E} [Field E] [CMBase E] {D : PEL E} {V : ValuationSubring ℂ} {k} [Field k] {φ : V →+* k}
  {Z τ} {X : ThetaFamily D Z τ} {x : ThetaObject X _} (hw : D.IsGoodAt (ker x.baseHom)) {y :
  ThetaObject X _} (e : y.FullStructure) (ho : x.IsPullbackAlong (specMap φ) y) {C C'} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

variable (x C) in

attribute [local simp ←] Spec.map_comp Spec.map_comp_assoc map_smul Algebra.smul_def

attribute [local simp] algebraMap_eq_inl' cancel_mono Spec.map_inj CommRingCat.hom_ext_iff
  RingHom.ext_iff TrivSqZeroExt.ext_iff entrywise fst_sum snd_sum sub_eq_zero_of_eq vecMulVec
  Function.Embedding.punit specMap

include ho

attribute [local simp] OverMorphism.ext_iff sub_smul pow_succ' specOver.map in

include hw
```
