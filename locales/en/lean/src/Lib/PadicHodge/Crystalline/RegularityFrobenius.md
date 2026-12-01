# Mathematical notes on `RegularityFrobenius.lean`

Source file `src/Lib/PadicHodge/Crystalline/RegularityFrobenius.lean`

Declarations identified: 24.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Known result: Potentially crystalline representations, Hodge–Tate weights and the Weil–Deligne
> Frobenius. The file uses abstract modules over any p-adic coefficient ring, takes Colmez's B_max as
> period ring, and defines crystalline by the condition that the invariants span. Polynomials killing
> one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
> Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
> potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
> Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.
> 
> This file: Admissibility under subobjects, tensors, duals; the linear Weil–Deligne Frobenius and
> killing polynomials.

## `eventually_tensorAction_eq`

**Lemma**

For any parameter of type $\iota \to \mathord{\text{\_}}$ $x$, parameter $a$, assuming For any parameter $i$, $x\left(i\right)$ belongs to $\mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)$ (denoted by $\mathord{\text{hx}}$), For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $F$, $\mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), \mathord{\text{linearCombination}}\left(\mathord{\text{Bcris}}, x, a\right)\right)$ equals $\mathord{\text{linearCombination}}\left(\mathord{\text{\_}}, x, \mathord{\text{toGp}}\left(g\right) \cdot a\right)$.

$$
\begin{gathered}
\forall\, x : \iota \to \mathord{\text{\_}},\; \mathord{\text{hx}} : \forall\, i,\quad x\left(i\right) \in \mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right),\; a, \\
\forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, F, \\
\mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), \mathord{\text{linearCombination}}\left(\mathord{\text{Bcris}}, x, a\right)\right) = \mathord{\text{linearCombination}}\left(\mathord{\text{\_}}, x, \mathord{\text{toGp}}\left(g\right) \cdot a\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma eventually_tensorAction_eq {x : ι → _} (hx : ∀ i, x i ∈ fixedPeriods ρ Bcris F) a : ∀ᶠ g in F,
  tensorAction _ (toGp
  g) (ρ g) (linearCombination Bcris x a) = linearCombination _ x (toGp g • a)
```

## `coefEnd_tmul`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 33)**

```lean
@[simp] lemma coefEnd_tmul a b x : coefEnd R T a (b ⊗ₜ x) = b ⊗ₜ (a • x) := rfl
```

## `map_eq_zero_of_roots`

> Let K be algebraically closed of characteristic 0 and φ: K[X] → A a ring homomorphism with
> φ(X)^n = 1 for some n > 0. If φ(Q) = 0, then φ(P) = 0 for every P vanishing at all roots of
> Q.

**Lemma**

For any parameter $K$, $A$, parameter of type $K\left[X\right] \mathbin{\text{→+*}} A$ $\varphi$, parameter $P$, $Q$, assuming $K$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(K\right)$ is available and $A$ is a ring, if (There exists parameter $n$ such that $n$ is greater than $0$ and $\varphi\left(X\right)^{n}$ equals $1$) and $\varphi\left(Q\right)$ equals $0$ and (For any parameter $x$, if $\mathord{\text{Q.IsRoot}}\left(x\right)$ holds, then $\mathord{\text{P.IsRoot}}\left(x\right)$ holds), then $\varphi\left(P\right)$ equals $0$.

$$
\begin{gathered}
\forall\, K, A,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\; \left[\mathord{\text{CharZero}}\left(K\right)\right],\; \left[\mathord{\text{Ring}}\left(A\right)\right],\; \varphi : K\left[X\right] \mathbin{\text{→+*}} A,\; P, Q, \\
\left(\exists\, n,\quad n > 0 \land \varphi\left(X\right)^{n} = 1\right)\;\Longrightarrow \\
\varphi\left(Q\right) = 0\;\Longrightarrow \\
\left(\forall\, x,\quad \mathord{\text{Q.IsRoot}}\left(x\right) \Longrightarrow \mathord{\text{P.IsRoot}}\left(x\right)\right)\;\Longrightarrow \\
\varphi\left(P\right) = 0
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma map_eq_zero_of_roots {K A} [Field K] [IsAlgClosed K] [CharZero K] [Ring A] (φ : K[X] →+* A) {P
  Q} : (∃ n > 0, φ X ^ n = 1) → φ Q = 0 → (∀ x, Q.IsRoot x → P.IsRoot x) → φ P = 0
```

## `IsWeilPair.inv`

**Lemma**

if $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ holds, then $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s^{-1}\right), 0\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)\;\Longrightarrow \\
\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s^{-1}\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma IsWeilPair.inv : IsWeilPair (toGp s) 0 → IsWeilPair (toGp s⁻¹) 0
```

## `exists_retraction`

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{Bcris}}}} \mathord{\text{\_}}$ $\Psi$ such that $\mathord{\text{LeftInverse}}\left(\Psi, x, i \mapsto f\left(i\right).\mathord{\text{baseChange}}\left(\mathord{\text{Bcris}}, x\right)\right)$ holds.

$$
\exists\, \Psi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{Bcris}}}} \mathord{\text{\_}},\quad \mathord{\text{LeftInverse}}\left(\Psi, x, i \mapsto f\left(i\right).\mathord{\text{baseChange}}\left(\mathord{\text{Bcris}}, x\right)\right)
$$

**Lean declaration (line 48)**

```lean
lemma exists_retraction : ∃ Ψ : _ →ₗ[Bcris] _, LeftInverse Ψ fun x i ↦ (f i).baseChange Bcris x
```

## `fontaine_regularity`

> Fontaine's regularity: let j have open image and every set of F contain the preimage of a
> neighbourhood of 1. If b ≠ 0 in B, w ∈ B^(ι) and b·gw = (gb)·w along F, then w = b·a with a
> ∈ B^(ι) fixed along F.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 61)**

```lean
lemma fontaine_regularity (w : ι →₀ Bcris) (n : b ≠ 0) (h : ∀ᶠ g in F, b • toGp g • w = (toGp g •
  b) • w) : ∃ a, w = b • a ∧ ∀ᶠ g in F, toGp g • a = a := ((range_mapRange _ (mul_zero b)).ge
  fun i ↦ .imp (by tauto) (let ⟨_, m, _,
    e⟩ := exists_witt_ratio n (nhds_one_le_map_nearOne Γ (hF (h.mono fun _ k ↦ congr($k i))))
  ((BPlus.isUnit_p.pow m).map (algebraMap ..)).dvd_mul_left.1 (by simp [e]))).imp
  (by rintro a rfl; simp_all [Finsupp.ext_iff, mul_left_comm b, smul_eq_zero_iff_eq])
```

## `le_of_fixed_mem_of_saturated`

> Elimination. Let j have open image, F be coarser than 'near 1', and W ⊂ B^(ι) a saturated
> submodule, each v in W having j(g)v in W for F-almost all g. Then the vectors of W fixed by
> F-almost all g span W.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 71)**

```lean
lemma le_of_fixed_mem_of_saturated {W W' : Submodule Bcris (ι →₀ Bcris)} (hs : ∀ b ≠ (0 : Bcris),
  ∀ w, b • w ∈ W → w ∈ W) (hW : ∀ v ∈ W, ∀ᶠ g in F, toGp g • v ∈ W) (H : ∀ w ∈ W, (∀ᶠ g in F,
  toGp g • w = w) → w ∈ W') : W ≤ W' := le_of_echelon 1 fun v hv n h ↦ (ne_iff.1 n).rec fun k n ↦
  (fontaine_regularity hF v n ((hW v hv).mono fun _ ↦ (h _ · (by aesop) k))).imp
  (by simp; grind [Finsupp.smul_apply, smul_eq_mul, left_eq_mul₀, mul_eq_zero])
```

## `IsAdmissible.exists_basis`

> Let j have open image and every set of F contain the preimage of a neighbourhood of 1. If
> the elements of B⊗T fixed by F-almost all g span B⊗T over B = `Bcris`, then B⊗T has a
> B-basis of such elements.

**Lemma**

For any parameter of type $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ $h$, There exists parameter of type $\mathord{\text{Set}}\left(\mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)\right)$ $s$ such that There exists parameter of type $\mathord{\text{Basis}}\left(s, \mathord{\text{Bcris}}, \mathord{\text{\_}}\right)$ $v$ such that For any parameter $i$, $v\left(i\right)$ belongs to $\mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsAdmissible}}\left(\rho, F\right), \\
\exists\, s : \mathord{\text{Set}}\left(\mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)\right),\quad \exists\, v : \mathord{\text{Basis}}\left(s, \mathord{\text{Bcris}}, \mathord{\text{\_}}\right),\quad \forall\, i,\quad v\left(i\right) \in \mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{Bcris}}, F\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma IsAdmissible.exists_basis (h : IsAdmissible ρ F) : ∃ s : Set (fixedPeriods ρ Bcris F), ∃ v :
  Basis s Bcris _, ∀ i, v i ∈ fixedPeriods ρ Bcris F
```

## `IsAdmissible.of_retraction`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 91)**

```lean
lemma IsAdmissible.of_retraction (Φ : ∀ i, _ →ₗ[Bcris] Bcris ⊗ S i) (H : ∀ i, ∀ᶠ g in F, ∀ x,
  Φ i (tensorAction Bcris (toGp g) (ρ' g) x) = tensorAction _ (toGp g) (τ i g) (Φ i x)) (Ψ :
  _ →ₗ[Bcris] _) (e : LeftInverse Ψ (pi Φ)) : IsAdmissible ρ' F := by
  choose s v hv using (hA · |>.exists_basis hF)
  let Θ := (Pi.basis v).1.1 ∘ₗ pi Φ; have I : Injective Θ := by simp [Θ, e.injective]
  have E x : ∀ᶠ g in F, Θ (tensorAction _ (toGp g) (ρ' g) x) = toGp g • Θ x := .mono (.all fun i ↦
    (H i).and (eventually_tensorAction_eq (hv i) ((v i).1 (Φ i x)))) (by aesop)
  exact top_unique ((gciMapComap I).l_le_l_iff.1 (le_of_fixed_mem_of_saturated hF
    (by simp_all [Θ, range_comp, range_eq_ker_of_leftInverse e]) (by simp; peel E; bound)
    fun _ ⟨y, h⟩ k ↦ ⟨y, subset_span ((E y).mp (k.mono (by lia))), h.2⟩))
```

## `IsAdmissible.of_jointly_injective`

> Let every set of the filter F contain the j-preimage of a neighbourhood of 1. If finitely
> many jointly injective Z_p-linear f_i: T' → S_i are equivariant along F, and elements fixed
> along F span each B⊗S_i, they span B⊗T'.

**Lemma**

$\mathord{\text{IsAdmissible}}\left(\mathord{\text{ρ'}}, F\right)$ holds.

$$
\mathord{\text{IsAdmissible}}\left(\mathord{\text{ρ'}}, F\right)
$$

**Lean declaration (line 107)**

```lean
lemma IsAdmissible.of_jointly_injective : IsAdmissible ρ' F
```

## `IsWeilPair.smul_eq_of_fixed_nearOne`

> Let j have open image and let (j(s), m) be a Weil pair. If b in B is fixed by j(g) for all g
> near 1, then φ^m j(s) fixes b.

**Lemma**

assuming For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, $\mathord{\text{toGp}}\left(g\right) \cdot b$ equals $b$ (denoted by $h$), $\left(\mathord{\text{ofAdd}}\left(m\right), \mathord{\text{toGp}}\left(s\right)\right) \cdot b$ equals $b$.

$$
\begin{gathered}
\forall\, h : \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma,\quad \mathord{\text{toGp}}\left(g\right) \cdot b = b, \\
\left(\mathord{\text{ofAdd}}\left(m\right), \mathord{\text{toGp}}\left(s\right)\right) \cdot b = b
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma IsWeilPair.smul_eq_of_fixed_nearOne (h : ∀ᶠ g in nearOne Γ, toGp g • b = b) :
  (ofAdd m, toGp s) • b = b
```

## `linearFrob_apply`

> For j with open image, T potentially crystalline and (j(s), m) a Weil pair, the operator
> β_{s,m} agrees with φ^m j(s) ⊗ ρ(s) on every element d of B⊗T fixed near 1.

**Lemma**

For any parameter $d$, if $d$ belongs to $\mathord{\text{Dpcris}}\left(\rho\right)$, then $\mathord{\text{linearFrob}}\left(\rho, s, m, d\right)$ equals $\mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofAdd}}\left(m\right), \mathord{\text{toGp}}\left(s\right)\right), \rho\left(s\right), d\right)$.

$$
\begin{gathered}
\forall\, d, \\
d \in \mathord{\text{Dpcris}}\left(\rho\right)\;\Longrightarrow \\
\mathord{\text{linearFrob}}\left(\rho, s, m, d\right) = \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofAdd}}\left(m\right), \mathord{\text{toGp}}\left(s\right)\right), \rho\left(s\right), d\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
@[local simp] lemma linearFrob_apply {d} : d ∈ Dpcris ρ → linearFrob ρ s m d =
  tensorAction _ (ofAdd m, toGp s) (ρ s) d
```

## `linearFrob_mul`

> Multiplicativity of the linear Frobenius: for j with open image, T potentially crystalline,
> and Weil pairs (j(s), m) and (j(t), k), one has β_{st, m+k} = β_{s,m} β_{t,k}.

**Lemma**

For any parameter of type $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(t\right), k\right)$ $\mathord{\text{ht}}$, $\mathord{\text{linearFrob}}\left(\rho, s \cdot t, m + k\right)$ equals $\mathord{\text{linearFrob}}\left(\rho, s, m\right) \cdot \mathord{\text{linearFrob}}\left(\rho, t, k\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ht}} : \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(t\right), k\right), \\
\mathord{\text{linearFrob}}\left(\rho, s \cdot t, m + k\right) = \mathord{\text{linearFrob}}\left(\rho, s, m\right) \cdot \mathord{\text{linearFrob}}\left(\rho, t, k\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma linearFrob_mul (ht : IsWeilPair (toGp t) k) : linearFrob ρ (s * t) (m + k) =
  linearFrob ρ s m * linearFrob ρ t k
```

## `linearFrob_pow`

**Lemma**

For any parameter $n$, $\mathord{\text{linearFrob}}\left(\rho, s^{n}, n \cdot m\right)$ equals $\mathord{\text{linearFrob}}\left(\rho, s, m\right)^{n}$.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{linearFrob}}\left(\rho, s^{n}, n \cdot m\right) = \mathord{\text{linearFrob}}\left(\rho, s, m\right)^{n}
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma linearFrob_pow n : linearFrob ρ (s ^ n) (n * m) = linearFrob ρ s m ^ n
```

## `baseChange_linearFrob`

> Let T, T' be potentially crystalline, (j(s), m) a Weil pair, f: T → T' Z_p-linear and
> equivariant for s and for all g near 1. Then 1⊗f: B⊗T → B⊗T' intertwines the operators
> β_{s,m} of T and T'.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 153)**

```lean
lemma baseChange_linearFrob (h' : IsPotCrys ρ') (f : T →ₗ[_] _) (hf : ∀ᶠ g in nearOne Γ ⊔ pure s,
  ∀ x, f (ρ g x) = ρ' g (f x)) x : f.baseChange _ (linearFrob ρ s m x) = linearFrob ρ' s m
  (f.baseChange _ x) := by induction eq_top_iff'.1 h x using span_induction <;> simp_all
  [fixedPeriods.map hf.1, tensorAction_periodTensorMap hf.2, baseChange_eq_periodTensorMap]
```

## `commute_coefEnd_linearFrob`

**Lemma**

For any parameter $a$, $\mathord{\text{Commute}}\left(\mathord{\text{coefEnd}}\left(R, T, a\right), \mathord{\text{linearFrob}}\left(\rho, s, m\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{Commute}}\left(\mathord{\text{coefEnd}}\left(R, T, a\right), \mathord{\text{linearFrob}}\left(\rho, s, m\right)\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma commute_coefEnd_linearFrob a : Commute (coefEnd R T a) (linearFrob ρ s m)
```

## `linearFrob_twist_cyclotomicGp`

> For j with open image, ρ potentially crystalline, (j(s), m) a Weil pair, d a natural number
> and σ the twist of ρ by χ^(−d), the operator β_{s,m} of σ equals p^(md) times that of ρ.

**Lemma**

For any natural number $d$, assuming For any parameter $g$, $x$, $\sigma\left(g, x\right)$ equals $\left(\chi\left(g\right)^{\left(-d : \mathbb{Z}\right)}\right).1 \cdot \rho\left(g, x\right)$ (denoted by $e$), $\mathord{\text{linearFrob}}\left(\sigma, s, m\right)$ equals $\left(p : \mathord{\text{Bcris}}\right)^{m \cdot d} \cdot \mathord{\text{linearFrob}}\left(\rho, s, m\right)$.

$$
\begin{gathered}
\forall\, d\in \mathbb{N},\; e : \forall\, g, x,\quad \sigma\left(g, x\right) = \left(\chi\left(g\right)^{\left(-d : \mathbb{Z}\right)}\right).1 \cdot \rho\left(g, x\right), \\
\mathord{\text{linearFrob}}\left(\sigma, s, m\right) = \left(p : \mathord{\text{Bcris}}\right)^{m \cdot d} \cdot \mathord{\text{linearFrob}}\left(\rho, s, m\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma linearFrob_twist_cyclotomicGp (d : ℕ) (e : ∀ g x, σ g x = (χ g ^ (-d : ℤ)).1 • ρ g x) :
  linearFrob σ s m = (p : Bcris) ^ (m * d) • linearFrob ρ s m
```

## `IsKilledBy.of_jointly_injective`

> Let T' have jointly injective φ-semilinear maps, equivariant near 1 and at s, to finitely
> many potentially crystalline S_i on which P = φ(Q) kills the Weil pair (s,m), j having open
> image. Then T' is potentially crystalline and Q kills (s,m) on T'.

**Lemma**

For any parameter of type $\forall\, i,\quad \mathord{\text{IsKilledBy}}\left(\tau\left(i\right), s, m, P\right)$ $h$, parameter $\varphi$, $Q$, assuming $\mathord{\text{nearOne}}\left(\Gamma\right) \sqcup \mathord{\text{pure}}\left(s\right)$ is less than or equal to $F$ (denoted by $k$) and $\mathord{\text{.map}}\left(\varphi, Q\right)$ equals $P$ (denoted by $e$) and For any parameter $i$, $a$, $x$, $f\left(i, a \cdot x\right)$ equals $\varphi\left(a\right) \cdot f\left(i, x\right)$ (denoted by $\mathord{\text{hφ}}$), $\mathord{\text{IsKilledBy}}\left(\mathord{\text{ρ'}}, s, m, Q\right)$ holds.

$$
\begin{gathered}
\forall\, k : \mathord{\text{nearOne}}\left(\Gamma\right) \sqcup \mathord{\text{pure}}\left(s\right) \le F,\; h : \forall\, i,\quad \mathord{\text{IsKilledBy}}\left(\tau\left(i\right), s, m, P\right),\; \varphi, Q,\; e : \mathord{\text{.map}}\left(\varphi, Q\right) = P,\; \mathord{\text{hφ}} : \forall\, i, a, x,\quad f\left(i, a \cdot x\right) = \varphi\left(a\right) \cdot f\left(i, x\right), \\
\mathord{\text{IsKilledBy}}\left(\mathord{\text{ρ'}}, s, m, Q\right)
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma IsKilledBy.of_jointly_injective (k : nearOne Γ ⊔ pure s ≤ F) (h : ∀ i, IsKilledBy (τ i) s m P)
    {φ Q} (e : .map φ Q = P) (hφ : ∀ i a x, f i (a • x) = φ a • f i x) : IsKilledBy ρ' s m
  Q
```

## `IsCrystalline.linearFrob_eq_one`

> For j with open image, T crystalline and j(s) in inertia, the operator β_{s,0} on B⊗T is the
> identity.

**Lemma**

For any parameter of type $\mathord{\text{IsCrystalline}}\left(\rho\right)$ $h$, parameter of type $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ $\mathord{\text{hs}}$, $\mathord{\text{linearFrob}}\left(\rho, s, 0\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCrystalline}}\left(\rho\right),\; \mathord{\text{hs}} : \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right), \\
\mathord{\text{linearFrob}}\left(\rho, s, 0\right) = 1
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
lemma IsCrystalline.linearFrob_eq_one (h : IsCrystalline ρ) (hs : IsWeilPair (toGp s) 0) :
  linearFrob ρ s 0 = 1
```

## `IsPotCrys.eventually_linearFrob_eq_one`

> For T finite free over R and potentially crystalline, β_{g,0} is the identity for all g such
> that j(g) is close enough to 1 and lies in inertia.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, assuming an instance of $\mathord{\text{Module.Finite}}\left(R, T\right)$ is available and an instance of $\mathord{\text{Free}}.\{\text{0}\}\left(R, T\right)$ is available, For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, if $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(g\right), 0\right)$ holds, then $\mathord{\text{linearFrob}}\left(\rho, g, 0\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module.Finite}}\left(R, T\right)\right],\; \left[\mathord{\text{Free}}.\{\text{0}\}\left(R, T\right)\right],\; h : \mathord{\text{IsPotCrys}}\left(\rho\right), \\
\forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma, \\
\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(g\right), 0\right)\;\Longrightarrow \\
\mathord{\text{linearFrob}}\left(\rho, g, 0\right) = 1
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
lemma IsPotCrys.eventually_linearFrob_eq_one [Module.Finite R T] [Free.{0} R T]
    (h : IsPotCrys ρ) : ∀ᶠ g in nearOne Γ,
  IsWeilPair (toGp g) 0 → linearFrob ρ g 0 = 1
```

## `baseChangePairing_mem_fixedPeriods`

**Lemma**

For any parameter $x$, $y$, if $x$ belongs to $\mathord{\text{fixedPeriods}}\left(\sigma, \mathord{\text{\_}}, F\right)$ and $y$ belongs to $\mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{\_}}, F\right)$, then $\mathord{\text{baseChangePairing}}\left(B, x, y\right)$ belongs to $\mathord{\text{fixedPeriods}}\left(\mathord{\text{ρ'}}, \mathord{\text{Bcris}}, F\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
x \in \mathord{\text{fixedPeriods}}\left(\sigma, \mathord{\text{\_}}, F\right)\;\Longrightarrow \\
y \in \mathord{\text{fixedPeriods}}\left(\rho, \mathord{\text{\_}}, F\right)\;\Longrightarrow \\
\mathord{\text{baseChangePairing}}\left(B, x, y\right) \in \mathord{\text{fixedPeriods}}\left(\mathord{\text{ρ'}}, \mathord{\text{Bcris}}, F\right)
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma baseChangePairing_mem_fixedPeriods {x y} : x ∈ fixedPeriods σ _ F → y ∈ fixedPeriods ρ _ F →
  baseChangePairing B x y ∈ fixedPeriods ρ' Bcris F
```

## `IsAdmissible.of_bilinear`

> Let the values of a Γ-equivariant Z_p-bilinear map T'' × T → T' span T' over Z_p. If T'' and T
> are spanned, after tensoring with the period ring, by elements fixed along F, so is T'.

**Lemma**

For any parameter of type $\mathord{\text{IsAdmissible}}\left(\sigma, F\right)$ $h$, parameter of type $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ $k$, parameter of type $\mathord{\text{Surjective}}\left(\mathord{\text{lift}}\left(B\right)\right)$ $H$, $\mathord{\text{IsAdmissible}}\left(\mathord{\text{ρ'}}, F\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsAdmissible}}\left(\sigma, F\right),\; k : \mathord{\text{IsAdmissible}}\left(\rho, F\right),\; H : \mathord{\text{Surjective}}\left(\mathord{\text{lift}}\left(B\right)\right), \\
\mathord{\text{IsAdmissible}}\left(\mathord{\text{ρ'}}, F\right)
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma IsAdmissible.of_bilinear (h : IsAdmissible σ F) (k : IsAdmissible ρ F) (H : Surjective
  (lift B)) : IsAdmissible ρ' F
```

## `linearFrob_baseChangePairing`

> `linearFrob` is compatible with tensor products.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\mathord{\text{ρ'}}\right)$ $w$, $\mathord{\text{baseChangePairing}}\left(B\right).\mathord{\text{compl₁₂}}\left(\mathord{\text{linearFrob}}\left(\sigma, s, m\right), \mathord{\text{linearFrob}}\left(\rho, s, m\right)\right)$ equals $\mathord{\text{baseChangePairing}}\left(B\right).\mathord{\text{compr₂}}\left(\mathord{\text{linearFrob}}\left(\mathord{\text{ρ'}}, s, m\right)\right)$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{IsPotCrys}}\left(\mathord{\text{ρ'}}\right), \\
\mathord{\text{baseChangePairing}}\left(B\right).\mathord{\text{compl₁₂}}\left(\mathord{\text{linearFrob}}\left(\sigma, s, m\right), \mathord{\text{linearFrob}}\left(\rho, s, m\right)\right) = \mathord{\text{baseChangePairing}}\left(B\right).\mathord{\text{compr₂}}\left(\mathord{\text{linearFrob}}\left(\mathord{\text{ρ'}}, s, m\right)\right)
\end{gathered}
$$

**Lean declaration (line 220)**

```lean
lemma linearFrob_baseChangePairing (w : IsPotCrys ρ') : (baseChangePairing B).compl₁₂ (linearFrob σ
  s m) (linearFrob ρ s m) = (baseChangePairing B).compr₂ (linearFrob ρ' s m)
```

## `IsAdmissible.of_pairing`

> Let F be coarser than 'near 1', T finite free over R with `IsAdmissible` for F, and T'' ≅
> Hom_R(T, R(c)) equivariantly. Then T'' has `IsAdmissible` for F, and on inertia what kills
> (s, 0) on T kills (s⁻¹, 0) on T''.
> 
> Known result: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne
> Frobenius.

**Lemma**

For any parameter of type $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ $w$, parameter of type $T'' \mathbin{\text{≃ₗ}_{R}} T \mathbin{\text{→ₗ}_{R}} R$ $b$, assuming an instance of $\mathord{\text{Module.Finite}}\left(R, T\right)$ is available and an instance of $\mathord{\text{Free}}.\{\text{0}\}\left(R, T\right)$ is available and For any parameter $g$, $x$, $y$, $b\left(\sigma\left(g, x\right), \rho\left(g, y\right)\right)$ equals $\left(\chi\left(g\right)^{c}\right).1 \cdot b\left(x, y\right)$ (denoted by $H$), $\mathord{\text{IsAdmissible}}\left(\sigma, F\right)$ holds and (For any parameter $s$, $Q$, if $\mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right)$ holds and $\mathord{\text{IsKilledBy}}\left(\rho, s, 0, Q\right)$ holds, then $\mathord{\text{IsKilledBy}}\left(\sigma, s^{-1}, 0, Q\right)$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module.Finite}}\left(R, T\right)\right],\; \left[\mathord{\text{Free}}.\{\text{0}\}\left(R, T\right)\right],\; w : \mathord{\text{IsAdmissible}}\left(\rho, F\right),\; b : T'' \mathbin{\text{≃ₗ}_{R}} T \mathbin{\text{→ₗ}_{R}} R,\; H : \forall\, g, x, y,\quad b\left(\sigma\left(g, x\right), \rho\left(g, y\right)\right) = \left(\chi\left(g\right)^{c}\right).1 \cdot b\left(x, y\right), \\
\mathord{\text{IsAdmissible}}\left(\sigma, F\right) \land \left(\forall\, s, Q,\quad \mathord{\text{IsWeilPair}}\left(\mathord{\text{toGp}}\left(s\right), 0\right) \Longrightarrow \mathord{\text{IsKilledBy}}\left(\rho, s, 0, Q\right) \Longrightarrow \mathord{\text{IsKilledBy}}\left(\sigma, s^{-1}, 0, Q\right)\right)
\end{gathered}
$$

**Lean declaration (line 234)**

```lean
lemma IsAdmissible.of_pairing [Module.Finite R T] [Free.{0} R T]
    (w : IsAdmissible ρ F) (b : T'' ≃ₗ[R] T →ₗ[R] R) (H : ∀ g x y,
  b (σ g x) (ρ g y) = (χ g ^ c).1 • b x y) : IsAdmissible σ F ∧ ∀ s Q, IsWeilPair (toGp s) 0 →
  IsKilledBy ρ s 0 Q → IsKilledBy σ s⁻¹ 0 Q
```

## Lean context

```lean
open TensorProduct Filter Classical Submodule Finsupp Module LinearMap Function Polynomial Lift Free
  Bcris Multiplicative IsPrincipal Fint Multiset

attribute [-simp] Set.forall_neg_mem _root_.map_eq_zero map_smul_of_tower smul_assoc

attribute [local simp] isWeilPair_zero_iff tensorAction_smul

variable {p} [ThePrime p] {Γ R'} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p] {F} (hF
  : nearOne Γ ≤ F) {s t m k R T T' T''} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T'] {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ _} {ι κ :
  Type*} (h : IsPotCrys ρ) (hs : IsWeilPair (𝒥.toGp s) m) {b : Bcris} [Finite κ] {S : κ → _} [∀ i,
  AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S
  i)] {τ : ∀ _, Representation R Γ _} {P} (hA : ∀ i, IsAdmissible (τ i) F) (f : ∀ i, T' →ₗ[ℤ_[p]] S
  i) (hf : ∀ i, ∀ᶠ g in F, ∀ x, f i (ρ' g x) = τ i g (f i x)) (hi : ∀ x, (∀ i, f i x = 0) → x = 0)

include hi in

open AlgebraTensorModule in

section

include hF

include hA

include hf hi

end

section

include hs

include h

end

include hs hf hi in

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''} (v : IsPotCrys σ)
  (B : (_ →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type)) (e : ∀ g x y, B (σ g x) (ρ g y) = ρ' g (B x y))

include e

include h hs v in

omit e

include hF
```
