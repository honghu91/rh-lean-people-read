# Mathematical notes on `HodgeTateFrame.lean`

Source file `src/Lib/PadicHodge/Crystalline/HodgeTateFrame.lean`

Declarations identified: 26.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
> (known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> This file: Base change of a bilinear pairing and its naturality. Admissibility passes to cyclotomic
> twists, subgroups, images; basic rules of the period action. Potentially crystalline representations
> are Hodge–Tate: frame over C_p and rank-many jumps.

## `Lift.instLinearOrderIdealOb`

**Typeclass instance**

provide an instance of $\mathord{\text{LinearOrder}}\left(\mathord{\text{Ideal}}\left(\mathord{\text{OFlat}}\right)\right)$.

$$
\mathord{\text{LinearOrder}}\left(\mathord{\text{Ideal}}\left(\mathord{\text{OFlat}}\right)\right)
$$

**Lean declaration (line 16)**

```lean
noncomputable instance Lift.instLinearOrderIdealOb : LinearOrder (Ideal OFlat)
```

## `Lift.baseChangePairing`

> The base change to A of a ℤ_p-bilinear map b : T × T' → T'': the A-bilinear map (A ⊗ T) × (A
> ⊗ T') → A ⊗ T'' extending b.

**Definition**

define $\mathord{\text{Lift.baseChangePairing}}$ as $\left(\mathord{\text{baseChangeHom}}\left(\mathord{\text{\_}}, A\,\ldots\right) \circ \mathord{\text{ₗ}}\left(b\right)\right).\mathord{\text{liftBaseChange}}\left(A\right)$.

$$
\mathord{\text{Lift.baseChangePairing}} = \left(\mathord{\text{baseChangeHom}}\left(\mathord{\text{\_}}, A\,\ldots\right) \circ \mathord{\text{ₗ}}\left(b\right)\right).\mathord{\text{liftBaseChange}}\left(A\right)
$$

**Lean declaration (line 20)**

```lean
noncomputable def Lift.baseChangePairing := (baseChangeHom _ A .. ∘ₗ b).liftBaseChange A
```

## `Lift.baseChangePairing_map`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 22)**

```lean
lemma Lift.baseChangePairing_map {ψ : A →ₗ[ℤ_[p]] A'} {f f' f''} (h : ∀ t t', b (f t) (f' t') =
  f'' (b t t')) x y (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b := by simp) : baseChangePairing b
  (TensorProduct.map ψ f x) (TensorProduct.map ψ f' y) = TensorProduct.map ψ f'' (baseChangePairing
  b x y) := by induction x <;> induction y <;> simp_all [baseChangePairing, smul_tmul']
```

## `overZp`

> A representation of Γ on a module T over a Z_p-algebra R, regarded as a Z_p-linear
> representation.

**Abbreviation**

Given parameter of type $\mathord{\text{Representation}}\left(R, \Gamma, T\right)$ $\rho$, define $\mathord{\text{overZp}}\left(\rho\right)$ as $\mathord{\text{actionRep}}\left(\mathord{\text{ℤ\_}}\left[p\right], T, \rho\right)$.

$$
\mathord{\text{overZp}}\left(\rho\right) = \mathord{\text{actionRep}}\left(\mathord{\text{ℤ\_}}\left[p\right], T, \rho\right)
$$

**Lean declaration (line 39)**

```lean
noncomputable abbrev overZp (ρ : Representation R Γ T) := actionRep ℤ_[p] T ρ
```

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 41)**

```lean
instance : IsTorsionFree Bcris (Bcris ⊗[ℤ_[p]] T) :=
    (Free.of_equiv (AlgebraTensorModule.cancelBaseChange _ ℚ_[p] ..)).instIsTorsionFree
```

## `periodTensorMap`

> `b ⊗ x ↦ b ⊗ f x` along a map `B → B'` of period rings

**Definition**

define $\mathord{\text{periodTensorMap}}$ as $\mathord{\text{AlgebraTensorModule.map}}\left(\mathord{\text{Algebra.linearMap}}\left(B, B'\right), f\right)$.

$$
\mathord{\text{periodTensorMap}} = \mathord{\text{AlgebraTensorModule.map}}\left(\mathord{\text{Algebra.linearMap}}\left(B, B'\right), f\right)
$$

**Lean declaration (line 46)**

```lean
noncomputable def periodTensorMap := AlgebraTensorModule.map (Algebra.linearMap B B') f
```

## `baseChange_eq_periodTensorMap`

**Lemma**

$\mathord{\text{f.baseChange}}\left(B\right)$ equals $\mathord{\text{periodTensorMap}}\left(B, B, f\right)$.

$$
\mathord{\text{f.baseChange}}\left(B\right) = \mathord{\text{periodTensorMap}}\left(B, B, f\right)
$$

**Lean declaration (line 48)**

```lean
lemma baseChange_eq_periodTensorMap : f.baseChange B = periodTensorMap B B f
```

## `tensorAction_smul`

**Lemma**

For any parameter of type $B$ $b$, parameter $x$, $\mathord{\text{tensorAction}}\left(B, m, g, b \cdot x\right)$ equals $\left(m \cdot b\right) \cdot \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, m, g, x\right)$.

$$
\begin{gathered}
\forall\, b : B,\; x, \\
\mathord{\text{tensorAction}}\left(B, m, g, b \cdot x\right) = \left(m \cdot b\right) \cdot \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, m, g, x\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma tensorAction_smul (b : B) x : tensorAction B m g (b • x) =
  (m • b) • tensorAction _ m g x
```

## `tensorAction_periodTensorMap`

**Lemma**

For any parameter of type $\mathord{\text{End}}\left(R', \mathord{\text{\_}}\right)$ $g'$, parameter of type $M$ $m$, parameter $x$, assuming For any parameter $x$, $f\left(g\left(x\right)\right)$ equals $g'\left(f\left(x\right)\right)$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, m, g', \mathord{\text{periodTensorMap}}\left(B, B', f, x\right)\right)$ equals $\mathord{\text{periodTensorMap}}\left(B, \mathord{\text{\_}}, f, \mathord{\text{tensorAction}}\left(B, m, g, x\right)\right)$.

$$
\begin{gathered}
\forall\, g' : \mathord{\text{End}}\left(R', \mathord{\text{\_}}\right),\; \mathord{\text{hf}} : \forall\, x,\quad f\left(g\left(x\right)\right) = g'\left(f\left(x\right)\right),\; m : M,\; x, \\
\mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, m, g', \mathord{\text{periodTensorMap}}\left(B, B', f, x\right)\right) = \mathord{\text{periodTensorMap}}\left(B, \mathord{\text{\_}}, f, \mathord{\text{tensorAction}}\left(B, m, g, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma tensorAction_periodTensorMap {g' : End R' _} (hf : ∀ x, f (g x) = g' (f x)) (m : M) x :
    tensorAction _ m g' (periodTensorMap B B' f x) =
  periodTensorMap B _ f (tensorAction B m g x)
```

## `tensorAction_tensorAction`

**Lemma**

For any parameter $x$, $\mathord{\text{tensorAction}}\left(B, m, g, \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, n, k, x\right)\right)$ equals $\mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, m \cdot n, g \cdot k, x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{tensorAction}}\left(B, m, g, \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, n, k, x\right)\right) = \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, m \cdot n, g \cdot k, x\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma tensorAction_tensorAction x : tensorAction B m g (tensorAction _ n k x) =
  tensorAction _ (m * n) (g * k) x
```

## `isAdmissible_of_one_tmul_mem_span`

> If every 1⊗x, x in T, lies in the B-span of the elements of B⊗T fixed by F-almost all g,
> then these fixed elements span B⊗T over B.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 67)**

```lean
lemma isAdmissible_of_one_tmul_mem_span (h : ∀ x, 1 ⊗ₜ x ∈ span Bcris (fixedPeriods ρ Bcris F)) :
    IsAdmissible ρ F :=
  top_unique (by simpa [← baseChange_top, baseChange_eq_span, span_le, Set.subset_def])
```

## `fixedPeriods.map`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), B\right)$ is available and an instance of $\mathord{\text{SMulCommClass}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℤ\_}}\left[p\right], B\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(B, \mathord{\text{Bcris}}\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], B, \mathord{\text{Bcris}}\right)$ is available and an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), B, \mathord{\text{Bcris}}\right)$ is available, if $x$ belongs to $\mathord{\text{fixedPeriods}}\left(\rho, B, F\right)$, then $\mathord{\text{periodTensorMap}}\left(B, \mathord{\text{Bcris}}, f, x\right)$ belongs to $\mathord{\text{fixedPeriods}}\left(\mathord{\text{ρ'}}, \mathord{\text{Bcris}}, F\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), B\right)\right],\; \left[\mathord{\text{SMulCommClass}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{ℤ\_}}\left[p\right], B\right)\right],\; \left[\mathord{\text{Algebra}}\left(B, \mathord{\text{Bcris}}\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], B, \mathord{\text{Bcris}}\right)\right],\; \left[\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), B, \mathord{\text{Bcris}}\right)\right],\; x, \\
x \in \mathord{\text{fixedPeriods}}\left(\rho, B, F\right)\;\Longrightarrow \\
\mathord{\text{periodTensorMap}}\left(B, \mathord{\text{Bcris}}, f, x\right) \in \mathord{\text{fixedPeriods}}\left(\mathord{\text{ρ'}}, \mathord{\text{Bcris}}, F\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma fixedPeriods.map [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] [Algebra B Bcris]
    [IsScalarTower ℤ_[p] B Bcris] [SMulDistribClass (Gp p) B Bcris] {x} : x ∈ fixedPeriods ρ B F →
  periodTensorMap B Bcris f
  x ∈ fixedPeriods ρ' Bcris F
```

## `exists_tate_twist_unit`

**Lemma**

There exists parameter of type $\mathord{\text{Bcrisˣ}}$ $t$, $P$ such that $\mathord{\text{P.1}}$ equals $p$ and (For any natural number $n$, parameter $g$, $y$, $\mathord{\text{tensorAction}}\left(\mathord{\text{Bcris}}, \left(\mathord{\text{ofAdd}}\left(n\right), \mathord{\text{toGp}}\left(g\right)\right), \sigma\left(g\right), \mathord{\text{t.1}} \cdot y\right)$ equals $\left(t \cdot P^{n \cdot -c}\right).1 \cdot \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofAdd}}\left(n\right), \mathord{\text{toGp}}\left(g\right)\right), \rho\left(g\right), y\right)$).

$$
\exists\, t, P : \mathord{\text{Bcrisˣ}},\quad \mathord{\text{P.1}} = p \land \left(\forall\, n\in \mathbb{N},\;g, y,\quad \mathord{\text{tensorAction}}\left(\mathord{\text{Bcris}}, \left(\mathord{\text{ofAdd}}\left(n\right), \mathord{\text{toGp}}\left(g\right)\right), \sigma\left(g\right), \mathord{\text{t.1}} \cdot y\right) = \left(t \cdot P^{n \cdot -c}\right).1 \cdot \mathord{\text{tensorAction}}\left(\mathord{\text{\_}}, \left(\mathord{\text{ofAdd}}\left(n\right), \mathord{\text{toGp}}\left(g\right)\right), \rho\left(g\right), y\right)\right)
$$

**Lean declaration (line 78)**

```lean
lemma exists_tate_twist_unit : ∃ t P : Bcrisˣ, P.1 = p ∧ ∀ (n : ℕ) g y, tensorAction Bcris (ofAdd n,
  toGp g) (σ g) (t.1 • y) = (t * P ^ (n * -c)).1 • tensorAction _ (ofAdd n, toGp g) (ρ g) y
```

## `IsAdmissible.tate_twist`

> Tate twists: if B⊗T is spanned over B by the elements fixed under ρ by F-almost all g, the
> same holds for the twist σ = χ^c ρ, for any integer c.

**Lemma**

$\mathord{\text{IsAdmissible}}\left(\sigma, F\right)$ holds.

$$
\mathord{\text{IsAdmissible}}\left(\sigma, F\right)
$$

**Lean declaration (line 91)**

```lean
lemma IsAdmissible.tate_twist : IsAdmissible σ F
```

## `IsAdmissible.mono`

> If B⊗T is spanned over B by the elements fixed by F-almost all g, the same holds for every
> finer filter F' ≤ F on Γ.

**Lemma**

For any parameter of type $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ $h$, assuming $F'$ is less than or equal to $F$ (denoted by $h'$), $\mathord{\text{IsAdmissible}}\left(\rho, F'\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsAdmissible}}\left(\rho, F\right),\; h' : F' \le F, \\
\mathord{\text{IsAdmissible}}\left(\rho, F'\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma IsAdmissible.mono (h : IsAdmissible ρ F) (h' : F' ≤ F) : IsAdmissible ρ F'
```

## `IsAdmissible.baseChange_mem_span_fixedPeriods`

**Lemma**

For any parameter of type $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ $h$, parameter of type $T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} T'$ $f$, parameter $x$, assuming For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $F$, For any parameter $x$, $f\left(\rho\left(g, x\right)\right)$ equals $\mathord{\text{ρ'}}\left(g, f\left(x\right)\right)$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{periodTensorMap}}\left(\mathord{\text{Bcris}}, \mathord{\text{\_}}, f, x\right)$ belongs to $\mathord{\text{span}}\left(\mathord{\text{Bcris}}, \mathord{\text{fixedPeriods}}\left(\mathord{\text{ρ'}}, \mathord{\text{Bcris}}, F\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsAdmissible}}\left(\rho, F\right),\; f : T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} T',\; \mathord{\text{hf}} : \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, F,\quad \forall\, x,\quad f\left(\rho\left(g, x\right)\right) = \mathord{\text{ρ'}}\left(g, f\left(x\right)\right),\; x, \\
\mathord{\text{periodTensorMap}}\left(\mathord{\text{Bcris}}, \mathord{\text{\_}}, f, x\right) \in \mathord{\text{span}}\left(\mathord{\text{Bcris}}, \mathord{\text{fixedPeriods}}\left(\mathord{\text{ρ'}}, \mathord{\text{Bcris}}, F\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma IsAdmissible.baseChange_mem_span_fixedPeriods (h : IsAdmissible ρ F) {f :
  T →ₗ[ℤ_[p]] T'} (hf : ∀ᶠ g in F, ∀ x, f (ρ g x) = ρ' g (f x)) x : periodTensorMap Bcris _ f x ∈
  span Bcris (fixedPeriods ρ' Bcris F)
```

## `IsCrystalline.isPotCrys`

**Lemma**

if $\mathord{\text{IsCrystalline}}\left(\rho\right)$ holds, then $\mathord{\text{IsPotCrys}}\left(\rho\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsCrystalline}}\left(\rho\right)\;\Longrightarrow \\
\mathord{\text{IsPotCrys}}\left(\rho\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma IsCrystalline.isPotCrys : IsCrystalline ρ → IsPotCrys ρ
```

## `isAdmissible_of_cyclotomicGp_zpow`

**Lemma**

if (For any parameter $g$, $x$, $\rho\left(g, x\right)$ equals $\left(\chi\left(g\right)^{c}\right).1 \cdot x$), then $\mathord{\text{IsAdmissible}}\left(\rho, F\right)$ holds.

$$
\begin{gathered}
\left(\forall\, g, x,\quad \rho\left(g, x\right) = \left(\chi\left(g\right)^{c}\right).1 \cdot x\right)\;\Longrightarrow \\
\mathord{\text{IsAdmissible}}\left(\rho, F\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma isAdmissible_of_cyclotomicGp_zpow : (∀ g x, ρ g x = (χ g ^ c).1 • x) → IsAdmissible ρ F
```

## `isAdmissible_comp_iff`

> For a homomorphism φ: Γ' → Γ and a filter F on Γ', the invariants along F for (j∘φ, ρ∘φ)
> span B⊗T if and only if the invariants along the image filter φ(F) for (j, ρ) do.

**Lemma**

For any parameter $h$, parameter $F$, $\mathord{\text{IsAdmissible}}\left(\left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{toGp.comp}}\left(\varphi\right), h \right\rangle\right), \mathord{\text{ρ.comp}}\left(\varphi\right), F\right)$ holds if and only if $\mathord{\text{IsAdmissible}}\left(\rho, \mathord{\text{F.map}}\left(\varphi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h,\; F, \\
\mathord{\text{IsAdmissible}}\left(\left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{toGp.comp}}\left(\varphi\right), h \right\rangle\right), \mathord{\text{ρ.comp}}\left(\varphi\right), F\right) \iff \mathord{\text{IsAdmissible}}\left(\rho, \mathord{\text{F.map}}\left(\varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma isAdmissible_comp_iff h {F} : IsAdmissible (𝒥 := ⟨toGp.comp φ, h⟩) (ρ.comp φ) F ↔
  IsAdmissible ρ (F.map φ)
```

## `map_nearOne`

**Lemma**

For any parameter of type $\mathord{\text{Function.Injective}}\left(\mathord{\text{𝒥.toGp}}\right)$ $\mathord{\text{hi}}$, parameter $h$, $\mathord{\text{nearOne}}\left(\mathord{\text{\_}}, \left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{toGp.comp}}\left(\varphi\right), h \right\rangle\right).\mathord{\text{map}}, \varphi\right)$ equals $\mathord{\text{nearOne}}\left(\Gamma\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hi}} : \mathord{\text{Function.Injective}}\left(\mathord{\text{𝒥.toGp}}\right),\; h, \\
\mathord{\text{nearOne}}\left(\mathord{\text{\_}}, \left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{toGp.comp}}\left(\varphi\right), h \right\rangle\right).\mathord{\text{map}}, \varphi\right) = \mathord{\text{nearOne}}\left(\Gamma\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma map_nearOne (hi : Function.Injective 𝒥.toGp) h : nearOne _ (𝒥 := ⟨toGp.comp φ, h⟩).map φ =
  nearOne Γ
```

## `IsPotCrys.comp`

> If ρ is potentially crystalline for j: Γ → G_p and φ: Γ' → Γ is a homomorphism such that j∘φ
> has open image in G_p, then ρ∘φ is potentially crystalline for j∘φ.

**Lemma**

For any parameter $h$, if $\mathord{\text{IsPotCrys}}\left(\rho\right)$ holds, then $\mathord{\text{IsPotCrys}}\left(\left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{toGp.comp}}\left(\varphi\right), h \right\rangle\right), \mathord{\text{ρ.comp}}\left(\varphi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{IsPotCrys}}\left(\rho\right)\;\Longrightarrow \\
\mathord{\text{IsPotCrys}}\left(\left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{toGp.comp}}\left(\varphi\right), h \right\rangle\right), \mathord{\text{ρ.comp}}\left(\varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma IsPotCrys.comp {h} : IsPotCrys ρ → IsPotCrys (𝒥 := ⟨toGp.comp φ, h⟩) (ρ.comp φ)
```

## `inv_mul_apply_of_isHodgeTateFrame`

> If N·g(P)·diag(χ(g)^{k_i}) = P for matrices N, P over C_p with P invertible and g in G_p,
> then the (i,l) entry of P⁻¹N is χ(g)^{−k_i} times g applied to the (i,l) entry of P⁻¹.

**Lemma**

For any parameter $N$, $k$, $g$, parameter of type $\mathord{\text{GL}}\left(\iota, \mathord{\text{\_}}\right)$ $P$, parameter of type $\mathord{\text{IsHodgeTateFrame}}\left(N, \mathord{\text{P.1}}, k, g\right)$ $h$, parameter $i$, $l$, $\left(P^{-1}.1 \cdot N\right)\left(i, l\right)$ equals $\left(\mathord{\text{cyclotomicGp}}\left(g\right)^{-k\left(i\right)}\right).1 \cdot g \cdot P^{-1}\left(i, l\right)$.

$$
\begin{gathered}
\forall\, N, k, g,\; P : \mathord{\text{GL}}\left(\iota, \mathord{\text{\_}}\right),\; h : \mathord{\text{IsHodgeTateFrame}}\left(N, \mathord{\text{P.1}}, k, g\right),\; i, l, \\
\left(P^{-1}.1 \cdot N\right)\left(i, l\right) = \left(\mathord{\text{cyclotomicGp}}\left(g\right)^{-k\left(i\right)}\right).1 \cdot g \cdot P^{-1}\left(i, l\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma inv_mul_apply_of_isHodgeTateFrame {N k g} {P : GL ι _} (h : IsHodgeTateFrame N P.1 k g) i l :
  (P⁻¹.1 * N) i l = (cyclotomicGp g ^ (-k i)).1 • g • P⁻¹ i l
```

## `hasJumps_of_rows`

> For j of open image, R algebraic over Z_p, T with finite basis e: if Q is invertible over
> C_p and Q·γ(ρ(g)) = diag(χ(g)^(−k_i))·gQ near 1, the k_i are the jumps at γ and the rows of
> Q give a basis of γ-semilinear forms, the i-th in `hodgeTateMaps` for k_i.

**Lemma**

For any parameter $\gamma$, parameter of type $\mathord{\text{GL}}\left(\iota, \mathord{\text{\_}}\right)$ $Q$, parameter $k$, assuming For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, For any parameter $i$, $l$, $\left(\mathord{\text{Q.1}} \cdot \rho\left(g\right).\mathord{\text{toMatrix}}\left(e, e\right).\mathord{\text{map}}\left(\gamma\right)\right)\left(i, l\right)$ equals $\left(\chi\left(g\right)^{-k\left(i\right)}\right).1 \cdot \mathord{\text{toGp}}\left(g\right) \cdot Q\left(i, l\right)$ (denoted by $h$), $\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{univ.1.map}}\left(k\right)\right)$ holds and (There exists parameter of type $\mathord{\text{Basis}}\left(\iota, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}}\right)$ $b$ such that (For any parameter $i$, $b\left(i\right)$ belongs to $\mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, k\left(i\right)\right)$) and (For any parameter $i$, $l$, $b\left(i, e\left(l\right)\right)$ equals $Q\left(i, l\right)$)).

$$
\begin{gathered}
\forall\, \gamma,\; Q : \mathord{\text{GL}}\left(\iota, \mathord{\text{\_}}\right),\; k,\; h : \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma,\quad \forall\, i, l,\quad \left(\mathord{\text{Q.1}} \cdot \rho\left(g\right).\mathord{\text{toMatrix}}\left(e, e\right).\mathord{\text{map}}\left(\gamma\right)\right)\left(i, l\right) = \left(\chi\left(g\right)^{-k\left(i\right)}\right).1 \cdot \mathord{\text{toGp}}\left(g\right) \cdot Q\left(i, l\right), \\
\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{univ.1.map}}\left(k\right)\right) \land \left(\exists\, b : \mathord{\text{Basis}}\left(\iota, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}}\right),\quad \left(\forall\, i,\quad b\left(i\right) \in \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, k\left(i\right)\right)\right) \land \left(\forall\, i, l,\quad b\left(i, e\left(l\right)\right) = Q\left(i, l\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma hasJumps_of_rows {γ} (Q : GL ι _) k (h : ∀ᶠ g in nearOne Γ, ∀ i l,
    (Q.1 * ((ρ g).toMatrix e e).map γ) i l = (χ g ^ (-k i)).1 • toGp g • Q i l) : HasJumps ρ γ
  (univ.1.map k) ∧ ∃ b : Basis ι ℂ_[p] _, (∀ i, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l, b i (e l) =
  Q i l
```

## `IsPotCrys.top_le_span_fixed`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 148)**

```lean
lemma IsPotCrys.top_le_span_fixed (h : IsPotCrys ρ) (δ : R →ₐ[ℤ_[p]] PadicAlgCl p) : ⊤ ≤ span BdR
  {v | ∀ᶠ g in nearOne Γ, (((ρ g).toMatrix e e).map δ).map (algebraMap _ BdR) *ᵥ toGp g • v = v} :=
    ((eq_top_iff_forall_basis_mem (Pi.basisFun ..)).2
    (((liftBaseChange Bcris (((IsScalarTower.toAlgHom _ _ BdR).comp δ).toLinearMap.compLeft ι ∘ₗ
    e.equivFun.1)).map_span_le _ (restrictScalars ..)).2 (fun y h ↦ subset_span (by
    apply EventuallyEq.trans _ (h.out.mono fun _ ↦ congrArg _)
    exact y.inductionOn (fun _ x ↦
      .mono (.all (eventually_nearOne_apply_eq Γ <| δ <| e.1 x ·)) (by
      simp [funext_iff, tensorAction, ← toMatrix_mulVec_repr e, mulVec_eq_sum, Algebra.smul_def,
        mul_sum]
      grind)) fun _ _ ↦ by simpa using .add)) ⟨1 ⊗ₜ e ·, h.ge ⟨⟩, by aesop⟩)).ge
```

## `IsPotCrys.exists_isHodgeTateFrame`

> For j of open image, R algebraic over Z_p, T potentially crystalline with finite basis: some
> invertible P over C_p has γ(ρ(g))·gP·diag(χ(g)^k_i) = P near 1, the k_i are the jumps at γ,
> and the rows of P⁻¹ give a basis of γ-semilinear forms, the i-th in `hodgeTateMaps` for k_i.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, parameter of type $R \mathbin{\text{→ₐ}_{\mathord{\text{\_}}}} \mathord{\text{\_}}$ $\gamma$, There exists parameter of type $\mathord{\text{GL}}\left(\iota, \mathord{\text{\_}}\right)$ $P$ such that There exists parameter $k$ such that (For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, $\mathord{\text{IsHodgeTateFrame}}\left(\rho\left(g\right).\mathord{\text{toMatrix}}\left(e, e\right).\mathord{\text{map}}\left(\gamma\right), \mathord{\text{P.1}}, k, \mathord{\text{toGp}}\left(g\right)\right)$ holds) and ($\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{univ.1.map}}\left(k\right)\right)$ holds and (There exists parameter of type $\mathord{\text{Basis}}\left(\iota, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}}\right)$ $b$ such that (For any parameter $i$, $b\left(i\right)$ belongs to $\mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, k\left(i\right)\right)$) and (For any parameter $i$, $l$, $b\left(i, e\left(l\right)\right)$ equals $P^{-1}\left(i, l\right)$))).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; \gamma : R \mathbin{\text{→ₐ}_{\mathord{\text{\_}}}} \mathord{\text{\_}}, \\
\exists\, P : \mathord{\text{GL}}\left(\iota, \mathord{\text{\_}}\right),\quad \exists\, k,\quad \left(\forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma,\quad \mathord{\text{IsHodgeTateFrame}}\left(\rho\left(g\right).\mathord{\text{toMatrix}}\left(e, e\right).\mathord{\text{map}}\left(\gamma\right), \mathord{\text{P.1}}, k, \mathord{\text{toGp}}\left(g\right)\right)\right) \land \mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{univ.1.map}}\left(k\right)\right) \land \left(\exists\, b : \mathord{\text{Basis}}\left(\iota, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}}\right),\quad \left(\forall\, i,\quad b\left(i\right) \in \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, k\left(i\right)\right)\right) \land \left(\forall\, i, l,\quad b\left(i, e\left(l\right)\right) = P^{-1}\left(i, l\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma IsPotCrys.exists_isHodgeTateFrame (h : IsPotCrys ρ) (γ : R →ₐ[_] _) : ∃ P : GL ι _, ∃ k,
  (∀ᶠ g in nearOne Γ, IsHodgeTateFrame (((ρ g).toMatrix e e).map γ) P.1 k (toGp g)) ∧
  HasJumps ρ γ (univ.1.map k) ∧ ∃ b : Basis ι ℂ_[p] _, (∀ i, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l,
  b i (e l) = P⁻¹ i l
```

## `IsPotCrys.exists_hasJumps`

> Let j have open image, R be algebraic over Z_p, and T be finite free over R and potentially
> crystalline. Then at each γ: R → C_p the jumps of T, with multiplicity, form a multiset of
> cardinality the rank of T.
> 
> Known result: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne
> Frobenius.

**Lemma**

For any parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, parameter $\gamma$, assuming an instance of $\mathord{\text{Free}}\left(R, T\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(R, T\right)$ is available, There exists parameter $J$ such that $\mathord{\text{J.card}}$ equals $\mathord{\text{finrank}}\left(R, T\right)$ and $\mathord{\text{HasJumps}}\left(\rho, \gamma, J\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; \left[\mathord{\text{Free}}\left(R, T\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(R, T\right)\right],\; \gamma, \\
\exists\, J,\quad \mathord{\text{J.card}} = \mathord{\text{finrank}}\left(R, T\right) \land \mathord{\text{HasJumps}}\left(\rho, \gamma, J\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma IsPotCrys.exists_hasJumps (h : IsPotCrys ρ) [Free R T] [Module.Finite R T] γ : ∃ J, J.card =
  finrank R T ∧ HasJumps ρ γ J
```

## Lean context

```lean
open Module Filter Finset LinearMap Matrix Multiplicative Submodule TensorProduct

variable {p : ℕ} [ThePrime p] {T T' T'' A A' : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A'] (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

variable {Γ : Type*} {R} {T : Type*} {R'} {T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T]
  [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R']
  [AddCommGroup T'] [Module R' T'] [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T']
  [𝒥 : OverGp Γ p] {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' B} (B') {M}
  [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B] [SMulCommClass M ℤ_[p] B]
  [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B'] [SMulCommClass M ℤ_[p] B']
  [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B'] (h : IsAdmissible ρ F)
  {f : T →ₗ[ℤ_[p]] T'} (hf : ∀ᶠ g in F, ∀ x, f (ρ g x) = ρ' g (f x)) (c : ℤ) {Γ'} [Group Γ']
  (φ : Γ' →* Γ) (e : ∀ g x, σ g x = (χ g ^ c).1 • ρ g x) (m n : M) (g k : End R T)

variable (B f) in

attribute [-simp] map_smul smul_assoc

attribute [local simp] mul_smul smul_tmul' tensorAction periodTensorMap

variable {B' g} in

include hf in

include e in

include h e in

variable {p : ℕ} [ThePrime p] {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T]
  [Algebra ℤ_[p] R] [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T} {ι}
  [Fintype ι] (e : Basis ι R T)

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

omit [Algebra.IsAlgebraic ℤ_[p] R] in
```
