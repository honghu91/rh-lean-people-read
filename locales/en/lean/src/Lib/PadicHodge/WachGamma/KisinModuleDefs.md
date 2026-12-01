# Mathematical notes on `KisinModuleDefs.lean`

Source file `src/Lib/PadicHodge/WachGamma/KisinModuleDefs.lean`

Declarations identified: 59.
Declarations shown in the original Lean: 18.

See the Lean context at the end for file-level parameters and notation.

> Known result: the Artin–Schreier–Witt resolution over the tilt. This file treats only the φ−1
> step of Herr's complex, on Witt vectors of the tilt of C_p modulo p^m, and not the Γ-step. Source:
> L. Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
> 
> Part of: Kisin modules: Galois action trivial modulo the variable, Hodge–Tate weights read off
> (known result; see Lib.PadicHodge.WachGamma.Letters).
> 
> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> Artin–Schreier–Witt: φ-1 onto on W(C♭)⊗Z/p^m(1);
> φd − d ∈ W(m♭) forces d ∈ Z/p^m(1) + W(m♭); continuity. Kisin module of a
> lattice inside A_inf, invariant forms, decomposition by unramified embeddings.

## `Lift.DiagTensor`

> For a ℤ_p-representation ρ of Γ on T, the module W(C^♭) ⊗ T; ℤ × Γ acts by (n, g)(w ⊗ t) =
> φ^n j(g)w ⊗ ρ(g)t.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 30)**

```lean
def Lift.DiagTensor (T : Rep ℤ_[p] Γ) := WittCFlat ⊗[ℤ_[p]] T deriving AddCommGroup
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Module}}\left(R, \mathord{\text{DiagTensor}}\left(\rho\right)\right)$.

$$
\mathord{\text{Module}}\left(R, \mathord{\text{DiagTensor}}\left(\rho\right)\right)
$$

**Lean declaration (line 34)**

```lean
instance : Module R (DiagTensor ρ)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{DistribMulAction}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), \mathord{\text{DiagTensor}}\left(\rho\right)\right)$.

$$
\mathord{\text{DistribMulAction}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), \mathord{\text{DiagTensor}}\left(\rho\right)\right)
$$

**Lean declaration (line 38)**

```lean
instance : DistribMulAction (FrobGroup Γ) (DiagTensor ρ)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulCommClass}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), \mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{DiagTensor}}\left(\rho\right)\right)$.

$$
\mathord{\text{SMulCommClass}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), \mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{DiagTensor}}\left(\rho\right)\right)
$$

**Lean declaration (line 41)**

```lean
instance : SMulCommClass (FrobGroup Γ) ℤ_[p] (DiagTensor ρ)
```

## `map`

> For a Z_p-linear map f: T → T', the W(C^♭)-linear map 1 ⊗ f from W(C^♭) ⊗ T to W(C^♭) ⊗ T'.

**Definition**

define $\mathord{\text{map}}$ as $\mathord{\text{f.baseChange}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{DiagTensor}}\left(\rho\right) \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \mathord{\text{DiagTensor}}\left(\mathord{\text{ρ'}}\right)$.

$$
\mathord{\text{map}} = \mathord{\text{f.baseChange}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 44)**

```lean
def map : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' := f.baseChange _
```

## `pair`

> For a Z_p-bilinear map b: T × T' → T'', its W(C^♭)-bilinear extension (W(C^♭) ⊗ T) × (W(C^♭)
> ⊗ T') → W(C^♭) ⊗ T''.

**Definition**

define $\mathord{\text{pair}}$ as $\mathord{\text{baseChangePairing}}\left(b\right)$ with values of type $\mathord{\text{DiagTensor}}\left(\rho\right) \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \mathord{\text{DiagTensor}}\left(\mathord{\text{ρ'}}\right) \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \mathord{\text{DiagTensor}}\left(\mathord{\text{ρ''}}\right)$.

$$
\mathord{\text{pair}} = \mathord{\text{baseChangePairing}}\left(b\right)
$$

**Lean declaration (line 48)**

```lean
def pair : DiagTensor ρ →ₗ[WittCFlat] DiagTensor ρ' →ₗ[WittCFlat] DiagTensor ρ'' :=
  baseChangePairing b
```

## `mk`

> The canonical map (a, t) ↦ a ⊗ t into W(C^♭) ⊗ T, linear over W(C^♭) in a and over Z_p in t.

**Definition**

define $\mathord{\text{mk}}$ as $\mathord{\text{AlgebraTensorModule.mk}}\,\ldots$ with values of type $\mathord{\text{WittCFlat}} \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \rho \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{DiagTensor}}\left(\rho\right)$.

$$
\mathord{\text{mk}} = \mathord{\text{AlgebraTensorModule.mk}}\,\ldots
$$

**Lean declaration (line 52)**

```lean
def mk : WittCFlat →ₗ[WittCFlat] ρ →ₗ[ℤ_[p]] DiagTensor ρ := AlgebraTensorModule.mk ..
```

## `_root_.Lift.diagTensor_induction`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 54)**

```lean
lemma _root_.Lift.diagTensor_induction {P : DiagTensor ρ → Prop} (h : ∀ a t, P (mk a t)) (k : ∀ x y,
  P x → P y →
  P (x + y) := by simp +contextual <;> grind) x : P x := x.induction_on (by simpa using! h 0) h k
```

## `smul_mk`

**Lemma**

For any parameter $m$, $a$, $t$, $m \cdot \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a, t\right)\right)$ equals $\mathord{\text{mk}}\left(m \cdot a, \mathord{\text{ρ.ρ}}\left(\mathord{\text{FrobGroup.snd}}\left(m\right), t\right)\right)$.

$$
\begin{gathered}
\forall\, m, a, t, \\
m \cdot \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a, t\right)\right) = \mathord{\text{mk}}\left(m \cdot a, \mathord{\text{ρ.ρ}}\left(\mathord{\text{FrobGroup.snd}}\left(m\right), t\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
@[simp] lemma smul_mk m a t : m • no_index (mk a t) = mk (m • a) (ρ.ρ (FrobGroup.snd m) t)
```

## `Instance 4`

**Typeclass instance**

Given an instance of $\mathord{\text{SMul}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), R\right)$ is available, an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), R, \mathord{\text{WittCFlat}}\right)$ is available, provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), R, \mathord{\text{DiagTensor}}\left(\rho\right)\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), R, \mathord{\text{DiagTensor}}\left(\rho\right)\right)
$$

**Lean declaration (line 60)**

```lean
instance [SMul (FrobGroup Γ) R] [SMulDistribClass (FrobGroup Γ) R WittCFlat] :
  SMulDistribClass (FrobGroup Γ) R
  (DiagTensor ρ)
```

## `map_mk`

**Lemma**

For any parameter $a$, $t$, $\mathord{\text{map}}\left(f, \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a, t\right)\right)\right)$ equals $\mathord{\text{mk}}\left(a, f\left(t\right)\right)$.

$$
\begin{gathered}
\forall\, a, t, \\
\mathord{\text{map}}\left(f, \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a, t\right)\right)\right) = \mathord{\text{mk}}\left(a, f\left(t\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
@[simp] lemma map_mk a t : map f (no_index (mk a t)) = mk a (f t)
```

## `pair_mk`

**Lemma**

For any parameter $a$, $a'$, $t$, $t'$, $\mathord{\text{pair}}\left(b, \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a, t\right)\right), \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a', t'\right)\right)\right)$ equals $\mathord{\text{mk}}\left(a \cdot a', b\left(t, t'\right)\right)$.

$$
\begin{gathered}
\forall\, a, a', t, t', \\
\mathord{\text{pair}}\left(b, \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a, t\right)\right), \mathord{\text{no\_index}}\left(\mathord{\text{mk}}\left(a', t'\right)\right)\right) = \mathord{\text{mk}}\left(a \cdot a', b\left(t, t'\right)\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
@[simp] lemma pair_mk a a' t t' : pair b (no_index (mk a t)) (no_index (mk a' t')) =
  mk (a * a') (b t t')
```

## `smallPart`

> The A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of W(C^♭) ⊗ ℤ/p^m(1), the image of the ideal
> `Lift.wittMaxIdeal`; here Γ acts on ℤ/p^m by the cyclotomic character.

**Definition**

Given parameter $m$, define $\mathord{\text{smallPart}}\left(m\right)$ as $\mathord{\text{Submodule.map}}\left(\mathord{\text{.toSpanSingleton}}\left(\mathord{\text{\_}}, \mathord{\text{DiagTensor}}\left(\mathord{\text{.of}}\left(\mathord{\text{charRep}}\left(\mathord{\text{QuotSpan}}\left(\left(p^{m} : \mathord{\text{ℤ\_}}\left[p\right]\right)\right), \chi\right)\right)\right), \mathord{\text{.mk}}\left(1, 1\right)\right), \mathord{\text{wittMaxIdeal}}\right)$.

$$
\mathord{\text{smallPart}}\left(m\right) = \mathord{\text{Submodule.map}}\left(\mathord{\text{.toSpanSingleton}}\left(\mathord{\text{\_}}, \mathord{\text{DiagTensor}}\left(\mathord{\text{.of}}\left(\mathord{\text{charRep}}\left(\mathord{\text{QuotSpan}}\left(\left(p^{m} : \mathord{\text{ℤ\_}}\left[p\right]\right)\right), \chi\right)\right)\right), \mathord{\text{.mk}}\left(1, 1\right)\right), \mathord{\text{wittMaxIdeal}}\right)
$$

**Lean declaration (line 82)**

```lean
def smallPart m := Submodule.map (.toSpanSingleton _
  (DiagTensor (.of (charRep (QuotSpan (p ^ m : ℤ_[p])) χ))) (.mk 1 1)) wittMaxIdeal
```

## `FrobGroup.snd_inr`

**Lemma**

For any parameter $g$, $\mathord{\text{snd}}\left(\mathord{\text{.inr}}\left(g\right)\right)$ equals $g$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{snd}}\left(\mathord{\text{.inr}}\left(g\right)\right) = g
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
@[simp] lemma FrobGroup.snd_inr g : snd (.inr g) = g
```

## `FrobGroup.snd_φ`

**Lemma**

$\mathord{\text{snd}}\left(\varphi\right)$ equals $1$.

$$
\mathord{\text{snd}}\left(\varphi\right) = 1
$$

**Lean declaration (line 87)**

```lean
@[simp] lemma FrobGroup.snd_φ : snd φ = 1
```

## `FrobGroup.phi_mul_comm`

**Lemma**

For any parameter $n$, $\mathord{\text{Commute}}\left(\varphi, n\right)$ holds.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{Commute}}\left(\varphi, n\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma FrobGroup.phi_mul_comm n : Commute φ n
```

## `smul_mem_smallPart`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 91)**

```lean
lemma smul_mem_smallPart {m} (g : Γ) {x} : x ∈ smallPart m → inr g • x ∈ smallPart m | ⟨a, h, e⟩ => e ▸ ⟨_,
                           wittMaxIdeal.smul_of_tower_mem (χ g) (mem_wittMaxIdeal.2 (mem_wittMaxIdeal.1 h · ∘ .of_map
                           (MulDistribMulAction.toMulEquiv ..) _)), by simpa [smul_distrib_smul] using! smul_tmul ..⟩
```

## `TateTwist.smallPart_spec`

> Let S be the image of W(𝔪^♭) in M=W(C^♭)⊗ℤ/p^m(1). Then p^m kills M, φ−1 is onto, φd−d∈S
> implies d∈ℤ/p^m(1)+S, S∩ℤ/p^m(1)=0; and for ρ trivial modulo p^m near 1, L: W(C^♭)⊗ρ→M
> linear and any v, L(hv−v)∈S for h near 1.
> 
> Known result: Artin–Schreier–Witt resolution over the tilt.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 100)**

```lean
lemma TateTwist.smallPart_spec {m} {ρ : Rep ℤ_[p] Γ} (h : ∀ y, ∀ᶠ h in nearOne Γ, ∃ w, ρ.ρ h y - y =
  p ^ m • w) (L : DiagTensor ρ →ₗ[WittCFlat] _) : let S := smallPart m
  (∀ d, p ^ m • d = 0 ∧ (∃ e, d = φ • e - e) ∧ (φ • d - d ∈ S → ∃ k, d - .mk 1 k ∈ S))
                  ∧ (∀ k, .mk 1 k ∈ S → k = 0) ∧ ∀ v, ∀ᶠ h in nearOne Γ, L (inr h • v - v) ∈ S := by
  let : ∀ d, p ^ m • d = L 0 := diagTensor_induction (by simp [← map_nsmul, ↓nsmul_quot_eq_zero])
  have s : (.mk · 1 : _ → type_of% (L 0)).Surjective := flip_mk_surjective _ mk_surjective
  have M x : .mk x 1 ∈ smallPart m ↔ _ := exists_congr fun _ ↦ and_congr_right'
    ((tensorQuotEquivQuotSMul ..).apply_eq_iff_eq.symm.trans (comm.trans SModEq.sub_mem))
  simp_all [s.forall, s.exists, mk_surjective.forall, mk_surjective.exists, -map_sub, show ∀ c,
    (.mk 1 (mk _ c) : type_of% (L 0)) = .mk _ 1 from includeRight.commutes, eq_zero_iff_dvd,
    phi_smul_wittCFlat,
    ← DiagTensor.mk.map_sub₂, mem_span_singleton, ← algebraMap_eq_smul_one, sub_eq_iff_eq_add]
  use fun x ↦ ⟨(artin_schreier_witt 1 x).imp (by aesop), fun a _ ⟨w, _⟩ ↦ ?_⟩, fun _ _ ha h ↦ by
    erw [mem_wittMaxIdeal, ← wittVector_map_algebraMap (R := OFlat), ← map_dvd_iff (equiv p).symm,
      map_pow, map_natCast, ← sub_zero ((equiv p).symm _), pow_dvd_sub_iff_coeff_eq] at *
    peel h
    simpa using ha _ ∘ ((coe_inj ..).1 this).subst ∘ .map _, diagTensor_induction (fun x y ↦
    (s (L (.mk 1 y))).rec fun d _ ↦
    ((WittCFlat.eventually_smul_sub_mem x d m).comap _).mp ((h y).mono fun _ ⟨_, _⟩ ↦ by
    erw [← M, DiagTensor.mk.map_smul₂]
    simpa [*, ← map_smul, ← DiagTensor.mk.map_smul₂] using! (·)))
    fun _ _ ↦ (·.mp <| ·.mono (by simp_all [add_sub_add_comm, add_mem]))
  obtain ⟨⟨e, rfl⟩, w, rfl⟩ := a.exists_frobEnd_sub_xi_pow_mul_eq 0, artin_schreier_witt 1 w
  obtain ⟨c⟩ := exists_algebraMap_eq_of_frobenius_eq (toWittResidue e) (by simp_all [wittMaxIdeal,
    toWittResidue, frobEnd_eq_frobenius, WittVector.ext_iff])
  peel exists_algebraMap_eq_of_frobenius_eq (x - (p ^ m * w + ↑(e - c)) : WittCFlat) (by
    simp_all [← phi_smul_wittCFlat, frobGroup_phi_smul, smul_sub, sub_eq_iff_eq_add]; ring)
  exact ⟨e - c, by simp_all [WittCFlat, wittMaxIdeal]⟩
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulCommClass}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{Ainf}}, \mathord{\text{WittCFlat}}\right)$.

$$
\mathord{\text{SMulCommClass}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{Ainf}}, \mathord{\text{WittCFlat}}\right)
$$

**Lean declaration (line 135)**

```lean
instance : SMulCommClass ℤ_[p] Ainf WittCFlat
```

## `saturateBy`

> The saturation of a submodule P of X by a submonoid M: the x in X with mx in P for some m in
> M.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 139)**

```lean
def saturateBy (M : Submonoid R) (P : Submodule R X) := ((torsion' _ _ M).comap P.mkQ).copy
  {x | ∃ r ∈ M, r • x ∈ P} (by simp [← Quotient.mk_smul])
```

## `le_saturateBy`

**Lemma**

For any parameter $M$, $x$, assuming $x$ belongs to $Q$ (denoted by $h$), $x$ belongs to $\mathord{\text{saturateBy}}\left(M, Q\right)$.

$$
\begin{gathered}
\forall\, M, x,\; h : x \in Q, \\
x \in \mathord{\text{saturateBy}}\left(M, Q\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma le_saturateBy {M x} (h : x ∈ Q) : x ∈ saturateBy M Q
```

## `mem_saturateBy_of_smul`

**Lemma**

For any parameter $M$, $r$, $s$, $x$, assuming $r$ divides $s$ (denoted by $d$) and $s$ belongs to $M$ (denoted by $h$), if $r \cdot x$ belongs to $\mathord{\text{saturateBy}}\left(M, Q\right)$, then $x$ belongs to $\mathord{\text{saturateBy}}\left(M, Q\right)$.

$$
\begin{gathered}
\forall\, M, r, s, x,\; d : r \mid s,\; h : s \in M, \\
r \cdot x \in \mathord{\text{saturateBy}}\left(M, Q\right)\;\Longrightarrow \\
x \in \mathord{\text{saturateBy}}\left(M, Q\right)
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma mem_saturateBy_of_smul {M r s x} (d : r ∣ s) (h : s ∈ M) : r • x ∈ saturateBy M Q → x ∈
  saturateBy M Q
```

## `saturateBy_induction`

**Lemma**

For any parameter $\iota$, $x$, parameter of type $\iota \to R$ $f$, parameter of type $X \to \mathord{\text{Prop}}$ $C$, parameter of type $\forall\, x,\quad x \in Q \Longrightarrow C\left(x\right)$ $\mathord{\text{h₀}}$, parameter of type $\forall\, a, x,\quad C\left(f\left(a\right) \cdot x\right) \Longrightarrow C\left(x\right)$ $\mathord{\text{h₁}}$, assuming $x$ belongs to $\mathord{\text{saturateBy}}\left(\mathord{\text{.closure}}\left(\mathord{\text{range}}\left(f\right)\right), Q\right)$ (denoted by $\mathord{\text{hx}}$), $C\left(x\right)$ holds.

$$
\begin{gathered}
\forall\, \iota, x,\; f : \iota \to R,\; C : X \to \mathord{\text{Prop}},\; \mathord{\text{hx}} : x \in \mathord{\text{saturateBy}}\left(\mathord{\text{.closure}}\left(\mathord{\text{range}}\left(f\right)\right), Q\right),\; \mathord{\text{h₀}} : \forall\, x,\quad x \in Q \Longrightarrow C\left(x\right),\; \mathord{\text{h₁}} : \forall\, a, x,\quad C\left(f\left(a\right) \cdot x\right) \Longrightarrow C\left(x\right), \\
C\left(x\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
@[elab_as_elim] lemma saturateBy_induction {ι x} {f : ι → R} {C : X → Prop} (hx : x ∈ saturateBy
  (.closure (range f)) Q) (h₀ : ∀ x ∈ Q, C x) (h₁ : ∀ a x, C (f a • x) → C x) : C x
```

## `Letter`

> The letters of a Kummer chart: the multiplicative group of the field with p^f elements in
> O^♭.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 156)**

```lean
def Letter := (flatFq k.f)ˣ deriving CommGroup, Finite, IsCyclic
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{Letter}}\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{Letter}}\right)
$$

**Lean declaration (line 158)**

```lean
instance : Fintype Letter
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{Invertible}}\left(\left(\mathord{\text{card}}\left(\mathord{\text{Letter}}\right) : \mathord{\text{ℤ\_}}\left[p\right]\right)\right)$.

$$
\mathord{\text{Invertible}}\left(\left(\mathord{\text{card}}\left(\mathord{\text{Letter}}\right) : \mathord{\text{ℤ\_}}\left[p\right]\right)\right)
$$

**Lean declaration (line 160)**

```lean
instance : Invertible (card Letter : ℤ_[p])
```

## `letterFrob`

> The permutation i ↦ i^p of the letters, the units of the field with p^f elements.

**Definition**

define $\mathord{\text{letterFrob}}$ as $\mathord{\text{Units.mapEquiv}}\left(\mathord{\text{frobeniusEquiv}}\left(\mathord{\text{\_}}, p\right).\mathord{\text{toMulEquiv}}\right).1$ with values of type $\mathord{\text{Equiv.Perm}}\left(\mathord{\text{Letter}}\right)$.

$$
\mathord{\text{letterFrob}} = \mathord{\text{Units.mapEquiv}}\left(\mathord{\text{frobeniusEquiv}}\left(\mathord{\text{\_}}, p\right).\mathord{\text{toMulEquiv}}\right).1
$$

**Lean declaration (line 164)**

```lean
def letterFrob : Equiv.Perm Letter := (Units.mapEquiv (frobeniusEquiv _ p).toMulEquiv).1
```

## `letterTeich`

> The multiplicative map sending a letter to its Teichmüller lift in the Witt vectors of the
> field with p^f elements, viewed in the ring S of the chart.

**Definition**

define $\mathord{\text{letterTeich}}$ as $\mathord{\text{algebraMap}}\,\ldots.1.\mathord{\text{comp}}\left(\mathord{\text{teichmuller}}\left(p\right).\mathord{\text{comp}}\left(\mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right)\right)\right)$ with values of type $\mathord{\text{Letter}} \mathbin{\text{→*}} \mathord{\text{k.S}}$.

$$
\mathord{\text{letterTeich}} = \mathord{\text{algebraMap}}\,\ldots.1.\mathord{\text{comp}}\left(\mathord{\text{teichmuller}}\left(p\right).\mathord{\text{comp}}\left(\mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 168)**

```lean
def letterTeich : Letter →* k.S := (algebraMap ..).1.comp ((teichmuller p).comp (Units.coeHom _))
```

## `LetterRoot`

> The elements ζ of O with ζ^q = 1, where q = p^f − 1 is the number of letters of the chart.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 171)**

```lean
abbrev LetterRoot O [Monoid O] := {ζ : O // ζ ^ .card Letter = 1}
```

## `Coeffs`

> A coefficient ring for the Kummer chart k: the integer ring O of a finite extension of ℚ_p
> (`PadicIntegerRing`) with an element ζ satisfying ζ^(p^f − 1) = 1.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 175)**

```lean
structure Coeffs where (O) [commRing : CommRing O] [algebraZp : PadicIntegerRing O p]
                       (ζ : LetterRoot O)
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeSort}}\left(\mathord{\text{Coeffs}}, \mathord{\text{Type}}\right)$.

$$
\mathord{\text{CoeSort}}\left(\mathord{\text{Coeffs}}, \mathord{\text{Type}}\right)
$$

**Lean declaration (line 180)**

```lean
instance : CoeSort Coeffs Type
```

## `JumpLattice`

> A lattice Y, crystalline over Γ', with finite sets U_i of integers containing its jumps at
> every embedding γ of O with γ(ζ) = θ(ω(i)), for each letter i.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 184)**

```lean
structure JumpLattice (O : Coeffs) extends toGalLattice : GalLattice O Γ where
  (U : _ → _) /-- one set of integers for each embedding of `O` -/ (embJumps)
  /-- the lattice is crystalline on `Γ'` and has its jumps at the embedding `g` in `embJumps g` -/
  inClass : InClass (.map Γ'.subtype ⊤) ⊥ embJumps toGalLattice
  /-- `U i` contains `embJumps g` for the embeddings `g` above the letter `i` -/
  embJumps_subset {g i} : g O.ζ = (theta (letterTeich i)).1 → embJumps g ⊆ U i
```

## `Letter.stepBack`

> The letter a steps before i: the image of i under the a-th power of the inverse of the
> permutation x ↦ x^p.

**Abbreviation**

define $\mathord{\text{Letter.stepBack}}$ as $\left(\mathord{\text{k.letterFrob}}^{a}\right)^{-1}\left(i\right)$.

$$
\mathord{\text{Letter.stepBack}} = \left(\mathord{\text{k.letterFrob}}^{a}\right)^{-1}\left(i\right)
$$

**Lean declaration (line 195)**

```lean
@[simp] abbrev Letter.stepBack := (k.letterFrob ^ a)⁻¹ i
```

## `stdExponent`

> The exponent at φ^a E on the line of the jump u that is 0 for a < l and −u for a ≥ l.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 198)**

```lean
@[grind] def stdExponent := if a < l then 0 else -u
```

## `Ambient`

> The module W(C^♭)⊗L for the lattice underlying L.

**Abbreviation**

define $\mathord{\text{Ambient}}$ as $\mathord{\text{DiagTensor}}\left(\mathord{\text{.of}}\left(\mathord{\text{overZp}}\left(\mathord{\text{L.ρ}}\right)\right)\right)$.

$$
\mathord{\text{Ambient}} = \mathord{\text{DiagTensor}}\left(\mathord{\text{.of}}\left(\mathord{\text{overZp}}\left(\mathord{\text{L.ρ}}\right)\right)\right)
$$

**Lean declaration (line 203)**

```lean
abbrev Ambient := DiagTensor (.of (overZp L.ρ))
```

## `wittMap`

> For an O-linear map F between the lattices underlying L and L', the W(C^♭)-linear map 1 ⊗ F
> from W(C^♭) ⊗ L to W(C^♭) ⊗ L'.

**Abbreviation**

Given parameter of type $\mathord{\text{L.Carrier}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{L'.Carrier}}$ $F$, define $\mathord{\text{wittMap}}\left(F\right)$ as $\mathord{\text{DiagTensor.map}}\left(F\right)$ with values of type $\mathord{\text{L.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \mathord{\text{L'.Ambient}}$.

$$
\mathord{\text{wittMap}}\left(F\right) = \mathord{\text{DiagTensor.map}}\left(F\right)
$$

**Lean declaration (line 207)**

```lean
abbrev wittMap (F : L.Carrier →ₗ[O] L'.Carrier) : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  DiagTensor.map F
```

## `ainfLattice`

> The A_inf-submodule of W(C^♭) ⊗ L spanned by the elements 1 ⊗ y, y in L.

**Definition**

define $\mathord{\text{ainfLattice}}$ as $\mathord{\text{span}}\left(\mathord{\text{Ainf}}, \left(M := \mathord{\text{L.Ambient}}\right), \mathord{\text{range}}\left(\mathord{\text{DiagTensor.mk}}\left(1\right)\right)\right)$.

$$
\mathord{\text{ainfLattice}} = \mathord{\text{span}}\left(\mathord{\text{Ainf}}, \left(M := \mathord{\text{L.Ambient}}\right), \mathord{\text{range}}\left(\mathord{\text{DiagTensor.mk}}\left(1\right)\right)\right)
$$

**Lean declaration (line 211)**

```lean
def ainfLattice := span Ainf (M := L.Ambient) (range (DiagTensor.mk 1))
```

## `Functional`

> The type of A_inf-linear maps from W(C^♭) ⊗ L to B_dR.

**Abbreviation**

define $\mathord{\text{Functional}}$ as $\mathord{\text{L.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{Ainf}}}} \mathord{\text{BdR}}$.

$$
\mathord{\text{Functional}} = \mathord{\text{L.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{Ainf}}}} \mathord{\text{BdR}}
$$

**Lean declaration (line 214)**

```lean
abbrev Functional := L.Ambient →ₗ[Ainf] BdR
```

## `forms`

> The set of A_inf-linear maps μ: W(C^♭) ⊗ L → B_dR that are Γ'-equivariant on 1 ⊗ L, that is,
> μ(1 ⊗ gt) = g·μ(1 ⊗ t).

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 218)**

```lean
def forms := {μ : L.Functional | ∀ t (g : k.Γ'), μ (.mk 1 (L.ρ g t)) = toGp g.1 • μ (.mk 1 t)}
```

## `frobGroup_smul_smul`

**Lemma**

For any parameter of type $\mathord{\text{FrobGroup}}\left(\Gamma\right)$ $m$, parameter of type $\mathord{\text{Ainf}}$ $r$, parameter of type $\mathord{\text{L.Ambient}}$ $x$, $m \cdot r \cdot x$ equals $\left(m \cdot r\right) \cdot m \cdot x$.

$$
\begin{gathered}
\forall\, m : \mathord{\text{FrobGroup}}\left(\Gamma\right),\; r : \mathord{\text{Ainf}},\; x : \mathord{\text{L.Ambient}}, \\
m \cdot r \cdot x = \left(m \cdot r\right) \cdot m \cdot x
\end{gathered}
$$

**Lean declaration (line 220)**

```lean
lemma frobGroup_smul_smul (m : FrobGroup Γ) (r : Ainf) (x : L.Ambient) : m • r • x =
  (m • r) • m • x
```

## `semilinearAct`

> The action of an element m of ℤ × Γ on W(C^♭) ⊗ L, as a map semilinear for the action of m
> on A_inf.

**Definition**

Given parameter of type $\mathord{\text{FrobGroup}}\left(\Gamma\right)$ $m$, define $\mathord{\text{semilinearAct}}\left(m\right)$ as $\left\langle \left\langle \mathord{\text{\_}}, \mathord{\text{smul\_add}}\left(m\right) \right\rangle, \mathord{\text{frobGroup\_smul\_smul}}\left(m\right) \right\rangle$ with values of type $\mathord{\text{L.Ambient}} \mathbin{\text{→ₛₗ}_{\mathord{\text{MulSemiringAction.toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{Ainf}}, m\right)}} \mathord{\text{L.Ambient}}$.

$$
\mathord{\text{semilinearAct}}\left(m\right) = \left\langle \left\langle \mathord{\text{\_}}, \mathord{\text{smul\_add}}\left(m\right) \right\rangle, \mathord{\text{frobGroup\_smul\_smul}}\left(m\right) \right\rangle
$$

**Lean declaration (line 225)**

```lean
@[simps] def semilinearAct (m : FrobGroup Γ) : L.Ambient →ₛₗ[MulSemiringAction.toRingHom _ Ainf m]
  L.Ambient := ⟨⟨_, smul_add m⟩, frobGroup_smul_smul m⟩
```

## `kisinAinf`

> The A_inf-module of the x in A_inf[1/τ] ⊗ L with μ(φ^n x) in B_dR^+ for all n ≥ 1 and all μ
> in `Lift.KummerChart.JumpLattice.forms`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 230)**

```lean
def kisinAinf := saturateBy (.powers tau) L.ainfLattice ⊓ ⟨⟨⟨{x | ∀ n, ∀ μ ∈ L.forms, μ (φ ^ (n + 1)
  • x) ∈ hodgeFil 0}, by aesop⟩, by simp⟩, by simp_all [frobGroup_smul_smul, smul_of_tower_mem]⟩
```

## `crysForms`

> The invariant functionals μ (`Lift.KummerChart.JumpLattice.forms`) whose restriction to 1 ⊗ L
> comes from a Z_p-linear map of L into the crystalline period ring B.

**Definition**

define $\mathord{\text{crysForms}}$ as $\left\{ \mu \in \mathord{\text{L.forms}} \;\middle|\; \exists\, l : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{Bcris}},\quad \forall\, t,\quad \mu\left(\mathord{\text{.mk}}\left(1, t\right)\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, l\left(t\right)\right) \right\}$.

$$
\mathord{\text{crysForms}} = \left\{ \mu \in \mathord{\text{L.forms}} \;\middle|\; \exists\, l : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{Bcris}},\quad \forall\, t,\quad \mu\left(\mathord{\text{.mk}}\left(1, t\right)\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, l\left(t\right)\right) \right\}
$$

**Lean declaration (line 235)**

```lean
def crysForms := {μ ∈ L.forms | ∃ l : _ →ₗ[ℤ_[p]] Bcris, ∀ t, μ (.mk 1 t) = algebraMap _ _ (l t)}
```

## `valueFieldPoints`

> For an A_inf-submodule Q of W(C^♭) ⊗ L, the S-submodule of x in Q with μ(x) in the field 𝒦₀
> (`Lift.KummerChart.valueField` 0) for every Γ'-equivariant form μ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 239)**

```lean
def valueFieldPoints (Q : Submodule Ainf L.Ambient) : Submodule k.S L.Ambient := ⟨⟨⟨{x ∈ Q | ∀ μ ∈
  forms, μ x ∈ valueField 0}, by aesop⟩, by simp⟩, fun s _ ↦ .imp (smul_mem _ _) (by
  simpa [phiInvToBdR, smul_def'] using! mul_mem (phiInvToBdR_mem_valueField s) <| · · ·)⟩
```

## `kisinModule`

> The Kisin module of L: the S-module of the x in `Lift.KummerChart.JumpLattice.kisinAinf` on
> which all Γ'-equivariant forms take values in the field 𝒦₀ (`Lift.KummerChart.valueField`).

**Abbreviation**

define $\mathord{\text{kisinModule}}$ as $\mathord{\text{valueFieldPoints}}\left(\mathord{\text{L.kisinAinf}}\right)$.

$$
\mathord{\text{kisinModule}} = \mathord{\text{valueFieldPoints}}\left(\mathord{\text{L.kisinAinf}}\right)
$$

**Lean declaration (line 245)**

```lean
abbrev kisinModule := valueFieldPoints L.kisinAinf
```

## `frobKisinAinf`

> The A_inf-submodule φ^l(M) of W(C^♭) ⊗ L: the x with φ^{−l}x in M =
> `Lift.KummerChart.JumpLattice.kisinAinf`.

**Definition**

define $\mathord{\text{frobKisinAinf}}$ as $\mathord{\text{L.kisinAinf.comap}}\left(\mathord{\text{semilinearAct}}\left(\left(\varphi^{l}\right)^{-1}\right)\right)$.

$$
\mathord{\text{frobKisinAinf}} = \mathord{\text{L.kisinAinf.comap}}\left(\mathord{\text{semilinearAct}}\left(\left(\varphi^{l}\right)^{-1}\right)\right)
$$

**Lean declaration (line 249)**

```lean
def frobKisinAinf := L.kisinAinf.comap (semilinearAct (φ ^ l)⁻¹)
```

## `kisinLocAinf`

> The module M = `Lift.KummerChart.JumpLattice.kisinAinf` with all φ^a E inverted: the x in W(C^♭)
> ⊗ L that some finite product of the φ^a E multiplies into M.

**Definition**

define $\mathord{\text{kisinLocAinf}}$ as $\mathord{\text{saturateBy}}\left(\left(\mathord{\text{.closure}}\left(\left(\mathord{\text{range}}\left(\left(\mathord{\text{k.frobE}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)\right)\right)\right), \mathord{\text{L.kisinAinf}}\right)$.

$$
\mathord{\text{kisinLocAinf}} = \mathord{\text{saturateBy}}\left(\left(\mathord{\text{.closure}}\left(\left(\mathord{\text{range}}\left(\left(\mathord{\text{k.frobE}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)\right)\right)\right), \mathord{\text{L.kisinAinf}}\right)
$$

**Lean declaration (line 253)**

```lean
def kisinLocAinf := saturateBy (.closure (range (k.frobE · |>.1))) L.kisinAinf
```

## `kisinLoc`

> The Kisin module N with all φ^a E inverted: the x in W(C^♭) ⊗ L that some product of the φ^a
> E multiplies into N.

**Definition**

define $\mathord{\text{kisinLoc}}$ as $\mathord{\text{L.valueFieldPoints}}\left(\mathord{\text{kisinLocAinf}}\right)$.

$$
\mathord{\text{kisinLoc}} = \mathord{\text{L.valueFieldPoints}}\left(\mathord{\text{kisinLocAinf}}\right)
$$

**Lean declaration (line 257)**

```lean
def kisinLoc := L.valueFieldPoints kisinLocAinf
```

## `Hom`

> A Γ-equivariant O-linear map L → L' between lattices with the same element ζ.

**Abbreviation**

define $\mathord{\text{Hom}}$ as $\mathord{\text{L.ρ.IntertwiningMap}}\left(\mathord{\text{L'.ρ}}\right)$.

$$
\mathord{\text{Hom}} = \mathord{\text{L.ρ.IntertwiningMap}}\left(\mathord{\text{L'.ρ}}\right)
$$

**Lean declaration (line 260)**

```lean
abbrev Hom := L.ρ.IntertwiningMap L'.ρ
```

## `Hom.wittMap`

> For an equivariant map F : L → L', the W(C^♭)-linear map W(C^♭)⊗L → W(C^♭)⊗L' obtained by
> extension of scalars.

**Abbreviation**

Given parameter $L'$, parameter of type $\mathord{\text{Hom}}\left(L'\right)$ $F$, define $\mathord{\text{Hom.wittMap}}\left(L', F\right)$ as $\mathord{\text{L.wittMap}}\left(\mathord{\text{\_}}, \mathord{\text{F.1}}\right)$.

$$
\mathord{\text{Hom.wittMap}}\left(L', F\right) = \mathord{\text{L.wittMap}}\left(\mathord{\text{\_}}, \mathord{\text{F.1}}\right)
$$

**Lean declaration (line 264)**

```lean
abbrev Hom.wittMap {L'} (F : Hom L') := L.wittMap _ F.1
```

## `mulZeta`

> Scalar multiplication on L by the root of unity ζ of the coefficient ring O, as an
> equivariant map from L to itself.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 268)**

```lean
def mulZeta : L.Hom L := ⟨.lsmul _ _ O.ζ, by aesop⟩
```

## `letterOp`

> The endomorphism ω(i)⁻¹ζ of W(C^♭) ⊗ L, with ζ acting through L and ω(i), the Teichmüller
> lift of the letter i, as a scalar.

**Definition**

define $\mathord{\text{letterOp}}$ as $\mathord{\text{k.letterTeich}}\left(i^{-1}\right) \cdot \mathord{\text{L.mulZeta.wittMap}}$.

$$
\mathord{\text{letterOp}} = \mathord{\text{k.letterTeich}}\left(i^{-1}\right) \cdot \mathord{\text{L.mulZeta.wittMap}}
$$

**Lean declaration (line 272)**

```lean
def letterOp := k.letterTeich i⁻¹ • L.mulZeta.wittMap
```

## `letterPart`

> The part of W(C^♭) ⊗ L at the letter i: the A_inf-submodule on which ζ acts as the
> Teichmüller lift ω(i).

**Definition**

define $\mathord{\text{letterPart}}$ as $\left(\mathord{\text{L.letterOp}}\left(i\right) - 1\right).\mathord{\text{ker.restrictScalars}}\left(\mathord{\text{Ainf}}\right)$.

$$
\mathord{\text{letterPart}} = \left(\mathord{\text{L.letterOp}}\left(i\right) - 1\right).\mathord{\text{ker.restrictScalars}}\left(\mathord{\text{Ainf}}\right)
$$

**Lean declaration (line 276)**

```lean
def letterPart := (L.letterOp i - 1).ker.restrictScalars Ainf
```

## `letterProj`

> The endomorphism q⁻¹ Σ_{n<q} (ω(i)⁻¹ζ)^n of W(C^♭) ⊗ L, q = p^f − 1; it projects to the
> letter i when ζ^q = 1.

This declaration is shown in the original Lean. Unsupported term ⅟.

**Lean declaration (line 280)**

```lean
def letterProj := ⅟(card Letter : ℤ_[p]) • ∑ n ∈ .range (card Letter), L.letterOp i ^ n
```

## `formsOfType`

> The A_inf-linear μ: W(C^♭) ⊗ L → B_dR that are Γ'-equivariant on 1 ⊗ L and send the
> projection of 1 ⊗ L to the letter i into t^{−u}B_dR^+.

**Definition**

define $\mathord{\text{formsOfType}}$ as $\left\{ \mu \in \mathord{\text{L.forms}} \;\middle|\; \forall\, t,\quad \mu\left(\mathord{\text{L.letterProj}}\left(i, \mathord{\text{.mk}}\left(1, t\right)\right)\right) \in \mathord{\text{hodgeFil}}\left(-u\right) \right\}$.

$$
\mathord{\text{formsOfType}} = \left\{ \mu \in \mathord{\text{L.forms}} \;\middle|\; \forall\, t,\quad \mu\left(\mathord{\text{L.letterProj}}\left(i, \mathord{\text{.mk}}\left(1, t\right)\right)\right) \in \mathord{\text{hodgeFil}}\left(-u\right) \right\}
$$

**Lean declaration (line 284)**

```lean
def formsOfType := {μ ∈ L.forms | ∀ t, μ (L.letterProj i (.mk 1 t)) ∈ hodgeFil (-u)}
```

## `jumpMultiplicity`

> The total multiplicity of the Hodge–Tate jump u of L over all embeddings γ of O in ℂ_p above
> the letter i, that is, with γ(ζ) = θ(ω(i)).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 288)**

```lean
abbrev jumpMultiplicity := ∑ γ with γ O.ζ = ↑(theta (k.letterTeich i)), jump L.ρ γ u
```

## `fracSpan`

> The x in W(C^♭) ⊗ L that some non-zero element of A_inf multiplies into the A_inf-span of 1
> ⊗ L.

**Abbreviation**

define $\mathord{\text{fracSpan}}$ as $\mathord{\text{saturateBy}}\left(\mathord{\text{nonZeroDivisors}}\left(\mathord{\text{\_}}\right), \mathord{\text{L.ainfLattice}}\right)$.

$$
\mathord{\text{fracSpan}} = \mathord{\text{saturateBy}}\left(\mathord{\text{nonZeroDivisors}}\left(\mathord{\text{\_}}\right), \mathord{\text{L.ainfLattice}}\right)
$$

**Lean declaration (line 292)**

```lean
abbrev fracSpan := saturateBy (nonZeroDivisors _) L.ainfLattice
```

## `jumpBound`

> The least natural number a such that all Hodge–Tate jumps of L, as a Z_p-representation of
> Γ', lie in [−a, a]; it is 0 if there is none.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 296)**

```lean
def jumpBound :=
  sInf {a : ℕ | ∀ u, jump ((overZp L.ρ).comp k.Γ'.subtype) (ofId ..) u ≠ 0 → -a ≤ u ∧ u ≤ a}
```

## `valueAt`

> For an A_inf-linear μ: W(C^♭) ⊗ L → B_dR, the map μ ∘ φ^{−a}, semilinear along
> `Lift.phiInvToBdR` a: A_inf → B_dR, which is φ^{−a} followed by the structure map.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 301)**

```lean
def valueAt (μ : L.Functional) : L.Ambient →ₛₗ[phiInvToBdR a] BdR :=
  ⟨μ.1.comp (semilinearAct (φ ^ a)⁻¹).1, by simp [phiInvToBdR, smul_def']⟩
```

## Lean context

```lean
noncomputable section

section

open TensorProduct

variable {p} [ThePrime p] [Γ : GroupOverGp p] {ρ ρ' ρ'' : Rep ℤ_[p] Γ} (f : ρ →ₗ[ℤ_[p]] ρ')
  (b : ρ →ₗ[ℤ_[p]] ρ' →ₗ[ℤ_[p]] ρ'') {R R'} [Semiring R] [Module R WittCFlat] [SMulCommClass ℤ_[p] R
  WittCFlat] [Semiring R'] [Module R' WittCFlat] [SMulCommClass ℤ_[p] R' WittCFlat] [SMul R R']
  [IsScalarTower R R' WittCFlat]

namespace Lift.DiagTensor

end Lift.DiagTensor

end

namespace Lift

section

open Algebra TensorProduct Ideal Ideal.Quotient FrobGroup algebraMap WittVector Witt

variable {p} [ThePrime p] [Γ : GroupOverGp p]

end

open WittVector Submodule Set FrobGroup Module Fintype Algebra

variable {p} [ThePrime p] [Γ : GroupOverGp p] [k :
  KummerChart Γ] {R X} [CommRing R] [AddCommGroup X] [Module R X] {Q : Submodule R X}

namespace KummerChart

attribute [instance] Coeffs.commRing Coeffs.algebraZp

variable {k O} {L : JumpLattice O} (L' : JumpLattice O) (i : Letter) (l a : ℕ) (u : ℤ)

namespace JumpLattice
```
