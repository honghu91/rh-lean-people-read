# Mathematical notes on `LiftCharacters.lean`

Source file `src/New/Seesaw/LiftCharacters.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> Part of: Trading denominators at the level prime for a column operator (see
> New.Columns.TwistedHeckeType).
> 
> This file: Column level at N read as conjugated mirabolic group; restriction keeps valuation, size.
> Index bound at N for preimage of the lattice under the Gauss-sum operator power. Splitting
> characters of the chain: unramified above the level prime, double splitting.

## `Data.GaugeLe.restrictToY_of_diag`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)$ $d$, parameter $c$, $\varphi$, parameter of type $\mathord{\text{GaugeLe}}\left(d, c, \varphi\right)$ $h$, assuming For any parameter $\tau$, $\mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right), \mathord{\text{d.1}}\right)$ equals $\mathord{\text{diagGL}}\left(\left(\mathord{\text{ite}}\left(\mathord{\cdot}.\mathord{\text{isLeft}}, 1, \mathord{\text{ite}}\left(\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \in \mathord{\text{D.piPlaces}}, \mathord{\text{.mk0}}\left(\uparrow \mathord{\text{D.N}}, \mathord{\text{out}}\right), 1\right)\right)\right)\right)$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{GaugeLe}}\left(1, c, \mathord{\text{D.restrictToY}}\left(\varphi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, d : \mathord{\text{Gf}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right),\; \mathord{\text{hs}} : \forall\, \tau,\quad \mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right), \mathord{\text{d.1}}\right) = \mathord{\text{diagGL}}\left(\left(\mathord{\text{ite}}\left(\mathord{\cdot}.\mathord{\text{isLeft}}, 1, \mathord{\text{ite}}\left(\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \in \mathord{\text{D.piPlaces}}, \mathord{\text{.mk0}}\left(\uparrow \mathord{\text{D.N}}, \mathord{\text{out}}\right), 1\right)\right)\right)\right),\; c, \varphi,\; h : \mathord{\text{GaugeLe}}\left(d, c, \varphi\right), \\
\mathord{\text{GaugeLe}}\left(1, c, \mathord{\text{D.restrictToY}}\left(\varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma Data.GaugeLe.restrictToY_of_diag {d : Gf _ _} (hs : ∀ τ, .map (adeleExtension (weightEmbedding
  ιₚ τ)) d.1 = diagGL (ite ·.isLeft 1 (ite (star (inducedPlace τ) ∈ D.piPlaces) (.mk0 ↑D.N out) 1)))
  {c φ} (h : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ)
```

## `Data.GaugeLe.restrictToY`

> Let p ≠ N be prime and ι : ℂ → ℂ_p. If the gauge at ι of φ(g) on the lattice of g is at most
> c for all g, the same holds for the restriction of φ to Y_m.

**Lemma**

For any parameter $c$, $\varphi$, assuming $p$ does not equal $\mathord{\text{D.N}}$ (denoted by $\mathord{\text{hp}}$), if $\mathord{\text{GaugeLe}}\left(1, c, \varphi\right)$ holds, then $\mathord{\text{GaugeLe}}\left(1, c, \mathord{\text{D.restrictToY}}\left(\varphi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : p \ne \mathord{\text{D.N}},\; c, \varphi, \\
\mathord{\text{GaugeLe}}\left(1, c, \varphi\right)\;\Longrightarrow \\
\mathord{\text{GaugeLe}}\left(1, c, \mathord{\text{D.restrictToY}}\left(\varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma Data.GaugeLe.restrictToY (hp : p ≠ D.N) {c φ} :
    GaugeLe 1 c φ → GaugeLe 1 c (D.restrictToY φ)
```

## `Data.weylNormSq_restrictToY_le`

**Lemma**

For any parameter of type $\mathbb{C} \mathbin{\text{→+*}} \mathbb{C}$ $\sigma$, parameter $\varphi$, $h$, $\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{D.restrictToY}}\left(\varphi\right).1\left(h\right)\right)$ is less than or equal to $\mathord{\text{.exp}}\left(\mathord{\text{D.x}}^{70} - \left(\sum_{\tau} \mathord{\text{D.branchExp}}\left(\tau\right) : \mathbb{R}\right) \cdot \mathord{\text{.log}}\left(\mathord{\text{D.N}}\right)\right) \cdot \mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{φ.1}}\left(\mathord{\text{D.borderU}}\left(h\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \sigma : \mathbb{C} \mathbin{\text{→+*}} \mathbb{C},\; \varphi, h, \\
\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{D.restrictToY}}\left(\varphi\right).1\left(h\right)\right) \le \mathord{\text{.exp}}\left(\mathord{\text{D.x}}^{70} - \left(\sum_{\tau} \mathord{\text{D.branchExp}}\left(\tau\right) : \mathbb{R}\right) \cdot \mathord{\text{.log}}\left(\mathord{\text{D.N}}\right)\right) \cdot \mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{φ.1}}\left(\mathord{\text{D.borderU}}\left(h\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma Data.weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) φ h : weylNormSq (σ ∘ (D.restrictToY φ).1 h) ≤
  .exp (D.x ^ 70 - (∑ τ, D.branchExp τ : ℝ) * .log D.N) * weylNormSq (σ ∘ φ.1 (D.borderU h))
```

## `Data.nonInducedPlaces`

> The set of complex conjugates of the primes `Data.inducedPlace` τ of E above p, as τ runs over
> the embeddings in the CM type Φ.

**Definition**

define $\mathord{\text{Data.nonInducedPlaces}}$ as $\mathord{\text{univ.image}}\left(\tau \mapsto \mathord{\text{star}}\left(\mathord{\text{D.inducedPlace}}\left(\tau\right)\right)\right)$.

$$
\mathord{\text{Data.nonInducedPlaces}} = \mathord{\text{univ.image}}\left(\tau \mapsto \mathord{\text{star}}\left(\mathord{\text{D.inducedPlace}}\left(\tau\right)\right)\right)
$$

**Lean declaration (line 55)**

```lean
noncomputable def Data.nonInducedPlaces := univ.image fun τ ↦ star (D.inducedPlace τ)
```

## `Data.isSplitLevel_nonInducedPlaces`

**Lemma**

assuming an instance of $\mathord{\text{PadicPlace}}\left(\mathord{\text{D.N}}\right)$ is available, $\mathord{\text{IsSplitLevel}}\left(\mathord{\text{D.nonInducedPlaces}}, \mathord{\text{D.N}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicPlace}}\left(\mathord{\text{D.N}}\right)\right], \\
\mathord{\text{IsSplitLevel}}\left(\mathord{\text{D.nonInducedPlaces}}, \mathord{\text{D.N}}\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Data.isSplitLevel_nonInducedPlaces [PadicPlace D.N] : IsSplitLevel D.nonInducedPlaces
  D.N
```

## `Data.diagPointN`

> The finite adelic unitary point on X_j supported on S ∪ S̄, with component diag(1, …, 1, N)
> at the w in S dividing π and 1 at the other w in S; S = `Data.nonInducedPlaces` above N.

**Abbreviation**

Given parameter $j$, define $\mathord{\text{Data.diagPointN}}\left(j\right)$ as $\mathord{\text{l.embedGL}}\left(\mathord{\text{diagN}}\left(\mathord{\text{D.InitIndex}}\left(j\right), \mathord{\text{D.piPlaces}}\right)\right)$.

$$
\mathord{\text{Data.diagPointN}}\left(j\right) = \mathord{\text{l.embedGL}}\left(\mathord{\text{diagN}}\left(\mathord{\text{D.InitIndex}}\left(j\right), \mathord{\text{D.piPlaces}}\right)\right)
$$

**Lean declaration (line 67)**

```lean
noncomputable abbrev Data.diagPointN j := l.embedGL (diagN (D.InitIndex j) D.piPlaces)
```

## `Data.conjEmbedGL`

> The homomorphism from GL(∏_{w∈S} E_w) to the finite adelic unitary group of X_j given by
> `IsSplitLevel.embedGL` followed by conjugation g ↦ dgd⁻¹, d = `Data.diagPointN` j.

**Definition**

Given parameter $j$, define $\mathord{\text{Data.conjEmbedGL}}\left(j\right)$ as $\mathord{\text{MulAut.conj}}\left(\mathord{\text{D.diagPointN}}\left(j\right)\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{l.embedGL}}\right)$.

$$
\mathord{\text{Data.conjEmbedGL}}\left(j\right) = \mathord{\text{MulAut.conj}}\left(\mathord{\text{D.diagPointN}}\left(j\right)\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{l.embedGL}}\right)
$$

**Lean declaration (line 71)**

```lean
noncomputable def Data.conjEmbedGL j := (MulAut.conj (D.diagPointN j)).toMonoidHom.comp l.embedGL
```

## `Data.nonInducedRep`

> The representation of the general linear group over ∏_{w∈S} E_w on smooth forms of stage j,
> by right translation through the conjugated embedding `Data.conjEmbedGL`.

**Abbreviation**

Given parameter $j$, define $\mathord{\text{Data.nonInducedRep}}\left(j\right)$ as $\mathord{\text{Rep.of}}\left(\left(X := \mathord{\text{D.Stage}}\left(j\right)\right), \mathord{\text{smoothFormRep}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{D.conjEmbedGL}}\left(j\right)\right)\right)$.

$$
\mathord{\text{Data.nonInducedRep}}\left(j\right) = \mathord{\text{Rep.of}}\left(\left(X := \mathord{\text{D.Stage}}\left(j\right)\right), \mathord{\text{smoothFormRep}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{D.conjEmbedGL}}\left(j\right)\right)\right)
$$

**Lean declaration (line 75)**

```lean
noncomputable abbrev Data.nonInducedRep j :=
  Rep.of (X := D.Stage j) ((smoothFormRep ..).comp (D.conjEmbedGL j))
```

## `Data.adeleExtension_map_diagN`

**Lemma**

For any parameter $j$, $S$, $\tau$, $\mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right), \mathord{\text{l.embedGL}}\left(\mathord{\text{diagN}}\left(\mathord{\text{D.InitIndex}}\left(j\right), S\right)\right).1\right)$ equals $\mathord{\text{diagGL}}\left(\left(\mathord{\text{ite}}\left(\mathord{\cdot}.\mathord{\text{isLeft}}, 1, \mathord{\text{ite}}\left(\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \in S, \mathord{\text{.mk0}}\left(\uparrow \mathord{\text{D.N}}, \mathord{\text{out}}\right), 1\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, j, S, \tau, \\
\mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right), \mathord{\text{l.embedGL}}\left(\mathord{\text{diagN}}\left(\mathord{\text{D.InitIndex}}\left(j\right), S\right)\right).1\right) = \mathord{\text{diagGL}}\left(\left(\mathord{\text{ite}}\left(\mathord{\cdot}.\mathord{\text{isLeft}}, 1, \mathord{\text{ite}}\left(\mathord{\text{star}}\left(\mathord{\text{inducedPlace}}\left(\tau\right)\right) \in S, \mathord{\text{.mk0}}\left(\uparrow \mathord{\text{D.N}}, \mathord{\text{out}}\right), 1\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma Data.adeleExtension_map_diagN j S τ : .map (adeleExtension (weightEmbedding ιₚ τ))
  (l.embedGL (diagN (D.InitIndex j) S)).1 = diagGL (ite ·.isLeft 1
  (ite (star (inducedPlace τ) ∈ S) (.mk0 ↑D.N out) 1))
```

## `Data.lastColDatum_conj_ne_zero_iff`

**Lemma**

For any parameter $j$, parameter of type $\mathord{\text{Gf}}\left(\mathord{\text{\_}}, \mathord{\text{D.X}}\left(j\right)\right)$ $k$, $\mathord{\text{l.lastColDatum}}\left(\mathord{\text{lastBasisVector}}, \mathord{\text{atPlaces}}\left(\mathord{\text{\_}}, \mathord{\text{D.diagPointN}}\left(j\right)^{-1} \cdot k \cdot \mathord{\text{D.diagPointN}}\left(j\right)\right).1\right)$ does not equal $0$ if and only if (For any parameter $w$, if $w$ belongs to $\mathord{\text{D.nonInducedPlaces}}$, then (For any parameter $b$, $c$, $v\left(\mathord{\text{k.atPlace}}\left(w, b, c\right)\right)$ is less than or equal to $1$) and ((if $\mathord{\text{star}}\left(w\right)$ belongs to $\mathord{\text{D.piPlaces}}$, then For any parameter $b$, $v\left(\left(k^{-1}.\mathord{\text{atPlace}}\left(\mathord{\text{star}}\left(w\right)\right).1 - 1\right)\left(\mathord{\text{.inr}}\left(\left(\right)\right), b\right)\right)$ is less than or equal to $\mathord{\text{exp}}\left(-1\right)$) and (if $w$ belongs to $\mathord{\text{D.piPlaces}}$, then For any parameter $b$, $v\left(\left(\mathord{\text{k.atPlace}}\left(w\right).1 - 1\right)\left(\mathord{\text{.inr}}\left(\left(\right)\right), b\right)\right)$ is less than or equal to $\mathord{\text{exp}}\left(-1\right)$))).

$$
\begin{gathered}
\forall\, j,\; k : \mathord{\text{Gf}}\left(\mathord{\text{\_}}, \mathord{\text{D.X}}\left(j\right)\right), \\
\mathord{\text{l.lastColDatum}}\left(\mathord{\text{lastBasisVector}}, \mathord{\text{atPlaces}}\left(\mathord{\text{\_}}, \mathord{\text{D.diagPointN}}\left(j\right)^{-1} \cdot k \cdot \mathord{\text{D.diagPointN}}\left(j\right)\right).1\right) \ne 0 \iff \left(\forall\, w,\quad w \in \mathord{\text{D.nonInducedPlaces}} \Longrightarrow \left(\forall\, b, c,\quad v\left(\mathord{\text{k.atPlace}}\left(w, b, c\right)\right) \le 1\right) \land \left(\mathord{\text{star}}\left(w\right) \in \mathord{\text{D.piPlaces}} \Longrightarrow \left(\forall\, b,\quad v\left(\left(k^{-1}.\mathord{\text{atPlace}}\left(\mathord{\text{star}}\left(w\right)\right).1 - 1\right)\left(\mathord{\text{.inr}}\left(\left(\right)\right), b\right)\right) \le \mathord{\text{exp}}\left(-1\right)\right)\right) \land \left(w \in \mathord{\text{D.piPlaces}} \Longrightarrow \left(\forall\, b,\quad v\left(\left(\mathord{\text{k.atPlace}}\left(w\right).1 - 1\right)\left(\mathord{\text{.inr}}\left(\left(\right)\right), b\right)\right) \le \mathord{\text{exp}}\left(-1\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma Data.lastColDatum_conj_ne_zero_iff {j} (k : Gf _ (D.X j)) : l.lastColDatum lastBasisVector
  (atPlaces _ ((D.diagPointN j)⁻¹ * k * D.diagPointN j)).1 ≠ 0 ↔ ∀ w ∈ D.nonInducedPlaces, (∀ b c,
  v (k.atPlace w b c) ≤ 1) ∧ (star w ∈ D.piPlaces → ∀ b, v (((k⁻¹.atPlace (star w)).1 - 1) (.inr ())
  b) ≤ exp (-1)) ∧ (w ∈ D.piPlaces → ∀ b, v (((k.atPlace w).1 - 1) (.inr ()) b) ≤ exp (-1))
```

## `Data.atPlaces_conj_mem_mirabolic`

**Lemma**

For any parameter $j$, parameter of type $\mathord{\text{D.columnLevel}}\left(j\right)$ $k$, $\mathord{\text{atPlaces}}\left(\mathord{\text{\_}}, \mathord{\text{D.diagPointN}}\left(j\right)^{-1} \cdot \mathord{\text{k.1}} \cdot \mathord{\text{D.diagPointN}}\left(j\right)\right)$ belongs to $\mathord{\text{l.mirabolic}}$.

$$
\begin{gathered}
\forall\, j,\; k : \mathord{\text{D.columnLevel}}\left(j\right), \\
\mathord{\text{atPlaces}}\left(\mathord{\text{\_}}, \mathord{\text{D.diagPointN}}\left(j\right)^{-1} \cdot \mathord{\text{k.1}} \cdot \mathord{\text{D.diagPointN}}\left(j\right)\right) \in \mathord{\text{l.mirabolic}}
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma Data.atPlaces_conj_mem_mirabolic {j} (k : D.columnLevel j) :
  atPlaces _ ((D.diagPointN j)⁻¹ * k.1 * D.diagPointN j) ∈ l.mirabolic
```

## `Data.mem_ramified_of_mem_ramifiedColumns`

**Lemma**

For any parameter $\varphi$, assuming $\varphi$ belongs to $\mathord{\text{D.ramifiedColumns}}$ (denoted by $r$), $\mathord{\text{φ.1}}$ belongs to $\mathord{\text{l.ramified}}\left(\mathord{\text{D.nonInducedRep}}\left(0\right)\right)$.

$$
\begin{gathered}
\forall\, \varphi,\; r : \varphi \in \mathord{\text{D.ramifiedColumns}}, \\
\mathord{\text{φ.1}} \in \mathord{\text{l.ramified}}\left(\mathord{\text{D.nonInducedRep}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma Data.mem_ramified_of_mem_ramifiedColumns {φ} (r : φ ∈ D.ramifiedColumns) :
  φ.1 ∈ l.ramified (D.nonInducedRep 0)
```

## `Data.fourierOp_mem_column`

> The operator F = `IsSplitLevel.fourierOp` of the representation `Data.nonInducedRep` on smooth
> forms of stage 0 sends columns to columns.

**Lemma**

For any parameter $\varphi$, assuming $\varphi$ belongs to $\mathord{\text{D.Column}}$ (denoted by $r$), $\mathord{\text{fourierOp}}\left(\mathord{\text{D.nonInducedRep}}\left(0\right), \varphi\right)$ belongs to $\mathord{\text{D.Column}}$.

$$
\begin{gathered}
\forall\, \varphi,\; r : \varphi \in \mathord{\text{D.Column}}, \\
\mathord{\text{fourierOp}}\left(\mathord{\text{D.nonInducedRep}}\left(0\right), \varphi\right) \in \mathord{\text{D.Column}}
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma Data.fourierOp_mem_column {φ} (r : φ ∈ D.Column) :
  fourierOp (D.nonInducedRep 0) φ ∈ D.Column
```

## `Data.exists_indexDvd_fourierOp_pow`

> At an embedding ι : ℂ → ℂ_N, the ι-integral columns have index (`IndexDvd`) dividing N^e, for
> some e ≤ 4mfb·dim(columns), relative to the smooth forms that F^{ϱ+1} sends to columns
> integral at `Data.diagPointN`; F = `IsSplitLevel.fourierOp` of `Data.nonInducedRep`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 128)**

```lean
lemma Data.exists_indexDvd_fourierOp_pow {P} {D : Data P} [PadicPlace _] (l :=
  D.isSplitLevel_nonInducedPlaces) : ∃ e : ℕ, e ≤ 4 * D.m * D.f * D.b * Module.finrank ℂ D.Column ∧
  IndexDvd (integralFormsAt D.Column 1) ((integralFormsAt D.Column (D.diagPointN 0)).comap
  ((fourierOp (D.nonInducedRep 0) ^ (D.ϱ + 1)).restrictScalars _)) (D.N ^ e) := by
  let t a := ∑ i : StdClasses (D.columnLevel 0) × WeylIndex (D.X 0) D.κ, ∑ τ, tableauWeight i.2 τ a
  let d S := (l.embedGL (diagN (D.InitIndex 0) S))⁻¹
  have h b : IndexDvd (integralFormsAt D.Column (D.diagPointN 0 * d b))
    (integralFormsAt D.Column (D.diagPointN 0)) (D.N ^ t (.inr ()))
  choose γ h h' using fun c ↦ exists_mul_mem_integralAbove D.N (c * (D.diagPointN 0 * d b)) (d b)
  use ((IndexDvd.of_det_dvd (det_diagonal.trans (prod_pow_eq_pow_sum ..)).dvd le_rfl).map
    ((Algebra.linearMap
    ..).compLeft _) le_sup_left le_rfl).comap ⟨⟨fun φ x ↦ φ.1 (stdEmbFin (γ x.1.out) * x.1.out)
    x.2, by tauto⟩, by tauto⟩ (fun _ H ↦ ⟨(⟨_, (weylGauge_le_one_iff _ (by simp_all [mul_assoc])).1
    (H.2 _) ·.2⟩), ⟨⟩, rfl⟩) fun φ ⟨H, _⟩ ⟨_, ⟨y, _, rfl⟩, e⟩ ↦ ⟨H, fun g ↦ ?_⟩
  obtain ⟨c, _, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin (D.columnLevel 0) Quotient.out_eq g
  erw [levelSpace_smoothFormRep_apply H, one_smul, mul_assoc, mul_assoc, weylGauge_embFin,
    ← weylGauge_embFin, ← φ.2.2 (γ c.out), ← weylGauge_mul _ (inv_mem (mul_mem (h' c.out)
    (mem_integralAbove_of_inclGL_eq (D.atPlaces_conj_mem_mirabolic k).choose_spec.2))), weylGauge,
    show ιₚ ∘ _ = schur _ (fun _ ↦ diagonal (1 ⊕ᵥ D.N)) *ᵥ (ιₚ <| y ⟨c, ·⟩) by
    ext; simpa [schur_diagonal, prod_pow_eq_pow_sum] using congr(ιₚ ($e (c, _))).symm]
  simp [weylRep, lastEntry, mul_assoc, d, adeleExtension_map_diagN, -coe_units_inv]
  grw [norm_schur_mulVec_le .refl, pi_norm_le_iff_of_nonempty]; use (y ⟨c, ·⟩ |>.2)
  intro; split <;> simp [← map_inv, diagonal_apply, apply_ite (‖·‖ ≤ 1), norm_p_lt_one.le,
    NeZero.ne]
  use t (.inr ()) * (D.ϱ + 1 + 1), ?_
  induction _ + 1; simpa [d] using! h D.piPlaces
  simp [pow_succ', mul_add, pow_add] at *
  use .trans ‹_› ((h D.nonInducedPlaces).comap _ (fun _ H ↦ ?_) (by tauto)); use
    D.fourierOp_mem_column H.1; intro
  conv in fourierOp .. => unfold fourierOp
  simp; apply weylGauge_sum_le; simp; intros
  erw [weylGauge_smul, P.norm_map_psi₀,
    ← weylGauge_mul _ (mem_integralAbove_of_inclGL_eq (l.atPlaces_embedGL _).symm)]
  simpa [conjEmbedGL, ← mul_assoc] using! H.2 (_ / D.diagPointN 0)
  have s a b : t a = t b := by simpa [t, schur_diagonal, prod_pow_eq_pow_sum, swap_apply_eq_iff,
    ← submatrix_mul, Fintype.sum_prod_type] using det_mul_comm (schur D.κ fun _ ↦ (diagonal (if · =
    a then (2 : ℤ) else 1)).submatrix id (swap a b)) (schur _ fun _ ↦ submatrix 1 (swap a b) id)
  have a : ∑ a, t a ≤ _ := sum_comm_cycle.ge.trans (by grw
    [(sum_tableauWeight · · |>.trans_le (sum_height_mul_kappa_le ..))])
  simp [finrank_levelSpace_smoothFormRep, classAut_columnLevel_eq_bot, ↓card_X, n, ← @Nat.cast_le ℝ,
    ← le_div_iff₀', -Fintype.card_pi, -MonoidHom.coe_range, s _ (.inr ())] at *
  grw [a]; field; use D.le_of_hasLogBound
```

## `Data.charUnramifiedAt_rankTwist_of_N_mem`

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\mathord{\text{ϑ}}$, $j$, $n$, parameter $w$, assuming $n$ is a finite type and $\uparrow \mathord{\text{D.N}}$ belongs to $\mathord{\text{w.1}}$ (denoted by $h$), $\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, j\right), n\right).\mathord{\text{baseChange.finPart}}, w\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; \mathord{\text{ϑ}}, j, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; w,\; h : \uparrow \mathord{\text{D.N}} \in \mathord{\text{w.1}}, \\
\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, j\right), n\right).\mathord{\text{baseChange.finPart}}, w\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma Data.charUnramifiedAt_rankTwist_of_N_mem {P} (D : Data P) ϑ j n [Fintype n] w (h :
  ↑D.N ∈ w.1) : CharUnramifiedAt (rankTwist (D.chainChar ϑ j) n).baseChange.finPart w
```

## `Data.spaceChar_rankTwist`

> For the character ν of lift i and twist ϑ, applying `rankTwist` for X_j and then
> `AutChar.spaceChar` in rank |X_j| gives the Hecke character x ↦ ν(x/x̄).

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\mathord{\text{ϑ}}$, $j$, $i$, $\mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, i\right), \mathord{\text{D.X}}\left(j\right)\right).\mathord{\text{spaceChar}}\left(\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(j\right)\right)\right)$ equals $\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, i\right).\mathord{\text{baseChange}}$.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; \mathord{\text{ϑ}}, j, i, \\
\mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, i\right), \mathord{\text{D.X}}\left(j\right)\right).\mathord{\text{spaceChar}}\left(\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(j\right)\right)\right) = \mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, i\right).\mathord{\text{baseChange}}
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma Data.spaceChar_rankTwist {P} (D : Data P) ϑ j i :
  (rankTwist (D.chainChar ϑ i) (D.X j)).spaceChar (Fintype.card (D.X j)) =
  (D.chainChar ϑ i).baseChange
```

## Lean context

```lean
open Finset Fintype Gf IsSplitLevel Matrix NeZero Valued WithZero Equiv

attribute [-simp] WithZero.inv_exp

variable {P} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

variable [PadicPlace D.N] [l : IsSplitLevel D.nonInducedPlaces D.N]
```
