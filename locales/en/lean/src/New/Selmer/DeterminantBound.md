# Mathematical notes on `DeterminantBound.lean`

Source file `src/New/Selmer/DeterminantBound.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Denominator of projection to lifts, without the even part (see
> New.Selmer.DenominatorBound).
> 
> Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).
> 
> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
> result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Bloch–Kato finite condition at places above ℓ as relations on global cocycles. Conditions
> on Hodge-Tate jumps of a row; explicit crystalline loss per prime. Dictionary between complex
> embeddings, places above l and cosets of local Galois groups. Operators clearing denominators at
> each eigenvector combine to bound the Gram determinant.

## `localChart`

**Typeclass instance**

Given natural number $\mathord{\text{ℓ}}$, an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available, parameter $E$, $E$ is a field, an instance of $\mathord{\text{UnramCMField}}\left(E\right)$ is available, parameter of type $\mathord{\text{placesDividing}}\left(E, \mathord{\text{ℓ}}\right)$ $v$, provide an instance of $\mathord{\text{PadicPlaceEmbedding}}\left(E, \mathord{\text{placeOver}}\left(\mathord{\text{v.1}}\right), \mathord{\text{ℓ}}\right)$.

$$
\mathord{\text{PadicPlaceEmbedding}}\left(E, \mathord{\text{placeOver}}\left(\mathord{\text{v.1}}\right), \mathord{\text{ℓ}}\right)
$$

**Lean declaration (line 22)**

```lean
instance localChart (ℓ : ℕ) [ThePrime ℓ] (E) [Field E] [UnramCMField E] (v : placesDividing E ℓ)
             : PadicPlaceEmbedding E (placeOver v.1) ℓ
```

## `coeffEmb`

> For g in Gal(ℚ̄_ℓ over ℚ_ℓ), the embedding of the coefficient ring O in ℂ_ℓ sending x to
> g(x).

**Definition**

define $\mathord{\text{coeffEmb}}$ as $\mathord{\text{IsScalarTower.toAlgHom}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right).\mathord{\text{comp}}\left(\mathord{\text{g.toAlgHom.restrictScalars}}\left(\mathord{\text{\_}}\right)\right).\mathord{\text{comp}}\left(\mathord{\text{O'.1.val}}\right)$.

$$
\mathord{\text{coeffEmb}} = \mathord{\text{IsScalarTower.toAlgHom}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right).\mathord{\text{comp}}\left(\mathord{\text{g.toAlgHom.restrictScalars}}\left(\mathord{\text{\_}}\right)\right).\mathord{\text{comp}}\left(\mathord{\text{O'.1.val}}\right)
$$

**Lean declaration (line 34)**

```lean
def coeffEmb :=
  ((IsScalarTower.toAlgHom _ _ ℂ_[ℓ]).comp (g.toAlgHom.restrictScalars _)).comp O'.1.val
```

## `ZfAt`

> The O-module Z_f at v: crystalline cocycles (`crysCocycles`) of the decomposition group of the
> chosen place above v, with values in O^n acted on through u.

**Definition**

define $\mathord{\text{ZfAt}}$ as $\mathord{\text{crysCocycles}}\left(\mathord{\text{actionRep}}\left(O, n \to \uparrow O, \mathord{\text{u.comp}}\left(\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, \mathord{\text{placeOver}}\left(\mathord{\text{v.1}}\right)\right).\mathord{\text{subtype}}\right)\right)\right)$.

$$
\mathord{\text{ZfAt}} = \mathord{\text{crysCocycles}}\left(\mathord{\text{actionRep}}\left(O, n \to \uparrow O, \mathord{\text{u.comp}}\left(\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, \mathord{\text{placeOver}}\left(\mathord{\text{v.1}}\right)\right).\mathord{\text{subtype}}\right)\right)\right)
$$

**Lean declaration (line 39)**

```lean
def ZfAt := crysCocycles (actionRep O (n → ↑O) (u.comp (decompGroup _ (placeOver v.1)).subtype))
```

## `crysRels`

> The linear relations holding on the crystalline cocycles Z_f of u on the chosen
> decomposition group at some v above ℓ, read as relations on functions on Gal(Ω/E).

This declaration is shown in the original Lean. Unsupported term ⋃.

**Lean declaration (line 43)**

```lean
def crysRels := ⋃ v, Finsupp.mapDomain Subtype.val '' relationsOn (ZfAt v u)
```

## `blockLoss`

> The loss of the block u modulo ℓ^M: the length of the cocycles obeying the relations among
> the w_x(g) − 1, modulo those that obey `crysRels`.

**Abbreviation**

Given parameter $X$, $\sigma$, $\sigma$ is a finite type, parameter of type $X \to \mathord{\text{Gal}}\left(\frac{\Omega}{E}\right) \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(\sigma, \sigma, O\right)$ $w$, natural number $M$, define $\mathord{\text{blockLoss}}\left(X, \sigma, w, M\right)$ as $\mathord{\text{relLength}}\left(\mathord{\text{obeyingCocycles}}\left(w, u, \mathord{\text{ℓ}}^{M}\right), \mathord{\text{obeying}}\left(\mathord{\text{crysRels}}\left(u\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{blockLoss}}\left(X, \sigma, w, M\right) = \mathord{\text{relLength}}\left(\mathord{\text{obeyingCocycles}}\left(w, u, \mathord{\text{ℓ}}^{M}\right), \mathord{\text{obeying}}\left(\mathord{\text{crysRels}}\left(u\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 47)**

```lean
abbrev blockLoss {X σ} [Fintype σ] (w : X → Gal(Ω/E) →* Matrix σ σ O) (M : ℕ) := relLength
    (obeyingCocycles w u (ℓ ^ M)) (obeying (crysRels u) _)
```

## `obeying_crysRels`

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 50)**

```lean
lemma obeying_crysRels {a : ↑O} : obeying (crysRels u) (QuotSpan a) = ⨅ v : placesDividing E ℓ,
  (obeying (relationsOn (ZfAt v u))
  _).comap (.funLeft O _ (↑)) := by ext; simp [crysRels, obeying, @forall_comm (_ →₀ _)]; rfl
```

## `cmSign`

> Function of a complex embedding σ of E returning 1 if σ is the embedding the CM type chooses
> at its place, and −1 otherwise.

**Definition**

Given parameter $E$, $E$ is a field, an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available, parameter $\sigma$, define $\mathord{\text{cmSign}}\left(E, \sigma\right)$ as $\mathord{\text{ite}}\left(\sigma = \mathord{\text{c.1}}\left(\mathord{\text{.mk}}\left(\sigma\right)\right), 1, \left(-1 : \mathord{\text{ℤˣ}}\right)\right)$.

$$
\mathord{\text{cmSign}}\left(E, \sigma\right) = \mathord{\text{ite}}\left(\sigma = \mathord{\text{c.1}}\left(\mathord{\text{.mk}}\left(\sigma\right)\right), 1, \left(-1 : \mathord{\text{ℤˣ}}\right)\right)
$$

**Lean declaration (line 56)**

```lean
def cmSign {E} [Field E] [c : PlaceEmbedding E] σ := ite (σ = c.1 (.mk σ)) 1 (-1 : ℤˣ)
```

## `complexEmbOf`

> The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, for e: E → ℚ̄_ℓ and g in G_ℓ.

**Definition**

Given parameter $\mathord{\text{ℓ}}$, an instance of $\mathord{\text{Fact}}\left(\mathord{\text{ℓ.Prime}}\right)$ is available, an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available, parameter $e$, parameter of type $\mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right)$ $g$, define $\mathord{\text{complexEmbOf}}\left(\mathord{\text{ℓ}}, e, g\right)$ as $\mathord{\text{ιℓ.symm.toRingHom.comp}}\left(g^{-1}.\mathord{\text{toRingHom.comp}}\left(\left(\alpha := E'\right), e\right)\right)$.

$$
\mathord{\text{complexEmbOf}}\left(\mathord{\text{ℓ}}, e, g\right) = \mathord{\text{ιℓ.symm.toRingHom.comp}}\left(g^{-1}.\mathord{\text{toRingHom.comp}}\left(\left(\alpha := E'\right), e\right)\right)
$$

**Lean declaration (line 59)**

```lean
def complexEmbOf {ℓ} [Fact ℓ.Prime] [PadicIso ℓ] e (g : Gp ℓ) := ιℓ.symm.toRingHom.comp
    (g⁻¹.toRingHom.comp (α := E') e)
```

## `IsRowType`

> Jumps of a row, 1 ≤ r ≤ D.r, t ≤ D.t: each low (h₂/2 ≤ |u| ≤ h₂²) or within D.t of ∓w_j, one
> j ≤ m; at most rm/k per embedding with |u| ≤ 2h₂²; at most r negative at σ, σ̄ together.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 64)**

```lean
structure IsRowType (r t) (J : _ → Multiset ℤ) where
  rank_mem : r ∈ Set.Icc 1 D.r
  t_le : t ≤ D.t
  low_or_high : ∃ j ≤ D.m, ∀ σ, ∀ u ∈ J σ,
    D.h₂ ≤ 2 * u.natAbs ∧ u.natAbs ≤ D.h₂ ^ 2 ∨ |cmSign σ * u + D.w j (.mk σ)| ≤ D.t
  card_low_le σ : (J σ).countP (·.natAbs ≤ 2 * D.h₂ ^ 2) * D.k ≤ r * D.m
  card_neg_le σ : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r
```

## `lambdaLoss`

> The l-adic valuation of (2b)! times the h³-th power of the product of the natural numbers k
> with max(b − 30h³, 0) < k ≤ b + 30h³.

**Definition**

Given natural number $h$, $b$, $l$, define $\mathord{\text{lambdaLoss}}\left(h, b, l\right)$ as $\mathord{\text{padicValNat}}\left(l, \left(2 \cdot b\right).\mathord{\text{factorial}} \cdot \left(\prod_{k \in \mathord{\text{.Ioc}}\left(b - 30 \cdot h^{3}, b + 30 \cdot h^{3}\right)} k\right)^{h^{3}}\right)$.

$$
\mathord{\text{lambdaLoss}}\left(h, b, l\right) = \mathord{\text{padicValNat}}\left(l, \left(2 \cdot b\right).\mathord{\text{factorial}} \cdot \left(\prod_{k \in \mathord{\text{.Ioc}}\left(b - 30 \cdot h^{3}, b + 30 \cdot h^{3}\right)} k\right)^{h^{3}}\right)
$$

**Lean declaration (line 74)**

```lean
@[irreducible] def lambdaLoss (h b l : ℕ) := padicValNat l
    ((2 * b).factorial * (∏ k ∈ .Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3)
```

## `loss`

> The local loss at l: 10⁶(m/k)(b₁·v_l(g) + lam), with lam = `lambdaLoss` at h₂, b₁ and l.

**Definition**

Given natural number $l$, define $\mathord{\text{loss}}\left(l\right)$ as $10^{6} \cdot \left(\frac{\mathord{\text{D.m}}}{\mathord{\text{D.k}}} \cdot \left(\mathord{\text{D.b₁}} \cdot \mathord{\text{padicValNat}}\left(l, \mathord{\text{D.gProd}}\right) + \mathord{\text{lambdaLoss}}\left(\mathord{\text{D.h₂}}, \mathord{\text{D.b₁}}, l\right)\right)\right)$ with values of type $\mathord{\text{NNReal}}$.

$$
\mathord{\text{loss}}\left(l\right) = 10^{6} \cdot \left(\frac{\mathord{\text{D.m}}}{\mathord{\text{D.k}}} \cdot \left(\mathord{\text{D.b₁}} \cdot \mathord{\text{padicValNat}}\left(l, \mathord{\text{D.gProd}}\right) + \mathord{\text{lambdaLoss}}\left(\mathord{\text{D.h₂}}, \mathord{\text{D.b₁}}, l\right)\right)\right)
$$

**Lean declaration (line 78)**

```lean
def loss (l : ℕ) :
  NNReal := 10 ^ 6 * (D.m / D.k * (D.b₁ * padicValNat l D.gProd + lambdaLoss D.h₂ D.b₁ l))
```

## `coeffEmb_surjective`

**Lemma**

$\mathord{\text{coeffEmb}}\left(O\right).\mathord{\text{Surjective}}$ holds.

$$
\mathord{\text{coeffEmb}}\left(O\right).\mathord{\text{Surjective}}
$$

**Lean declaration (line 81)**

```lean
lemma coeffEmb_surjective : (coeffEmb O).Surjective
```

## `tateTwist_smul`

**Lemma**

For any parameter $A$, parameter of type $\mathord{\text{PadicPlaceEmbedding}}\left(E, A, \mathord{\text{ℓ}}\right)$ $h$, parameter $c$, $g$, parameter of type $\mathord{\text{Unit}} \to \uparrow O$ $x$, $\mathord{\text{tateTwist}}\left(\mathord{\text{ℓ}}, E, O, c, \mathord{\text{g.1}}\right) \cdot x$ equals $\mathord{\text{cyclotomicGp}}\left(\mathord{\text{h.toGp}}\left(g\right)\right)^{\left(-c : \mathbb{Z}\right)} \cdot x$.

$$
\begin{gathered}
\forall\, A,\; h : \mathord{\text{PadicPlaceEmbedding}}\left(E, A, \mathord{\text{ℓ}}\right),\; c, g,\; x : \mathord{\text{Unit}} \to \uparrow O, \\
\mathord{\text{tateTwist}}\left(\mathord{\text{ℓ}}, E, O, c, \mathord{\text{g.1}}\right) \cdot x = \mathord{\text{cyclotomicGp}}\left(\mathord{\text{h.toGp}}\left(g\right)\right)^{\left(-c : \mathbb{Z}\right)} \cdot x
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma tateTwist_smul {A} {h : PadicPlaceEmbedding E A ℓ} c g (x : Unit → ↑O) :
  tateTwist ℓ E O c g.1 • x = cyclotomicGp (h.toGp g) ^ (-c : ℤ) • x
```

## `IsCompletionGroup.complexEmbOf_eq_iff`

**Lemma**

For any parameter $E$, $\Gamma$, parameter of type $E \mathbin{\text{→+*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)$ $e$, parameter of type $\Gamma \mathbin{\text{→*}} \mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right)$ $j$, parameter of type $\mathord{\text{IsCompletionGroup}}\left(e, j\right)$ $\mathord{\text{hj}}$, parameter $g$, $g'$, assuming $E$ is a field and $\Gamma$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available, $\mathord{\text{complexEmbOf}}\left(e, g\right)$ equals $\mathord{\text{complexEmbOf}}\left(e, g'\right)$ if and only if $g \cdot g'^{-1}$ belongs to $\mathord{\text{j.range}}$.

$$
\begin{gathered}
\forall\, E, \Gamma,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{Group}}\left(\Gamma\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\Gamma\right)\right],\; e : E \mathbin{\text{→+*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right),\; j : \Gamma \mathbin{\text{→*}} \mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right),\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; \mathord{\text{hj}} : \mathord{\text{IsCompletionGroup}}\left(e, j\right),\; g, g', \\
\mathord{\text{complexEmbOf}}\left(e, g\right) = \mathord{\text{complexEmbOf}}\left(e, g'\right) \iff g \cdot g'^{-1} \in \mathord{\text{j.range}}
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsCompletionGroup.complexEmbOf_eq_iff {E Γ} [Field E] [Group Γ] [TopologicalSpace Γ] {e :
  E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ} [PadicIso ℓ] (hj : IsCompletionGroup e j) {g g'} :
  complexEmbOf e g = complexEmbOf e g' ↔ g * g'⁻¹ ∈ j.range
```

## `IsCompletionGroup.index_eq_card_range`

**Lemma**

For any parameter of type $\mathord{\text{IsCompletionGroup}}\left(e, j\right)$ $\mathord{\text{hj}}$, $\mathord{\text{j.range.index}}$ equals $\mathord{\text{.card}}\left(\mathord{\text{Set.range}}\left(\mathord{\text{complexEmbOf}}\left(e\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hj}} : \mathord{\text{IsCompletionGroup}}\left(e, j\right), \\
\mathord{\text{j.range.index}} = \mathord{\text{.card}}\left(\mathord{\text{Set.range}}\left(\mathord{\text{complexEmbOf}}\left(e\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma IsCompletionGroup.index_eq_card_range (hj : IsCompletionGroup e j) : j.range.index =
  .card (Set.range (complexEmbOf e))
```

## `sum_complexEmbOf_le`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 102)**

```lean
lemma sum_complexEmbOf_le (a : _ → ℕ) : ∑ v, ∑ σ with ∃ g, complexEmbOf
  ((localChart ℓ E v).e.comp (algebraMap E Ω)) g = σ, a σ ≤ ∑ σ, a σ := (sum_biUnion fun _ _ _ _ ↦
  (disjoint_filter.2 fun _ _ ⟨_, H⟩ ⟨_, K⟩ ↦ · (by ext; simpa [← ((localChart ℓ E
  _).inducesPlace.1.1 ▸ FinPlace.isPlaceOver_placeOver _) _, val_comap_lt_one, complexEmbOf,
  ← smul_coe_Cp] using congr(‖(ιℓ ($(H.trans K.symm) _) : ℂ_[ℓ])‖ < 1)))).ge.trans (by gcongr; simp)
```

## `norm_gram_det_le_of_operators`

> Let A span Z, of finite dimension, x_b ∈ Z. Suppose each nonzero p ∈ A has a map G, a multiple
> of j on each v ∈ A, whose scalars ι⁻¹(l) at p have ‖lm‖ ≥ e^{−γ}, and ‖m·ιη_a(w)‖ ≤ 1 if w ∈ Z,
> jw = Gx_b. Then ‖ι det η_a(x_b)‖ ≤ e^{γ dim Z}.

**Lemma**

For any type $V$, $W$, parameter $A$, $Z$, parameter of type $V \mathbin{\text{→ₗ}_{\mathbb{C}}} W$ $j$, parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, Z\right)\right) \to \mathord{\text{Dual}}\left(\mathbb{C}, V\right)$ $\eta$, parameter of type $\mathord{\text{\_}} \to V$ $x$, parameter $\gamma$, parameter $m$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(V\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, V\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(W\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, W\right)$ is available and $\mathord{\text{span}}\left(\mathbb{C}, A\right)$ equals $Z$ (denoted by $\mathord{\text{hZ}}$) and an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, Z\right)$ is available and For any parameter $b$, $x\left(b\right)$ belongs to $Z$ (denoted by $\mathord{\text{hx}}$) and For any parameter $p$, if $p$ belongs to $A$ and $p$ does not equal $0$, then There exists parameter of type $V \mathbin{\text{→ₗ}_{\mathbb{C}}} W$ $G$ such that (For any parameter $v$, if $v$ belongs to $A$, then There exists complex number $l$ such that $G\left(v\right)$ equals $l \cdot j\left(v\right)$) and ((For any parameter $l$, if $G\left(p\right)$ equals $l \cdot j\left(p\right)$, then $\mathord{\text{exp}}\left(-\gamma\right)$ is less than or equal to $\left\lVert \mathord{\text{ιℓ}}\left(l\right) \cdot m \right\rVert$) and (For any parameter $a$, $b$, For any parameter $w$, if $w$ belongs to $Z$ and $j\left(w\right)$ equals $G\left(x\left(b\right)\right)$, then $\left\lVert m \cdot \mathord{\text{ιℓ}}\left(\eta\left(a, w\right)\right) \right\rVert$ is less than or equal to $1$)) (denoted by $h$), $\left\lVert \mathord{\text{ιℓ}}\left(\mathord{\text{of}}\left(a, b \mapsto \eta\left(a, x\left(b\right)\right)\right).\mathord{\text{det}}\right) \right\rVert$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, Z\right) \cdot \gamma\right)$.

$$
\begin{gathered}
\forall\, V, W : \mathord{\text{Type}},\; \left[\mathord{\text{AddCommGroup}}\left(V\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, V\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(W\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, W\right)\right],\; A, Z,\; \mathord{\text{hZ}} : \mathord{\text{span}}\left(\mathbb{C}, A\right) = Z,\; \left[\mathord{\text{Module.Finite}}\left(\mathbb{C}, Z\right)\right],\; j : V \mathbin{\text{→ₗ}_{\mathbb{C}}} W,\; \eta : \mathord{\text{Fin}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, Z\right)\right) \to \mathord{\text{Dual}}\left(\mathbb{C}, V\right),\; x : \mathord{\text{\_}} \to V,\; \mathord{\text{hx}} : \forall\, b,\quad x\left(b\right) \in Z,\; \gamma,\; m,\; h : \forall\, p,\quad p \in A \Longrightarrow p \ne 0 \Longrightarrow \left(\exists\, G : V \mathbin{\text{→ₗ}_{\mathbb{C}}} W,\quad \left(\forall\, v,\quad v \in A \Longrightarrow \left(\exists\, l\in \mathbb{C},\quad G\left(v\right) = l \cdot j\left(v\right)\right)\right) \land \left(\forall\, l,\quad G\left(p\right) = l \cdot j\left(p\right) \Longrightarrow \mathord{\text{exp}}\left(-\gamma\right) \le \left\lVert \mathord{\text{ιℓ}}\left(l\right) \cdot m \right\rVert\right) \land \left(\forall\, a, b,\quad \forall\, w,\quad w \in Z \Longrightarrow j\left(w\right) = G\left(x\left(b\right)\right) \Longrightarrow \left\lVert m \cdot \mathord{\text{ιℓ}}\left(\eta\left(a, w\right)\right) \right\rVert \le 1\right)\right), \\
\left\lVert \mathord{\text{ιℓ}}\left(\mathord{\text{of}}\left(a, b \mapsto \eta\left(a, x\left(b\right)\right)\right).\mathord{\text{det}}\right) \right\rVert \le \mathord{\text{exp}}\left(\mathord{\text{finrank}}\left(\mathbb{C}, Z\right) \cdot \gamma\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma norm_gram_det_le_of_operators {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] {A Z} (hZ : span ℂ A = Z) [Module.Finite ℂ Z] (j : V →ₗ[ℂ] W) (η : Fin (finrank ℂ
  Z) → Dual ℂ V) {x : _ → V} (hx : ∀ b, x b ∈ Z) {γ} m (h : ∀ p ∈ A, p ≠ 0 → ∃ G : V →ₗ[ℂ] W, (∀ v ∈
  A, ∃ l : ℂ, G v = l • j v) ∧ (∀ l, G p = l • j p → exp (-γ) ≤ ‖ιℓ l * m‖) ∧ ∀ a b, ∀ w ∈ Z, j w =
  G (x b) → ‖m * ιℓ (η a w)‖ ≤ 1) : ‖ιℓ (of fun a b ↦ η a (x b)).det‖ ≤ exp (finrank ℂ Z * γ)
```

## Lean context

```lean
noncomputable section

open Module Finset IsAlgClosed Matrix MvPolynomial Real Submodule Algebra.IsAlgebraic

variable {ℓ : ℕ} [ThePrime ℓ] {n} [Fintype n] {E} [Field E] [UnramCMField E] (v :
  placesDividing E ℓ) {O : CoeffRing ℓ}
  (u : Gal(Ω/E) →* Matrix n n O) (O' : CoeffRing ℓ) (g : Gp ℓ) {E'} [Field E'] {P} (D : Data P)

variable {Γ} [Group Γ] [TopologicalSpace Γ] {e : E' →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ} [PadicIso ℓ]
```
