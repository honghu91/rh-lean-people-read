# Mathematical notes on `HeckeTransfer.lean`

Source file `src/Lib/Weil/Unramified/HeckeTransfer.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
> (known result; see Lib.General.LinearAlgebra.ColumnLattices).
> 
> This file: Eichler commutation relation of Hecke polynomials through theta lifts at split places.

## `maximum_principle`

> Maximum principle: if v is bounded above, ∑|a_i| < l, and l·v(g) ≤ ∑|a_i|·v(r g i) for all g
> (a finite sum), then v ≤ 0 everywhere.

**Lemma**

For any type $G$, $\iota$, parameter $v$, parameter of type $\mathord{\text{BddAbove}}\left(\mathord{\text{.range}}\left(v\right)\right)$ $\mathord{\text{hb}}$, parameter $l$, parameter of type $\iota \to \mathbb{C}$ $a$, parameter of type $G \to \iota \to G$ $r$, parameter $g$, assuming $\iota$ is a finite type and $\sum_{i} \left\lVert a\left(i\right) \right\rVert$ is less than $l$ (denoted by $\mathord{\text{hl}}$) and For any parameter $g$, $l \cdot v\left(g\right)$ is less than or equal to $\sum_{i} \left\lVert a\left(i\right) \right\rVert \cdot v\left(r\left(g, i\right)\right)$ (denoted by $h$), $v\left(g\right)$ is less than or equal to $0$.

$$
\begin{gathered}
\forall\, G, \iota : \mathord{\text{Type*}},\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; v,\; \mathord{\text{hb}} : \mathord{\text{BddAbove}}\left(\mathord{\text{.range}}\left(v\right)\right),\; l,\; a : \iota \to \mathbb{C},\; r : G \to \iota \to G,\; \mathord{\text{hl}} : \sum_{i} \left\lVert a\left(i\right) \right\rVert < l,\; h : \forall\, g,\quad l \cdot v\left(g\right) \le \sum_{i} \left\lVert a\left(i\right) \right\rVert \cdot v\left(r\left(g, i\right)\right),\; g, \\
v\left(g\right) \le 0
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma maximum_principle {G ι : Type*} [Fintype ι] {v} (hb : BddAbove (.range v)) {l} (a :
  ι → ℂ) (r : G → ι → G) (hl : ∑ i, ‖a i‖ < l) (h : ∀ g, l * v g ≤ ∑ i, ‖a i‖ * v (r g i)) g : v g ≤
  0
```

## `FinPlace.q_eq_sqrt_sq`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 26)**

```lean
lemma FinPlace.q_eq_sqrt_sq : (w.q : ℂ) = √w.q ^ 2 := mod_cast by simp
```

## `CharUnramifiedAt.apply_locFullIdele`

**Lemma**

For any parameter $\chi$, parameter of type $\mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{finPart}}\left(\chi\right), w\right)$ $h$, parameter $x$, $\mathord{\text{χ.1}}\left(\mathord{\text{locFullIdele}}\left(w, x\right)\right)$ equals $\mathord{\text{χ.atUnif}}\left(w\right)^{-v\left(\mathord{\text{x.1}}\right).\mathord{\text{log}}}$.

$$
\begin{gathered}
\forall\, \chi,\; h : \mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{finPart}}\left(\chi\right), w\right),\; x, \\
\mathord{\text{χ.1}}\left(\mathord{\text{locFullIdele}}\left(w, x\right)\right) = \mathord{\text{χ.atUnif}}\left(w\right)^{-v\left(\mathord{\text{x.1}}\right).\mathord{\text{log}}}
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma CharUnramifiedAt.apply_locFullIdele {χ} (h : CharUnramifiedAt (finPart χ) w) x :
  χ.1 (locFullIdele w x) =
  χ.atUnif w ^ (-(v x.1).log)
```

## `heckePolyOp_eq_sum`

**Lemma**

For any parameter $v$, parameter $X$, assuming $v$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ (denoted by $\mathord{\text{hv}}$), $\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, X, v\right)$ equals $\sum_{U} \mathord{\text{heckePolyCoeff}}\left(X, U\right) \cdot \pi\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, \mathord{\text{transposeGL}}\left(\mathord{\text{basicCosetRep}}\left(U\right)\right)\right), v\right)$ and $\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw.star}}, X, v\right)$ equals $\sum_{U} \mathord{\text{heckePolyCoeff}}\left(X, U\right) \cdot \pi\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, \mathord{\text{basicCosetRep}}\left(U\right)^{-1}\right), v\right)$.

$$
\begin{gathered}
\forall\, v,\; \mathord{\text{hv}} : v \in \mathord{\text{sphericalAt}}\left(\pi, w\right),\; X, \\
\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, X, v\right) = \sum_{U} \mathord{\text{heckePolyCoeff}}\left(X, U\right) \cdot \pi\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, \mathord{\text{transposeGL}}\left(\mathord{\text{basicCosetRep}}\left(U\right)\right)\right), v\right) \land \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw.star}}, X, v\right) = \sum_{U} \mathord{\text{heckePolyCoeff}}\left(X, U\right) \cdot \pi\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, \mathord{\text{basicCosetRep}}\left(U\right)^{-1}\right), v\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma heckePolyOp_eq_sum {v} (hv : v ∈ sphericalAt π w) X : heckePolyOp π hw X v = ∑ U,
  heckePolyCoeff X U • π (atSplit hw (transposeGL (basicCosetRep U))) v ∧
  heckePolyOp π hw.star X v = ∑ U, heckePolyCoeff X U • π (atSplit hw (basicCosetRep U)⁻¹)
  v
```

## `HeckeChar.norm_atUnif`

**Lemma**

For any parameter of type $\mathord{\text{HeckeChar}}\left(E\right)$ $\chi$, parameter $w$, $\left\lVert \mathord{\text{χ.atUnif}}\left(w\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, \chi : \mathord{\text{HeckeChar}}\left(E\right),\; w, \\
\left\lVert \mathord{\text{χ.atUnif}}\left(w\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
@[simp] lemma HeckeChar.norm_atUnif (χ : HeckeChar E) w : ‖χ.atUnif w‖ = 1
```

## `isSphericalWith_trivialHecke`

> At a split place w of norm q, a vector fixed by the finite adelic unitary group of rank n is
> spherical, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l X).

**Lemma**

For any parameter $v$, assuming For any parameter $g$, $\pi\left(g, v\right)$ equals $v$ (denoted by $\mathord{\text{hv}}$), $\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, \mathord{\text{card}}\left(n\right)\right), v\right)$ holds.

$$
\begin{gathered}
\forall\, v,\; \mathord{\text{hv}} : \forall\, g,\quad \pi\left(g, v\right) = v, \\
\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, \mathord{\text{card}}\left(n\right)\right), v\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma isSphericalWith_trivialHecke {v} (hv : ∀ g, π g v = v) : IsSphericalWith π hw
  (trivialHecke w.q (card n)) v
```

## `CharUnramifiedAt.det_maxCompactAt_eq_one`

**Lemma**

For any parameter $g$, $s$, assuming $g$ belongs to $\mathord{\text{maxCompactAt}}\left(n, w\right)$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, g, s,\; \mathord{\text{hg}} : g \in \mathord{\text{maxCompactAt}}\left(n, w\right), \\
\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma CharUnramifiedAt.det_maxCompactAt_eq_one {g s} (hg : g ∈ maxCompactAt n w) :
  a.1 (detFin s g) = 1
```

## `sum_heckePolyCoeff_smul_pairWeil`

> Let w be split, f vacuum at w, a, b unramified there. The Hecke sum at X of U(T), or U(S),
> sends f to f named at w by `trivialHecke`(d − rk(x mod w), νX) on integral x; (d, ν) = (m,
> a.frobValue n w), or (n, b.frobValue m w) (`AutChar.frobValue`).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 61)**

```lean
lemma sum_heckePolyCoeff_smul_pairWeil X : let N d c :=
    (name _ {w} (residueDatum (fun _ ↦ w) fun x ↦ trivialHecke w.q (d - (x ()).rank)
    (X * c)) f); ∑ U, heckePolyCoeff X U • pairWeil S T a b ((1, 1), 1, atSplit hw (transposeGL
    (basicCosetRep U))) f = N (card m) (a.frobValue n w) ∧ ∑ U, heckePolyCoeff X U • pairWeil S T a
    b ((1, atSplit hw (basicCosetRep U)⁻¹), 1, 1) f = N (card n) (b.frobValue m w) := by
  nth_rw 2 3 [← hf]
  simp (disch := simp [*]) only [← name_boxIndicator, pairWeil_name_on, smul_name,
    ← _root_.sum_apply, ← map_sum, ← coe_singleton, detOn_eq_prod, frobValue, AutChar.spaceChar]
  constructor <;> congr with <;> simp [*, apply_locFullIdele, atUnif, ideleAbs_locFullIdele,
    charUnramifiedAt_upsilon, norm_locField_eq_q_zpow, basicCosetRep_spec, (basicCosetRep_spec
    _).1.2, -coe_units_inv, Real.sqrt_eq_rpow, ← Real.rpow_pow_comm, mem_integralBox,
    Real.inv_rpow, idem_mul_mem_Ô, ← evalAt_apply, matToVec, RingHom.map_matrix_mul, ite_and,
    ← transpose_apply (_ * Matrix.map _ _), -transpose_apply, @forall_comm m, ← card_ResField,
    residueDatum, v_mul_inv_le_one_iff
    (basicCosetRep_spec _).1, -rank_transpose, -mulVecLin_transpose, sum_filter, ↓card_sub_rank,
    ← rank_transpose (.map _ _), ← q_binomial_submodule, atSplit, Gf.atPlace, evalAt_star_locGL,
    ← GeneralLinearGroup.val_map_apply, -Units.coe_star] <;> congr! 3 <;> ring
```

## `hecke_transfer_of_equivariant`

> Hecke transfer: w split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, Λ
> linear, Λ(ω(g,h)f) = π(g)ρ(h)Λf for finite g, h. Then Λf is K_w-fixed for π and ρ, and
> P_w^ρ(X)Λf = ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·P_{w̄}^π(q^{k/2}χ_Sχ_T⁻¹(w)X)Λf.
> 
> Known result: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} W$ $\Lambda$, parameter $\pi$, $\rho$, assuming For any parameter $g$, $h$, $\Lambda\left(\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, g\right), 1, h\right), f\right)\right)$ equals $\pi\left(g, \rho\left(h, \Lambda\left(f\right)\right)\right)$ (denoted by $\mathord{\text{hΛ}}$), $\Lambda\left(f\right)$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ and ($\Lambda\left(f\right)$ belongs to $\mathord{\text{sphericalAt}}\left(\rho, w\right)$ and (For any parameter $X$, $\mathord{\text{heckePolyOp}}\left(\rho, \mathord{\text{hw}}, X, \Lambda\left(f\right)\right)$ equals $\mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, k, \mathord{\text{a.frobValue}}\left(n, w\right) \cdot X\right) \cdot \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw.star}}, \frac{\mathord{\text{w.q}}^{k} \cdot \mathord{\text{a.frobValue}}\left(n, w\right)}{\mathord{\text{b.frobValue}}\left(m, w\right)} \cdot X, \Lambda\left(f\right)\right)$)).

$$
\begin{gathered}
\forall\, \Lambda : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} W,\; \pi, \rho,\; \mathord{\text{hΛ}} : \forall\, g, h,\quad \Lambda\left(\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, g\right), 1, h\right), f\right)\right) = \pi\left(g, \rho\left(h, \Lambda\left(f\right)\right)\right), \\
\Lambda\left(f\right) \in \mathord{\text{sphericalAt}}\left(\pi, w\right) \land \Lambda\left(f\right) \in \mathord{\text{sphericalAt}}\left(\rho, w\right) \land \left(\forall\, X,\quad \mathord{\text{heckePolyOp}}\left(\rho, \mathord{\text{hw}}, X, \Lambda\left(f\right)\right) = \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, k, \mathord{\text{a.frobValue}}\left(n, w\right) \cdot X\right) \cdot \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw.star}}, \frac{\mathord{\text{w.q}}^{k} \cdot \mathord{\text{a.frobValue}}\left(n, w\right)}{\mathord{\text{b.frobValue}}\left(m, w\right)} \cdot X, \Lambda\left(f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma hecke_transfer_of_equivariant (Λ : _ →ₗ[ℂ] W) π ρ (hΛ : ∀ g h,
  Λ (pairWeil S T a b ((1, g), 1, h) f) = π g (ρ h (Λ f))) : Λ f ∈ sphericalAt π w ∧
  Λ f ∈ sphericalAt ρ w ∧ ∀ X, heckePolyOp ρ hw X (Λ f) = trivialHecke w.q k (a.frobValue n w * X) •
  heckePolyOp π hw.star (w.q ^ k * a.frobValue n w / b.frobValue m w * X) (Λ f)
```

## `hecke_transfer_of_pairing`

> Let w be split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, B bilinear,
> ρ(h)B(f,v) = B(ω(g,h)f, π(g)v) for finite g, h, and v K_w-fixed. Then B(f,v) is K_w-fixed
> and P_w^ρ(X)B(f,v) = ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·B(f, P_w^π(q^{k/2}χ_Sχ_T⁻¹(w)X)v).

**Lemma**

For any parameter $\rho$, parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{\_}}\right)$ $M$, parameter of type $M \mathbin{\text{→ₗ}_{\mathbb{C}}} W \mathbin{\text{→ₗ}_{\mathbb{C}}} Z$ $B$, parameter $o$, parameter $v$, assuming For any parameter $g$, $h$, $v$, There exists parameter $\Psi$ such that $\mathord{\text{Ψ.1}}$ equals $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, g\right), 1, h\right), f\right)$ and $\rho\left(h, B\left(\left\langle f, o \right\rangle, v\right)\right)$ equals $B\left(\Psi, \pi\left(g, v\right)\right)$ (denoted by $\mathord{\text{hB}}$) and $v$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ (denoted by $\mathord{\text{hv}}$), $B\left(\left\langle f, o \right\rangle, v\right)$ belongs to $\mathord{\text{sphericalAt}}\left(\rho, w\right)$ and (For any parameter $X$, $\mathord{\text{heckePolyOp}}\left(\rho, \mathord{\text{hw}}, X, B\left(\left\langle f, o \right\rangle, v\right)\right)$ equals $\mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, k, \mathord{\text{a.frobValue}}\left(n, w\right) \cdot X\right) \cdot B\left(\left\langle f, o \right\rangle, \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, \frac{\mathord{\text{w.q}}^{k} \cdot \mathord{\text{a.frobValue}}\left(n, w\right)}{\mathord{\text{b.frobValue}}\left(m, w\right)} \cdot X, v\right)\right)$).

$$
\begin{gathered}
\forall\, \rho,\; M : \mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{\_}}\right),\; B : M \mathbin{\text{→ₗ}_{\mathbb{C}}} W \mathbin{\text{→ₗ}_{\mathbb{C}}} Z,\; o,\; \mathord{\text{hB}} : \forall\, g, h, v,\quad \exists\, \Psi,\quad \mathord{\text{Ψ.1}} = \mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, g\right), 1, h\right), f\right) \land \rho\left(h, B\left(\left\langle f, o \right\rangle, v\right)\right) = B\left(\Psi, \pi\left(g, v\right)\right),\; v,\; \mathord{\text{hv}} : v \in \mathord{\text{sphericalAt}}\left(\pi, w\right), \\
B\left(\left\langle f, o \right\rangle, v\right) \in \mathord{\text{sphericalAt}}\left(\rho, w\right) \land \left(\forall\, X,\quad \mathord{\text{heckePolyOp}}\left(\rho, \mathord{\text{hw}}, X, B\left(\left\langle f, o \right\rangle, v\right)\right) = \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, k, \mathord{\text{a.frobValue}}\left(n, w\right) \cdot X\right) \cdot B\left(\left\langle f, o \right\rangle, \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, \frac{\mathord{\text{w.q}}^{k} \cdot \mathord{\text{a.frobValue}}\left(n, w\right)}{\mathord{\text{b.frobValue}}\left(m, w\right)} \cdot X, v\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma hecke_transfer_of_pairing {ρ} {M : Submodule ℂ _} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z) o (hB : ∀ g h v,
  ∃ Ψ, Ψ.1 = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, o⟩ v) = B Ψ (π g v)) {v} (hv :
  v ∈ sphericalAt π w) : B ⟨f, o⟩ v ∈ sphericalAt ρ w ∧ ∀ X, heckePolyOp ρ hw X (B ⟨f, o⟩ v) =
  trivialHecke w.q k (a.frobValue n w * X) • B ⟨f, o⟩ (heckePolyOp π hw
  (w.q ^ k * a.frobValue n w / b.frobValue m w * X) v)
```

## `isSphericalWith_formLift`

> Let w be split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, f an arrow
> e → e' (`IsArrow`). If y is spherical at w with Hecke eigenvalue p(X), so is its lift, with
> ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·p(q^{k/2}χ_Sχ_T⁻¹(w)X).

**Lemma**

For any parameter $e$, $e'$, $y$, parameter of type $\mathord{\text{IsArrow}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right), e, e', f\right)$ $A$, parameter of type $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{S.formRep}}\left(e\right), \mathord{\text{hw}}, p, y\right)$ $h$, $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{T.formRep}}\left(e'\right), \mathord{\text{hw}}, X \mapsto \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, k, \mathord{\text{a.frobValue}}\left(n, w\right) \cdot X\right) \cdot p\left(\frac{\mathord{\text{w.q}}^{k} \cdot \mathord{\text{a.frobValue}}\left(n, w\right)}{\mathord{\text{b.frobValue}}\left(m, w\right)} \cdot X\right), \mathord{\text{formLift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right), e, \mathord{\text{\_}}, f, y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e, e', y,\; A : \mathord{\text{IsArrow}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right), e, e', f\right),\; h : \mathord{\text{IsSphericalWith}}\left(\mathord{\text{S.formRep}}\left(e\right), \mathord{\text{hw}}, p, y\right), \\
\mathord{\text{IsSphericalWith}}\left(\mathord{\text{T.formRep}}\left(e'\right), \mathord{\text{hw}}, X \mapsto \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, k, \mathord{\text{a.frobValue}}\left(n, w\right) \cdot X\right) \cdot p\left(\frac{\mathord{\text{w.q}}^{k} \cdot \mathord{\text{a.frobValue}}\left(n, w\right)}{\mathord{\text{b.frobValue}}\left(m, w\right)} \cdot X\right), \mathord{\text{formLift}}\left(\mathord{\text{pairThetaKer}}\left(S, T, a, b\right), e, \mathord{\text{\_}}, f, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma isSphericalWith_formLift {e e' y} (A : IsArrow (pairThetaKer S T a b) e e' f) (h :
  IsSphericalWith (S.formRep e) hw p y) : IsSphericalWith (T.formRep e') hw (fun X ↦ trivialHecke
  w.q k (a.frobValue n w * X) * p (w.q ^ k * a.frobValue n w / b.frobValue m w * X)) (formLift
  (pairThetaKer S T a b) e _ f y)
```

## Lean context

```lean
open Matrix Fintype WeilData AutChar HeckeChar Valued Space G CharUnramifiedAt

open Finset hiding card

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [Fintype m] {w} [AddCommGroup W]
  [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k}
  (hk : card m = card n + k) (ha : CharUnramifiedAt a.baseChange.finPart w) (hb :
  CharUnramifiedAt b.baseChange.finPart w) (hw : w.IsSplit)

include ha hw

variable [WeilData E] {s t} {S : Space E n s} {T : Space E m t} {f p}
  (hf : (S.hom T).projOn {w} f = f)

include hb hf

include hk
```
