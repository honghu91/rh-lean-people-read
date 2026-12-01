# Mathematical notes on `LocalTranslates.lean`

Source file `src/Lib/GaloisRep/LocalGlobal/LocalTranslates.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Local-global compatibility at tame level, away from and at l (known result; see
> Lib.GaloisRep.LocalGlobal.LabelCompatibility).
> 
> Part of: Congruence subgroups and level structures of adelic groups (known result; see
> Lib.Adelic.Unitary.CongruenceLevel).
> 
> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
> result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Forms spherical off S; simultaneous diagonalisation of Hecke operators; levels off finite
> sets. Local component of a form: smooth, admissible, translates keep the Hecke eigensystem.

## `exists_inf_trivialOn_le`

**Lemma**

For any parameter $H$, parameter of type $\mathord{\text{H.IsOpen}}$ $\mathord{\text{hH}}$, There exists parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $S$ such that (For any parameter $w$, if $\mathord{\text{maxCompactAt}}\left(n, w\right)$ is less than or equal to $H$, then $w$ does not belong to $S$ and $\mathord{\text{star}}\left(w\right)$ does not belong to $S$) and $\mathord{\text{Kf}}\left(E, n\right) \sqcap \mathord{\text{Gf.trivialOn}}\left(n, S\right)$ is less than or equal to $H$.

$$
\begin{gathered}
\forall\, H,\; \mathord{\text{hH}} : \mathord{\text{H.IsOpen}}, \\
\exists\, S : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right),\quad \left(\forall\, w,\quad \mathord{\text{maxCompactAt}}\left(n, w\right) \le H \Longrightarrow w \notin S \land \mathord{\text{star}}\left(w\right) \notin S\right) \land \mathord{\text{Kf}}\left(E, n\right) \sqcap \mathord{\text{Gf.trivialOn}}\left(n, S\right) \le H
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma exists_inf_trivialOn_le {H} (hH : H.IsOpen) : ∃ S : Finset _,
  (∀ w, maxCompactAt n w ≤ H → w ∉ S ∧ star w ∉ S)
  ∧ Kf E n ⊓ Gf.trivialOn n S ≤ H
```

## `hasHeckePolyAt_iff`

> A form f has Hecke polynomial P at a split place w if and only if K_w fixes f and there are
> scalars t_j with T_{w,j} f = t_j f for all j and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}.

**Lemma**

For any parameter $f$, $w$, parameter $\mathord{\text{hw}}$, parameter $P$, $\mathord{\text{HasHeckePolyAt}}\left(\mathord{\text{f.1}}, w, \mathord{\text{hw}}, P\right)$ holds if and only if ($f$ belongs to $\mathord{\text{sphericalAt}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), w\right)$ and (There exists parameter $t$ such that $P$ equals $\mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{Fintype.card}}\left(n\right), t\right)$ and (For any parameter $j$, $\mathord{\text{heckeSplit}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), \mathord{\text{hw}}, j, f\right)$ equals $t\left(j\right) \cdot f$))).

$$
\begin{gathered}
\forall\, f, w,\; \mathord{\text{hw}},\; P, \\
\mathord{\text{HasHeckePolyAt}}\left(\mathord{\text{f.1}}, w, \mathord{\text{hw}}, P\right) \iff f \in \mathord{\text{sphericalAt}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), w\right) \land \left(\exists\, t,\quad P = \mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{Fintype.card}}\left(n\right), t\right) \land \left(\forall\, j,\quad \mathord{\text{heckeSplit}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), \mathord{\text{hw}}, j, f\right) = t\left(j\right) \cdot f\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma hasHeckePolyAt_iff {f w} hw {P} : HasHeckePolyAt f.1 w hw P ↔
  f ∈ sphericalAt (V.formTranslation κ) w ∧ ∃ t, P
  = heckePoly w.q (Fintype.card n) t ∧ ∀ j, heckeSplit (V.formTranslation κ) hw j f = t j • f
```

## `offPartComap`

> For a split place w, the open subgroup of the g in G_f that lie in H once their components
> at w and w̄ are replaced by 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 39)**

```lean
noncomputable def offPartComap (H : OpenSubgroup (Gf E n)) := H.comap
    (.mk' (fun g ↦ g * (atSplit hw (g.atPlace w))⁻¹) (by simp [(Gf.commute_supportedOn_trivialOn
  (atSplit_mem_supportedOn _ _) _).inv_left.eq, mul_assoc])) (by simp; fun_prop)
```

## `le_span_isSphericalOff`

> A finite-dimensional space M of forms fixed by the integral points trivial at S, and stable
> under all T_{w,j} at split w with w, w̄ ∉ S, is spanned by its elements that are Hecke
> eigenvectors off S (`IsSphericalOff`).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 46)**

```lean
lemma le_span_isSphericalOff {S : Finset _} M (h : M ≤ levelSpace (V.formTranslation κ) (Kf .. ⊓
  Gf.trivialOn n S)) [Module.Finite ℂ M] (T : ∀ w hw, w ∉ S → star w ∉ S → ∀ j, ∀ f ∈ M, heckeSplit
  (V.formTranslation κ) (w := w) hw j f ∈ M) : M ≤ .span ℂ {f ∈ M | ∃ P, IsSphericalOff S f.1 P} :=
  ((V.exists_isUnitary_formTranslation κ).choose_spec.le_span_hecke_eigenvectors (by grind
  [star_star]) (fun w (o : w.IsSplit ∧ _) ↦ h.trans (And.elim levelSpace_le_sphericalAt o.2)) (by
  tauto)).trans (Submodule.span_le.2 fun _ ⟨m, c, _⟩ ↦ by_cases (by aesop) (Submodule.subset_span
  ⟨m, _, ·, by simpa [Subtype.ext_iff] using h m, fun w _ a b ↦ (hasHeckePolyAt_iff _).2
  ⟨levelSpace_le_sphericalAt a b (h m), dite _ (c ⟨⟨w, ·⟩, ·⟩) default, rfl, by aesop⟩⟩))
```

## `embedAtSplit`

> For a split place w, the homomorphism GL_N(E_w) → G_f, N the cardinality of n, given by a
> chosen numbering of n followed by `atSplit`.

**Abbreviation**

Given parameter of type $\mathord{\text{\_}}$ $E$, parameter of type $\mathord{\text{\_}}$ $n$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available, $n$ is a finite type, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, $\mathord{\text{\_}}$ does not equal $w$ (denoted by $\mathord{\text{hw}}$), define $\mathord{\text{embedAtSplit}}\left(E, n, w, \mathord{\text{hw}}\right)$ as $\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right).\mathord{\text{comp}}\left(\mathord{\text{reindexGL}}\left(\mathord{\text{Fintype.equivFin}}\left(n\right)\right).\mathord{\text{symm.toMonoidHom}}\right)$.

$$
\mathord{\text{embedAtSplit}}\left(E, n, w, \mathord{\text{hw}}\right) = \mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right).\mathord{\text{comp}}\left(\mathord{\text{reindexGL}}\left(\mathord{\text{Fintype.equivFin}}\left(n\right)\right).\mathord{\text{symm.toMonoidHom}}\right)
$$

**Lean declaration (line 60)**

```lean
noncomputable abbrev embedAtSplit {E : _} {n : _} [Field E] [NumberField E]
    [NumberField.IsCMField E] [Fintype n] {w : FinPlace E} (hw : _ ≠ w) :=
  (atSplit hw).comp (reindexGL (Fintype.equivFin n)).symm.toMonoidHom
```

## `localFormRep`

> The representation of GL_N(E_w), N the cardinality of n, on forms of weight κ on V at a
> split place w, through a chosen numbering of n.

**Abbreviation**

define $\mathord{\text{localFormRep}}$ as $\mathord{\text{Rep.of}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right).\mathord{\text{comp}}\left(\mathord{\text{embedAtSplit}}\left(\mathord{\text{hw}}\right)\right)\right)$.

$$
\mathord{\text{localFormRep}} = \mathord{\text{Rep.of}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right).\mathord{\text{comp}}\left(\mathord{\text{embedAtSplit}}\left(\mathord{\text{hw}}\right)\right)\right)
$$

**Lean declaration (line 66)**

```lean
noncomputable abbrev localFormRep := Rep.of ((V.formTranslation κ).comp (embedAtSplit hw))
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsSmoothRep}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho\right)$.

$$
\mathord{\text{IsSmoothRep}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho\right)
$$

**Lean declaration (line 74)**

```lean
instance : IsSmoothRep (localFormRep V κ hw).ρ
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{cyclicSpan}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, x\right).\mathord{\text{submoduleOf}}\left(\mathord{\text{levelSpace}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, \mathord{\text{proIwahori}}\right)\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{cyclicSpan}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, x\right).\mathord{\text{submoduleOf}}\left(\mathord{\text{levelSpace}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, \mathord{\text{proIwahori}}\right)\right)\right)
$$

**Lean declaration (line 77)**

```lean
instance : Module.Finite ℂ ((cyclicSpan (localFormRep V κ hw).ρ x).submoduleOf (levelSpace
  (localFormRep V κ hw).ρ proIwahori))
```

## `isUnitary_localFormRep`

**Lemma**

$\mathord{\text{IsUnitary}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, \mathord{\text{V.exists\_isUnitary\_formTranslation}}\left(\kappa\right).\mathord{\text{choose}}\right)$ holds.

$$
\mathord{\text{IsUnitary}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, \mathord{\text{V.exists\_isUnitary\_formTranslation}}\left(\kappa\right).\mathord{\text{choose}}\right)
$$

**Lean declaration (line 85)**

```lean
lemma isUnitary_localFormRep : IsUnitary (localFormRep V κ hw).ρ (V.exists_isUnitary_formTranslation
  κ).choose
```

## `IsEigenform.of_mem_cyclicSpan`

> If a form x on V is an eigenform for the system P of Hecke polynomials, then so is every
> non-zero y in the span of the translates of x under the local group GL_n(E_w) at a split
> place w.

**Lemma**

For any parameter $y$, $P$, parameter of type $\mathord{\text{IsEigenform}}\left(\mathord{\text{x.1}}, P\right)$ $h$, assuming $y$ belongs to $\mathord{\text{cyclicSpan}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, x\right)$ (denoted by $\mathord{\text{hy}}$) and $y$ does not equal $0$ (denoted by $\mathord{\text{\_}}$), $\mathord{\text{IsEigenform}}\left(\mathord{\text{y.1}}, P\right)$ holds.

$$
\begin{gathered}
\forall\, y, P,\; h : \mathord{\text{IsEigenform}}\left(\mathord{\text{x.1}}, P\right),\; \mathord{\text{hy}} : y \in \mathord{\text{cyclicSpan}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, x\right),\; \mathord{\text{\_}} : y \ne 0, \\
\mathord{\text{IsEigenform}}\left(\mathord{\text{y.1}}, P\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsEigenform.of_mem_cyclicSpan {y P} (h : IsEigenform x.1 P) (hy :
  y ∈ cyclicSpan (localFormRep V κ hw).ρ x) (_ : y ≠ 0) : IsEigenform
  y.1 P
```

## `hasHeckePolyAt_iff_localFormRep`

> At a split place w, a form x has Hecke polynomial P if and only if, in the local
> representation of GL_n(E_w) on forms, GL_n(O_w) fixes x, the j-th Hecke operator scales x by
> t_j, and P = Σ (−1)^j q_w^{j(j−1)/2} t_j X^{n−j}.

**Lemma**

For any parameter $P$, $\mathord{\text{HasHeckePolyAt}}\left(\mathord{\text{x.1}}, w, \mathord{\text{hw}}, P\right)$ holds if and only if ($x$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, \mathord{\text{Kw}}\,\ldots\right)$ and (There exists parameter $t$ such that $P$ equals $\mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{card}}\left(n\right), t\right)$ and (For any parameter $j$, $\mathord{\text{heckeGL}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, j, x\right)$ equals $t\left(j\right) \cdot x$))).

$$
\begin{gathered}
\forall\, P, \\
\mathord{\text{HasHeckePolyAt}}\left(\mathord{\text{x.1}}, w, \mathord{\text{hw}}, P\right) \iff x \in \mathord{\text{levelSpace}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, \mathord{\text{Kw}}\,\ldots\right) \land \left(\exists\, t,\quad P = \mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{card}}\left(n\right), t\right) \land \left(\forall\, j,\quad \mathord{\text{heckeGL}}\left(\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{hw}}\right).\rho, j, x\right) = t\left(j\right) \cdot x\right)\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma hasHeckePolyAt_iff_localFormRep {P} : HasHeckePolyAt x.1 w hw P ↔
  x ∈ levelSpace (localFormRep V κ hw).ρ (Kw ..) ∧
  ∃ t, P = heckePoly w.q (card n) t ∧ ∀ j, heckeGL (localFormRep V κ hw).ρ j x = t j • x
```

## Lean context

```lean
variable {E n : Type} [Field E] [CMType E] [Fintype n] {V : Space E n 1} {κ : Weight E}
  {w : FinPlace E} (hw : _ ≠ w)

variable {E n : _} [Field E] [CMType E] [Fintype n]
  (V : Space E n 1) (κ : Weight E) {w : FinPlace E} (hw : _ ≠ w)

open Set Fintype Submodule Module End Gf

attribute [local simp] atPlace_atSplit_of_ne mem_intGL

variable {V} {κ} {hw} {x : ↑(localFormRep V κ hw)}
```
