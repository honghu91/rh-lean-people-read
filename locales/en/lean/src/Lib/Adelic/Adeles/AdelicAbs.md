# Mathematical notes on `AdelicAbs.lean`

Source file `src/Lib/Adelic/Adeles/AdelicAbs.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Modulus of an idele: multiplicativity, continuity, product formula, invariance under
> conjugation.

## `ideleAbs`

> The module of an idele: the homomorphism x ↦ |x| (the adelic absolute value if E is totally
> complex) from the idele group of E to the multiplicative monoid ℝ.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 15)**

```lean
noncomputable def ideleAbs : (𝔸 E)ˣ →* ℝ :=
  ⟨⟨fun x ↦ (∏ w, ‖x.1.1 w‖ ^ 2) * ∏ᶠ w, ‖x.1.2 w‖, by simp⟩,
  fun x y ↦ have h (z : (𝔸 E)ˣ) t := (finite_idele_val_ne_one (z.map (snd ..))).subset (t := t)
  by simp +contextual [sq, norm_def, not_imp_not, field, finprod_mul_distrib (h x _ _) (h y _ _)]⟩
```

## `ideleAbs_nonneg_and_ne_zero`

**Lemma**

$0$ is less than or equal to $\mathord{\text{ideleAbs}}\left(x\right)$ and $\mathord{\text{ideleAbs}}\left(x\right)$ does not equal $0$.

$$
0 \le \mathord{\text{ideleAbs}}\left(x\right) \land \mathord{\text{ideleAbs}}\left(x\right) \ne 0
$$

**Lean declaration (line 20)**

```lean
@[simp] lemma ideleAbs_nonneg_and_ne_zero : 0 ≤ ideleAbs x ∧ ideleAbs x ≠ 0
```

## `ideleAbs_pos`

**Lemma**

$0$ is less than $\mathord{\text{ideleAbs}}\left(x\right)$.

$$
0 < \mathord{\text{ideleAbs}}\left(x\right)
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma ideleAbs_pos : 0 < ideleAbs x
```

## `ideleAbs_eq_prod_of_v_eq_one`

**Lemma**

if (For any parameter $w$, $\mathord{\text{Valued.v}}\left(\mathord{\text{x.1.2}}\left(w\right)\right)$ equals $1$), then $\mathord{\text{ideleAbs}}\left(x\right)$ equals $\prod_{w} \left\lVert \mathord{\text{x.1.1}}\left(w\right) \right\rVert^{2}$.

$$
\begin{gathered}
\left(\forall\, w,\quad \mathord{\text{Valued.v}}\left(\mathord{\text{x.1.2}}\left(w\right)\right) = 1\right)\;\Longrightarrow \\
\mathord{\text{ideleAbs}}\left(x\right) = \prod_{w} \left\lVert \mathord{\text{x.1.1}}\left(w\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma ideleAbs_eq_prod_of_v_eq_one : (∀ w, Valued.v (x.1.2 w) = 1) → ideleAbs x =
  ∏ w, ‖x.1.1 w‖ ^ 2
```

## `continuous_ideleAbs`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 28)**

```lean
@[fun_prop] lemma continuous_ideleAbs : Continuous (@ideleAbs E _ _)
```

## `ideleAbs_toAdele`

> The product formula: for a totally complex number field E and x in E^×, the principal idele of x
> has module `ideleAbs` equal to 1.

**Lemma**

For any parameter of type $\mathord{\text{Eˣ}}$ $x$, assuming an instance of $\mathord{\text{IsTotallyComplex}}\left(E\right)$ is available and an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available, $\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{x.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTotallyComplex}}\left(E\right)\right],\; \left[\mathord{\text{PlaceEmbedding}}\left(E\right)\right],\; x : \mathord{\text{Eˣ}}, \\
\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{x.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma ideleAbs_toAdele [IsTotallyComplex E] [PlaceEmbedding E] (x : Eˣ) : @ideleAbs E _ _
  (x.map (toAdele (E := E))) = 1
```

## `ideleAbs_star`

**Lemma**

assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, $\mathord{\text{ideleAbs}}\left(\mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{ideleAbs}}\left(x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right], \\
\mathord{\text{ideleAbs}}\left(\mathord{\text{star}}\left(x\right)\right) = \mathord{\text{ideleAbs}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
@[simp] lemma ideleAbs_star [IsCMField E] : ideleAbs (star x) = ideleAbs x
```

## `ideleAbs_eq_one_of_mem_unitary`

**Lemma**

assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available and $\mathord{\text{x.1}}$ belongs to $\mathord{\text{unitary}}\left(\mathord{\text{\_}}\right)$ (denoted by $h$), $\mathord{\text{ideleAbs}}\left(x\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right],\; h : \mathord{\text{x.1}} \in \mathord{\text{unitary}}\left(\mathord{\text{\_}}\right), \\
\mathord{\text{ideleAbs}}\left(x\right) = 1
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma ideleAbs_eq_one_of_mem_unitary [IsCMField E] (h : x.1 ∈ unitary _) : ideleAbs x = 1
```

## Lean context

```lean
open MonoidHom NumberField FinitePlace

variable {E} [Field E] [NumberField E] {x : (𝔸 E)ˣ}
```
