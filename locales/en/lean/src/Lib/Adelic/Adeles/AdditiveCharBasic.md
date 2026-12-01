# Mathematical notes on `AdditiveCharBasic.lean`

Source file `src/Lib/Adelic/Adeles/AdditiveCharBasic.lean`

Declarations identified: 14.

See the Lean context at the end for file-level parameters and notation.

> Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
> (known result; see Lib.Adelic.Adeles.OneSidedPoisson).
> 
> This file: Standard additive character: conductor is the different, non-degeneracy, field is own
> annihilator.

## `isOfFinOrder_ψf`

**Lemma**

For any parameter $x$, $\mathord{\text{IsOfFinOrder}}\left(\left(\mathord{\text{ψf}}\left(E, x\right) : \mathbb{C}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{IsOfFinOrder}}\left(\left(\mathord{\text{ψf}}\left(E, x\right) : \mathbb{C}\right)\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma isOfFinOrder_ψf x : IsOfFinOrder (ψf E x : ℂ)
```

## `continuous_ψf`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{ψf}}\left(E\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{ψf}}\left(E\right)\right)
$$

**Lean declaration (line 18)**

```lean
@[fun_prop] lemma continuous_ψf : Continuous (ψf E)
```

## `continuous_stdAddChar`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{stdAddChar}}\left(E\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{stdAddChar}}\left(E\right)\right)
$$

**Lean declaration (line 21)**

```lean
@[fun_prop] lemma continuous_stdAddChar : Continuous (stdAddChar E)
```

## `forall_ψf_mul_eq_one`

> For a finite adele x of E, ψ_f(ux) = 1 for all integral finite adeles u if and only if dx is
> integral for every d in the different of E over ℚ.

**Lemma**

For any parameter $x$, (For any parameter $u$, if $u$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\mathord{\text{ψf}}\left(E, u \cdot x\right)$ equals $1$) if and only if (For any parameter $d$, if $d$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right)$, then $\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, d\right) \cdot x$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\begin{gathered}
\forall\, x, \\
\left(\forall\, u,\quad u \in \mathord{\text{Ô}}\left(E\right) \Longrightarrow \mathord{\text{ψf}}\left(E, u \cdot x\right) = 1\right) \iff \left(\forall\, d,\quad d \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right) \Longrightarrow \mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, d\right) \cdot x \in \mathord{\text{Ô}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma forall_ψf_mul_eq_one {x} : (∀ u ∈ Ô E, ψf E (u * x) = 1) ↔ ∀ d ∈ differentIdeal ℤ (𝓞 E),
  algebraMap E _ d * x ∈ Ô E
```

## `eq_zero_of_forall_mul_integral`

**Lemma**

For any parameter $a$, assuming For any parameter $x$, $x \cdot a$ belongs to $\mathord{\text{Ô}}\left(E\right)$ (denoted by $H$), $a$ equals $0$.

$$
\begin{gathered}
\forall\, a,\; H : \forall\, x,\quad x \cdot a \in \mathord{\text{Ô}}\left(E\right), \\
a = 0
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma eq_zero_of_forall_mul_integral {a} (H : ∀ x, x * a ∈ Ô E) : a = 0
```

## `eq_of_ψf`

> Nondegeneracy of the additive character ψ_f of the finite adeles of a number field E: if
> ψ_f(ta) = ψ_f(tb) for every finite adele t, then a = b.

**Lemma**

For any parameter $a$, $b$, assuming For any parameter $t$, $\mathord{\text{ψf}}\left(E, t \cdot a\right)$ equals $\mathord{\text{ψf}}\left(E, t \cdot b\right)$ (denoted by $h$), $a$ equals $b$.

$$
\begin{gathered}
\forall\, a, b,\; h : \forall\, t,\quad \mathord{\text{ψf}}\left(E, t \cdot a\right) = \mathord{\text{ψf}}\left(E, t \cdot b\right), \\
a = b
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma eq_of_ψf {a b} (h : ∀ t, ψf E (t * a) = ψf E (t * b)) : a = b
```

## `ψf_star`

**Lemma**

assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, For any parameter $x$, $\mathord{\text{ψf}}\left(E, x\right)$ equals $\mathord{\text{ψf}}\left(E, \mathord{\text{star}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right], \\
\forall\, x, \\
\mathord{\text{ψf}}\left(E, x\right) = \mathord{\text{ψf}}\left(E, \mathord{\text{star}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma ψf_star [IsCMField E] : ∀ x, ψf E x = ψf E (star x)
```

## `abs_norm_eq_prod_norm_sq`

**Lemma**

For any parameter of type $E$ $x$, $\left\lvert \uparrow \mathord{\text{norm}}\left(\mathbb{Q}, x\right) \right\rvert$ equals $\prod_{v} \left\lVert \Phi\left(v, x\right) \right\rVert^{2}$.

$$
\begin{gathered}
\forall\, x : E, \\
\left\lvert \uparrow \mathord{\text{norm}}\left(\mathbb{Q}, x\right) \right\rvert = \prod_{v} \left\lVert \Phi\left(v, x\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma abs_norm_eq_prod_norm_sq (x : E) : |↑(norm ℚ x)| = ∏ v, ‖Φ v x‖ ^ 2
```

## `one_le_prod_norm_Φ`

**Lemma**

For any parameter of type $E$ $y$, parameter of type $\mathord{\text{IsIntegral}}\left(\mathbb{Z}, y\right)$ $h$, assuming $y$ does not equal $0$ (denoted by $\mathord{\text{hy}}$), $1$ is less than or equal to $\prod_{v} \left\lVert \Phi\left(v, y\right) \right\rVert$.

$$
\begin{gathered}
\forall\, y : E,\; h : \mathord{\text{IsIntegral}}\left(\mathbb{Z}, y\right),\; \mathord{\text{hy}} : y \ne 0, \\
1 \le \prod_{v} \left\lVert \Phi\left(v, y\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma one_le_prod_norm_Φ {y : E} (h : IsIntegral ℤ y) (hy : y ≠ 0) : 1 ≤ ∏ v, ‖Φ v y‖
```

## `trace_eq_sum_Φ`

**Lemma**

For any parameter $x$, $\mathord{\text{trace}}\left(\mathbb{Q}, E, x\right)$ equals $\sum_{w} 2 \cdot \Phi\left(w, x\right).\mathord{\text{re}}$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{trace}}\left(\mathbb{Q}, E, x\right) = \sum_{w} 2 \cdot \Phi\left(w, x\right).\mathord{\text{re}}
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma trace_eq_sum_Φ x : trace ℚ E x = ∑ w, 2 * (Φ w x).re
```

## `psi_toAdele`

> For E totally complex, the standard additive character ψ of the adeles is trivial on the
> diagonal image of E.

**Lemma**

For any parameter $x$, $\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(x\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(x\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma psi_toAdele x : stdAddChar E (toAdele x) = 1
```

## `exists_eq_emb_of_trace_rat`

**Lemma**

For any parameter $z$, assuming For any parameter of type $E$ $b$, There exists rational number $q$ such that $\sum_{w} 2 \cdot \left(\Phi\left(w, b\right) \cdot z\left(w\right)\right).\mathord{\text{re}}$ equals $q$ (denoted by $h$), There exists parameter $a$ such that $z$ equals $\left(\Phi\left(\mathord{\cdot}, a\right)\right)$.

$$
\begin{gathered}
\forall\, z,\; h : \forall\, b : E,\quad \exists\, q\in \mathbb{Q},\quad \sum_{w} 2 \cdot \left(\Phi\left(w, b\right) \cdot z\left(w\right)\right).\mathord{\text{re}} = q, \\
\exists\, a,\quad z = \left(\Phi\left(\mathord{\cdot}, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma exists_eq_emb_of_trace_rat {z} (h : ∀ b : E, ∃ q : ℚ, ∑ w, 2 * (Φ w b * z w).re = q) :
    ∃ a, z = (Φ · a)
```

## `mem_ratAdeles_of_psi`

> For a totally complex number field E, an adele x with ψ(ax) = 1 for all a in E lies in the
> diagonal image of E; here ψ is the standard additive character `stdAddChar` of the adeles.

**Lemma**

For any parameter $x$, assuming For any parameter $a$, $\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(a\right) \cdot x\right)$ equals $1$ (denoted by $h$), $x$ belongs to $\mathord{\text{ratAdeles}}\left(E\right)$.

$$
\begin{gathered}
\forall\, x,\; h : \forall\, a,\quad \mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(a\right) \cdot x\right) = 1, \\
x \in \mathord{\text{ratAdeles}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma mem_ratAdeles_of_psi {x} (h : ∀ a, stdAddChar E (toAdele a * x) = 1) : x ∈ ratAdeles E
```

## `eq_zero_of_forall_stdAddChar_eq_one`

**Lemma**

For any parameter $x$, assuming For any parameter $u$, $\mathord{\text{stdAddChar}}\left(E, u \cdot x\right)$ equals $1$ (denoted by $h$), $x$ equals $0$.

$$
\begin{gathered}
\forall\, x,\; h : \forall\, u,\quad \mathord{\text{stdAddChar}}\left(E, u \cdot x\right) = 1, \\
x = 0
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma eq_zero_of_forall_stdAddChar_eq_one {x} (h : ∀ u, stdAddChar E (u * x) = 1) : x = 0
```

## Lean context

```lean
open NumberField RingOfIntegers AddChar FractionalIdeal Finset Algebra Int InfinitePlace

variable {E} [Field E] [NumberField E]

attribute [local simp] stdAddChar ψf_eq map_neg_eq_inv ψf_of_mem

variable [IsTotallyComplex E] [PlaceEmbedding E]
```
