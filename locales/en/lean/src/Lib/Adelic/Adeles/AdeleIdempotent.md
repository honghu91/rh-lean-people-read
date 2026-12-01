# Mathematical notes on `AdeleIdempotent.lean`

Source file `src/Lib/Adelic/Adeles/AdeleIdempotent.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Idempotents of sets of places, reduction maps, conjugation on integral finite adeles.

## `finAdele_add_apply`

**Lemma**

$\left(x + y\right)\left(w\right)$ equals $x\left(w\right) + y\left(w\right)$.

$$
\left(x + y\right)\left(w\right) = x\left(w\right) + y\left(w\right)
$$

**Lean declaration (line 13)**

```lean
@[simp] lemma finAdele_add_apply : (x + y) w = x w + y w
```

## `finAdele_sub_apply`

**Lemma**

$\left(x - y\right)\left(w\right)$ equals $x\left(w\right) - y\left(w\right)$.

$$
\left(x - y\right)\left(w\right) = x\left(w\right) - y\left(w\right)
$$

**Lean declaration (line 15)**

```lean
@[simp] lemma finAdele_sub_apply : (x - y) w = x w - y w
```

## `finAdele_neg_apply`

**Lemma**

$\left(-x\right)\left(w\right)$ equals $-x\left(w\right)$.

$$
\left(-x\right)\left(w\right) = -x\left(w\right)
$$

**Lean declaration (line 17)**

```lean
@[simp] lemma finAdele_neg_apply : (-x) w = -x w
```

## `finAdele_one_apply`

**Lemma**

$\left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right)$ equals $1$.

$$
\left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right) = 1
$$

**Lean declaration (line 19)**

```lean
@[simp] lemma finAdele_one_apply : (1 : 𝔸f E) w = 1
```

## `finAdele_pow_apply`

**Lemma**

For any parameter $k$, $\left(x^{k}\right)\left(w\right)$ equals $x\left(w\right)^{k}$.

$$
\begin{gathered}
\forall\, k, \\
\left(x^{k}\right)\left(w\right) = x\left(w\right)^{k}
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
@[simp] lemma finAdele_pow_apply k : (x ^ k) w = x w ^ k
```

## `finAdele_natCast_apply`

**Lemma**

For any natural number $k$, $\left(k : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right)$ equals $k$.

$$
\begin{gathered}
\forall\, k\in \mathbb{N}, \\
\left(k : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right) = k
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma finAdele_natCast_apply (k : ℕ) : (k : 𝔸f E) w = k
```

## `finAdele_zero_apply`

**Lemma**

$\left(0 : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right)$ equals $0$.

$$
\left(0 : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right) = 0
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma finAdele_zero_apply : (0 : 𝔸f E) w = 0
```

## `v_inv`

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $x$, $x^{-1}.1\left(w\right)$ equals $\mathord{\text{x.1}}\left(w\right)^{-1}$ and $\mathord{\text{x.1}}\left(w\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right), \\
x^{-1}.1\left(w\right) = \mathord{\text{x.1}}\left(w\right)^{-1} \land \mathord{\text{x.1}}\left(w\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma v_inv (x : (𝔸f E)ˣ) : x⁻¹.1 w = (x.1 w)⁻¹ ∧ x.1 w ≠ 0
```

## `idem`

> The finite adele with component 1 at the places in S and 0 at the other places.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 31)**

```lean
noncomputable def idem : 𝔸f E := ⟨(if · ∈ S then 1 else 0), by simp [ite_mem]⟩
```

## `reduceAt_algebraMap`

**Lemma**

For any parameter $x$, $\mathord{\text{reduceAt}}\left(w, \mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_}}, x\right)\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{reduceAt}}\left(w, \mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_}}, x\right)\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
@[simp] lemma reduceAt_algebraMap x : reduceAt w (algebraMap (𝓞 E) _ x) = algebraMap _ _ x
```

## `idem_apply`

**Lemma**

$\mathord{\text{idem}}\left(S, w\right)$ equals $\mathord{\text{ite}}\left(w \in S, 1, 0\right)$.

$$
\mathord{\text{idem}}\left(S, w\right) = \mathord{\text{ite}}\left(w \in S, 1, 0\right)
$$

**Lean declaration (line 35)**

```lean
@[local simp] lemma idem_apply : idem S w = ite (w ∈ S) 1 0
```

## `idem_mem_Ô`

**Lemma**

$\mathord{\text{idem}}\left(S\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\mathord{\text{idem}}\left(S\right) \in \mathord{\text{Ô}}\left(E\right)
$$

**Lean declaration (line 37)**

```lean
@[simp] lemma idem_mem_Ô : idem S ∈ Ô E
```

## `reduceAt_idem`

**Lemma**

$\mathord{\text{reduceAt}}\left(w, \left\langle \mathord{\text{\_}}, \mathord{\text{idem\_mem\_Ô}}\left(S\right) \right\rangle\right)$ equals $\mathord{\text{ite}}\left(w \in S, 1, 0\right)$.

$$
\mathord{\text{reduceAt}}\left(w, \left\langle \mathord{\text{\_}}, \mathord{\text{idem\_mem\_Ô}}\left(S\right) \right\rangle\right) = \mathord{\text{ite}}\left(w \in S, 1, 0\right)
$$

**Lean declaration (line 39)**

```lean
@[simp] lemma reduceAt_idem : reduceAt w ⟨_, idem_mem_Ô S⟩ = ite (w ∈ S) 1 0
```

## `idem_mul_self`

**Lemma**

$\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{idem}}\left(S\right)$ equals $\mathord{\text{idem}}\left(S\right)$.

$$
\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{idem}}\left(S\right) = \mathord{\text{idem}}\left(S\right)
$$

**Lean declaration (line 42)**

```lean
lemma idem_mul_self : idem S * idem S = idem S
```

## `idem_compl`

**Lemma**

$\mathord{\text{idem}}\left(\mathord{\text{Sᶜ}}\right)$ equals $1 - \mathord{\text{idem}}\left(S\right)$.

$$
\mathord{\text{idem}}\left(\mathord{\text{Sᶜ}}\right) = 1 - \mathord{\text{idem}}\left(S\right)
$$

**Lean declaration (line 44)**

```lean
lemma idem_compl : idem Sᶜ = 1 - idem S
```

## `exists_idele_eq_uniformizer_zpow`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathbb{Z}$ $d$, parameter of type $\mathord{\text{d.HasFiniteSupport}}$ $\mathord{\text{hd}}$, There exists parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $x$ such that For any parameter $w$, $\mathord{\text{x.1}}\left(w\right)$ equals $\uparrow \left(\left(\mathord{\text{uniformizer}}\left(w\right)^{-1}\right)^{d\left(w\right)}\right)$.

$$
\begin{gathered}
\forall\, d : \mathord{\text{\_}} \to \mathbb{Z},\; \mathord{\text{hd}} : \mathord{\text{d.HasFiniteSupport}}, \\
\exists\, x : \mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right),\quad \forall\, w,\quad \mathord{\text{x.1}}\left(w\right) = \uparrow \left(\left(\mathord{\text{uniformizer}}\left(w\right)^{-1}\right)^{d\left(w\right)}\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma exists_idele_eq_uniformizer_zpow (d : _ → ℤ) (hd : d.HasFiniteSupport) : ∃ x : (𝔸f E)ˣ, ∀ w,
  x.1 w = ↑((uniformizer w)⁻¹ ^ d w)
```

## `idem_of_mem`

**Lemma**

if $w$ belongs to $S$, then $\mathord{\text{idem}}\left(S, w\right)$ equals $1$.

$$
\begin{gathered}
w \in S\;\Longrightarrow \\
\mathord{\text{idem}}\left(S, w\right) = 1
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
@[simp] lemma idem_of_mem : w ∈ S → idem S w = 1
```

## `idem_of_notMem`

**Lemma**

if $w$ does not belong to $S$, then $\mathord{\text{idem}}\left(S, w\right)$ equals $0$.

$$
\begin{gathered}
w \notin S\;\Longrightarrow \\
\mathord{\text{idem}}\left(S, w\right) = 0
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
@[simp] lemma idem_of_notMem : w ∉ S → idem S w = 0
```

## `idem_mul_mem_Ô`

**Lemma**

$\mathord{\text{idem}}\left(S\right) \cdot x$ belongs to $\mathord{\text{Ô}}\left(E\right)$ if and only if (For any parameter $w$, if $w$ belongs to $S$, then $v\left(x\left(w\right)\right)$ is less than or equal to $1$).

$$
\mathord{\text{idem}}\left(S\right) \cdot x \in \mathord{\text{Ô}}\left(E\right) \iff \left(\forall\, w,\quad w \in S \Longrightarrow v\left(x\left(w\right)\right) \le 1\right)
$$

**Lean declaration (line 55)**

```lean
lemma idem_mul_mem_Ô : idem S * x ∈ Ô E ↔ ∀ w ∈ S, v (x w) ≤ 1
```

## `reduceAt_eq_zero`

**Lemma**

For any parameter $x$, $\mathord{\text{reduceAt}}\left(w, x\right)$ equals $0$ if and only if $v\left(\mathord{\text{x.1}}\left(w\right)\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{reduceAt}}\left(w, x\right) = 0 \iff v\left(\mathord{\text{x.1}}\left(w\right)\right) < 1
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
@[simp] lemma reduceAt_eq_zero {x} : reduceAt w x = 0 ↔ v (x.1 w) < 1
```

## `isUnit_Ô`

**Lemma**

For any parameter of type $\mathord{\text{Ô}}\left(E\right)$ $x$, $\mathord{\text{IsUnit}}\left(x\right)$ holds if and only if (For any parameter $w$, $v\left(\mathord{\text{x.1}}\left(w\right)\right)$ equals $1$).

$$
\begin{gathered}
\forall\, x : \mathord{\text{Ô}}\left(E\right), \\
\mathord{\text{IsUnit}}\left(x\right) \iff \left(\forall\, w,\quad v\left(\mathord{\text{x.1}}\left(w\right)\right) = 1\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
@[simp] lemma isUnit_Ô {x : Ô E} : IsUnit x ↔ ∀ w, v (x.1 w) = 1
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{StarRing}}\left(\mathord{\text{Ô}}\left(E\right)\right)$.

$$
\mathord{\text{StarRing}}\left(\mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 65)**

```lean
noncomputable instance : StarRing (Ô E)
```

## `coe_star_Ô`

**Lemma**

For any parameter $x$, $\left(\mathord{\text{star}}\left(x\right) : \mathord{\text{Ô}}\left(E\right)\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{x.1}}\right)$.

$$
\begin{gathered}
\forall\, x, \\
\left(\mathord{\text{star}}\left(x\right) : \mathord{\text{Ô}}\left(E\right)\right) = \mathord{\text{star}}\left(\mathord{\text{x.1}}\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
@[simp, norm_cast] lemma coe_star_Ô x : (star x : Ô E) = star x.1
```

## `v_star_apply`

**Lemma**

$v\left(\mathord{\text{star}}\left(x, w\right)\right)$ equals $v\left(x\left(\mathord{\text{star}}\left(w\right)\right)\right)$.

$$
v\left(\mathord{\text{star}}\left(x, w\right)\right) = v\left(x\left(\mathord{\text{star}}\left(w\right)\right)\right)
$$

**Lean declaration (line 69)**

```lean
@[simp] lemma v_star_apply : v (star x w) = v (x (star w))
```

## `q_star`

**Lemma**

$\mathord{\text{star}}\left(w\right).q$ equals $\mathord{\text{w.q}}$.

$$
\mathord{\text{star}}\left(w\right).q = \mathord{\text{w.q}}
$$

**Lean declaration (line 71)**

```lean
@[simp] lemma q_star : (star w).q = w.q
```

## `star_idem`

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 74)**

```lean
lemma star_idem S : star (idem S : 𝔸f E) = idem (star ⁻¹' S) := by aesop
```

## `star_singleAdele`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $u$, $w$, parameter $h$, $x$, $\mathord{\text{star}}\left(\mathord{\text{singleAdele}}\left(u, x\right)\right)$ equals $\mathord{\text{singleAdele}}\left(w, \mathord{\text{conjLoc}}\left(h, x\right)\right)$.

$$
\begin{gathered}
\forall\, u, w : \mathord{\text{FinPlace}}\left(E\right),\; h, x, \\
\mathord{\text{star}}\left(\mathord{\text{singleAdele}}\left(u, x\right)\right) = \mathord{\text{singleAdele}}\left(w, \mathord{\text{conjLoc}}\left(h, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma star_singleAdele {u w : FinPlace E} h x : star (singleAdele u x) =
  singleAdele w (conjLoc h x)
```

## Lean context

```lean
open NumberField RestrictedProduct Valued StarSubsemiring Ideal

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

variable {S x w}

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)
```
