# Mathematical notes on `SpaceGram.lean`

Source file `src/Lib/Adelic/Unitary/SpaceGram.lean`

Declarations identified: 11.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
> Lib.Adelic.Reduction.MinkowskiSecond).
> 
> This file: Gram matrix of an adelically framed hermitian space is invertible and hermitian.

## `stdForm_mul_self`

**Lemma**

$\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{stdForm}}\left(E, s\right)$ equals $1$.

$$
\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) = 1
$$

**Lean declaration (line 15)**

```lean
@[simp] lemma stdForm_mul_self : stdForm E s * stdForm E s = 1
```

## `stdForm_one`

**Lemma**

$\mathord{\text{stdForm}}\left(\left(n := n\right), E, 1\right)$ equals $1$.

$$
\mathord{\text{stdForm}}\left(\left(n := n\right), E, 1\right) = 1
$$

**Lean declaration (line 19)**

```lean
@[simp] lemma stdForm_one : stdForm (n := n) E 1 = 1
```

## `isUnit_stdForm`

**Lemma**

$\mathord{\text{IsUnit}}\left(\mathord{\text{stdForm}}\left(E, s\right)\right)$ holds.

$$
\mathord{\text{IsUnit}}\left(\mathord{\text{stdForm}}\left(E, s\right)\right)
$$

**Lean declaration (line 21)**

```lean
@[simp] lemma isUnit_stdForm : IsUnit (stdForm E s)
```

## `stdForm_conjTranspose`

**Lemma**

$\mathord{\text{stdForm}}\left(E, s, \mathord{\text{ᴴ}}\right)$ equals $\mathord{\text{stdForm}}\left(E, s\right)$.

$$
\mathord{\text{stdForm}}\left(E, s, \mathord{\text{ᴴ}}\right) = \mathord{\text{stdForm}}\left(E, s\right)
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma stdForm_conjTranspose : (stdForm E s)ᴴ = stdForm E s
```

## `conjTranspose_map_toAdele`

**Lemma**

For any parameter $m$, $k$, parameter of type $\mathord{\text{Matrix}}\left(m, k, E\right)$ $a$, $\mathord{\text{a.map}}\left(\mathord{\text{toAdele}}, \mathord{\text{ᴴ}}\right)$ equals $\mathord{\text{aᴴ.map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\begin{gathered}
\forall\, m, k,\; a : \mathord{\text{Matrix}}\left(m, k, E\right), \\
\mathord{\text{a.map}}\left(\mathord{\text{toAdele}}, \mathord{\text{ᴴ}}\right) = \mathord{\text{aᴴ.map}}\left(\mathord{\text{toAdele}}\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
@[simp] lemma conjTranspose_map_toAdele {m k} (a : Matrix m k E) : (a.map toAdele)ᴴ =
  aᴴ.map toAdele
```

## `Space.map_J`

**Lemma**

$\mathord{\text{V.J.map}}\left(\mathord{\text{toAdele}}\right)$ equals $\mathord{\text{V.x}}^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{V.x}}^{-1}$.

$$
\mathord{\text{V.J.map}}\left(\mathord{\text{toAdele}}\right) = \mathord{\text{V.x}}^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{V.x}}^{-1}
$$

**Lean declaration (line 33)**

```lean
lemma Space.map_J : V.J.map toAdele = V.x⁻¹.1ᴴ * stdForm E s * V.x⁻¹
```

## `Space.isUnit_J`

> The matrix J over E of a space (J, x) is invertible.

**Lemma**

$\mathord{\text{IsUnit}}\left(\mathord{\text{V.J}}\right)$ holds.

$$
\mathord{\text{IsUnit}}\left(\mathord{\text{V.J}}\right)
$$

**Lean declaration (line 37)**

```lean
@[simp] lemma Space.isUnit_J : IsUnit V.J
```

## `Space.map_J_inv_mul_map_J`

**Lemma**

$\mathord{\text{V.J}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{V.J.map}}\left(\mathord{\text{toAdele}}\right)$ equals $1$.

$$
\mathord{\text{V.J}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{V.J.map}}\left(\mathord{\text{toAdele}}\right) = 1
$$

**Lean declaration (line 39)**

```lean
lemma Space.map_J_inv_mul_map_J : V.J⁻¹.map toAdele * V.J.map toAdele = 1
```

## `Space.map_J_inv`

**Lemma**

$\mathord{\text{V.J}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)$ equals $\mathord{\text{V.x}} \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{V.x.1}}\left(\mathord{\text{ᴴ}}\right)$.

$$
\mathord{\text{V.J}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right) = \mathord{\text{V.x}} \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{V.x.1}}\left(\mathord{\text{ᴴ}}\right)
$$

**Lean declaration (line 42)**

```lean
lemma Space.map_J_inv : V.J⁻¹.map toAdele = V.x * stdForm E s * V.x.1ᴴ
```

## `Space.isHermitian_J`

> The matrix J over E of a space (J, x) is hermitian: Jᴴ = J.

**Lemma**

$\mathord{\text{V.J.IsHermitian}}$ holds.

$$
\mathord{\text{V.J.IsHermitian}}
$$

**Lean declaration (line 46)**

```lean
lemma Space.isHermitian_J : V.J.IsHermitian
```

## `Space.conjTranspose_J`

**Lemma**

$\mathord{\text{V.Jᴴ}}$ equals $\mathord{\text{V.J}}$.

$$
\mathord{\text{V.Jᴴ}} = \mathord{\text{V.J}}
$$

**Lean declaration (line 49)**

```lean
lemma Space.conjTranspose_J : V.Jᴴ = V.J
```

## Lean context

```lean
open Matrix

section

variable {E : Type*} [Field E] [NumberField E] {n : Type _} [Fintype n] {s : n → ℤˣ}

omit [Fintype n] in

end

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] {s : n → ℤˣ} (V : Space E n s)

omit [Fintype n] in
```
