# Mathematical notes on `AdeleSelfDual.lean`

Source file `src/Lib/Adelic/Adeles/AdeleSelfDual.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
> (known result; see Lib.Adelic.Adeles.OneSidedPoisson).
> 
> This file: Rational scalars and matrices are their own annihilators in the adeles.

## `ψf_half`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, $\mathord{\text{ψf}}\left(E, \left(2^{-1} : E\right) \cdot \left(x + \mathord{\text{star}}\left(x\right)\right)\right)$ equals $\mathord{\text{ψf}}\left(E, x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right],\; x, \\
\mathord{\text{ψf}}\left(E, \left(2^{-1} : E\right) \cdot \left(x + \mathord{\text{star}}\left(x\right)\right)\right) = \mathord{\text{ψf}}\left(E, x\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma ψf_half [IsCMField E] x : ψf E ((2⁻¹ : E) * (x + star x)) = ψf E x
```

## `stdAddChar_half`

**Lemma**

For any type $E$, parameter $x$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(2^{-1}\right) \cdot \left(x + \mathord{\text{star}}\left(x\right)\right)\right)$ equals $\mathord{\text{stdAddChar}}\left(E, x\right)$.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; x, \\
\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(2^{-1}\right) \cdot \left(x + \mathord{\text{star}}\left(x\right)\right)\right) = \mathord{\text{stdAddChar}}\left(E, x\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma stdAddChar_half {E : Type _} [Field E] [CMType E]
    x : stdAddChar E (toAdele 2⁻¹ * (x + star x)) =
  stdAddChar E x
```

## `isDualFamily_ratAdeles`

> Self-duality of the adeles (Tate): a ↦ (x ↦ ψ(ax)) is an injective homomorphism from E to
> continuous unitary characters of the adeles trivial on E, and the common kernel lies in E.
> 
> Known result: self-duality of a number field in its adeles.

**Typeclass instance**

provide an instance of $\mathord{\text{IsDualFamily}}\left(\mathord{\text{ratAdeles}}\left(E\right), \left(\mathord{\text{stdAddChar}}\left(E\right) \mathbin{<\!|} \mathord{\text{toAdele}}\left(\mathord{\cdot}\right) \cdot \mathord{\cdot}\right)\right)$.

$$
\mathord{\text{IsDualFamily}}\left(\mathord{\text{ratAdeles}}\left(E\right), \left(\mathord{\text{stdAddChar}}\left(E\right) \mathbin{<\!|} \mathord{\text{toAdele}}\left(\mathord{\cdot}\right) \cdot \mathord{\cdot}\right)\right)
$$

**Lean declaration (line 30)**

```lean
instance isDualFamily_ratAdeles : IsDualFamily (ratAdeles E) (stdAddChar E <| toAdele · * ·)
```

## `isDualFamily_ratMatrices`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDualFamily}}\left(\mathord{\text{ratMatrices}}\left(E, m, n\right), \left(\mathord{\text{stdAddChar}}\left(E\right) \mathbin{<\!|} \mathord{\text{trace}} \mathbin{<\!|} \mathord{@}\mathord{\text{map}}\left(n, m, E, \mathord{\text{\_}}, \mathord{\cdot}, \mathord{\text{toAdele}}\right) \cdot \mathord{\cdot}\right)\right)$.

$$
\mathord{\text{IsDualFamily}}\left(\mathord{\text{ratMatrices}}\left(E, m, n\right), \left(\mathord{\text{stdAddChar}}\left(E\right) \mathbin{<\!|} \mathord{\text{trace}} \mathbin{<\!|} \mathord{@}\mathord{\text{map}}\left(n, m, E, \mathord{\text{\_}}, \mathord{\cdot}, \mathord{\text{toAdele}}\right) \cdot \mathord{\cdot}\right)\right)
$$

**Lean declaration (line 35)**

```lean
instance isDualFamily_ratMatrices :
  IsDualFamily (ratMatrices E m n) (stdAddChar E <| trace <| @map n m E _ · toAdele * ·)
```

## Lean context

```lean
open NumberField Matrix Circle

variable {E m n : Type _} [Field E] [NumberField E]

attribute [local simp] AddChar.map_add_eq_mul norm_coe coe_eq_one add_mul mul_add ratAdeles
  ratMatrices trace single_apply ite_and

attribute [local simp ←] map_mul map_sum
seal stdAddChar

variable [IsTotallyComplex E] [PlaceEmbedding E] [Fintype m] [Fintype n]
```
