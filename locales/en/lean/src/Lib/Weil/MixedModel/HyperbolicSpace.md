# Mathematical notes on `HyperbolicSpace.lean`

Source file `src/Lib/Weil/MixedModel/HyperbolicSpace.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Framed hyperbolic space; matrices unitary at infinity and integral at finite places.

## `hypSigns`

> The sign function on two copies of p that is +1 on the first copy and −1 on the second.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 14)**

```lean
abbrev hypSigns p : p ⊕ p → ℤˣ := 1 ⊕ᵥ -1
```

## `hypSpace`

> Hyperbolic space of rank 2p: Gram matrix with blocks (0, 1; 1, 0), signs +1 on the first p
> and −1 on the last p coordinates, with an explicit adelic frame.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 23)**

```lean
@[simps J] noncomputable def hypSpace :
  Space E _ (hypSigns p) := let c := Weil.normNegOne.1.1; let ϵ : 𝔸f E := traceOneAdele
    by refine ⟨fromBlocks 0 1 1 0, mkAdelicGL (fun _ ↦ ⟨(√2 : ℂ)⁻¹ • fromBlocks 1 (-1) 1 1,
      (√2 : ℂ)⁻¹ • fromBlocks 1 1 (-1) 1, ?_, ?_⟩, ⟨fromBlocks 1 (-c • 1) (ϵ • 1)
      ((c * star ϵ) • 1), fromBlocks (star ϵ • 1) 1 ((star c * ϵ) • 1) (-star c • 1), ?_, ?_⟩),
      gram_mkAdelicGL ?_ ?_⟩ <;> simp [signMatrix] <;> grind [star_normNegOne_mul_self]
```

## `signs_comp_refl`

**Lemma**

For any parameter $m$, parameter of type $m \to \mathord{\text{ℤˣ}}$ $t$, $t \circ \mathord{\text{Equiv.refl}}\left(m\right)$ equals $t$.

$$
\begin{gathered}
\forall\, m,\; t : m \to \mathord{\text{ℤˣ}}, \\
t \circ \mathord{\text{Equiv.refl}}\left(m\right) = t
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma signs_comp_refl {m} {t : m → ℤˣ} : t ∘ Equiv.refl m = t
```

## `IsOrthoIntegral`

> The condition on an adelic matrix M that M_τ* M_τ = 1 at every infinite place τ and that all
> entries have integral finite part.

**Definition of the proposition**

For any type $E$, type $n$, $m$, parameter of type $\mathord{\text{Matrix}}\left(m, n, \mathord{\text{\_}}\right)$ $M$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and $m$ is a finite type, (For any parameter $w$, $\mathord{\text{M.map}}\left(\mathord{\text{evalInf}}\left(w\right), \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{M.map}}\left(\mathord{\text{evalInf}}\left(w\right)\right)$ equals $1$) and (For any parameter $i$, $k$, $M\left(i, k\right).2$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; n, m : \mathord{\text{Type}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; M : \mathord{\text{Matrix}}\left(m, n, \mathord{\text{\_}}\right), \\
\left(\forall\, w,\quad \mathord{\text{M.map}}\left(\mathord{\text{evalInf}}\left(w\right), \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{M.map}}\left(\mathord{\text{evalInf}}\left(w\right)\right) = 1\right) \land \left(\forall\, i, k,\quad M\left(i, k\right).2 \in \mathord{\text{Ô}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[local simp] def IsOrthoIntegral {E : Type _} [Field E] [NumberField E] {n m : Type _} [Fintype m]
    (M : Matrix m n _) := (∀ w,
  (M.map (evalInf w))ᴴ * M.map (evalInf w) = 1) ∧ ∀ i k, (M i k).2 ∈ Ô E
```

## `isOrthoIntegral_hypSpace`

**Lemma**

$\mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{hypSpace}}\left(E, p\right).\mathord{\text{x.1}}\right)$ holds and $\mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{hypSpace}}\left(E, p\right).x^{-1}.1\right)$ holds.

$$
\mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{hypSpace}}\left(E, p\right).\mathord{\text{x.1}}\right) \land \mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{hypSpace}}\left(E, p\right).x^{-1}.1\right)
$$

**Lean declaration (line 38)**

```lean
lemma isOrthoIntegral_hypSpace : IsOrthoIntegral (hypSpace E p).x.1 ∧ IsOrthoIntegral (hypSpace E
  p).x⁻¹.1
```

## `IsOrthoIntegral.of_stdForm`

**Lemma**

For any parameter $s$, $\mathord{\text{IsOrthoIntegral}}\left(\left(n := n\right), \mathord{\text{stdForm}}\left(E, s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{IsOrthoIntegral}}\left(\left(n := n\right), \mathord{\text{stdForm}}\left(E, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma IsOrthoIntegral.of_stdForm s :
  IsOrthoIntegral (n := n) (stdForm E s)
```

## `IsOrthoIntegral.one`

**Lemma**

$\mathord{\text{IsOrthoIntegral}}\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{𝔸}}\left(E\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsOrthoIntegral}}\left(\left(1 : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{𝔸}}\left(E\right)\right)\right)\right)
$$

**Lean declaration (line 46)**

```lean
lemma IsOrthoIntegral.one : IsOrthoIntegral (1 : Matrix n n (𝔸 E))
```

## `IsOrthoIntegral.mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, q, \mathord{\text{𝔸}}\left(E\right)\right)$ $B$, if $\mathord{\text{IsOrthoIntegral}}\left(B\right)$ holds, then $\mathord{\text{IsOrthoIntegral}}\left(A \cdot B\right)$ holds.

$$
\begin{gathered}
\forall\, B : \mathord{\text{Matrix}}\left(n, q, \mathord{\text{𝔸}}\left(E\right)\right), \\
\mathord{\text{IsOrthoIntegral}}\left(B\right)\;\Longrightarrow \\
\mathord{\text{IsOrthoIntegral}}\left(A \cdot B\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsOrthoIntegral.mul {B : Matrix n q (𝔸 E)} : IsOrthoIntegral B → IsOrthoIntegral (A * B)
```

## `IsOrthoIntegral.block_diag`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(p, q, \mathord{\text{\_}}\right)$ $B$, if $\mathord{\text{IsOrthoIntegral}}\left(B\right)$ holds, then $\mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{fromBlocks}}\left(A, 0, 0, B\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B : \mathord{\text{Matrix}}\left(p, q, \mathord{\text{\_}}\right), \\
\mathord{\text{IsOrthoIntegral}}\left(B\right)\;\Longrightarrow \\
\mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{fromBlocks}}\left(A, 0, 0, B\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma IsOrthoIntegral.block_diag {B : Matrix p q _} : IsOrthoIntegral B →
  IsOrthoIntegral (fromBlocks A 0 0 B)
```

## `IsOrthoIntegral.of_eq_submatrix_mul`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 64)**

```lean
lemma IsOrthoIntegral.of_eq_submatrix_mul {C : Matrix p q (𝔸 E)} (e : p → n) (hC :
  IsOrthoIntegral C) {B} (h : B = A.submatrix id e * C)
  (he : e.Injective := by simp [Function.Injective]) : IsOrthoIntegral B := h ▸ mul (by aesop) hC
```

## Lean context

```lean
open stdLattice MatMul Matrix

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] {p : Type _} [Fintype p] {m q : Type _} [Fintype m]

attribute [local simp ←] Complex.ofReal_mul Int.cast_mul ext_iff mul_assoc mul_inv

attribute [local simp] diagonal_apply Matrix.mul_apply mul_mem

variable (E p) in

omit [WeilData E] in

omit [WeilData E] in

variable {A : Matrix m n (𝔸 E)} (hA : IsOrthoIntegral A)

include hA

section

omit [WeilData E]

omit [Fintype n] in

omit [Fintype n] in

end
```
