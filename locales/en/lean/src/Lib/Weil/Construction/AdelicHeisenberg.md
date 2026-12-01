# Mathematical notes on `AdelicHeisenberg.lean`

Source file `src/Lib/Weil/Construction/AdelicHeisenberg.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Adelic vacuum function and Heisenberg cocycle of the standard hermitian form.

## `vacuumFn`

> The vacuum on adelic vectors: exp(−π ∑_{i,τ} Im(τȷ)|x_{i,τ}|²) times ψ_f(½c₀ȷ x_f*x_f) if
> the finite part x_f lies in αÔ^n, and 0 otherwise.

**Definition**

Given parameter $E$, $E$ is a field, an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, parameter $n$, $n$ is a finite type, parameter of type $n \to \mathord{\text{𝔸}}\left(E\right)$ $x$, define $\mathord{\text{vacuumFn}}\left(E, n, x\right)$ as $\left(-\left(\sum_{i} \sum_{w} \pi \cdot \Phi\left(w, j\right).\mathord{\text{im}} \cdot \left\lVert x\left(i\right).1\left(w\right) \right\rVert^{2}\right)\right).\mathord{\text{exp}} \cdot \mathord{\text{ite}}\left(\forall\, i,\quad \alpha^{-1}.1 \cdot x\left(i\right).2 \in \mathord{\text{Ô}}\left(E\right), \mathord{\text{ψf}}\left(E, \left(\frac{\mathord{\text{traceOne}} \cdot j}{2} : E\right) \cdot \left(\sum_{i} \mathord{\text{star}}\left(x\left(i\right).2\right) \cdot x\left(i\right).2\right)\right).1, 0\right)$.

$$
\mathord{\text{vacuumFn}}\left(E, n, x\right) = \left(-\left(\sum_{i} \sum_{w} \pi \cdot \Phi\left(w, j\right).\mathord{\text{im}} \cdot \left\lVert x\left(i\right).1\left(w\right) \right\rVert^{2}\right)\right).\mathord{\text{exp}} \cdot \mathord{\text{ite}}\left(\forall\, i,\quad \alpha^{-1}.1 \cdot x\left(i\right).2 \in \mathord{\text{Ô}}\left(E\right), \mathord{\text{ψf}}\left(E, \left(\frac{\mathord{\text{traceOne}} \cdot j}{2} : E\right) \cdot \left(\sum_{i} \mathord{\text{star}}\left(x\left(i\right).2\right) \cdot x\left(i\right).2\right)\right).1, 0\right)
$$

**Lean declaration (line 14)**

```lean
noncomputable def vacuumFn {E} [Field E] [CMType E]
  [WeilData E] {n} [Fintype n] (x : n → 𝔸 E) := (-∑ i, ∑ w, π * (Φ w j).im * ‖(x i).1 w‖ ^ 2).exp *
  ite (∀ i, α⁻¹.1 * (x i).2 ∈ Ô E) (ψf E ((traceOne * j / 2 : E) * ∑ i, star (x i).2 * (x i).2)).1 0
```

## `adelicHeis`

> The Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½ȷ h(y,x)), h being the
> standard hermitian form of signs s.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 20)**

```lean
noncomputable def adelicHeis E [Field E] [CMType E]
    [WeilData E] {n} [Fintype n] (s : n → ℤˣ) : Heisenberg (n → 𝔸 E) := by refine ⟨fun x y ↦
  stdAddChar E (toAdele (j / 2) * star y ⬝ᵥ stdForm E s *ᵥ x), ?_, ?_, fun x ↦
  stdAddChar_half (_ : 𝔸 E) ▸ ?_, ?_, .subtype_val (by fun_prop)⟩ <;> simp [mul_add, neg_div,
  AddChar.map_add_eq_mul, ← star_dotProduct, star_mulVec_dotProduct, Circle.norm_coe]
```

## Lean context

```lean
open Matrix Real WeilData
```
