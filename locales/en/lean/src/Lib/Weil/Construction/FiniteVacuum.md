# Mathematical notes on `FiniteVacuum.lean`

Source file `src/Lib/Weil/Construction/FiniteVacuum.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Self-dual lattice gives a vacuum for the finite Heisenberg group (lattice model).

## `isOpen_stdLattice`

**Lemma**

assuming $\iota$ is a finite type, $\mathord{\text{stdLattice}}\left(E, \iota\right).\mathord{\text{IsOpen}}$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right], \\
\mathord{\text{stdLattice}}\left(E, \iota\right).\mathord{\text{IsOpen}}
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma isOpen_stdLattice [Fintype ι] : (stdLattice E ι).IsOpen
```

## `mem_stdLattice`

**Lemma**

$x$ belongs to $\mathord{\text{stdLattice}}\,\ldots$ if and only if (For any parameter $i$, $x\left(i\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
x \in \mathord{\text{stdLattice}}\,\ldots \iff \left(\forall\, i,\quad x\left(i\right) \in \mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 21)**

```lean
lemma mem_stdLattice : x ∈ stdLattice .. ↔ ∀ i, x i ∈ Ô E
```

## `isCompact_stdLattice`

**Lemma**

$\mathord{\text{IsCompact}}\left(\mathord{\text{stdLattice}}\left(E, \iota\right).\mathord{\text{carrier}}\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\mathord{\text{stdLattice}}\left(E, \iota\right).\mathord{\text{carrier}}\right)
$$

**Lean declaration (line 23)**

```lean
lemma isCompact_stdLattice : IsCompact (stdLattice E ι).carrier
```

## `_root_.latticeMeasure`

> The Haar measure on n-tuples of finite adeles of E that gives the lattice Ô^n mass one.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 30)**

```lean
noncomputable def _root_.latticeMeasure n [Fintype n] : Measure (n → 𝔸f E) := addHaarMeasure
  ⟨⟨stdLattice E n, isCompact_stdLattice⟩, by simp [isOpen_stdLattice.interior_eq]⟩ deriving
  IsAddHaarMeasure
```

## `_root_.latticeMeasure_stdLattice`

**Lemma**

$\mathord{\text{latticeMeasure}}\left(E, \iota, \mathord{\text{stdLattice}}\left(E, \iota\right)\right)$ equals $1$.

$$
\mathord{\text{latticeMeasure}}\left(E, \iota, \mathord{\text{stdLattice}}\left(E, \iota\right)\right) = 1
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma _root_.latticeMeasure_stdLattice : latticeMeasure E ι (stdLattice E ι) = 1
```

## `star_mulVec_dot_mulVec`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 37)**

```lean
@[simp] lemma star_mulVec_dot_mulVec (g : Gf E ι) x y : star (g.1.1 *ᵥ x) ⬝ᵥ g.1.1 *ᵥ y =
  star x ⬝ᵥ y := by simpa using U.form_mulVec_mulVec g ..
```

## `smul_mem_stdLattice`

**Lemma**

For any parameter $r$, if $r$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and $x$ belongs to $\mathord{\text{stdLattice}}\,\ldots$, then $r \cdot x$ belongs to $\mathord{\text{stdLattice}}\,\ldots$.

$$
\begin{gathered}
\forall\, r, \\
r \in \mathord{\text{Ô}}\left(E\right)\;\Longrightarrow \\
x \in \mathord{\text{stdLattice}}\,\ldots\;\Longrightarrow \\
r \cdot x \in \mathord{\text{stdLattice}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma smul_mem_stdLattice {r} : r ∈ Ô E → x ∈ stdLattice .. →
  r • x ∈ stdLattice ..
```

## `dot_mem`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 46)**

```lean
lemma dot_mem : y ∈ stdLattice .. → z ∈ stdLattice .. → star z ⬝ᵥ y ∈ Ô E :=
  (sum_mem <| by simp [· _, · _])
```

## `semichar_add`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 51)**

```lean
lemma semichar_add x y : semichar x * semichar y * (finHeis E ι).β x y = psi₀ E (star traceOneAdele
  * star y ⬝ᵥ x) * semichar (x + y) := by simp [semichar, finHeis, ← map_add_eq_mul]; grind
  [psi₀_congr (traceOneAdele * half * star x ⬝ᵥ y) (zero_mem _), star_mul', star_dotProduct]
```

## `finVac_add`

**Lemma**

For any parameter $x$, if $y$ belongs to $\mathord{\text{stdLattice}}\,\ldots$, then $\mathord{\text{finVac}}\left(x\right) \cdot \mathord{\text{finVac}}\left(y\right) \cdot \mathord{\text{finHeis}}\,\ldots.\beta\left(x, y\right)$ equals $\mathord{\text{finVac}}\left(x + y\right)$.

$$
\begin{gathered}
\forall\, x, \\
y \in \mathord{\text{stdLattice}}\,\ldots\;\Longrightarrow \\
\mathord{\text{finVac}}\left(x\right) \cdot \mathord{\text{finVac}}\left(y\right) \cdot \mathord{\text{finHeis}}\,\ldots.\beta\left(x, y\right) = \mathord{\text{finVac}}\left(x + y\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma finVac_add x : y ∈ stdLattice .. → finVac x * finVac y * (finHeis ..).β x y =
  finVac (x + y)
```

## `semichar_mul_self`

**Lemma**

assuming $y$ belongs to $\mathord{\text{stdLattice}}\,\ldots$ (denoted by $h$), $\mathord{\text{semichar}}\left(y\right) \cdot \mathord{\text{semichar}}\left(y\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : y \in \mathord{\text{stdLattice}}\,\ldots, \\
\mathord{\text{semichar}}\left(y\right) \cdot \mathord{\text{semichar}}\left(y\right) = 1
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma semichar_mul_self (h : y ∈ stdLattice ..) :
  semichar y * semichar y = 1
```

## `mem_stdLattice_iff_psi₀`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 62)**

```lean
lemma mem_stdLattice_iff_psi₀ : x ∈ stdLattice .. ↔ ∀ y ∈ stdLattice .., psi₀ E (star y ⬝ᵥ x) = 1 :=
  ⟨by grind [psi₀_eq_one_of_mem, dot_mem], fun h i ↦ (forall_psi₀_mul_eq_one_iff _).1 fun _ k ↦ by
    simpa [mul_comm] using h _ (smul_mem_stdLattice (star_mem_Ô k) (single_mem_intVectors i))⟩
```

## `_root_.integral_psi₀_stdLattice`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 66)**

```lean
lemma _root_.integral_psi₀_stdLattice x : ∫ y in stdLattice E ι, psi₀ E (star x ⬝ᵥ y)
  ∂latticeMeasure E ι = ite (x ∈ stdLattice ..) 1 0 := by simp [↓setIntegral_char isOpen_stdLattice,
  map_add_eq_mul, real_def, star_dotProduct x, psi₀_star, map_neg_eq_inv, ← mem_stdLattice_iff_psi₀]
```

## `isVacuum_finVac`

**Typeclass instance**

provide an instance of $\mathord{\text{finHeis}}\left(E, \iota\right).\mathord{\text{IsVacuum}}\left(\mathord{\text{latticeMeasure}}\,\ldots, \mathord{\text{finVac}}\right)$.

$$
\mathord{\text{finHeis}}\left(E, \iota\right).\mathord{\text{IsVacuum}}\left(\mathord{\text{latticeMeasure}}\,\ldots, \mathord{\text{finVac}}\right)
$$

**Lean declaration (line 70)**

```lean
instance isVacuum_finVac :
  (finHeis E ι).IsVacuum (latticeMeasure ..) finVac
```

## Lean context

```lean
namespace stdLattice

open NumberField MeasureTheory Measure Matrix AddChar Heisenberg

section

variable {E ι : Type _} [Field E] [NumberField E]

end

variable {E ι : Type _} [Field E] [CMType E] {x y z : ι → 𝔸f E}

variable [Fintype ι]

variable (E) in

attribute [local simp] mul_mem star_mem_Ô finVac add_mem_cancel_right add_left add_right

omit [Fintype ι] in

variable [WeilData E]
```
