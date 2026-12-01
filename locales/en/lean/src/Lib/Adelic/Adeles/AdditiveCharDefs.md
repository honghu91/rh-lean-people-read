# Mathematical notes on `AdditiveCharDefs.lean`

Source file `src/Lib/Adelic/Adeles/AdditiveCharDefs.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
> (known result; see Lib.Adelic.Adeles.OneSidedPoisson).
> 
> This file: Standard additive character of the adeles; normalised Haar measures; topological
> instances.

## `fourierChar_eq_one`

**Lemma**

For any parameter $t$, $\mathord{\text{𝐞}}\left(t\right)$ equals $1$ if and only if (There exists integer $n$ such that $t$ equals $n$).

$$
\begin{gathered}
\forall\, t, \\
\mathord{\text{𝐞}}\left(t\right) = 1 \iff \left(\exists\, n\in \mathbb{Z},\quad t = n\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma fourierChar_eq_one {t} : 𝐞 t = 1 ↔ ∃ n : ℤ, t = n
```

## `volÔ`

> The number 2^{r₂}/√|disc E|: the volume of the integral finite adeles that gives the
> quotient of the adeles by E total mass one.

This declaration is shown in the original Lean. Unsupported symbol ₊.

**Lean declaration (line 21)**

```lean
def volÔ := 2 ^ InfinitePlace.nrComplexPlaces E / ‖discr E‖₊.sqrt
```

## `ψf`

> The standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for any
> a in E with x − a integral.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 25)**

```lean
def ψf : AddChar (𝔸f E) Circle := toAddMonoidHomEquiv.symm (.comp (((mk' _).comp (algebraMap E
  (𝔸f E))).liftOfSurjective (Quot.ind (exists_sub_mem_Ô · |>.imp fun _ ↦ .symm ∘ eq_iff_sub_mem.2))
  ⟨.mk' (𝐞 <| trace ℚ E ·) (by aesop (add simp map_add_eq_mul)), fun a _ ↦ fourierChar_eq_one.2 ⟨_,
  mod_cast (coe_trace_int ⟨a, by aesop⟩).symm⟩⟩) (mk' (Ô E).toAddSubgroup))
```

## `stdAddChar`

> The standard additive character of the adeles of E: the product of exp(−2πi ∑_w 2 Re x_w)
> over the infinite places and ψ_f of the finite part.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 32)**

```lean
def stdAddChar : AddChar (𝔸 E) Circle := ⟨fun x ↦ 𝐞 (-∑ w, 2 * (x.1 w).re) * ψf E x.2,
  by simp, by simp [mul_add, map_add_eq_mul]; grind⟩
```

## `Instance 1`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 37)**

```lean
instance : PolishSpace (U J) where
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{LocallyCompactSpace}}\left(U\left(J\right)\right)$.

$$
\mathord{\text{LocallyCompactSpace}}\left(U\left(J\right)\right)
$$

**Lean declaration (line 39)**

```lean
instance : LocallyCompactSpace (U J)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasureSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)$.

$$
\mathord{\text{MeasureSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)
$$

**Lean declaration (line 41)**

```lean
instance : MeasureSpace (LocField w)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{LocField}}\left(w\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{LocField}}\left(w\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 44)**

```lean
instance : IsAddHaarMeasure (@volume (LocField w) _)
```

## `volume_LocInt`

**Lemma**

$\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{LocField}}\left(w\right), \mathord{\text{\_}}, \mathord{\text{LocInt}}\left(w\right)\right)$ equals $1$.

$$
\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{LocField}}\left(w\right), \mathord{\text{\_}}, \mathord{\text{LocInt}}\left(w\right)\right) = 1
$$

**Lean declaration (line 46)**

```lean
@[simp] lemma volume_LocInt : @volume (LocField w) _ (LocInt w) = 1
```

## `volÔ_ne_zero`

**Lemma**

$\mathord{\text{volÔ}}\left(E\right)$ does not equal $0$.

$$
\mathord{\text{volÔ}}\left(E\right) \ne 0
$$

**Lean declaration (line 48)**

```lean
@[simp] lemma volÔ_ne_zero : volÔ E ≠ 0
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasureSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{MeasureSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 50)**

```lean
instance : MeasureSpace (𝔸f E)
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸f}}\left(E\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸f}}\left(E\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 53)**

```lean
instance : IsAddHaarMeasure (@volume (𝔸f E) _)
```

## `volume_Ô`

> For the chosen Haar measure on the finite adeles of E, the ring Ô of integral finite adeles
> has volume 2^{r₂}/√|disc E|.

**Lemma**

$\mathord{\text{volume}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Ô}}\left(E\right)\right)\right)$ equals $\mathord{\text{volÔ}}\left(E\right)$.

$$
\mathord{\text{volume}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Ô}}\left(E\right)\right)\right) = \mathord{\text{volÔ}}\left(E\right)
$$

**Lean declaration (line 57)**

```lean
@[simp] lemma volume_Ô : volume (SetLike.coe (Ô E)) = volÔ E
```

## `ψf_eq`

**Lemma**

For any parameter of type $E$ $a$, $\mathord{\text{ψf}}\left(E, a\right)$ equals $\mathord{\text{𝐞}}\left(\mathord{\text{trace}}\left(\mathbb{Q}, E, a\right)\right)$.

$$
\begin{gathered}
\forall\, a : E, \\
\mathord{\text{ψf}}\left(E, a\right) = \mathord{\text{𝐞}}\left(\mathord{\text{trace}}\left(\mathbb{Q}, E, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma ψf_eq (a : E) : ψf E a = 𝐞 (trace ℚ E a)
```

## `ψf_of_mem`

**Lemma**

For any parameter $x$, assuming $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$ (denoted by $h$), $\mathord{\text{ψf}}\left(E, x\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x,\; h : x \in \mathord{\text{Ô}}\left(E\right), \\
\mathord{\text{ψf}}\left(E, x\right) = 1
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma ψf_of_mem {x} (h : x ∈ Ô E) : ψf E x = 1
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{SigmaFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸f}}\left(E\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{SigmaFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸f}}\left(E\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 65)**

```lean
instance : SigmaFinite (@volume (𝔸f E) _)
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{SigmaFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸}}\left(E\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{SigmaFinite}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸}}\left(E\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 72)**

```lean
instance : SigmaFinite (@volume (𝔸 E) _)
```

## `isAddHaarMeasure_𝔸`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸}}\left(E\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{𝔸}}\left(E\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 74)**

```lean
instance isAddHaarMeasure_𝔸 : IsAddHaarMeasure (@volume (𝔸 E) _)
```

## Lean context

```lean
noncomputable section

open NumberField MeasureTheory Measure FourierTransform Algebra AddChar QuotientAddGroup

variable (E) [Field E] [NumberField E]

variable {E n} (w : FinPlace E) [Fintype n] (J : Matrix n n ℂ)
```
