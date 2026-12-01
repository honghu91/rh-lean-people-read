# Mathematical notes on `FiniteHeisenberg.lean`

Source file `src/Lib/Weil/Construction/FiniteHeisenberg.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Finite adelic Heisenberg group, self-dual lattice, additive character, semicharacter and
> vacuum.

## `_root_.stdLattice`

> The standard lattice Ô^ι, as an additive subgroup of the finite adelic vectors indexed by ι.

**Definition**

Given type $E$, $\iota$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, define $\mathord{\text{\_root\_.stdLattice}}\left(E, \iota\right)$ as $\mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E\right), \iota\right).\mathord{\text{toAddSubgroup}}$ with values of type $\mathord{\text{AddSubgroup}}\left(\iota \to \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{\_root\_.stdLattice}}\left(E, \iota\right) = \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E\right), \iota\right).\mathord{\text{toAddSubgroup}}
$$

**Lean declaration (line 17)**

```lean
def _root_.stdLattice (E ι : Type _) [Field E] [NumberField E] :
    AddSubgroup (ι → 𝔸f E) := (intVectors (Ô E) ι).toAddSubgroup
```

## `psi₀`

> The complex-valued additive character u ↦ ψ_f(ȷαᾱu) of the finite adeles of E, with ȷ and α
> from the Weil data.

**Definition**

define $\mathord{\text{psi₀}}$ as $\mathord{\text{coeHom.compAddChar}}\left(\mathord{\text{ψf}}\left(E\right).\mathord{\text{mulShift}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, j\right) \cdot \mathord{\text{α.1}} \cdot \mathord{\text{star}}\left(\mathord{\text{α.1}}\right)\right)\right)$.

$$
\mathord{\text{psi₀}} = \mathord{\text{coeHom.compAddChar}}\left(\mathord{\text{ψf}}\left(E\right).\mathord{\text{mulShift}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, j\right) \cdot \mathord{\text{α.1}} \cdot \mathord{\text{star}}\left(\mathord{\text{α.1}}\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
def psi₀ := coeHom.compAddChar ((ψf E).mulShift (algebraMap E _ j * α.1 * star α.1))
```

## `traceOneAdele`

> The integer c₀ of the Weil data (c₀ + c̄₀ = 1), viewed as a finite adele of E.

**Definition**

define $\mathord{\text{traceOneAdele}}$ as $\left(\mathord{\text{WeilData.traceOne}} : E\right)$ with values of type $\mathord{\text{𝔸f}}\left(E\right)$.

$$
\mathord{\text{traceOneAdele}} = \left(\mathord{\text{WeilData.traceOne}} : E\right)
$$

**Lean declaration (line 27)**

```lean
def traceOneAdele : 𝔸f E := (WeilData.traceOne : E)
```

## `half`

> The number ½, viewed as a finite adele of E.

**Definition**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, define $\mathord{\text{half}}\left(E\right)$ as $\left(2^{-1} : E\right)$ with values of type $\mathord{\text{𝔸f}}\left(E\right)$.

$$
\mathord{\text{half}}\left(E\right) = \left(2^{-1} : E\right)
$$

**Lean declaration (line 30)**

```lean
def half {E : Type _} [Field E] [NumberField E] : 𝔸f E := (2⁻¹ : E)
```

## `psi₀_apply`

**Lemma**

For any parameter $z$, $\mathord{\text{psi₀}}\left(E, z\right)$ equals $\mathord{\text{ψf}}\left(E, \mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, j\right) \cdot \mathord{\text{α.1}} \cdot \mathord{\text{star}}\left(\mathord{\text{α.1}}\right) \cdot z\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{psi₀}}\left(E, z\right) = \mathord{\text{ψf}}\left(E, \mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, j\right) \cdot \mathord{\text{α.1}} \cdot \mathord{\text{star}}\left(\mathord{\text{α.1}}\right) \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma psi₀_apply z : psi₀ E z = ψf E (algebraMap E _ j * α.1 * star α.1 * z)
```

## `norm_psi₀`

**Lemma**

For any parameter $z$, $\left\lVert \mathord{\text{psi₀}}\left(E, z\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, z, \\
\left\lVert \mathord{\text{psi₀}}\left(E, z\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma norm_psi₀ z : ‖psi₀ E z‖ = 1
```

## `continuous_psi₀`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{psi₀}}\left(E\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{psi₀}}\left(E\right)\right)
$$

**Lean declaration (line 36)**

```lean
@[fun_prop] lemma continuous_psi₀ : Continuous (psi₀ E)
```

## `psi₀_star`

**Lemma**

For any parameter $z$, $\mathord{\text{psi₀}}\left(E, \mathord{\text{star}}\left(z\right)\right)$ equals $\mathord{\text{psi₀}}\left(E, -z\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{psi₀}}\left(E, \mathord{\text{star}}\left(z\right)\right) = \mathord{\text{psi₀}}\left(E, -z\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma psi₀_star z : psi₀ E (star z) = psi₀ E (-z)
```

## `forall_psi₀_mul_eq_one_iff`

> Self-duality of Ô: a finite adele z satisfies ψ₀(zu) = 1 for all u in Ô if and only if z
> lies in Ô, where ψ₀ = ψ_f(ȷαᾱ·).

**Lemma**

For any parameter $z$, (For any parameter $u$, if $u$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\mathord{\text{psi₀}}\left(E, z \cdot u\right)$ equals $1$) if and only if $z$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\begin{gathered}
\forall\, z, \\
\left(\forall\, u,\quad u \in \mathord{\text{Ô}}\left(E\right) \Longrightarrow \mathord{\text{psi₀}}\left(E, z \cdot u\right) = 1\right) \iff z \in \mathord{\text{Ô}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma forall_psi₀_mul_eq_one_iff z : (∀ u ∈ Ô E, psi₀ E (z * u) = 1) ↔
  z ∈ Ô E
```

## `traceOneAdele_mem`

**Lemma**

$\mathord{\text{traceOneAdele}}$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\mathord{\text{traceOneAdele}} \in \mathord{\text{Ô}}\left(E\right)
$$

**Lean declaration (line 49)**

```lean
lemma traceOneAdele_mem : traceOneAdele ∈ Ô E
```

## `traceOneAdele_add_star`

> The element c₀ of the Weil data, viewed as a finite adele, satisfies c₀ + c̄₀ = 1.

**Lemma**

$\mathord{\text{traceOneAdele}} + \mathord{\text{star}}\left(\mathord{\text{traceOneAdele}}\right)$ equals $\left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{traceOneAdele}} + \mathord{\text{star}}\left(\mathord{\text{traceOneAdele}}\right) = \left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 52)**

```lean
@[simp] lemma traceOneAdele_add_star : traceOneAdele + star traceOneAdele = (1 :
  𝔸f E)
```

## `two_mul_half`

**Lemma**

$2 \cdot \mathord{\text{half}}$ equals $\left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
2 \cdot \mathord{\text{half}} = \left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 56)**

```lean
lemma two_mul_half : 2 * half = (1 : 𝔸f E)
```

## `star_half`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{half}}\right)$ equals $\mathord{@}\mathord{\text{half}}\left(E\,\ldots\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{half}}\right) = \mathord{@}\mathord{\text{half}}\left(E\,\ldots\right)
$$

**Lean declaration (line 59)**

```lean
lemma star_half : star half = @half E ..
```

## `psi₀_eq_one_of_mem`

**Lemma**

For any parameter $o$, if $o$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\mathord{\text{psi₀}}\left(E, o\right)$ equals $1$.

$$
\begin{gathered}
\forall\, o, \\
o \in \mathord{\text{Ô}}\left(E\right)\;\Longrightarrow \\
\mathord{\text{psi₀}}\left(E, o\right) = 1
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma psi₀_eq_one_of_mem {o} : o ∈ Ô E →
  psi₀ E o = 1
```

## `psi₀_congr`

**Lemma**

For any parameter $a$, $b$, $o$, parameter $t$, if $o$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and $a$ equals $b + \left(t + \mathord{\text{star}}\left(t\right)\right) + o$, then $\mathord{\text{psi₀}}\left(E, a\right)$ equals $\mathord{\text{psi₀}}\left(E, b\right)$.

$$
\begin{gathered}
\forall\, a, b, o,\; t, \\
o \in \mathord{\text{Ô}}\left(E\right)\;\Longrightarrow \\
a = b + \left(t + \mathord{\text{star}}\left(t\right)\right) + o\;\Longrightarrow \\
\mathord{\text{psi₀}}\left(E, a\right) = \mathord{\text{psi₀}}\left(E, b\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma psi₀_congr {a b o} t : o ∈ Ô E → a = b + (t + star t) + o → psi₀ E a = psi₀ E b
```

## `semichar`

> For a finite adelic vector x, the complex number sc(x) = ψ_f(½c₀ȷαᾱ x*x).

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 70)**

```lean
def semichar (x : ι → _) := psi₀ E (traceOneAdele * half * star x ⬝ᵥ x)
```

## `finVac`

> The finite vacuum: the function on finite adelic vectors equal to ψ_f(½c₀ȷαᾱ x*x) for x in
> Ô^ι and to 0 otherwise.

**Definition**

Given parameter $x$, define $\mathord{\text{finVac}}\left(x\right)$ as $\mathord{\text{ite}}\left(x \in \mathord{\text{stdLattice}}\left(E, \iota\right), \mathord{\text{delta}} \bmod \mathord{\text{semichar}}\left(x\right), 0\right)$.

$$
\mathord{\text{finVac}}\left(x\right) = \mathord{\text{ite}}\left(x \in \mathord{\text{stdLattice}}\left(E, \iota\right), \mathord{\text{delta}} \bmod \mathord{\text{semichar}}\left(x\right), 0\right)
$$

**Lean declaration (line 74)**

```lean
def finVac x := ite (x ∈ stdLattice E ι) (delta% semichar x) 0
```

## `finHeis`

> The Heisenberg datum on finite adelic vectors indexed by ι with bicharacter β(x,y) =
> ψ_f(½ȷαᾱ y*x).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 80)**

```lean
def finHeis : Heisenberg (ι → 𝔸f E) := by refine ⟨fun x y ↦ psi₀ E (half * star y ⬝ᵥ x), ?_, ?_,
  fun x ↦ (psi₀ E).2 ▸ psi₀_congr (traceOneAdele * half * star x ⬝ᵥ x) (zero_mem
  _) ?_, ?_, by fun_prop⟩ <;> simp [mul_add, map_add_eq_mul, half, ← star_dotProduct, ← add_mul]
```

## Lean context

```lean
noncomputable section

namespace stdLattice

open NumberField Matrix AddChar Circle WeilData

variable (E ι : Type _) [Field E] [CMType E] [WeilData E] [Fintype ι]

variable {E ι}

omit [WeilData E] in

omit [WeilData E] in

attribute [grind .] traceOneAdele_add_star two_mul_half star_half

variable (E ι)
```
