# Mathematical notes on `CyclotomicCharacter.lean`

Source file `src/Lib/ClassField/Places/CyclotomicCharacter.lean`

Declarations identified: 32.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Basic properties of decomposition groups, inertia groups and Frobenius elements.
> Cyclotomic characters: values on Frobenius and inertia; continuity, surjectivity.

## `isClosed_decompGroup`

**Typeclass instance**

provide an instance of $\mathord{\text{IsClosed}}\left(\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right) : \mathord{\text{Set}}\left(\Gamma\right)\right)\right)$.

$$
\mathord{\text{IsClosed}}\left(\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right) : \mathord{\text{Set}}\left(\Gamma\right)\right)\right)
$$

**Lean declaration (line 17)**

```lean
instance isClosed_decompGroup : IsClosed (decompGroup Γ A : Set Γ)
```

## `decompGroup.val_smul`

> For Γ the Galois group of Ω/K, an element σ of the decomposition group of A preserves the
> valuation of A: σx and x have the same valuation for every x in Ω.

**Lemma**

For any parameter $x$, assuming $\sigma$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ (denoted by $h$), $A\left(\sigma \cdot x\right)$ equals $A\left(x\right)$.

$$
\begin{gathered}
\forall\, h : \sigma \in \mathord{\text{decompGroup}}\left(\Gamma, A\right),\; x, \\
A\left(\sigma \cdot x\right) = A\left(x\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma decompGroup.val_smul (h : σ ∈ decompGroup Γ A) x : A (σ • x) = A x
```

## `isClosed_inertiaGroup`

**Typeclass instance**

provide an instance of $\mathord{\text{IsClosed}}\left(\left(\mathord{\text{inertiaGroup}}\left(\Gamma, A\right) : \mathord{\text{Set}}\left(\Gamma\right)\right)\right)$.

$$
\mathord{\text{IsClosed}}\left(\left(\mathord{\text{inertiaGroup}}\left(\Gamma, A\right) : \mathord{\text{Set}}\left(\Gamma\right)\right)\right)
$$

**Lean declaration (line 29)**

```lean
instance isClosed_inertiaGroup : IsClosed (inertiaGroup Γ A : Set Γ)
```

## `eq_of_pow_eq_one_of_val_sub_lt`

> Let A be a valuation subring of a field Ω and x, y in Ω with x^N = y^N = 1. If the
> multiplicative A-valuation of x − y is strictly smaller than that of N, then x = y.

**Lemma**

assuming $x^{N}$ equals $1$ (denoted by $\mathord{\text{hx}}$) and $y^{N}$ equals $1$ (denoted by $\mathord{\text{hy}}$) and $\mathord{\text{A.valuation}}\left(x - y\right)$ is less than $\mathord{\text{A.valuation}}\left(N\right)$ (denoted by $h$), $x$ equals $y$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x^{N} = 1,\; \mathord{\text{hy}} : y^{N} = 1,\; h : \mathord{\text{A.valuation}}\left(x - y\right) < \mathord{\text{A.valuation}}\left(N\right), \\
x = y
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma eq_of_pow_eq_one_of_val_sub_lt (hx : x ^ N = 1) (hy : y ^ N = 1) (h :
  A.valuation (x - y) < A.valuation N) : x = y
```

## `eq_of_val_sub_lt_one`

**Lemma**

assuming $A\left(N\right)$ equals $1$ (denoted by $\mathord{\text{hN}}$) and $x^{N}$ equals $1$ (denoted by $\mathord{\text{hx}}$) and $y^{N}$ equals $1$ (denoted by $\mathord{\text{hy}}$), if $A\left(x - y\right)$ is less than $1$, then $x$ equals $y$.

$$
\begin{gathered}
\forall\, \mathord{\text{hN}} : A\left(N\right) = 1,\; \mathord{\text{hx}} : x^{N} = 1,\; \mathord{\text{hy}} : y^{N} = 1, \\
A\left(x - y\right) < 1\;\Longrightarrow \\
x = y
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma eq_of_val_sub_lt_one (hN : A N = 1) (hx : x ^ N = 1) (hy : y ^ N = 1) :
    A (x - y) < 1 → x = y
```

## `cycCharMod_spec`

**Lemma**

For any parameter of type $\Gamma$ $g$, assuming $\zeta^{N}$ equals $1$ (denoted by $h$), $g \cdot \zeta$ equals $\zeta^{\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1.\mathord{\text{val}}}$.

$$
\begin{gathered}
\forall\, g : \Gamma,\; h : \zeta^{N} = 1, \\
g \cdot \zeta = \zeta^{\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1.\mathord{\text{val}}}
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma cycCharMod_spec (g : Γ) (h : ζ ^ N = 1) : g • ζ = ζ ^ (cycCharMod Ω N g).1.val
```

## `cycCharMod_eq_of_isPrimitiveRoot`

**Lemma**

For any parameter of type $\mathord{\text{IsPrimitiveRoot}}\left(\zeta, N\right)$ $h$, assuming $g \cdot \zeta$ equals $\zeta^{a}$ (denoted by $e$), $\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1$ equals $a$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPrimitiveRoot}}\left(\zeta, N\right),\; e : g \cdot \zeta = \zeta^{a}, \\
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1 = a
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma cycCharMod_eq_of_isPrimitiveRoot (h : IsPrimitiveRoot ζ N) (e : g • ζ = ζ ^ a) :
  (cycCharMod Ω N g).1 = a
```

## `cycCharMod_eq_iff`

**Lemma**

$\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1$ equals $a$ if and only if (For any parameter of type $\Omega$ $\zeta$, if $\zeta^{N}$ equals $1$, then $g \cdot \zeta$ equals $\zeta^{a}$).

$$
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1 = a \iff \left(\forall\, \zeta : \Omega,\quad \zeta^{N} = 1 \Longrightarrow g \cdot \zeta = \zeta^{a}\right)
$$

**Lean declaration (line 56)**

```lean
lemma cycCharMod_eq_iff : (cycCharMod Ω N g).1 = a ↔ ∀ ζ : Ω, ζ ^ N = 1 → g • ζ = ζ ^ a
```

## `cycCharMod_eq_of_dvd`

**Lemma**

if $M$ divides $N$ and $\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1$ equals $a$, then $\mathord{\text{cycCharMod}}\left(\Omega, M, g\right).1$ equals $a$.

$$
\begin{gathered}
M \mid N\;\Longrightarrow \\
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1 = a\;\Longrightarrow \\
\mathord{\text{cycCharMod}}\left(\Omega, M, g\right).1 = a
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma cycCharMod_eq_of_dvd : M ∣ N → (cycCharMod Ω N g).1 = a → (cycCharMod Ω M g).1 = a
```

## `cycCharMod_eq_one_of_dvd`

**Lemma**

if $M$ divides $N$ and $\mathord{\text{cycCharMod}}\left(\Omega, N, g\right)$ equals $1$, then $\mathord{\text{cycCharMod}}\left(\Omega, M, g\right)$ equals $1$.

$$
\begin{gathered}
M \mid N\;\Longrightarrow \\
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right) = 1\;\Longrightarrow \\
\mathord{\text{cycCharMod}}\left(\Omega, M, g\right) = 1
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma cycCharMod_eq_one_of_dvd : M ∣ N → cycCharMod Ω N g = 1 →
  cycCharMod Ω M g = 1
```

## `cycCharMod_eq_iff_unitsRep`

**Lemma**

$\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1$ equals $a$ if and only if (For any parameter of type $\mathord{\text{DiscreteUnits}}\left(\Omega\right)$ $u$, if $N \cdot u$ equals $0$, then $\mathord{\text{unitsRep}}\left(g, u\right)$ equals $a \cdot u$).

$$
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1 = a \iff \left(\forall\, u : \mathord{\text{DiscreteUnits}}\left(\Omega\right),\quad N \cdot u = 0 \Longrightarrow \mathord{\text{unitsRep}}\left(g, u\right) = a \cdot u\right)
$$

**Lean declaration (line 66)**

```lean
lemma cycCharMod_eq_iff_unitsRep : (cycCharMod Ω N g).1 = a ↔ ∀ ⦃u : DiscreteUnits Ω⦄, N • u = 0 →
  unitsRep g u = a • u
```

## `cycCharMod_eq_one_iff`

**Lemma**

$\mathord{\text{cycCharMod}}\left(\Omega, N, g\right)$ equals $1$ if and only if (For any parameter of type $\mathord{\text{DiscreteUnits}}\left(\Omega\right)$ $y$, if $N \cdot y$ equals $0$, then $\mathord{\text{unitsRep}}\left(g, y\right)$ equals $y$).

$$
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right) = 1 \iff \left(\forall\, y : \mathord{\text{DiscreteUnits}}\left(\Omega\right),\quad N \cdot y = 0 \Longrightarrow \mathord{\text{unitsRep}}\left(g, y\right) = y\right)
$$

**Lean declaration (line 70)**

```lean
lemma cycCharMod_eq_one_iff : cycCharMod Ω N g = 1 ↔ ∀ y : DiscreteUnits Ω, N • y = 0 →
  unitsRep g y = y
```

## `IsFrob.cycCharMod_eq`

**Lemma**

$\mathord{\text{\_root\_.cycCharMod}}\left(\Omega, N, \sigma\right).1$ equals $q$.

$$
\mathord{\text{\_root\_.cycCharMod}}\left(\Omega, N, \sigma\right).1 = q
$$

**Lean declaration (line 74)**

```lean
lemma IsFrob.cycCharMod_eq :
  (_root_.cycCharMod Ω N σ).1 = q
```

## `IsFrob.mem_ker_cycCharMod_iff`

> Let Ω be algebraically closed of characteristic 0, N ≥ 1 a unit of A, and σ stabilise A with
> σx ≡ x^q on A. Then σ fixes the N-th roots of unity if and only if q ≡ 1 mod N.

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 81)**

```lean
lemma IsFrob.mem_ker_cycCharMod_iff : σ ∈ (_root_.cycCharMod Ω N).ker ↔ q ≡ 1 [MOD N] := by
    simp_all [← h.cycCharMod_eq, ← natCast_eq_natCast_iff]
```

## `cycCharMod_of_mem_inertiaGroup`

**Lemma**

if $\sigma$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ and $A\left(N\right)$ equals $1$, then $\mathord{\text{cycCharMod}}\left(\Omega, N, \sigma\right)$ equals $1$.

$$
\begin{gathered}
\sigma \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right)\;\Longrightarrow \\
A\left(N\right) = 1\;\Longrightarrow \\
\mathord{\text{cycCharMod}}\left(\Omega, N, \sigma\right) = 1
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma cycCharMod_of_mem_inertiaGroup : σ ∈ inertiaGroup Γ A → A N = 1 → cycCharMod Ω N σ = 1
```

## `zmod_eq_natCast_val`

**Lemma**

For any residue class modulo $N$ $g$, $g$ equals $\mathord{\text{g.val}}$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{ZMod}}\left(N\right), \\
g = \mathord{\text{g.val}}
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma zmod_eq_natCast_val {g : ZMod N} : g = g.val
```

## `map_cycCharMod_mul`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\Omega\right)$ $\mu$, parameter of type $\Gamma$ $g$, parameter $a$, $\mu\left(\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1 \cdot a\right)$ equals $\mathord{\text{unitsRep}}\left(g, \mu\left(a\right)\right)$.

$$
\begin{gathered}
\forall\, \mu : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\Omega\right),\; g : \Gamma,\; a, \\
\mu\left(\mathord{\text{cycCharMod}}\left(\Omega, N, g\right).1 \cdot a\right) = \mathord{\text{unitsRep}}\left(g, \mu\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma map_cycCharMod_mul (μ : _ →+ DiscreteUnits Ω) (g : Γ) a :
    μ ((cycCharMod Ω N g).1 * a) = unitsRep g
  (μ a)
```

## `cycCharMod_prime_pow_eq`

**Lemma**

For any parameter $r$, $\mathord{\text{cycCharMod}}\left(\left(\Gamma := \Gamma\right), \Omega, \mathord{\text{\_}}\right)$ equals $\mathord{\text{Units.map}}\left(\mathord{\text{toZModPow}}\left(r\right).1\right).\mathord{\text{comp}}\left(\mathord{\text{cycChar}}\left(\Omega, l\right)\right)$.

$$
\begin{gathered}
\forall\, r, \\
\mathord{\text{cycCharMod}}\left(\left(\Gamma := \Gamma\right), \Omega, \mathord{\text{\_}}\right) = \mathord{\text{Units.map}}\left(\mathord{\text{toZModPow}}\left(r\right).1\right).\mathord{\text{comp}}\left(\mathord{\text{cycChar}}\left(\Omega, l\right)\right)
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma cycCharMod_prime_pow_eq r : cycCharMod (Γ := Γ) Ω _ = (Units.map (toZModPow r).1).comp
  (cycChar Ω l)
```

## `pow_dvd_cycChar_sub_iff`

**Lemma**

For any parameter $r$, $\mathord{\text{l.cast}}^{r}$ divides $\mathord{\text{cycChar}}\left(\Omega, l, \sigma\right).1 - q$ if and only if $\mathord{\text{cycCharMod}}\left(\Omega, l^{r}, \sigma\right).1$ equals $q$.

$$
\begin{gathered}
\forall\, r, \\
\mathord{\text{l.cast}}^{r} \mid \mathord{\text{cycChar}}\left(\Omega, l, \sigma\right).1 - q \iff \mathord{\text{cycCharMod}}\left(\Omega, l^{r}, \sigma\right).1 = q
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma pow_dvd_cycChar_sub_iff r : l.cast ^ r ∣ (cycChar Ω l σ).1 - q ↔ (cycCharMod Ω (l ^ r) σ).1 =
  q
```

## `map_cycChar_smul`

> Let Ω be algebraically closed of characteristic 0, A a ℤ_l-module and f : A → B additive
> with image killed by l^r. Then f(χ_l(σ)x) = χ_{l^r}(σ)·f(x), with χ_l the l-adic and χ_{l^r}
> the mod l^r cyclotomic character.

**Lemma**

For any parameter $A$, $B$, parameter of type $A \mathbin{\text{→+}} B$ $f$, parameter $r$, parameter $x$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(A\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[l\right], A\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(B\right)$ is available and For any parameter $x$, $l^{r} \cdot f\left(x\right)$ equals $0$ (denoted by $h$), $f\left(\mathord{\text{cycChar}}\left(\Omega, l, \sigma\right).1 \cdot x\right)$ equals $\mathord{\text{cycCharMod}}\left(\Omega, l^{r}, \sigma\right).1.\mathord{\text{val}} \cdot f\left(x\right)$.

$$
\begin{gathered}
\forall\, A, B,\; \left[\mathord{\text{AddCommGroup}}\left(A\right)\right],\; \left[\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[l\right], A\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(B\right)\right],\; f : A \mathbin{\text{→+}} B,\; r,\; h : \forall\, x,\quad l^{r} \cdot f\left(x\right) = 0,\; x, \\
f\left(\mathord{\text{cycChar}}\left(\Omega, l, \sigma\right).1 \cdot x\right) = \mathord{\text{cycCharMod}}\left(\Omega, l^{r}, \sigma\right).1.\mathord{\text{val}} \cdot f\left(x\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma map_cycChar_smul {A B} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B] (f : A →+ B) r (h :
  ∀ x, l ^ r • f x = 0) x : f ((cycChar Ω l σ).1 • x) = (cycCharMod Ω (l ^ r) σ).1.val • f x
```

## `IsFrob.cycChar_eq`

**Lemma**

For any parameter of type $\mathord{\text{IsFrob}}\left(A, q, \sigma\right)$ $h$, if $A\left(l\right)$ equals $1$, then $\mathord{\text{\_root\_.cycChar}}\left(\Omega, l, \sigma\right).1$ equals $q$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsFrob}}\left(A, q, \sigma\right), \\
A\left(l\right) = 1\;\Longrightarrow \\
\mathord{\text{\_root\_.cycChar}}\left(\Omega, l, \sigma\right).1 = q
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma IsFrob.cycChar_eq (h : IsFrob A q σ) : A l = 1 → (_root_.cycChar Ω l σ).1 = q
```

## `cycChar_of_mem_inertiaGroup`

**Lemma**

if $\sigma$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ and $A\left(l\right)$ equals $1$, then $\mathord{\text{cycChar}}\left(\Omega, l, \sigma\right)$ equals $1$.

$$
\begin{gathered}
\sigma \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right)\;\Longrightarrow \\
A\left(l\right) = 1\;\Longrightarrow \\
\mathord{\text{cycChar}}\left(\Omega, l, \sigma\right) = 1
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma cycChar_of_mem_inertiaGroup : σ ∈ inertiaGroup Γ A → A l = 1 → cycChar Ω l σ = 1
```

## `cycCharMod_eq_of_equivariant`

**Lemma**

assuming For any parameter $x$, $j\left(g \cdot x\right)$ equals $g' \cdot j\left(x\right)$ (denoted by $e$), $\mathord{\text{cycCharMod}}\left(\Omega, N, g\right)$ equals $\mathord{\text{cycCharMod}}\left(\mathord{\text{Ω'}}, N, g'\right)$.

$$
\begin{gathered}
\forall\, e : \forall\, x,\quad j\left(g \cdot x\right) = g' \cdot j\left(x\right), \\
\mathord{\text{cycCharMod}}\left(\Omega, N, g\right) = \mathord{\text{cycCharMod}}\left(\mathord{\text{Ω'}}, N, g'\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma cycCharMod_eq_of_equivariant (e : ∀ x, j (g • x) = g' • j x) : cycCharMod Ω N g =
  cycCharMod Ω' N g'
```

## `cycChar_eq_of_equivariant`

**Lemma**

assuming For any parameter $x$, $j\left(g \cdot x\right)$ equals $g' \cdot j\left(x\right)$ (denoted by $e$), $\mathord{\text{cycChar}}\left(\Omega, l, g\right)$ equals $\mathord{\text{cycChar}}\left(\mathord{\text{Ω'}}, l, g'\right)$.

$$
\begin{gathered}
\forall\, e : \forall\, x,\quad j\left(g \cdot x\right) = g' \cdot j\left(x\right), \\
\mathord{\text{cycChar}}\left(\Omega, l, g\right) = \mathord{\text{cycChar}}\left(\mathord{\text{Ω'}}, l, g'\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma cycChar_eq_of_equivariant (e : ∀ x, j (g • x) = g' • j x) : cycChar Ω l g = cycChar Ω' l
  g'
```

## `continuous_cycChar`

**Lemma**

assuming an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{IsProGalois}}\left(\Gamma, K, \Omega\right)$ is available, $\mathord{\text{Continuous}}\left(\mathord{\text{cycChar}}\left(\left(\Gamma := \Gamma\right), \Omega, l\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(K, \Omega\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\Gamma\right)\right],\; \left[G : \mathord{\text{IsProGalois}}\left(\Gamma, K, \Omega\right)\right], \\
\mathord{\text{Continuous}}\left(\mathord{\text{cycChar}}\left(\left(\Gamma := \Gamma\right), \Omega, l\right)\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma continuous_cycChar [Algebra K Ω] [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] :
    Continuous (cycChar (Γ := Γ) Ω l)
```

## `isOpen_ker_cycCharMod`

**Typeclass instance**

Given an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available, an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available, an instance of $\mathord{\text{IsProGalois}}\left(\Gamma, K, \Omega\right)$ is available, provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{cycCharMod}}\left(\left(\Gamma := \Gamma\right), \Omega, N\right).\mathord{\text{ker.IsOpen}}\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{cycCharMod}}\left(\left(\Gamma := \Gamma\right), \Omega, N\right).\mathord{\text{ker.IsOpen}}\right)
$$

**Lean declaration (line 129)**

```lean
instance isOpen_ker_cycCharMod [Algebra K Ω] [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] :
    Fact (cycCharMod (Γ := Γ) Ω N).ker.IsOpen
```

## `rootPowHom`

> A chosen injective homomorphism ℤ/N → Ω^× (written additively) with image the N-th roots of
> unity, together with the proof of these properties.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 137)**

```lean
noncomputable def rootPowHom : {f : ZMod N →+ DiscreteUnits Ω // Injective f ∧ ∀ y, y ∈ f.range ↔ N
  • y = 0} := have h := prim.choose_spec.isUnit_unit out; ⟨lift N ⟨zmultiplesHom _ (IsUnit.unit _),
  h.zpow_eq_one⟩, Subtype.val_injective.comp h.zmodEquivZPowers.injective,
  by simpa [intCast_surjective.exists, SetLike.ext_iff] using! h.zpowers_eq⟩
```

## `isPrimitiveRoot_rootPowHom_one`

**Lemma**

$\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{rootPowHom}}\left(\Omega, N\right).1\left(1\right).\mathord{\text{toMul}}, N\right)$ holds.

$$
\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{rootPowHom}}\left(\Omega, N\right).1\left(1\right).\mathord{\text{toMul}}, N\right)
$$

**Lean declaration (line 142)**

```lean
lemma isPrimitiveRoot_rootPowHom_one : IsPrimitiveRoot ((rootPowHom Ω N).1 1).toMul N
```

## `cycloGalGroup`

> The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois group of
> ℚ(ζ_N).

**Abbreviation**

define $\mathord{\text{cycloGalGroup}}$ as $\mathord{\text{cycCharMod}}\left(\mathord{\text{\_root\_.Ω}}, N\right).\mathord{\text{ker}}$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{Gal}}, \frac{\mathord{\text{\_root\_.Ω}}}{\mathbb{Q}}\right)$.

$$
\mathord{\text{cycloGalGroup}} = \mathord{\text{cycCharMod}}\left(\mathord{\text{\_root\_.Ω}}, N\right).\mathord{\text{ker}}
$$

**Lean declaration (line 147)**

```lean
noncomputable abbrev cycloGalGroup : Subgroup Gal(_root_.Ω/ℚ) := (cycCharMod _root_.Ω N).ker
```

## `cycloField`

> The cyclotomic field ℚ(ζ_N) inside ℚ̄, defined as the fixed field of `cycloGalGroup` N.

**Abbreviation**

define $\mathord{\text{cycloField}}$ as $\mathord{\text{fixedFieldOf}}\left(\mathord{\text{cycloGalGroup}}\left(N\right)\right)$.

$$
\mathord{\text{cycloField}} = \mathord{\text{fixedFieldOf}}\left(\mathord{\text{cycloGalGroup}}\left(N\right)\right)
$$

**Lean declaration (line 150)**

```lean
noncomputable abbrev cycloField := fixedFieldOf (cycloGalGroup N)
```

## `Instance 1`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 152)**

```lean
instance : IsCyclotomicExtension {N} ℚ (cycloField N) := by
  rw [cycloField, (_ : cycloGalGroup N = _), fixedFieldOf_fixingSubgroup]
  apply isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot; simp [prim]; ext
  erw [mem_fixingSubgroup_iff, forall_mem_adjoin_smul_eq_self_iff]
  simpa [ne] using! cycCharMod_eq_iff (a := 1)
```

## `cycCharMod_surjective`

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{cycCharMod}}\left(\left(\Gamma := \mathord{\text{Gal}}\left(\frac{\mathord{\text{\_root\_.Ω}}}{\mathbb{Q}}\right)\right), \mathord{\text{\_root\_.Ω}}, N\right)\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{cycCharMod}}\left(\left(\Gamma := \mathord{\text{Gal}}\left(\frac{\mathord{\text{\_root\_.Ω}}}{\mathbb{Q}}\right)\right), \mathord{\text{\_root\_.Ω}}, N\right)\right)
$$

**Lean declaration (line 158)**

```lean
lemma cycCharMod_surjective : Surjective (cycCharMod (Γ := Gal(_root_.Ω/ℚ)) _root_.Ω N)
```

## Lean context

```lean
open Function HasEnoughRootsOfUnity IntermediateField IsCyclotomicExtension MonoidHom NeZero
  PadicInt Subgroup Units ZMod rootsOfUnity

attribute [local simp↓] mul_smul mem_decompGroup_iff

variable {Γ Ω} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} {σ : Γ} {K}
  [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω] (x : Ω) {N : ℕ} {x y : Ω}

include K in

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {N q : ℕ} {σ g : Γ}
  {A : ValuationSubring Ω} (h : IsFrob A q σ) (hN : A N = 1) {ζ : Ω} [IsAlgClosed Ω] [CharZero Ω]
  [NeZero N] {a M : ℕ} [NeZero M] {l : ℕ} [Fact (Nat.Prime l)] {Γ' Ω'} [Group Γ'] [Field Ω']
  [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω'] [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'} {K : Type*}
  [Field K]

include h hN in

include h hN in

variable (l)

omit [IsAlgClosed Ω] [CharZero Ω] in

variable (Ω N)
```
