# Mathematical notes on `CyclicClass.lean`

Source file `src/Lib/ClassField/GaloisCohomology/CyclicClass.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
> quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).
> 
> This file: Discrete Q/Z, continuous characters and the cyclic symbol δχ ∪ w.

## `QZ`

> The group ℚ/ℤ; it is given the discrete topology.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 12)**

```lean
def QZ := AddCircle (1 : ℚ) deriving AddCommGroup, DivisibleBy _ ℤ
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{TopologicalSpace}}\left(\mathord{\text{QZ}}\right)$.

$$
\mathord{\text{TopologicalSpace}}\left(\mathord{\text{QZ}}\right)
$$

**Lean declaration (line 14)**

```lean
instance : TopologicalSpace QZ
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{QZ}}\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{QZ}}\right)
$$

**Lean declaration (line 16)**

```lean
instance : DiscreteTopology QZ
```

## `QZ.mk`

> The quotient homomorphism ℚ → ℚ/ℤ.

**Definition**

define $\mathord{\text{QZ.mk}}$ as $\mathord{\text{QuotientAddGroup.mk'}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathbb{Q} \mathbin{\text{→+}} \mathord{\text{QZ}}$.

$$
\mathord{\text{QZ.mk}} = \mathord{\text{QuotientAddGroup.mk'}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 19)**

```lean
def QZ.mk : ℚ →+ QZ := QuotientAddGroup.mk' _
```

## `QZ.fracRep`

> For a class a in ℚ/ℤ, its unique rational representative in the interval [0,1).

**Definition**

define $\mathord{\text{QZ.fracRep}}$ as $\mathord{\text{a.equivIco}}\left(1, 0\right).1$.

$$
\mathord{\text{QZ.fracRep}} = \mathord{\text{a.equivIco}}\left(1, 0\right).1
$$

**Lean declaration (line 25)**

```lean
def QZ.fracRep := (a.equivIco 1 0).1
```

## `QZ.carry`

> For a, b in ℚ/ℤ, the integer part of the sum of their representatives in [0,1), an integer
> equal to 0 or 1.

This declaration is shown in the original Lean. Unsupported term ⌊.

**Lean declaration (line 29)**

```lean
def QZ.carry b := ⌊fracRep a + fracRep b⌋
```

## `QZ.mk_fracRep`

**Lemma**

$\mathord{\text{mk}}\left(\mathord{\text{a.fracRep}}\right)$ equals $a$.

$$
\mathord{\text{mk}}\left(\mathord{\text{a.fracRep}}\right) = a
$$

**Lean declaration (line 31)**

```lean
@[simp] lemma QZ.mk_fracRep : mk a.fracRep = a
```

## `QZ.fracRep_mk`

**Lemma**

For any parameter $r$, $\mathord{\text{fracRep}}\left(\mathord{\text{mk}}\left(r\right)\right)$ equals $\mathord{\text{Int.fract}}\left(r\right)$.

$$
\begin{gathered}
\forall\, r, \\
\mathord{\text{fracRep}}\left(\mathord{\text{mk}}\left(r\right)\right) = \mathord{\text{Int.fract}}\left(r\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma QZ.fracRep_mk r : fracRep (mk r) = Int.fract r
```

## `QZ.cast_carry`

**Lemma**

For any parameter $b$, $\mathord{\text{carry}}\left(a, b\right)$ equals $\mathord{\text{fracRep}}\left(a\right) + \mathord{\text{fracRep}}\left(b\right) - \mathord{\text{fracRep}}\left(a + b\right)$.

$$
\begin{gathered}
\forall\, b, \\
\mathord{\text{carry}}\left(a, b\right) = \mathord{\text{fracRep}}\left(a\right) + \mathord{\text{fracRep}}\left(b\right) - \mathord{\text{fracRep}}\left(a + b\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
@[push_cast] lemma QZ.cast_carry b : carry a b = fracRep a + fracRep b - fracRep (a + b)
```

## `QZChar`

> Continuous characters `G → ℚ/ℤ`.

**Abbreviation**

define $\mathord{\text{QZChar}}$ as $\mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, G, \mathord{\text{QZ}}\right)\right)$.

$$
\mathord{\text{QZChar}} = \mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, G, \mathord{\text{QZ}}\right)\right)
$$

**Lean declaration (line 38)**

```lean
abbrev QZChar := Z1 (.trivial ℤ G QZ)
```

## `cyclicClass`

> The class δχ ∪ w in H²(G,M) of the cocycle (g,h) ↦ carry(χ(g), χ(h))·w, biadditive in the
> character χ: G → ℚ/ℤ and the invariant w.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 44)**

```lean
def cyclicClass : QZChar G →+ ρ.invariants →+ H2 ρ := by refine (.mk' (fun χ ↦ .mk' (fun w ↦
  ⟦⟨fun p ↦ (χ.1 p.1).carry (χ.1 p.2) • w, χ.2.imp (by fun_prop) ?_⟩⟧) ?_) fun ⟨χ, _, _⟩ ⟨ψ, _, _⟩ ↦
  AddMonoidHom.ext fun w ↦ QuotientAddGroup.eq_iff_sub_mem.2 ⟨fun g ↦
  (χ g).carry (ψ g) • -w, by fun_prop, ?_⟩) <;> intros <;>
  simp_all [(ρ.mem_invariants _).1 (Subtype.prop _)] <;>
  first | rfl | (match_scalars; qify; grind)
```

## Lean context

```lean
noncomputable section

variable (a : QZ) {R} (G) {M} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)

variable {G}
```
