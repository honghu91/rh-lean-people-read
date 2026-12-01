# Mathematical notes on `ModuliPoint.lean`

Source file `src/Lib/Shimura/Uniformisation/ModuliPoint.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> Set-up used by: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class
> number.
> 
> This file: Finite adelic vectors modulo integral ones give the torsion module (E/O)^n. Complex
> points of the unitary Shimura datum, lattices, periods, polarised tori, isomorphisms.

## `torsionClass_eq_iff`

**Lemma**

$\mathord{\text{torsionClass}}\left(x\right)$ equals $\mathord{\text{torsionClass}}\left(y\right)$ if and only if (For any parameter $i$, $x\left(i\right) - y\left(i\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\mathord{\text{torsionClass}}\left(x\right) = \mathord{\text{torsionClass}}\left(y\right) \iff \left(\forall\, i,\quad x\left(i\right) - y\left(i\right) \in \mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 23)**

```lean
lemma torsionClass_eq_iff : torsionClass x = torsionClass y ↔ ∀ i, x i - y i ∈ Ô E
```

## `torsionClass_eq_zero`

**Lemma**

$\mathord{\text{torsionClass}}\left(x\right)$ equals $0$ if and only if (For any parameter $i$, $x\left(i\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\mathord{\text{torsionClass}}\left(x\right) = 0 \iff \left(\forall\, i,\quad x\left(i\right) \in \mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 26)**

```lean
@[simp] lemma torsionClass_eq_zero : torsionClass x = 0 ↔ ∀ i, x i ∈ Ô E
```

## `torsionClass_induction`

**Lemma**

For any parameter of type $\mathord{\text{AdelicTorsion}}\left(E, n\right) \to \mathord{\text{Prop}}$ $p$, if (For any parameter $y$, $p\left(\mathord{\text{torsionClass}}\left(y\right)\right)$ holds), then For any parameter $s$, $p\left(s\right)$ holds.

$$
\begin{gathered}
\forall\, p : \mathord{\text{AdelicTorsion}}\left(E, n\right) \to \mathord{\text{Prop}}, \\
\left(\forall\, y,\quad p\left(\mathord{\text{torsionClass}}\left(y\right)\right)\right)\;\Longrightarrow \\
\forall\, s, \\
p\left(s\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma torsionClass_induction {p : AdelicTorsion E n → Prop} : (∀ y, p (torsionClass y)) → ∀ s,
  p s
```

## `exists_nsmul_adelicTorsion_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{AdelicTorsion}}\left(E, n\right)$ $s$, There exists parameter $m$ such that $m$ does not equal $0$ and $m \cdot s$ equals $0$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{AdelicTorsion}}\left(E, n\right), \\
\exists\, m,\quad m \ne 0 \land m \cdot s = 0
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma exists_nsmul_adelicTorsion_eq_zero : ∀ s : AdelicTorsion E n, ∃ m ≠ 0, m • s = 0
```

## `isOpen_preimage_torsionClass`

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 37)**

```lean
lemma isOpen_preimage_torsionClass s : IsOpen (@torsionClass E _ _ n ⁻¹' s) :=
    (discreteTopology (isOpen_set_pi (by simp) fun _ _ ↦ isOpen_Ô)).1.le s ⟨⟩
```

## `torsionClass_mulVec_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathord{\text{\_}}\right)$ $h$, if (For any parameter $i$, $j$, $h\left(i, j\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$) and $\mathord{\text{torsionClass}}\left(x\right)$ equals $0$, then $\mathord{\text{torsionClass}}\left(h \cdot \mathord{\text{ᵥ}}\left(x\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{\_}}\right), \\
\left(\forall\, i, j,\quad h\left(i, j\right) \in \mathord{\text{Ô}}\left(E\right)\right)\;\Longrightarrow \\
\mathord{\text{torsionClass}}\left(x\right) = 0\;\Longrightarrow \\
\mathord{\text{torsionClass}}\left(h \cdot \mathord{\text{ᵥ}}\left(x\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma torsionClass_mulVec_eq_zero {h : Matrix n n _} : (∀ i j, h i j ∈ Ô E) → torsionClass x = 0 →
  torsionClass (h *ᵥ x) = 0
```

## `RealVectors`

> The space (E ⊗ ℝ)ⁿ, written as n-tuples of elements of the product of copies of ℂ over the
> infinite places of E.

**Abbreviation**

Given parameter $E$, type $n$, an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available, define $\mathord{\text{RealVectors}}\left(E, n\right)$ as $n \to \mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{C}$.

$$
\mathord{\text{RealVectors}}\left(E, n\right) = n \to \mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{C}
$$

**Lean declaration (line 45)**

```lean
abbrev RealVectors E (n : Type) [Field.{0} E] := n → InfinitePlace E → ℂ
```

## `ModuliPoint`

> A point (x, ℓ, P): x in GL_n(𝔸_f), a reflection matrix ℓ satisfying with x the signature
> condition `IsSignedFrame`, and vectors P_i in (E ⊗ ℝ)ⁿ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 49)**

```lean
structure ModuliPoint (E n) [Field.{0} E] [CMBase E] [Fintype.{0} n] (ν) where
  (x : GL n (𝔸f E)) (reflection) P : Fin ν → RealVectors E n
  isSignedFrame : IsSignedFrame x reflection
  isReflection : IsReflection reflection
```

## `cmEmbedding`

> The ring homomorphism from E to the product of copies of C over infinite places, x ↦
> (Φ_v(x))_v, given by the CM type.

This declaration is shown in the original Lean. Unsupported symbol ‹.

**Lean declaration (line 56)**

```lean
abbrev cmEmbedding {E : Type} [Field E] [CMType E] := RingHom.pi ‹CMType E›.Φ
```

## `realVecAction`

> The action of a matrix β over E on (E ⊗ ℝ)ⁿ, through Φ_v(β) at the infinite place v.

**Abbreviation**

Given parameter of type $\mathord{\text{Matrix}}\left(n, n, E\right)$ $\beta$, define $\mathord{\text{realVecAction}}\left(\beta\right)$ as $\mathord{\text{β.map}}\left(\mathord{\text{cmEmbedding}}\right).\mathord{\text{mulVecLin}}$.

$$
\mathord{\text{realVecAction}}\left(\beta\right) = \mathord{\text{β.map}}\left(\mathord{\text{cmEmbedding}}\right).\mathord{\text{mulVecLin}}
$$

**Lean declaration (line 60)**

```lean
abbrev realVecAction (β : Matrix n n E) := (β.map cmEmbedding).mulVecLin
```

## `toRealVectors`

> The additive map E^n → (∏_v C)^n applying the CM-type embedding x ↦ (Φ_v(x))_v to each
> coordinate.

**Definition**

define $\mathord{\text{toRealVectors}}$ as $\mathord{@}\mathord{\text{cmEmbedding}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{toAddMonoidHom.compLeft}}\left(n\right)$.

$$
\mathord{\text{toRealVectors}} = \mathord{@}\mathord{\text{cmEmbedding}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{toAddMonoidHom.compLeft}}\left(n\right)
$$

**Lean declaration (line 65)**

```lean
@[simps!] def toRealVectors := (@cmEmbedding E _ _).toAddMonoidHom.compLeft n
```

## `frameCoords`

> The coordinates in the adelic frame g: the E-linear map y ↦ g⁻¹y from Eⁿ to n-tuples of finite
> adeles.

**Definition**

define $\mathord{\text{frameCoords}}$ as $g^{-1}.1.\mathord{\text{mulVecLin.restrictScalars}}\left(E\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{Algebra.linearMap}}\,\ldots.\mathord{\text{compLeft}}, n\right)$.

$$
\mathord{\text{frameCoords}} = g^{-1}.1.\mathord{\text{mulVecLin.restrictScalars}}\left(E\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{Algebra.linearMap}}\,\ldots.\mathord{\text{compLeft}}, n\right)
$$

**Lean declaration (line 69)**

```lean
noncomputable def frameCoords :=
  g⁻¹.1.mulVecLin.restrictScalars E ∘ₗ (Algebra.linearMap ..).compLeft n
```

## `frameTorsionClass`

> The O_E-linear map sending y in Eⁿ to the class of the adelic vector g⁻¹y in the torsion
> module (𝔸_f/Ô)ⁿ.

**Definition**

define $\mathord{\text{frameTorsionClass}}$ as $\mathord{\text{torsionClass}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{frameCoords}}\left(g\right).\mathord{\text{restrictScalars}}, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{frameTorsionClass}} = \mathord{\text{torsionClass}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{frameCoords}}\left(g\right).\mathord{\text{restrictScalars}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 74)**

```lean
@[simps! -isSimp apply] noncomputable def frameTorsionClass :=
  torsionClass ∘ₗ (frameCoords g).restrictScalars _
```

## `classLattice`

> The image in V, under the CM embedding followed by Q, of the group of y in Eⁿ such that the
> class of g⁻¹y in (𝔸_f/Ô)ⁿ lies in S.

**Definition**

Given parameter $V$, an instance of $\mathord{\text{FinComplexSpace}}.\{\text{0}\}\left(V\right)$ is available, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $g$, parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{AdelicTorsion}}\left(E, n\right)\right)$ $S$, parameter of type $\mathord{\text{RealVectors}}\left(E, n\right) \mathbin{\text{≃L}_{\mathbb{R}}} V$ $Q$, define $\mathord{\text{classLattice}}\left(V, g, S, Q\right)$ as $\mathord{\text{S.comap}}\left(\mathord{\text{frameTorsionClass}}\left(g\right)\right).\mathord{\text{map}}\left(\left(Q : \mathord{\text{RealVectors}}\left(E, n\right) \mathbin{\text{→+}} V\right).\mathord{\text{comp}}\left(\mathord{\text{toRealVectors}}\right)\right).\mathord{\text{toIntSubmodule}}$.

$$
\mathord{\text{classLattice}}\left(V, g, S, Q\right) = \mathord{\text{S.comap}}\left(\mathord{\text{frameTorsionClass}}\left(g\right)\right).\mathord{\text{map}}\left(\left(Q : \mathord{\text{RealVectors}}\left(E, n\right) \mathbin{\text{→+}} V\right).\mathord{\text{comp}}\left(\mathord{\text{toRealVectors}}\right)\right).\mathord{\text{toIntSubmodule}}
$$

**Lean declaration (line 80)**

```lean
noncomputable def classLattice {V} [FinComplexSpace.{0} V] (g : GL n (𝔸f E)) (S :
  AddSubgroup (AdelicTorsion E n)) (Q : RealVectors E n ≃L[ℝ] V) := ((S.comap
  (frameTorsionClass g)).map ((Q : RealVectors E n →+ V).comp toRealVectors)).toIntSubmodule
```

## `frameLattice`

> The lattice Λ_g = Eⁿ ∩ gÔⁿ, as an additive subgroup of (E ⊗ ℝ)ⁿ through the CM embedding.

**Definition**

define $\mathord{\text{frameLattice}}$ as $\mathord{\text{classLattice}}\left(g, \bot, \mathord{\text{.refl}}\,\ldots\right).\mathord{\text{toAddSubgroup}}$.

$$
\mathord{\text{frameLattice}} = \mathord{\text{classLattice}}\left(g, \bot, \mathord{\text{.refl}}\,\ldots\right).\mathord{\text{toAddSubgroup}}
$$

**Lean declaration (line 86)**

```lean
noncomputable def frameLattice := (classLattice g ⊥ (.refl ..)).toAddSubgroup
```

## `IsPeriodMap`

> Q carries the real endomorphism of (E ⊗ ℝ)ⁿ given by iℓ (ℓ a matrix) at v₀ and by i at the
> other places to multiplication by i.

**Definition of the proposition**

For any parameter $w$, $Q\left(\left(\mathord{\text{Complex.I}} \cdot \left(i, v \mapsto \left(\mathord{\text{ite}}\left(v = \mathord{\text{v₀}}, \mathord{\text{ℓ}}, 1\right) \cdot \mathord{\text{ᵥ}}\left(\left(w\left(\mathord{\cdot}, v\right)\right)\right)\right)\left(i\right)\right)\right)\right)$ equals $\mathord{\text{Complex.I}} \cdot Q\left(w\right)$.

$$
\begin{gathered}
\forall\, w, \\
Q\left(\left(\mathord{\text{Complex.I}} \cdot \left(i, v \mapsto \left(\mathord{\text{ite}}\left(v = \mathord{\text{v₀}}, \mathord{\text{ℓ}}, 1\right) \cdot \mathord{\text{ᵥ}}\left(\left(w\left(\mathord{\cdot}, v\right)\right)\right)\right)\left(i\right)\right)\right)\right) = \mathord{\text{Complex.I}} \cdot Q\left(w\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
def IsPeriodMap := ∀ w, Q (Complex.I • fun i v ↦ (ite (v = v₀) ℓ 1 *ᵥ (w · v)) i) = Complex.I • Q w
```

## `ModuliPoint.act`

> The point a·(g, α) = (xg, ℓ, (α_i P_i)) for a = (x, ℓ, P), a similitude g and integers α_i
> of E.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 99)**

```lean
noncomputable def ModuliPoint.act (a : ModuliPoint E n ν) (g : GUPlus E n) (α : Fin ν → 𝓞 E := 1) :
  ModuliPoint E n ν := { a with x := _ * g, P i := cmEmbedding (α i).val • a.P
                                  i, isSignedFrame := by simpa [ratConj] using a.4.mul 1 g.2.1 }
```

## `ModuliPoint.IsLevelIso`

> z is an isomorphism from (x, ℓ, P) to (x', ℓ', P') at level K: x'⁻¹zx ∈ K, zℓz⁻¹ = ℓ' at v₀,
> zP_i ≡ P'_i modulo Eⁿ ∩ x'Ôⁿ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 105)**

```lean
@[mk_iff] structure ModuliPoint.IsLevelIso (K : Subgroup (GL n (𝔸f E))) (z : GL n E) (a b :
  ModuliPoint E n ν) where
  mem_level : b.x⁻¹ * toFinGL z * a.x ∈ (K : Subgroup _)
  reflection_eq : ratConj z a.reflection = b.reflection
  sub_mem_lattice i : realVecAction z (a.P i) - b.P i ∈ frameLattice b.x
```

## Lean context

```lean
open Matrix NumberField QuotientAddGroup

section

variable {E n : Type} [Field E] [NumberField E] {x y : n → 𝔸f E} [Fintype n] (g : GL n (𝔸f E))

section

omit [Fintype n]

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] in

variable {E n : Type} [Field E] [CMType E] [Fintype n] in

variable {E n : Type} [Field E] [CMType E] [Fintype n] in

variable {E n : Type} [Field E] [CMType E] [Fintype n] (g : GL n (𝔸f E)) in

end

variable {E n : Type} [Field E] [CMBase E] {x : n → 𝔸f E} [Fintype n] (g : GL n (𝔸f E)) {V}
  [FinComplexSpace.{0} V] (ℓ : Matrix n n ℂ) (Q : RealVectors E n ≃L[ℝ] V) {ν : ℕ}
```
