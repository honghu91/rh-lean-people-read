# Mathematical notes on `SectionLifts.lean`

Source file `src/Lib/Shimura/ThetaGroup/SectionLifts.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
> (known result; see Lib.Shimura.ThetaGroup.RigidFibres).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Quasi-finiteness from ample pull-backs; identities for the pairing: ⟨x+y, z⟩ + ⟨x−y, z⟩ =
> 2⟨x, z⟩, ⟨mx, y⟩ = m⟨x, y⟩ for natural m, symmetry, and compatibility with additive maps; [m]*L =
> L^(m²). Maps on
> sections induced by isomorphisms of pulled-back line bundles; composition, uniqueness.

## `locallyQuasiFinite_of_pull_picClass`

> Let N be a linear system separating the points of A, proper over S, and let B be separated
> over S. An S-morphism f : A → B with f^*c = m[N] for some c in Pic B and m ≠ 0 is locally
> quasi-finite.

**Lemma**

For any parameter $\iota$, $c$, $m$, parameter of type $\mathord{\text{LineBundle}}\left(\mathord{\text{\_}}, \iota\right)$ $N$, parameter of type $\mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ $h$, parameter of type $A \longrightarrow B$ $f$, assuming an instance of $\mathord{\text{IsSeparated}}\left(\mathord{\text{B.hom}}\right)$ is available and $m$ does not equal $0$ (denoted by $\mathord{\text{hm}}$) and $\mathord{\text{.pull}}\left(\mathord{\text{f.left}}, c\right)$ equals $m \cdot \mathord{\text{N.picClass}}$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{LocallyQuasiFinite}}\left(\mathord{\text{f.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSeparated}}\left(\mathord{\text{B.hom}}\right)\right],\; \iota, c, m,\; N : \mathord{\text{LineBundle}}\left(\mathord{\text{\_}}, \iota\right),\; h : \mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right),\; f : A \longrightarrow B,\; \mathord{\text{hm}} : m \ne 0,\; \mathord{\text{hf}} : \mathord{\text{.pull}}\left(\mathord{\text{f.left}}, c\right) = m \cdot \mathord{\text{N.picClass}}, \\
\mathord{\text{LocallyQuasiFinite}}\left(\mathord{\text{f.1}}\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma locallyQuasiFinite_of_pull_picClass [IsSeparated B.hom] {ι c m} {N : LineBundle _ ι} (h :
  N.IsProjEmbedding A.hom) {f : A ⟶ B} (hm : m ≠ 0) (hf : .pull f.left c = m • N.picClass) :
  LocallyQuasiFinite f.1
```

## `Pic.ParallelogramLaw.pairing_add_add_pairing_sub`

**Lemma**

$\mathord{\text{c.pairing}}\left(x + y, z\right) + \mathord{\text{c.pairing}}\left(x - y, z\right)$ equals $2 \cdot \mathord{\text{c.pairing}}\left(x, z\right)$.

$$
\mathord{\text{c.pairing}}\left(x + y, z\right) + \mathord{\text{c.pairing}}\left(x - y, z\right) = 2 \cdot \mathord{\text{c.pairing}}\left(x, z\right)
$$

**Lean declaration (line 43)**

```lean
lemma Pic.ParallelogramLaw.pairing_add_add_pairing_sub : c.pairing (x + y) z + c.pairing (x - y)
  z = 2 • c.pairing x z
```

## `Pic.ParallelogramLaw.pairing_nsmul_left`

> If c in Pic A satisfies the parallelogram law on a commutative group scheme A over S, then
> ⟨mx, y⟩ = m⟨x, y⟩ in Pic T for T-points x, y and natural m, where ⟨x, y⟩ = (x+y)^*c − x^*c −
> y^*c + 0^*c.

**Lemma**

$\mathord{\text{c.pairing}}\left(m \cdot x, y\right)$ equals $m \cdot \mathord{\text{c.pairing}}\left(x, y\right)$.

$$
\mathord{\text{c.pairing}}\left(m \cdot x, y\right) = m \cdot \mathord{\text{c.pairing}}\left(x, y\right)
$$

**Lean declaration (line 49)**

```lean
lemma Pic.ParallelogramLaw.pairing_nsmul_left : c.pairing (m • x) y = m • c.pairing x y
```

## `Pic.ParallelogramLaw.nsmul_class_pairing`

**Lemma**

$\left(m \cdot c\right).\mathord{\text{pairing}}\left(x, y\right)$ equals $\mathord{\text{c.pairing}}\left(m \cdot x, y\right)$.

$$
\left(m \cdot c\right).\mathord{\text{pairing}}\left(x, y\right) = \mathord{\text{c.pairing}}\left(m \cdot x, y\right)
$$

**Lean declaration (line 53)**

```lean
lemma Pic.ParallelogramLaw.nsmul_class_pairing : (m • c).pairing x y =
  c.pairing (m • x) y
```

## `isGroupBaseChange_counit`

**Lemma**

$\mathord{\text{IsGroupBaseChange}}\left(b, \left(A := A\right), \mathord{\text{mapPullbackAdj}}\left(b\right).\mathord{\text{counit}}\left(A\right)\right)$ holds.

$$
\mathord{\text{IsGroupBaseChange}}\left(b, \left(A := A\right), \mathord{\text{mapPullbackAdj}}\left(b\right).\mathord{\text{counit}}\left(A\right)\right)
$$

**Lean declaration (line 58)**

```lean
lemma isGroupBaseChange_counit : IsGroupBaseChange b (A := A) ((mapPullbackAdj b).counit A)
```

## `pairing_comm`

**Lemma**

$\mathord{\text{c.pairing}}\left(x, y\right)$ equals $\mathord{\text{c.pairing}}\left(y, x\right)$.

$$
\mathord{\text{c.pairing}}\left(x, y\right) = \mathord{\text{c.pairing}}\left(y, x\right)
$$

**Lean declaration (line 61)**

```lean
lemma pairing_comm : c.pairing x y = c.pairing y x
```

## `pairing_comp`

**Lemma**

For any parameter of type $B \longrightarrow A$ $f$, parameter of type $T \longrightarrow \mathord{\text{\_}}$ $x$, $y$, assuming an instance of $\mathord{\text{AddObj}}\left(B\right)$ is available and an instance of $\mathord{\text{IsAdditive}}\left(f\right)$ is available, $\mathord{\text{c.pull}}\left(\mathord{\text{f.left}}\right).\mathord{\text{pairing}}\left(x, y\right)$ equals $\mathord{\text{c.pairing}}\left(x \gg f, y \gg f\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{AddObj}}\left(B\right)\right],\; f : B \longrightarrow A,\; \left[\mathord{\text{IsAdditive}}\left(f\right)\right],\; x, y : T \longrightarrow \mathord{\text{\_}}, \\
\mathord{\text{c.pull}}\left(\mathord{\text{f.left}}\right).\mathord{\text{pairing}}\left(x, y\right) = \mathord{\text{c.pairing}}\left(x \gg f, y \gg f\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma pairing_comp [AddObj B] (f : B ⟶ A) [IsAdditive f] (x y : T ⟶ _) : (c.pull f.left).pairing x
  y = c.pairing (x ≫ f) (y ≫ f)
```

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 66)**

```lean
instance [IsProper A.hom] [IsProper B.hom] : IsProper (A ⊗ B).hom := by simp; tauto
```

## `Instance 2`

**Typeclass instance**

Given an instance of $\mathord{\text{IsAbelianScheme}}\left(B\right)$ is available, provide an instance of $\mathord{\text{IsAbelianScheme}}\left(\mathord{\text{pullback}}\left(b, B\right)\right)$.

$$
\mathord{\text{IsAbelianScheme}}\left(\mathord{\text{pullback}}\left(b, B\right)\right)
$$

**Lean declaration (line 68)**

```lean
noncomputable instance [i : IsAbelianScheme B] :
  IsAbelianScheme (pullback b B)
```

## `atPoint_section`

**Lemma**

For any parameter $T$, parameter $z$, $\mathord{\text{c.atPoint}}\left(\mathord{\text{toUnit}}\left(T\right) \gg z\right)$ equals $0$.

$$
\begin{gathered}
\forall\, T,\; z, \\
\mathord{\text{c.atPoint}}\left(\mathord{\text{toUnit}}\left(T\right) \gg z\right) = 0
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma atPoint_section {T} z : c.atPoint (toUnit T ≫ z) = 0
```

## `atPoint_zero`

**Lemma**

For any parameter $T$, $\mathord{\text{c.atPoint}}\left(\left(T := T\right), 0\right)$ equals $0$.

$$
\begin{gathered}
\forall\, T, \\
\mathord{\text{c.atPoint}}\left(\left(T := T\right), 0\right) = 0
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
@[simp] lemma atPoint_zero {T} : c.atPoint (T := T) 0 = 0
```

## `pull_nsmul_eq_sq_smul`

> Let A be a commutative group scheme over a local ring and c a symmetric class in Pic A
> satisfying `Pic.ParallelogramLaw`. Then the pull-back of c under multiplication by a natural number
> m is m²c.
> 
> Known result: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified
> torsion.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 87)**

```lean
lemma pull_nsmul_eq_sq_smul (h : c.ParallelogramLaw) (m : ℕ) : .pull (m • 𝟙 A).left c = m ^ 2 • c :=
  m.rec atPoint_zero fun m ih ↦ by
  linear_combination (norm := (simp [pairing, add_smul]; simp [Pic.atPoint]; module))
    ih + h.pairing_nsmul_left (𝟙 A) (𝟙 _) m + m • h (𝟙 A) (𝟙 _)
```

## `IsPullbackVia`

> The condition that u is an isomorphism f^*L ≅ L' (a frame of L' ⊗ f^*L⁻¹) and that Φ on
> global sections is pull-back along f followed by u.

**Definition of the proposition**

For any parameter $u$, $\mathord{\text{L'.mul}}\left(\mathord{\text{L.pull}}\left(f\right).\mathord{\text{inv}}\right).\mathord{\text{IsFrame}}\left(u\right)$ holds and (For any parameter $s$, $i$, $a$, $B$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L'.opens}}\left(i\right)\right)$ holds and $\mathord{\text{LandsIn}}\left(t \gg f, \mathord{\text{L.opens}}\left(a\right)\right)$ holds, then $\Phi\left(s\right).1\left(i, B, t\right)$ equals $u\left(\left(i, a\right), B, t\right) \cdot \mathord{\text{s.1}}\left(a, B, t \gg f\right)$).

$$
\begin{gathered}
\forall\, u, \\
\mathord{\text{L'.mul}}\left(\mathord{\text{L.pull}}\left(f\right).\mathord{\text{inv}}\right).\mathord{\text{IsFrame}}\left(u\right) \land \left(\forall\, s, i, a, B, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L'.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t \gg f, \mathord{\text{L.opens}}\left(a\right)\right) \Longrightarrow \Phi\left(s\right).1\left(i, B, t\right) = u\left(\left(i, a\right), B, t\right) \cdot \mathord{\text{s.1}}\left(a, B, t \gg f\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
@[simp] def IsPullbackVia u := (L'.mul (L.pull f).inv).IsFrame u ∧ ∀ s i a B t, LandsIn t (L'.opens
  i) → LandsIn (t ≫ f) (L.opens a) → (Φ s).1 i B t = u (i, a) B t * s.1 a B (t ≫ f)
```

## `IsSectionLift`

> The condition that the map Φ : H⁰(L) → H⁰(L') is pull-back along f : X' → X followed by some
> isomorphism f^*L ≅ L'.

**Definition of the proposition**

There exists parameter $u$ such that $\mathord{\text{IsPullbackVia}}\left(\mathord{\text{\_}}, L, f, \Phi, u\right)$ holds.

$$
\exists\, u,\quad \mathord{\text{IsPullbackVia}}\left(\mathord{\text{\_}}, L, f, \Phi, u\right)
$$

**Lean declaration (line 105)**

```lean
def IsSectionLift := ∃ u, IsPullbackVia _ L f Φ u
```

## `IsTranslationLift`

> The R-linear endomorphism Φ of H⁰(L) is pull-back along the translation t_z by the section z
> followed by some isomorphism t_z^*L ≅ L.

**Abbreviation**

Given an instance of $\mathord{\text{AddObj}}\left(X\right)$ is available, parameter $z$, parameter of type $\mathord{\text{Module.End}}\left(R, \mathord{\text{L.H0}}\left(R\right)\right)$ $\Phi$, define $\mathord{\text{IsTranslationLift}}\left(z, \Phi\right)$ as $\mathord{\text{IsSectionLift}}\left(L, L, \mathord{\text{translation}}\left(z\right).\mathord{\text{left}}, \Phi\right)$.

$$
\mathord{\text{IsTranslationLift}}\left(z, \Phi\right) = \mathord{\text{IsSectionLift}}\left(L, L, \mathord{\text{translation}}\left(z\right).\mathord{\text{left}}, \Phi\right)
$$

**Lean declaration (line 109)**

```lean
abbrev IsTranslationLift [AddObj X] z (Φ : Module.End R (L.H0 R)) :=
  IsSectionLift L L (translation z).left Φ
```

## `coordSection`

> For a linear system L on an R-scheme and an index j, the j-th coordinate as an element of
> the R-module H⁰(L) of global sections.

**Definition**

Given parameter $j$, define $\mathord{\text{coordSection}}\left(j\right)$ as $\left(\left(\left\langle \mathord{\text{\_}}, \mathord{\text{h.isSection}}\left(j\right), \left(\mathord{\text{h.1}}\left(\mathord{\cdot}, j\right) \mathbin{|\!>} \mathord{\text{.2}}\right) \right\rangle : \mathord{\text{L.H0}}\left(R\right)\right)\right)$.

$$
\mathord{\text{coordSection}}\left(j\right) = \left(\left(\left\langle \mathord{\text{\_}}, \mathord{\text{h.isSection}}\left(j\right), \left(\mathord{\text{h.1}}\left(\mathord{\cdot}, j\right) \mathbin{|\!>} \mathord{\text{.2}}\right) \right\rangle : \mathord{\text{L.H0}}\left(R\right)\right)\right)
$$

**Lean declaration (line 116)**

```lean
def coordSection j := (⟨_, h.isSection j, (h.1 · j |>.2)⟩ : L.H0 R)
```

## `H0_ext`

**Lemma**

For any parameter of type $\mathord{\text{L.H0}}\left(R\right)$ $r$, $s$, assuming For any parameter $i$, if $\mathord{\text{r.1}}\left(i\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right)$ holds and $\mathord{\text{s.1}}\left(i\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right)$ holds, then For any parameter $B$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $\mathord{\text{r.1}}\left(i, B, t\right)$ equals $\mathord{\text{s.1}}\left(i, B, t\right)$ (denoted by $h$), $r$ equals $s$.

$$
\begin{gathered}
\forall\, r, s : \mathord{\text{L.H0}}\left(R\right),\; h : \forall\, i,\quad \mathord{\text{r.1}}\left(i\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{s.1}}\left(i\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \left(\forall\, B, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{r.1}}\left(i, B, t\right) = \mathord{\text{s.1}}\left(i, B, t\right)\right), \\
r = s
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma H0_ext {r s : L.H0 R} (h : ∀ {i}, (r.1 i).IsRegularOn (L.opens i) →
  (s.1 i).IsRegularOn (L.opens i) → ∀ B t, LandsIn t (L.opens i) → r.1 i B t = s.1 i B t) : r =
  s
```

## `H0_smul`

**Lemma**

For any parameter of type $R$ $a$, parameter of type $\mathord{\text{L.H0}}\left(R\right)$ $s$, parameter $i$, $B$, $t$, $\left(a \cdot s\right).1\left(i, B, t\right)$ equals $\mathord{\text{preimage}}\left(t \gg \mathord{\text{X.hom}}\right).\mathord{\text{hom}}\left(a\right) \cdot \mathord{\text{s.1}}\left(i, B, t\right)$.

$$
\begin{gathered}
\forall\, a : R,\; s : \mathord{\text{L.H0}}\left(R\right),\; i, B, t, \\
\left(a \cdot s\right).1\left(i, B, t\right) = \mathord{\text{preimage}}\left(t \gg \mathord{\text{X.hom}}\right).\mathord{\text{hom}}\left(a\right) \cdot \mathord{\text{s.1}}\left(i, B, t\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
@[local simp] lemma H0_smul (a : R) (s : L.H0 R) i B t :
    (a • s).1 i B t = (preimage (t ≫ X.hom)).hom a * s.1 i B t
```

## `IsSectionLift.picClass_eq`

**Lemma**

if $\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Phi\right)$ holds, then $\mathord{\text{L'.picClass}}$ equals $\mathord{\text{L.picClass.pull}}\left(f\right)$.

$$
\begin{gathered}
\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Phi\right)\;\Longrightarrow \\
\mathord{\text{L'.picClass}} = \mathord{\text{L.picClass.pull}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma IsSectionLift.picClass_eq : IsSectionLift _ L f Φ → L'.picClass = L.picClass.pull f
```

## `pullSections`

> For f : X' → X lying over the ring map φ : R → R' and M = f^*L, the φ-semilinear pull-back
> of global sections H⁰(L) → H⁰(M).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 130)**

```lean
@[simps! apply_coe] noncomputable def pullSections : L.H0 R →ₛₗ[φ] M.H0 R' := by
  use! (⟨_, ·.2.imp (e ▸ ·.pull f) (e ▸ by tauto)⟩) <;> intros <;> ext <;>
    simp_all; simp [← Category.assoc]
```

## `exists_isPullbackVia`

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{N.mul}}\left(\mathord{\text{L.pull}}\left(\mathord{\text{F.1}}\right).\mathord{\text{inv}}\right).\mathord{\text{IsFrame}}\left(u\right)$ $h$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}}$ $\Phi$ such that $\mathord{\text{IsPullbackVia}}\left(N, L, \mathord{\text{F.1}}, \Phi, u\right)$ holds.

$$
\begin{gathered}
\forall\, u,\; h : \mathord{\text{N.mul}}\left(\mathord{\text{L.pull}}\left(\mathord{\text{F.1}}\right).\mathord{\text{inv}}\right).\mathord{\text{IsFrame}}\left(u\right), \\
\exists\, \Phi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}},\quad \mathord{\text{IsPullbackVia}}\left(N, L, \mathord{\text{F.1}}, \Phi, u\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma exists_isPullbackVia u (h : (N.mul (L.pull F.1).inv).IsFrame u) : ∃ Φ : _ →ₗ[R] _,
  IsPullbackVia N L F.1 Φ u
```

## `exists_isSectionLift`

**Lemma**

if $\mathord{\text{N.picClass}}$ equals $\mathord{\text{L.picClass.pull}}\left(\mathord{\text{F.1}}\right)$, then There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}}$ $\Phi$ such that $\mathord{\text{IsSectionLift}}\left(N, L, \mathord{\text{F.1}}, \Phi\right)$ holds.

$$
\begin{gathered}
\mathord{\text{N.picClass}} = \mathord{\text{L.picClass.pull}}\left(\mathord{\text{F.1}}\right)\;\Longrightarrow \\
\exists\, \Phi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}},\quad \mathord{\text{IsSectionLift}}\left(N, L, \mathord{\text{F.1}}, \Phi\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma exists_isSectionLift : N.picClass = L.picClass.pull F.1 → ∃ Φ : _ →ₗ[R] _,
  IsSectionLift N L F.1 Φ
```

## `IsSectionLift.pull_eq_of_coordSection`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 145)**

```lean
lemma IsSectionLift.pull_eq_of_coordSection {L'} h' {Φ a} : IsSectionLift L' L f Φ →
  (∀ j, Φ (_root_.coordSection h j) = (a : R') • _root_.coordSection h' j) → L.pull f =
  L' | ⟨_, _, H⟩, e => h'.ext_of_transition_eq_mul (h.pull f) (by
         have := (e · ▸ H _); simp [_root_.coordSection,
           isUnit_iff_exists_inv] at *; grind [transition_self])
```

## `exists_isSectionLift_coordSection`

> Let L be a linear system, F : Y → X an R-morphism, and s_j sections of N, locally one of them a
> unit, proportional to the coordinates of F^*L. Then some R-linear lift Φ : H⁰(L) → H⁰(N) of F sends
> the j-th coordinate to s_j.

**Lemma**

For any parameter of type $\iota \to \mathord{\text{N.H0}}\left(R\right)$ $s$, assuming For any parameter $i$, $a$, $B$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{N.opens}}\left(i\right)\right)$ holds and $\mathord{\text{LandsIn}}\left(t \gg \mathord{\text{F.1}}, \mathord{\text{L.opens}}\left(a\right)\right)$ holds, then (There exists parameter $j$ such that $\mathord{\text{IsUnit}}\left(s\left(j\right).1\left(i, B, t\right)\right)$ holds) and (For any parameter $j$, $s\left(j\right).1\left(i, B, t\right)$ equals $s\left(a\right).1\left(i, B, t\right) \cdot \mathord{\text{L.transition}}\left(a, j, B, t \gg \mathord{\text{F.1}}\right)$) (denoted by $H$), There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}}$ $\Phi$ such that $\mathord{\text{IsSectionLift}}\left(N, L, \mathord{\text{F.1}}, \Phi\right)$ holds and (For any parameter $j$, $\Phi\left(\mathord{\text{\_root\_.coordSection}}\left(h, j\right)\right)$ equals $s\left(j\right)$).

$$
\begin{gathered}
\forall\, s : \iota \to \mathord{\text{N.H0}}\left(R\right),\; H : \forall\, i, a, B, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{N.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t \gg \mathord{\text{F.1}}, \mathord{\text{L.opens}}\left(a\right)\right) \Longrightarrow \left(\exists\, j,\quad \mathord{\text{IsUnit}}\left(s\left(j\right).1\left(i, B, t\right)\right)\right) \land \left(\forall\, j,\quad s\left(j\right).1\left(i, B, t\right) = s\left(a\right).1\left(i, B, t\right) \cdot \mathord{\text{L.transition}}\left(a, j, B, t \gg \mathord{\text{F.1}}\right)\right), \\
\exists\, \Phi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}},\quad \mathord{\text{IsSectionLift}}\left(N, L, \mathord{\text{F.1}}, \Phi\right) \land \left(\forall\, j,\quad \Phi\left(\mathord{\text{\_root\_.coordSection}}\left(h, j\right)\right) = s\left(j\right)\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma exists_isSectionLift_coordSection {s : ι → N.H0 R} (H : ∀ i a B t, LandsIn t (N.opens i) →
  LandsIn (t ≫ F.1) (L.opens a) → (∃ j, IsUnit ((s j).1 i B t)) ∧ ∀ j, (s j).1 i B t =
  (s a).1 i B t * L.transition a j B (t ≫ F.1)) : ∃ Φ : _ →ₗ[R] _, IsSectionLift N L F.1 Φ ∧ ∀ j,
  Φ (_root_.coordSection h j) = s j
```

## `isSectionLift_pullSections`

**Lemma**

$\mathord{\text{IsSectionLift}}\left(M, L, f, \mathord{\text{pullSections}}\left(\varphi, \mathord{\text{hf}}, e\right)\right)$ holds.

$$
\mathord{\text{IsSectionLift}}\left(M, L, f, \mathord{\text{pullSections}}\left(\varphi, \mathord{\text{hf}}, e\right)\right)
$$

**Lean declaration (line 162)**

```lean
lemma isSectionLift_pullSections : IsSectionLift M L f (pullSections φ hf e)
```

## `pullSections_coordSection`

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 166)**

```lean
lemma pullSections_coordSection i : pullSections φ hf e (_root_.coordSection h i) =
  _root_.coordSection (e ▸ h.pull f) i := by aesop
```

## `IsSectionLift.comp`

> Lifts compose: if Φ: H⁰(L) → H⁰(L') is pull-back along f followed by an isomorphism f^*L ≅
> L', and Θ: H⁰(L') → H⁰(L'') likewise along g, then Θ∘Φ is such a map along f∘g: X'' → X.

**Lemma**

For any parameter $X''$, $\mu$, $L''$, $g$, $\Theta$, if $\mathord{@}\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, R'', \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, X'', \mathord{\text{\_}}, \mu, L'', \mathord{\text{\_}}, g, \Theta\right)$ holds and $\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Phi\right)$ holds, then $\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, g \gg f, \Theta \circ \Phi\right)$ holds.

$$
\begin{gathered}
\forall\, X'', \mu, L'', g, \Theta, \\
\mathord{@}\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, R'', \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, X'', \mathord{\text{\_}}, \mu, L'', \mathord{\text{\_}}, g, \Theta\right)\;\Longrightarrow \\
\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Phi\right)\;\Longrightarrow \\
\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, g \gg f, \Theta \circ \Phi\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma IsSectionLift.comp {X'' μ L'' g Θ} : @IsSectionLift _ R'' _ _ _ X'' _ μ L'' _ g Θ →
  IsSectionLift _ L f Φ → IsSectionLift _ L (g ≫ f) (Θ ∘ Φ)
```

## `IsSectionLift.exists_eq_smul`

**Lemma**

For any parameter $\Psi$, parameter of type $\mathord{\text{HasConstFunctions}}\left(\mathord{\text{X'.hom}}\right)$ $\mathord{\text{hX}}$, assuming an instance of $\mathord{\text{AddObj}}\left(X'\right)$ is available, if $\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Phi\right)$ holds and $\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Psi\right)$ holds, then There exists parameter of type $R'$ $c$ such that For any parameter $s$, $\Phi\left(s\right)$ equals $c \cdot \Psi\left(s\right)$.

$$
\begin{gathered}
\forall\, \Psi,\; \left[\mathord{\text{AddObj}}\left(X'\right)\right],\; \mathord{\text{hX}} : \mathord{\text{HasConstFunctions}}\left(\mathord{\text{X'.hom}}\right), \\
\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Phi\right)\;\Longrightarrow \\
\mathord{\text{IsSectionLift}}\left(\mathord{\text{\_}}, L, f, \Psi\right)\;\Longrightarrow \\
\exists\, c : R',\quad \forall\, s,\quad \Phi\left(s\right) = c \cdot \Psi\left(s\right)
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma IsSectionLift.exists_eq_smul {Ψ} [AddObj X'] (hX : HasConstFunctions X'.hom) : IsSectionLift _
  L f Φ → IsSectionLift _ L f Ψ → ∃ c : R', ∀ s, Φ s = c • Ψ s
```

## `IsSectionLift.injective`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 185)**

```lean
lemma IsSectionLift.injective [IsSchemeTheoreticallyDominant f] [QuasiCompact f] :
  IsSectionLift _ L f Φ → Φ.Injective
  | ⟨_, _⟩, _, _, _ => H0_ext (·.ext_of_dominant f · L' (by simp_all [isUnit_iff_exists]; grind))
```

## Lean context

```lean
open CategoryTheory Over AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory AffineSpace
  LineBundle Pic IsFinite MorphismProperty

variable {S : Scheme} {A B T : Over S}

variable [AddObj A] {c : Pic A.left} {S'} (b : S' ⟶ S) {O} [CommRing O] [ModuleObj O A] (h :
  c.ParallelogramLaw) (x y z : T ⟶ A) (m : ℕ)

include h

omit h

variable {R} {A : Over (Spec R)} [IsLocalRing R] [AddObj A] {c : Pic A.left}

omit [AddObj A] in

open PointFn Spec AddMonObj

variable {R : _} {R' R''} [CommRing R] [CommRing R'] [CommRing R''] {X X' : Over _} {ι κ} (L' :
  LineBundle X'.left κ) (L : LineBundle _ ι) (f) (Φ : L.H0 R → L'.H0 R') {Y} (F : Y ⟶ X) (h :
  L.IsLinearSystem) {N : LineBundle Y.1 κ}
  (φ : R →+* R') (hf : f ≫ X.hom = X'.hom ≫ map (CommRingCat.ofHom φ)) {M} (e : M = L.pull f)

variable {L' L f Φ}

attribute [local simp] IsFrame IsSection IsRegularOn
```
