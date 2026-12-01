# Mathematical notes on `TangentCoords.lean`

Source file `src/Lib/Shimura/AbelianScheme/TangentCoords.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Lie algebra via étale charts and square-zero extensions; action matrices; signature
> condition.

## `exists_isAffineOpen_landsIn`

**Lemma**

For any parameter of type $\mathord{\text{Spec}}\left(B\right) \longrightarrow X$ $t$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(B\right)$ is available, There exists parameter $V$ such that $\mathord{\text{IsAffineOpen}}\left(V\right)$ holds and $\mathord{\text{LandsIn}}\left(t, V\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsLocalRing}}\left(B\right)\right],\; t : \mathord{\text{Spec}}\left(B\right) \longrightarrow X, \\
\exists\, V,\quad \mathord{\text{IsAffineOpen}}\left(V\right) \land \mathord{\text{LandsIn}}\left(t, V\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma exists_isAffineOpen_landsIn [IsLocalRing B] (t : Spec B ⟶ X) : ∃ V, IsAffineOpen V ∧
  LandsIn t V
```

## `IsSqZeroExt`

> The ring homomorphism ψ is surjective and its kernel has square zero.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 25)**

```lean
class IsSqZeroExt where surjective_and_mul_eq_zero : (⇑ψ).Surjective ∧ ∀ a b, ψ a = 0 → ψ b = 0 →
  a * b = 0
```

## `IsInfinitesimal`

> For ψ : C → C', the C-point y of the group scheme A becomes 0 in A(C').

**Definition of the proposition**

$\left(\mathord{\text{homMk}}\left(\mathord{\text{\_}}\right) : \mathord{\text{mk}}\left(\mathord{\text{map}}\left(\psi\right) \gg t\right) \longrightarrow \mathord{\text{\_}}\right) \gg y$ equals $0$.

$$
\left(\mathord{\text{homMk}}\left(\mathord{\text{\_}}\right) : \mathord{\text{mk}}\left(\mathord{\text{map}}\left(\psi\right) \gg t\right) \longrightarrow \mathord{\text{\_}}\right) \gg y = 0
$$

**Lean declaration (line 29)**

```lean
def IsInfinitesimal := (homMk _ : mk (map ψ ≫ t) ⟶ _) ≫ y = 0
```

## `tangentCoords`

> For a C-point y of A, the vector of differences z_i(y) − z_i(0) in C of the values of the
> functions z_i at y and at the zero point.

**Definition**

Given parameter $i$, define $\mathord{\text{tangentCoords}}\left(i\right)$ as $\mathord{\text{PointFn.ofSection}}\left(z\left(i\right), C, \mathord{\text{y.1}}\right) - \mathord{\text{PointFn.ofSection}}\left(z\left(i\right), C, \left(0 : \mathord{\text{mk}}\left(t\right) \longrightarrow A\right).1\right)$.

$$
\mathord{\text{tangentCoords}}\left(i\right) = \mathord{\text{PointFn.ofSection}}\left(z\left(i\right), C, \mathord{\text{y.1}}\right) - \mathord{\text{PointFn.ofSection}}\left(z\left(i\right), C, \left(0 : \mathord{\text{mk}}\left(t\right) \longrightarrow A\right).1\right)
$$

**Lean declaration (line 33)**

```lean
def tangentCoords i := PointFn.ofSection (z i) C y.1 - PointFn.ofSection (z i) C (0 : mk t ⟶ A).1
```

## `IsEtaleChart`

> The z_i are regular on V and étale coordinates for f: along square-zero extensions C → C',
> points in V lift uniquely over S with any prescribed lifts of the values z_i.

**Definition of the proposition**

For any parameter $V$, parameter of type $\iota \to \Gamma\left(\left(X, V\right)\right)$ $z$, For any parameter $C$, $D$, $\psi$, parameter $t$, parameter $x$, $l$, assuming an instance of $\mathord{@}\mathord{\text{IsSqZeroExt}}\left(C, D, \psi\right)$ is available, if $\mathord{\text{LandsIn}}\left(x, V\right)$ holds and $x \gg f$ equals $\mathord{\text{map}}\left(\psi\right) \gg t$ and $\psi \circ l$ equals $\left(\mathord{\text{PointFn.ofSection}}\left(\mathord{\cdot}, \mathord{\text{\_}}, x\right)\right) \circ z$, then There is a unique parameter of type $\mathord{\text{mk}}\left(t\right) \longrightarrow \mathord{\text{mk}}\left(f\right)$ $y$ such that $\mathord{\text{map}}\left(\psi\right) \gg \mathord{\text{y.1}}$ equals $x$ and $\left(\mathord{\text{PointFn.ofSection}}\left(\mathord{\cdot}, C, \mathord{\text{y.1}}\right)\right) \circ z$ equals $l$.

$$
\begin{gathered}
\forall\, V,\; z : \iota \to \Gamma\left(\left(X, V\right)\right), \\
\forall\, C, D, \psi,\; \left[\mathord{@}\mathord{\text{IsSqZeroExt}}\left(C, D, \psi\right)\right],\; t,\; x, l, \\
\mathord{\text{LandsIn}}\left(x, V\right)\;\Longrightarrow \\
x \gg f = \mathord{\text{map}}\left(\psi\right) \gg t\;\Longrightarrow \\
\psi \circ l = \left(\mathord{\text{PointFn.ofSection}}\left(\mathord{\cdot}, \mathord{\text{\_}}, x\right)\right) \circ z\;\Longrightarrow \\
\exists!\, y : \mathord{\text{mk}}\left(t\right) \longrightarrow \mathord{\text{mk}}\left(f\right),\quad \mathord{\text{map}}\left(\psi\right) \gg \mathord{\text{y.1}} = x \land \left(\mathord{\text{PointFn.ofSection}}\left(\mathord{\cdot}, C, \mathord{\text{y.1}}\right)\right) \circ z = l
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
def IsEtaleChart V (z : ι → Γ(X, V)) := ∀ ⦃C D ψ⦄ [@IsSqZeroExt C D ψ] ⦃t⦄ x l, LandsIn x V →
  x ≫ f = map ψ ≫ t → ψ ∘ l = (PointFn.ofSection · _ x) ∘ z → ∃! y : mk t ⟶ mk f, map ψ ≫ y.1 = x ∧
  (PointFn.ofSection · C y.1) ∘ z = l
```

## `sqZeroReduction`

**Abbreviation**

define $\mathord{\text{sqZeroReduction}}$ as $\mathord{\text{specMap}}\left(\mathord{\text{fstHom}}\left(R, R, M\right).1\right)$.

$$
\mathord{\text{sqZeroReduction}} = \mathord{\text{specMap}}\left(\mathord{\text{fstHom}}\left(R, R, M\right).1\right)
$$

**Lean declaration (line 42)**

```lean
abbrev sqZeroReduction := specMap (fstHom R R M).1
```

## `isSqZeroExt_fstHom`

**Typeclass instance**

provide an instance of $\mathord{\text{IsSqZeroExt}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{fstHom}}\left(R, R, M\right).1\right)\right)$.

$$
\mathord{\text{IsSqZeroExt}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{fstHom}}\left(R, R, M\right).1\right)\right)
$$

**Lean declaration (line 44)**

```lean
instance isSqZeroExt_fstHom : IsSqZeroExt (ofHom (fstHom R R M).1)
```

## `IsLieChart`

> The functions z are coordinates at 0 over s where O acts by matrices m.

**Definition of the proposition**

For any parameter $s$, $V$, $z$, parameter of type $O \to \mathord{\text{Matrix}}\left(\iota, \iota, B\right)$ $m$, assuming $\iota$ is a finite type, $\mathord{\text{IsEtaleChart}}\left(\mathord{\text{A.hom}}, V, z\right)$ holds and (For any parameter $C$, $\varphi$, $t$, if $\mathord{\text{map}}\left(\varphi\right) \gg s$ equals $t$, then $\mathord{\text{LandsIn}}\left(\left(0 : \mathord{\text{mk}}\left(t\right) \longrightarrow A\right).\mathord{\text{left}}, V\right)$ holds and (For any parameter $D$, $\psi$, parameter of type $\mathord{\text{mk}}\left(t\right) \longrightarrow A$ $y$, assuming an instance of $\mathord{@}\mathord{\text{IsSqZeroExt}}\left(C, D, \psi\right)$ is available, if $\mathord{\text{IsInfinitesimal}}\left(\psi, y\right)$ holds, then (For any parameter $a$, $\mathord{\text{tangentCoords}}\left(z, a \cdot y\right)$ equals $m\left(a\right).\mathord{\text{map}}\left(\varphi\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{tangentCoords}}, z, y\right)$) and (For any parameter $x$, if $\mathord{\text{IsInfinitesimal}}\left(\psi, x\right)$ holds, then $\mathord{\text{tangentCoords}}\left(z, y + x\right)$ equals $\mathord{\text{tangentCoords}}\left(z, y\right) + \mathord{\text{tangentCoords}}\left(z, x\right)$))).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; s, V, z,\; m : O \to \mathord{\text{Matrix}}\left(\iota, \iota, B\right), \\
\mathord{\text{IsEtaleChart}}\left(\mathord{\text{A.hom}}, V, z\right) \land \left(\forall\, C, \varphi, t,\quad \mathord{\text{map}}\left(\varphi\right) \gg s = t \Longrightarrow \mathord{\text{LandsIn}}\left(\left(0 : \mathord{\text{mk}}\left(t\right) \longrightarrow A\right).\mathord{\text{left}}, V\right) \land \left(\forall\, D, \psi,\;\left[\mathord{@}\mathord{\text{IsSqZeroExt}}\left(C, D, \psi\right)\right],\;y : \mathord{\text{mk}}\left(t\right) \longrightarrow A,\quad \mathord{\text{IsInfinitesimal}}\left(\psi, y\right) \Longrightarrow \left(\forall\, a,\quad \mathord{\text{tangentCoords}}\left(z, a \cdot y\right) = m\left(a\right).\mathord{\text{map}}\left(\varphi\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{tangentCoords}}, z, y\right)\right) \land \left(\forall\, x,\quad \mathord{\text{IsInfinitesimal}}\left(\psi, x\right) \Longrightarrow \mathord{\text{tangentCoords}}\left(z, y + x\right) = \mathord{\text{tangentCoords}}\left(z, y\right) + \mathord{\text{tangentCoords}}\left(z, x\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
def IsLieChart [Fintype ι]
    s V z (m : O → Matrix ι ι B) := IsEtaleChart A.hom V z ∧ ∀ ⦃C φ t⦄, map φ ≫ s = t →
  LandsIn (0 : mk t ⟶ A).left V ∧ ∀ ⦃D ψ⦄ [@IsSqZeroExt C D ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
  (∀ a, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y) ∧ ∀ x, IsInfinitesimal ψ x →
  tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x
```

## `HasSignature`

> Some vector X with a unit coordinate has m(a)X = ρ(a)X for all a in O, and m(b) − ρ(b')·1 =
> Xξᵀ for some vector ξ.

**Definition of the proposition**

For any parameter of type $O \mathbin{\text{→+*}} R$ $\rho$, parameter $b$, $b'$, parameter of type $O \to \mathord{\text{Matrix}}\left(\iota, \iota, R\right)$ $m$, assuming $\iota$ is a finite type, There exists parameter $X$, $\xi$, $k$ such that $\mathord{\text{IsUnit}}\left(X\left(k\right)\right)$ holds and ((For any parameter $a$, $m\left(a\right) \cdot \mathord{\text{ᵥ}}\left(X\right)$ equals $\rho\left(a\right) \cdot X$) and $m\left(b\right) - \rho\left(b'\right) \cdot 1$ equals $\mathord{\text{vecMulVec}}\left(X, \xi\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \rho : O \mathbin{\text{→+*}} R,\; b, b',\; m : O \to \mathord{\text{Matrix}}\left(\iota, \iota, R\right), \\
\exists\, X, \xi, k,\quad \mathord{\text{IsUnit}}\left(X\left(k\right)\right) \land \left(\forall\, a,\quad m\left(a\right) \cdot \mathord{\text{ᵥ}}\left(X\right) = \rho\left(a\right) \cdot X\right) \land m\left(b\right) - \rho\left(b'\right) \cdot 1 = \mathord{\text{vecMulVec}}\left(X, \xi\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
def HasSignature [Fintype ι] (ρ : O →+* R) b b' (m : O → Matrix ι ι R) := ∃ X ξ k,
  IsUnit (X k) ∧ (∀ a, m a *ᵥ X = ρ a • X) ∧ m b - ρ b' • 1 = vecMulVec X ξ
```

## `IsSqZeroExt.surjective`

**Lemma**

For any parameter of type $\mathord{\text{IsSqZeroExt}}\left(\psi\right)$ $h$, $\mathord{\text{Surjective}}\left(\mathord{\text{map}}\left(\psi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSqZeroExt}}\left(\psi\right), \\
\mathord{\text{Surjective}}\left(\mathord{\text{map}}\left(\psi\right)\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma IsSqZeroExt.surjective (h : IsSqZeroExt ψ) : Surjective (map ψ)
```

## `IsSqZeroExt.landsIn_of_comp`

**Lemma**

For any parameter of type $\mathord{\text{IsSqZeroExt}}\left(\psi\right)$ $h$, parameter $y$, $V$, if $\mathord{@}\mathord{\text{LandsIn}}\left(X, \mathord{\text{\_}}, \mathord{\text{map}}\left(\psi\right) \gg y, V\right)$ holds, then $\mathord{\text{LandsIn}}\left(y, V\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSqZeroExt}}\left(\psi\right),\; y, V, \\
\mathord{@}\mathord{\text{LandsIn}}\left(X, \mathord{\text{\_}}, \mathord{\text{map}}\left(\psi\right) \gg y, V\right)\;\Longrightarrow \\
\mathord{\text{LandsIn}}\left(y, V\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma IsSqZeroExt.landsIn_of_comp (h : IsSqZeroExt ψ) {y V} : @LandsIn X _ (map ψ ≫ y) V →
  LandsIn y V
```

## `exists_isEtaleChart`

> If f : X → S is smooth of relative dimension d, every point x of X has an open neighbourhood
> V on which some d functions are étale coordinates for f.

**Lemma**

For any parameter $x$, parameter $d$, parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(d, f\right)$ $H$, There exists parameter $V$ such that There exists parameter of type $\mathord{\text{Fin}}\left(d\right) \to \mathord{\text{\_}}$ $z$ such that $x$ belongs to $V$ and $\mathord{\text{IsEtaleChart}}\left(f, V, z\right)$ holds.

$$
\begin{gathered}
\forall\, x,\; d,\; H : \mathord{\text{SmoothOfRelativeDimension}}\left(d, f\right), \\
\exists\, V,\quad \exists\, z : \mathord{\text{Fin}}\left(d\right) \to \mathord{\text{\_}},\quad x \in V \land \mathord{\text{IsEtaleChart}}\left(f, V, z\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma exists_isEtaleChart x {d} (H : SmoothOfRelativeDimension d f) : ∃ V, ∃ z : Fin d → _, x ∈ V ∧
    IsEtaleChart f V z
```

## `tangentCoords_zero`

**Lemma**

$\mathord{\text{tangentCoords}}\left(z, \left(0 : \mathord{\text{mk}}\left(t\right) \longrightarrow A\right)\right)$ equals $0$.

$$
\mathord{\text{tangentCoords}}\left(z, \left(0 : \mathord{\text{mk}}\left(t\right) \longrightarrow A\right)\right) = 0
$$

**Lean declaration (line 91)**

```lean
@[simp] lemma tangentCoords_zero : tangentCoords z (0 : mk t ⟶ A) = 0
```

## `HasSignature.of_points`

> Let σ_n : B → D be ring maps with jointly trivial kernel such that the rank-one condition
> `HasSignature` holds after each σ_n. Then it holds after every φ : B → C with C local and
> φ(ρ(b) − ρ(b')) a unit.

**Lemma**

For any parameter of type $O \mathbin{\text{→+*}} B$ $\rho$, parameter $b$, $b'$, $N$, parameter of type $O \to \mathord{\text{Matrix}}\left(\iota, \iota, B\right)$ $m$, parameter of type $N \to \left(B \longrightarrow D\right)$ $\sigma$, parameter of type $\forall\, n,\quad \mathord{\text{HasSignature}}\left(\sigma\left(n\right).\mathord{\text{hom.comp}}\left(\rho\right), b, b', \left(m\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\sigma\left(n\right)\right)\right)\right)$ $H$, parameter of type $B \longrightarrow C$ $\varphi$, parameter of type $\mathord{\text{IsUnit}}\left(\varphi\left(\rho\left(b\right) - \rho\left(b'\right)\right)\right)$ $u$, assuming $\iota$ is a finite type and For any parameter $r$, if (For any parameter $n$, $\sigma\left(n, r\right)$ equals $0$), then $r$ equals $0$ (denoted by $h$) and an instance of $\mathord{\text{IsLocalRing}}\left(C\right)$ is available, $\mathord{\text{HasSignature}}\left(\mathord{\text{φ.hom.comp}}\left(\rho\right), b, b', \left(m\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \rho : O \mathbin{\text{→+*}} B,\; b, b', N,\; m : O \to \mathord{\text{Matrix}}\left(\iota, \iota, B\right),\; \sigma : N \to \left(B \longrightarrow D\right),\; h : \forall\, r,\quad \left(\forall\, n,\quad \sigma\left(n, r\right) = 0\right) \Longrightarrow r = 0,\; H : \forall\, n,\quad \mathord{\text{HasSignature}}\left(\sigma\left(n\right).\mathord{\text{hom.comp}}\left(\rho\right), b, b', \left(m\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\sigma\left(n\right)\right)\right)\right),\; \varphi : B \longrightarrow C,\; \left[\mathord{\text{IsLocalRing}}\left(C\right)\right],\; u : \mathord{\text{IsUnit}}\left(\varphi\left(\rho\left(b\right) - \rho\left(b'\right)\right)\right), \\
\mathord{\text{HasSignature}}\left(\mathord{\text{φ.hom.comp}}\left(\rho\right), b, b', \left(m\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma HasSignature.of_points [Fintype ι]
    {ρ : O →+* B} {b b' N} {m : O → Matrix ι ι B} {σ : N → (B ⟶ D)} (h :
  ∀ r, (∀ n, σ n r = 0) → r = 0) (H : ∀ n, HasSignature ((σ n).hom.comp ρ) b b' (m · |>.map (σ n)))
  (φ : B ⟶ C) [IsLocalRing C] (u : IsUnit (φ (ρ b - ρ b'))) :
  HasSignature (φ.hom.comp ρ) b b' (m · |>.map φ)
```

## `IsInfinitesimal.smul`

**Lemma**

For any parameter of type $O$ $c$, $\mathord{\text{IsInfinitesimal}}\left(\psi, c \cdot y\right)$ holds.

$$
\begin{gathered}
\forall\, c : O, \\
\mathord{\text{IsInfinitesimal}}\left(\psi, c \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma IsInfinitesimal.smul (c : O) : IsInfinitesimal ψ (c • y)
```

## `IsInfinitesimal.precomp`

**Lemma**

For any parameter of type $D \longrightarrow B$ $\varphi$, parameter $\kappa$, assuming $\chi \gg \varphi$ equals $\psi \gg \kappa$ (denoted by $w$), $\mathord{\text{IsInfinitesimal}}\left(\varphi, a \gg y\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi : D \longrightarrow B,\; \kappa,\; w : \chi \gg \varphi = \psi \gg \kappa, \\
\mathord{\text{IsInfinitesimal}}\left(\varphi, a \gg y\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma IsInfinitesimal.precomp {φ : D ⟶ B} κ (w : χ ≫ φ = ψ ≫ κ) : IsInfinitesimal φ (a ≫ y)
```

## `existsUnique_tangentCoords_eq`

**Lemma**

For any parameter of type $\mathord{\text{IsSqZeroExt}}\left(\psi\right)$ $h$, parameter $l$, assuming For any parameter $k$, $\psi\left(l\left(k\right)\right)$ equals $0$ (denoted by $e$), There is a unique parameter of type $\mathord{\text{mk}}\left(t\right) \longrightarrow A$ $y$ such that $\mathord{\text{IsInfinitesimal}}\left(\psi, y\right)$ holds and $\mathord{\text{tangentCoords}}\left(z, y\right)$ equals $l$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSqZeroExt}}\left(\psi\right),\; l,\; e : \forall\, k,\quad \psi\left(l\left(k\right)\right) = 0, \\
\exists!\, y : \mathord{\text{mk}}\left(t\right) \longrightarrow A,\quad \mathord{\text{IsInfinitesimal}}\left(\psi, y\right) \land \mathord{\text{tangentCoords}}\left(z, y\right) = l
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma existsUnique_tangentCoords_eq (h : IsSqZeroExt ψ) l (e : ∀ k, ψ (l k) = 0) : ∃! y : mk t ⟶ A,
  IsInfinitesimal ψ y ∧ tangentCoords z y = l
```

## `tangentCoords_comp`

**Lemma**

$\mathord{\text{tangentCoords}}\left(z, a \gg y\right)$ equals $\chi \circ \mathord{\text{tangentCoords}}\left(z, y\right)$.

$$
\mathord{\text{tangentCoords}}\left(z, a \gg y\right) = \chi \circ \mathord{\text{tangentCoords}}\left(z, y\right)
$$

**Lean declaration (line 134)**

```lean
lemma tangentCoords_comp : tangentCoords z (a ≫ y) =
  χ ∘ tangentCoords z y
```

## `map_tangentCoords_eq_zero`

**Lemma**

For any parameter $k$, $\psi\left(\mathord{\text{tangentCoords}}\left(z, y, k\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, k, \\
\psi\left(\mathord{\text{tangentCoords}}\left(z, y, k\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma map_tangentCoords_eq_zero k : ψ (tangentCoords z y k) = 0
```

## `eq_zero_of_tangentCoords`

**Lemma**

if $\mathord{\text{tangentCoords}}\left(z, y\right)$ equals $0$, then $y$ equals $0$.

$$
\begin{gathered}
\mathord{\text{tangentCoords}}\left(z, y\right) = 0\;\Longrightarrow \\
y = 0
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma eq_zero_of_tangentCoords : tangentCoords z y = 0 → y = 0
```

## `exists_isLieChart`

> Coordinates at 0 exist (Taylor's formula to first order, in two variables).

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{A.hom}}\right)$ $\mathord{\text{hd}}$, parameter $s$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(B\right)$ is available, There exists parameter $V$, $z$ such that There exists parameter of type $O \to \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(g\right), \mathord{\text{\_}}, B\right)$ $m$ such that For any parameter $C$, $t$, parameter of type $B \longrightarrow C$ $\varphi$, if $\mathord{\text{map}}\left(\varphi\right) \gg s$ equals $t$, then $\mathord{\text{IsLieChart}}\left(A, t, V, z, \left(m\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g,\; \mathord{\text{hd}} : \mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{A.hom}}\right),\; \left[\mathord{\text{IsLocalRing}}\left(B\right)\right],\; s, \\
\exists\, V, z,\quad \exists\, m : O \to \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(g\right), \mathord{\text{\_}}, B\right),\quad \forall\, C, t,\;\varphi : B \longrightarrow C,\quad \mathord{\text{map}}\left(\varphi\right) \gg s = t \Longrightarrow \mathord{\text{IsLieChart}}\left(A, t, V, z, \left(m\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\varphi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma exists_isLieChart {g} (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B] s : ∃ V z,
  ∃ m : O → Matrix (Fin g) _ B, ∀ {C t} {φ : B ⟶ C}, map φ ≫ s = t → IsLieChart A t V z (m · |>.map
  φ)
```

## `IsInfinitesimal.nsmul_injective_and_eq_zero`

> Let A → S be smooth of constant relative dimension, Spec C → S factor through a local ring,
> y ∈ A(C) vanish modulo a square-zero ideal, m ∈ ℕ. If m is invertible in C, my = 0 forces y
> = 0; if m = 0 in C, my = 0.

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{A.hom}}\right)$ $\mathord{\text{hd}}$, parameter of type $\mathord{\text{mk}}\left(t\right) \longrightarrow \mathord{\text{mk}}\left(s\right)$ $a$, natural number $m$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(B\right)$ is available, (if $\mathord{\text{IsUnit}}\left(\left(m : C\right)\right)$ holds and $m \cdot y$ equals $0$, then $y$ equals $0$) and (if $\left(m : C\right)$ equals $0$, then $m \cdot y$ equals $0$).

$$
\begin{gathered}
\forall\, g,\; \mathord{\text{hd}} : \mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{A.hom}}\right),\; \left[\mathord{\text{IsLocalRing}}\left(B\right)\right],\; a : \mathord{\text{mk}}\left(t\right) \longrightarrow \mathord{\text{mk}}\left(s\right),\; m\in \mathbb{N}, \\
\left(\mathord{\text{IsUnit}}\left(\left(m : C\right)\right) \Longrightarrow m \cdot y = 0 \Longrightarrow y = 0\right) \land \left(\left(m : C\right) = 0 \Longrightarrow m \cdot y = 0\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma IsInfinitesimal.nsmul_injective_and_eq_zero {g} (hd :
  SmoothOfRelativeDimension g A.hom) [IsLocalRing B] (a : mk t ⟶ mk s)
  (m : ℕ) : (IsUnit (m : C) → m • y = 0 → y = 0) ∧ ((m : C) = 0 → m • y = 0)
```

## Lean context

```lean
noncomputable section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat Spec Over Matrix IsLocalRing

variable {S X : Scheme} {A : Over S} {ι O R M : Type} {B C C' D : CommRingCat} {V} (f : X ⟶ S)
  [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} (ψ : C ⟶ C') (z : ι → Γ(A.1, V)) (y : .mk t ⟶ A)
  [CommRing O] [ModuleObj O A] [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ
  M] [IsCentralScalar R M]

variable (R M) in

variable (A) in

variable {ψ z f y}

attribute [local simp] dotProduct funext_iff sq

open MvPolynomial Algebra FormallySmooth FormallyUnramified RingHom in

variable (hz : IsEtaleChart A.hom V z) (i : LandsIn (0 : mk t ⟶ A).left V) (hy :
  IsInfinitesimal ψ y) {χ}

include hy

variable {t' : Spec D ⟶ S} (a : mk t' ⟶ mk t) (e : a.left = Spec.map χ) [h : IsSqZeroExt ψ]

include e in

omit [IsSqZeroExt ψ] in

namespace IsEtaleChart

include hz i

omit hy h in

include e in

end IsEtaleChart

omit hy in
```
