# Mathematical notes on `LongGap.lean`

Source file `src/New/Lift/LongGap.lean`

Declarations identified: 35.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Cokernel bounds and vanishing cup products for Kisin modules. Explicit powers of p
> (ℓ in the Selmer bound) and of the
> Eisenstein polynomial kill cokernels of Kisin modules on crystalline extensions, Galois operators
> give divisibility at a known cost, and a walk along Frobenius orbits makes cup products of
> crystalline classes vanish up to powers of ℓ; these tools bound the loss above ℓ in the Selmer
> bound. Zero cokernel for weights of one sign, cup products via Ext, and torsion bounds by Sen
> operators are known. Related work: Čoupek–Gazaki–Marmora, Exactness property of Breuil–Kisin
> functors and Bloch–Kato Selmer groups, 2026; Gao–Liu, Integral Sen theory and integral Hodge
> filtration, 2024; Chang–Diamond, Extensions of rank one (φ,Γ)-modules and crystalline
> representations, 2011.
> 
> Part of: Length bound for crystalline classes with few low weights (see New.Lift.ExponentTheorems).
> 
> This file: Points, strictness, safe pairs and the walk along Frobenius orbits killing cup products.
> Gap step: an explicit power kills cup products absent small negative weights. Long gap lemma: a deep
> point from one coefficient of the E-expansion.

## `Lift.KummerChart.tateLattice`

> The lattice datum O(1), on which Γ acts through the cyclotomic character, with jump set {−1}
> at every letter (`Lift.KummerChart.Letter`, a unit of the field with p^f elements).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 25)**

```lean
noncomputable abbrev Lift.KummerChart.tateLattice {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k :
  KummerChart Γ} O :
  JumpLattice O := ⟨⟨O, actionRep O O χ⟩, fun _ ↦ {-1}, _, .of_cyclotomic_pow 1 (by simp), by simp⟩
```

## `stepBack_zero`

**Lemma**

For any parameter of type $\mathord{\text{Letter}}$ $i$, $\mathord{\text{i.stepBack}}\left(0\right)$ equals $i$.

$$
\begin{gathered}
\forall\, i : \mathord{\text{Letter}}, \\
\mathord{\text{i.stepBack}}\left(0\right) = i
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma stepBack_zero (i : Letter) : i.stepBack 0 = i
```

## `inclKer`

> The inclusion of Y into the extension of C by Y, as an equivariant map of lattice data.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 40)**

```lean
abbrev inclKer : S.Hom S.extLattice := ⟨.inl .., by aesop (add simp extensionRep)⟩
```

## `projTrivLoc`

> The Z_p-linear map from `Lift.KummerChart.JumpLattice.kisinLoc` of the extension of C by Y to
> W(C^♭) ⊗ C induced by the projection onto C.

**Abbreviation**

define $\mathord{\text{projTrivLoc}}$ as $\mathord{\text{S.projTriv.wittMap.restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{S.extLattice.kisinLoc.subtype.restrictScalars}}, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{projTrivLoc}} = \mathord{\text{S.projTriv.wittMap.restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{S.extLattice.kisinLoc.subtype.restrictScalars}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 44)**

```lean
noncomputable abbrev projTrivLoc :=
  S.projTriv.wittMap.restrictScalars ℤ_[p] ∘ₗ S.extLattice.kisinLoc.subtype.restrictScalars _
```

## `deepElements`

> The Z_p-module of x in 𝒩 (`Lift.KummerChart.JumpLattice.kisinLoc`) of the extension that lie
> over a constant at i and are deep for o: gx − x ∈ `Lift.KummerChart.JumpLattice.withExponents` i o
> for g in Γ'.

**Definition**

Given parameter $o$, define $\mathord{\text{deepElements}}\left(o\right)$ as $\mathord{\text{S.constantAt}}\left(i\right).\mathord{\text{range.comap}}\left(\mathord{\text{S.projTrivLoc}}\right) \sqcap \mathord{\text{invariantsMod}}\left(\mathord{\text{S.extLattice.withExponents}}\left(i, o\right)\right).\mathord{\text{comap}}\left(\mathord{\text{S.extLattice.kisinLoc.subtype.restrictScalars}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{deepElements}}\left(o\right) = \mathord{\text{S.constantAt}}\left(i\right).\mathord{\text{range.comap}}\left(\mathord{\text{S.projTrivLoc}}\right) \sqcap \mathord{\text{invariantsMod}}\left(\mathord{\text{S.extLattice.withExponents}}\left(i, o\right)\right).\mathord{\text{comap}}\left(\mathord{\text{S.extLattice.kisinLoc.subtype.restrictScalars}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 50)**

```lean
noncomputable def deepElements o := (S.constantAt i).range.comap S.projTrivLoc ⊓ (invariantsMod
  (S.extLattice.withExponents i o)).comap (S.extLattice.kisinLoc.subtype.restrictScalars _)
```

## `kerWithExponents`

> The A_inf-submodule of elements of W(C^♭) ⊗ Ỹ, Ỹ the extension of S, with exponents o at the
> letter i (`Lift.KummerChart.JumpLattice.withExponents`) that map to 0 in W(C^♭) ⊗ C.

**Definition**

Given parameter $o$, define $\mathord{\text{kerWithExponents}}\left(o\right)$ as $\mathord{\text{S.extLattice.withExponents}}\left(i, o\right) \sqcap \mathord{\text{S.projTriv.wittMap.restrictScalars}}\left(\mathord{\text{\_}}\right).\mathord{\text{ker}}$.

$$
\mathord{\text{kerWithExponents}}\left(o\right) = \mathord{\text{S.extLattice.withExponents}}\left(i, o\right) \sqcap \mathord{\text{S.projTriv.wittMap.restrictScalars}}\left(\mathord{\text{\_}}\right).\mathord{\text{ker}}
$$

**Lean declaration (line 55)**

```lean
noncomputable def kerWithExponents o :=
  S.extLattice.withExponents i o ⊓ (S.projTriv.wittMap.restrictScalars _).ker
```

## `Reaches`

> The additive endomorphism A of 𝒩 has cost e: for all i, o and x in
> `Lift.KummerChart.PairingSide.deepElements` i o, Ax − p^e x lies in
> `Lift.KummerChart.PairingSide.kerWithExponents` i o.

**Definition of the proposition**

For any natural number $e$, parameter of type $\mathord{\text{S.extLattice.kisinLoc}} \mathbin{\text{→+}} \mathord{\text{S.extLattice.kisinLoc}}$ $A$, For any parameter $i$, $o$, $x$, if $x$ belongs to $\mathord{\text{S.deepElements}}\left(i, o\right)$, then $A\left(x\right) - p^{e} \cdot x$ belongs to $\mathord{\text{locKisinPart}}\left(\mathord{\text{S.kerWithExponents}}\left(i, o\right)\right)$.

$$
\begin{gathered}
\forall\, e\in \mathbb{N},\; A : \mathord{\text{S.extLattice.kisinLoc}} \mathbin{\text{→+}} \mathord{\text{S.extLattice.kisinLoc}}, \\
\forall\, i, o, x, \\
x \in \mathord{\text{S.deepElements}}\left(i, o\right)\;\Longrightarrow \\
A\left(x\right) - p^{e} \cdot x \in \mathord{\text{locKisinPart}}\left(\mathord{\text{S.kerWithExponents}}\left(i, o\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
def Reaches (e : ℕ) (A : S.extLattice.kisinLoc →+ S.extLattice.kisinLoc) := ∀ ⦃i o x⦄,
  x ∈ S.deepElements i o → A x - p ^ e • x ∈ locKisinPart (S.kerWithExponents i o)
```

## `SidePairing`

> The type of pairings (`Lift.Pairing`) between the lattices Y and Y' of the sides S and S'.

**Abbreviation**

define $\mathord{\text{SidePairing}}$ as $\mathord{\text{Pairing}}\left(\mathord{\text{S.toGalLattice}}, \mathord{\text{S'.toGalLattice}}\right)$.

$$
\mathord{\text{SidePairing}} = \mathord{\text{Pairing}}\left(\mathord{\text{S.toGalLattice}}, \mathord{\text{S'.toGalLattice}}\right)
$$

**Lean declaration (line 65)**

```lean
abbrev SidePairing := Pairing S.toGalLattice S'.toGalLattice
```

## `pointsOver`

> x lies in `Lift.KummerChart.JumpLattice.kisinLoc` of the extension, maps to p^e times the
> letter-i part of 1⊗c, has exponents o, and all gx − x (g ∈ Γ') have exponents o'.

**Definition**

define $\mathord{\text{pointsOver}}$ as $\left\{ x \in \mathord{\text{S.extLattice.kisinLoc}} \;\middle|\; \mathord{\text{S.projTriv.wittMap}}\left(x\right) = p^{e} \cdot \mathord{\text{S.constantAt}}\left(i', c'\right) \land x \in \mathord{\text{S.extLattice.withExponents}}\left(i', \mathord{\text{o₁}}\right) \land x \in \mathord{\text{invariantsMod}}\left(\mathord{\text{S.extLattice.withExponents}}\left(i', o'\right)\right) \right\}$.

$$
\mathord{\text{pointsOver}} = \left\{ x \in \mathord{\text{S.extLattice.kisinLoc}} \;\middle|\; \mathord{\text{S.projTriv.wittMap}}\left(x\right) = p^{e} \cdot \mathord{\text{S.constantAt}}\left(i', c'\right) \land x \in \mathord{\text{S.extLattice.withExponents}}\left(i', \mathord{\text{o₁}}\right) \land x \in \mathord{\text{invariantsMod}}\left(\mathord{\text{S.extLattice.withExponents}}\left(i', o'\right)\right) \right\}
$$

**Lean declaration (line 69)**

```lean
def pointsOver := {x ∈ S.extLattice.kisinLoc | S.projTriv.wittMap x = p ^ e • S.constantAt i' c' ∧
  x ∈ S.extLattice.withExponents i' o₁ ∧ x ∈ invariantsMod (S.extLattice.withExponents i' o')}
```

## `HasDeepPoint`

> Condition on S at letter i: a point over p^e c, exponents o(i), depth d, with z + d +
> min(−v, o') > 0 on all lines; a cut σ^{−r}i; if Q, o(i) ≥ `Lift.KummerChart.stdExponent` l and φ^r z
> + d + min(o', φ^l o') > 0.

**Definition of the proposition**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{Prop}}$ $\mathord{\text{cut}}$, parameter $l$, parameter of type $\mathord{\text{\_}} \to \mathbb{N} \to \mathbb{Z} \to \mathbb{Z}$ $o$, $o'$, $z$, proposition $Q$, There exists parameter $d$, $r$ such that $\mathord{\text{S.pointsOver}}\left(c', i', e, o\left(i'\right), d\right).\mathord{\text{Nonempty}}$ holds and ($\mathord{\text{cut}}\left(\mathord{\text{i'.stepBack}}\left(r\right)\right)$ holds and (For any parameter $a$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(\mathord{\text{i'.stepBack}}\left(a\right)\right)$, then For any parameter $v$, if $v$ belongs to $\mathord{\text{S'.U}}\left(\mathord{\text{i'.stepBack}}\left(a\right)\right)$, then $-z\left(i', a, -u - v - 1\right) - d\left(a, u\right)$ is less than $\mathord{\text{min}}\left(-v, o'\left(i', a, v\right)\right)$ and (if $Q$ holds, then $\mathord{\text{stdExponent}}\left(l, a, u\right)$ is less than or equal to $o\left(i', a, u\right)$ and $-\mathord{\text{frobExponent}}\left(r, 0, z\left(\mathord{\text{i'.stepBack}}\left(r\right)\right), a, -u - v - 1\right) - d\left(a, u\right)$ is less than $\mathord{\text{min}}\left(o'\left(i', a, v\right), \mathord{\text{frobExponent}}\left(l, 0, o'\left(\mathord{\text{i'.stepBack}}\left(l\right)\right), a, v\right)\right)$))).

$$
\begin{gathered}
\forall\, \mathord{\text{cut}} : \mathord{\text{\_}} \to \mathord{\text{Prop}},\; l,\; o, o', z : \mathord{\text{\_}} \to \mathbb{N} \to \mathbb{Z} \to \mathbb{Z},\; Q : \mathord{\text{Prop}}, \\
\exists\, d, r,\quad \mathord{\text{S.pointsOver}}\left(c', i', e, o\left(i'\right), d\right).\mathord{\text{Nonempty}} \land \mathord{\text{cut}}\left(\mathord{\text{i'.stepBack}}\left(r\right)\right) \land \left(\forall\, a,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(\mathord{\text{i'.stepBack}}\left(a\right)\right) \Longrightarrow \left(\forall\, v,\quad v \in \mathord{\text{S'.U}}\left(\mathord{\text{i'.stepBack}}\left(a\right)\right) \Longrightarrow -z\left(i', a, -u - v - 1\right) - d\left(a, u\right) < \mathord{\text{min}}\left(-v, o'\left(i', a, v\right)\right) \land \left(Q \Longrightarrow \mathord{\text{stdExponent}}\left(l, a, u\right) \le o\left(i', a, u\right) \land -\mathord{\text{frobExponent}}\left(r, 0, z\left(\mathord{\text{i'.stepBack}}\left(r\right)\right), a, -u - v - 1\right) - d\left(a, u\right) < \mathord{\text{min}}\left(o'\left(i', a, v\right), \mathord{\text{frobExponent}}\left(l, 0, o'\left(\mathord{\text{i'.stepBack}}\left(l\right)\right), a, v\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
def HasDeepPoint (cut : _ → Prop) l (o o' z : _ → ℕ → ℤ → ℤ) (Q : Prop) := ∃ d r,
    (S.pointsOver c' i' e (o i') d).Nonempty ∧ cut (i'.stepBack r) ∧ ∀ a, ∀ u ∈ S.U (i'.stepBack a),
  ∀ v ∈ S'.U (i'.stepBack a), -z i' a (-u - v - 1) - d a u < min (-v) (o' i' a v) ∧
  (Q → stdExponent l a u ≤ o i' a u ∧ -frobExponent r 0 (z (i'.stepBack r)) a (-u - v - 1) - d a u <
  min (o' i' a v) (frobExponent l 0 (o' (i'.stepBack l)) a v))
```

## `wittFst_inclKer`

**Lemma**

For any parameter $y$, $\mathord{\text{wittFst}}\left(\mathord{\text{\_}}, \mathord{\text{S.inclKer.wittMap}}\left(y\right)\right)$ equals $y$ and $\mathord{\text{S.projTriv.wittMap}}\left(\mathord{\text{S.inclKer.wittMap}}\left(y\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{wittFst}}\left(\mathord{\text{\_}}, \mathord{\text{S.inclKer.wittMap}}\left(y\right)\right) = y \land \mathord{\text{S.projTriv.wittMap}}\left(\mathord{\text{S.inclKer.wittMap}}\left(y\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
@[simp] lemma wittFst_inclKer : ∀ y, wittFst _ (S.inclKer.wittMap y) = y ∧
  S.projTriv.wittMap (S.inclKer.wittMap y) = 0
```

## `isSafe_sum`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $u$, $v$, parameter of type $\forall\, i,\quad \mathord{\text{P.IsSafe}}\left(\kappa, u\left(i\right), v\left(i\right)\right)$ $f$, assuming For any parameter $i$, $u\left(i\right)$ belongs to $\mathord{\text{S.extLattice.letterPart}}\left(i\right)$ and $v\left(i\right)$ belongs to $\mathord{\text{S'.extLattice.letterPart}}\left(i\right)$ (denoted by $h$), $\mathord{\text{P.IsSafe}}\left(\kappa, \sum_{i} u\left(i\right), \sum_{i} v\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, u, v : \mathord{\text{\_}} \to \mathord{\text{\_}},\; h : \forall\, i,\quad u\left(i\right) \in \mathord{\text{S.extLattice.letterPart}}\left(i\right) \land v\left(i\right) \in \mathord{\text{S'.extLattice.letterPart}}\left(i\right),\; f : \forall\, i,\quad \mathord{\text{P.IsSafe}}\left(\kappa, u\left(i\right), v\left(i\right)\right), \\
\mathord{\text{P.IsSafe}}\left(\kappa, \sum_{i} u\left(i\right), \sum_{i} v\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma isSafe_sum {u v : _ → _} (h : ∀ i, u i ∈ S.extLattice.letterPart i ∧
  v i ∈ S'.extLattice.letterPart i)
  (f : ∀ i, P.IsSafe κ (u i) (v i)) : P.IsSafe κ (∑ i, u i) (∑ i, v i)
```

## `exists_extend_form`

> An invariant functional μ on Y with μ(1 ⊗ Y) in a B_dR^+-submodule W of B_dR extends to an
> invariant functional on the extension of C by Y that maps the A_inf-span of the lattice into
> W.

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(\mathord{\text{BdRPlus}}, \mathord{\text{\_}}\right)$ $W$, parameter $\mu$, assuming $\mu$ belongs to $\mathord{\text{S.forms}}$ (denoted by $h$) and For any parameter $t$, $\mu\left(\mathord{\text{.mk}}\left(1, t\right)\right)$ belongs to $W$ (denoted by $m$), There exists parameter $\nu$ such that $\nu$ belongs to $\mathord{\text{S.extLattice.forms}}$ and ($\mathord{\text{S.extLattice.ainfLattice}}$ is less than or equal to $\mathord{\text{W.restrictScalars}}\left(\mathord{\text{\_}}\right).\mathord{\text{comap}}\left(\nu\right)$ and $\nu \circ \mathord{\text{ₗ}}\left(\mathord{\text{S.inclKer.wittMap}}\right)$ equals $\mu$).

$$
\begin{gathered}
\forall\, W : \mathord{\text{Submodule}}\left(\mathord{\text{BdRPlus}}, \mathord{\text{\_}}\right),\; \mu,\; h : \mu \in \mathord{\text{S.forms}},\; m : \forall\, t,\quad \mu\left(\mathord{\text{.mk}}\left(1, t\right)\right) \in W, \\
\exists\, \nu,\quad \nu \in \mathord{\text{S.extLattice.forms}} \land \mathord{\text{S.extLattice.ainfLattice}} \le \mathord{\text{W.restrictScalars}}\left(\mathord{\text{\_}}\right).\mathord{\text{comap}}\left(\nu\right) \land \nu \circ \mathord{\text{ₗ}}\left(\mathord{\text{S.inclKer.wittMap}}\right) = \mu
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma exists_extend_form (W : Submodule BdRPlus _) {μ} (h : μ ∈ S.forms) (m : ∀ t,
  μ (.mk 1 t) ∈ W) : ∃ ν ∈ S.extLattice.forms, S.extLattice.ainfLattice ≤
  (W.restrictScalars _).comap ν ∧ ν ∘ₗ S.inclKer.wittMap = μ
```

## `Reaches.mem_of_stable`

**Lemma**

For any parameter $A$, $P$, $x$, parameter of type $\mathord{\text{S.Reaches}}\left(e, A\right)$ $H$, assuming $\mathord{\text{locKisinPart}}\left(\mathord{\text{S.kerWithExponents}}\left(i, o\right)\right)$ is less than or equal to $P$ (denoted by $l$) and $x$ belongs to $P$ (denoted by $m$) and $x$ belongs to $\mathord{\text{S.deepElements}}\left(i, o\right)$ (denoted by $y$), $A\left(x\right)$ belongs to $P$.

$$
\begin{gathered}
\forall\, A, P, x,\; H : \mathord{\text{S.Reaches}}\left(e, A\right),\; l : \mathord{\text{locKisinPart}}\left(\mathord{\text{S.kerWithExponents}}\left(i, o\right)\right) \le P,\; m : x \in P,\; y : x \in \mathord{\text{S.deepElements}}\left(i, o\right), \\
A\left(x\right) \in P
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma Reaches.mem_of_stable {A P x} (H : S.Reaches e A) (l : locKisinPart (S.kerWithExponents i o) ≤
  P) (m : x ∈ P) (y : x ∈ S.deepElements i o) :
  A x ∈ P
```

## `kerWithExponents_le_deepElements`

**Lemma**

$\mathord{\text{locKisinPart}}\left(\mathord{\text{S.kerWithExponents}}\left(i, o\right)\right)$ is less than or equal to $\mathord{\text{S.deepElements}}\left(i, o\right)$.

$$
\mathord{\text{locKisinPart}}\left(\mathord{\text{S.kerWithExponents}}\left(i, o\right)\right) \le \mathord{\text{S.deepElements}}\left(i, o\right)
$$

**Lean declaration (line 126)**

```lean
lemma kerWithExponents_le_deepElements : locKisinPart (S.kerWithExponents i o) ≤
  S.deepElements i o
```

## `exists_inclKer_eq_of_projTriv_eq_zero`

> Strictness: a vector w of the extension with exponents o at the letter i and image 0 in
> W(C^♭) ⊗ C comes from a vector y of the sublattice with exponents o, and y lies in 𝒩 if w
> does.

**Lemma**

assuming $w$ belongs to $\mathord{\text{S.kerWithExponents}}\left(i, o\right)$ (denoted by $\mathord{\text{hw}}$), There exists parameter $y$ such that $y$ belongs to $\mathord{\text{S.withExponents}}\left(i, o\right)$ and ($\mathord{\text{S.inclKer.wittMap}}\left(y\right)$ equals $w$ and (if $w$ belongs to $\mathord{\text{S.extLattice.kisinLoc}}$, then $y$ belongs to $\mathord{\text{S.kisinLoc}}$)).

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : w \in \mathord{\text{S.kerWithExponents}}\left(i, o\right), \\
\exists\, y,\quad y \in \mathord{\text{S.withExponents}}\left(i, o\right) \land \mathord{\text{S.inclKer.wittMap}}\left(y\right) = w \land \left(w \in \mathord{\text{S.extLattice.kisinLoc}} \Longrightarrow y \in \mathord{\text{S.kisinLoc}}\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma exists_inclKer_eq_of_projTriv_eq_zero (hw : w ∈ S.kerWithExponents i o) : ∃ y ∈
  S.withExponents i o, S.inclKer.wittMap y = w ∧ (w ∈ S.extLattice.kisinLoc → y ∈ S.kisinLoc)
```

## `pointsOver_nonempty_of_killsCokernel`

> If p^κ E^s kills the cokernel at the letter i (`Lift.KummerChart.PairingSide.KillsCokernel`),
> then for each c in C there is a point over p^κ c whose exponents and depth are −u − s at E and −u at
> φ^a E, a ≥ 1.

**Lemma**

For any parameter of type $\mathord{\text{S.KillsCokernel}}\left(i, \kappa, s\right)$ $\mathord{\text{hK}}$, parameter $c$, $\mathord{\text{S.pointsOver}}\left(c, i, \kappa, \mathord{\text{raisedAtE}}\left(-s\right), \mathord{\text{raisedAtE}}\left(-s\right)\right).\mathord{\text{Nonempty}}$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hK}} : \mathord{\text{S.KillsCokernel}}\left(i, \kappa, s\right),\; c, \\
\mathord{\text{S.pointsOver}}\left(c, i, \kappa, \mathord{\text{raisedAtE}}\left(-s\right), \mathord{\text{raisedAtE}}\left(-s\right)\right).\mathord{\text{Nonempty}}
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma pointsOver_nonempty_of_killsCokernel (hK : S.KillsCokernel i κ s) c : (S.pointsOver c i κ
  (raisedAtE (-s)) (raisedAtE (-s))).Nonempty
```

## `exists_reaches_deep`

> For a finite set I of steps (a, n) there is an additive map A on 𝒩, of cost the sum of
> v_p(n) + d + 3a (`cost`, d = `differentExp`) over I, raising depth c to depth c' whenever I
> contains all (a, n) with
> c_a(u) ≤ n < c'_a(u), u an allowed jump.

**Lemma**

There exists parameter $A$ such that $\mathord{\text{S.Reaches}}\left(\sum_{q \in I} \mathord{\text{cost}}\left(\mathord{\text{q.1}}, \mathord{\text{q.2}}\right), A\right)$ holds and (For any parameter $i$, $c$, $x$, if $x$ belongs to $\mathord{\text{S.deepElements}}\left(i, c\right)$, then For any parameter $c'$, if (For any parameter $a$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$, then For any parameter $n$, if $c\left(a, u\right)$ is less than or equal to $n$ and $n$ is less than $c'\left(a, u\right)$, then $\left\langle a, n \right\rangle$ belongs to $I$), then $A\left(x\right)$ belongs to $\mathord{\text{S.deepElements}}\left(i, c'\right)$).

$$
\exists\, A,\quad \mathord{\text{S.Reaches}}\left(\sum_{q \in I} \mathord{\text{cost}}\left(\mathord{\text{q.1}}, \mathord{\text{q.2}}\right), A\right) \land \left(\forall\, i, c, x,\quad x \in \mathord{\text{S.deepElements}}\left(i, c\right) \Longrightarrow \left(\forall\, c',\quad \left(\forall\, a,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow \left(\forall\, n,\quad c\left(a, u\right) \le n \Longrightarrow n < c'\left(a, u\right) \Longrightarrow \left\langle a, n \right\rangle \in I\right)\right) \Longrightarrow A\left(x\right) \in \mathord{\text{S.deepElements}}\left(i, c'\right)\right)\right)
$$

**Lean declaration (line 165)**

```lean
lemma exists_reaches_deep : ∃ A, S.Reaches (∑ q ∈ I, cost q.1 q.2) A ∧ ∀ ⦃i c x⦄, x ∈ S.deepElements
  i c → ∀ c', (∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ n, c a u ≤ n → n < c' a u → ⟨a, n⟩ ∈ I) → A x ∈
  S.deepElements i c'
```

## `pointsOver_nonempty_of_costs`

> A point over p^e c with exponents o₁ and depth o gives a point over p^{e'} c of depth o'
> with exponents `Lift.KummerChart.JumpLattice.improvedExponent`, if I contains all steps from o to o'
> and e' ≥ e + the total cost of I.

**Lemma**

assuming For any parameter $a$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$, then For any parameter $n$, if $o\left(a, u\right)$ is less than or equal to $n$ and $n$ is less than $o'\left(a, u\right)$, then $\left\langle a, n \right\rangle$ belongs to $I$ (denoted by $H$) and $e + \sum_{n \in I} \mathord{\text{cost}}\left(\mathord{\text{n.1}}, \mathord{\text{n.2}}\right)$ is less than or equal to $e'$ (denoted by $\mathord{\text{he}}$), $\mathord{\text{S.pointsOver}}\left(c, i, e', \mathord{\text{improvedExponent}}\left(\mathord{\text{o₁}}, o'\right), o'\right).\mathord{\text{Nonempty}}$ holds.

$$
\begin{gathered}
\forall\, H : \forall\, a,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow \left(\forall\, n,\quad o\left(a, u\right) \le n \Longrightarrow n < o'\left(a, u\right) \Longrightarrow \left\langle a, n \right\rangle \in I\right),\; \mathord{\text{he}} : e + \sum_{n \in I} \mathord{\text{cost}}\left(\mathord{\text{n.1}}, \mathord{\text{n.2}}\right) \le e', \\
\mathord{\text{S.pointsOver}}\left(c, i, e', \mathord{\text{improvedExponent}}\left(\mathord{\text{o₁}}, o'\right), o'\right).\mathord{\text{Nonempty}}
\end{gathered}
$$

**Lean declaration (line 197)**

```lean
lemma pointsOver_nonempty_of_costs (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ n, o a u ≤ n → n < o' a u →
  ⟨a, n⟩ ∈ I) (he : e + ∑ n ∈ I, cost n.1 n.2 ≤ e') :
  (S.pointsOver c i e' (improvedExponent o₁ o') o').Nonempty
```

## `smul_sub_mem_kerWithExponents`

**Lemma**

For any parameter of type $\mathord{\text{galMonoid}}$ $g$, assuming $x$ belongs to $\mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{o₁}}, o\right)$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{k.zTauUnit}}^{-1} \cdot \left(g \cdot x - x\right)$ belongs to $\mathord{\text{S.kerWithExponents}}\left(i, o\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{o₁}}, o\right),\; g : \mathord{\text{galMonoid}}, \\
\mathord{\text{k.zTauUnit}}^{-1} \cdot \left(g \cdot x - x\right) \in \mathord{\text{S.kerWithExponents}}\left(i, o\right)
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma smul_sub_mem_kerWithExponents (hx : x ∈ S.pointsOver c i e o₁ o) (g : galMonoid) :
  k.zTauUnit⁻¹ • (g • x - x) ∈ S.kerWithExponents i o
```

## `sub_mem_kerWithExponents_of_pointsOver`

**Lemma**

assuming $x$ belongs to $\mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{o₁}}, o\right)$ (denoted by $\mathord{\text{hx}}$) and $w$ belongs to $\mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{o₂}}, \mathord{\text{o₃}}\right)$ (denoted by $\mathord{\text{hw}}$), $w - x$ belongs to $\mathord{\text{S.kerWithExponents}}\left(i, \mathord{\text{o₁}} \sqcap \mathord{\text{o₂}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{o₁}}, o\right),\; \mathord{\text{hw}} : w \in \mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{o₂}}, \mathord{\text{o₃}}\right), \\
w - x \in \mathord{\text{S.kerWithExponents}}\left(i, \mathord{\text{o₁}} \sqcap \mathord{\text{o₂}}\right)
\end{gathered}
$$

**Lean declaration (line 213)**

```lean
lemma sub_mem_kerWithExponents_of_pointsOver (hx : x ∈ S.pointsOver c i e o₁ o) (hw :
  w ∈ S.pointsOver c i e o₂ o₃) : w - x ∈ S.kerWithExponents i (o₁ ⊓ o₂)
```

## `phi_pow_smul_mem_pointsOver`

**Lemma**

assuming $w$ belongs to $\mathord{\text{S.pointsOver}}\left(c, \mathord{\text{i.stepBack}}\left(l\right), e, o, o'\right)$ (denoted by $\mathord{\text{hw}}$), $\mathord{\text{FrobGroup.φ}}^{l} \cdot w$ belongs to $\mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{frobExponent}}\left(l, 0, o\right), \mathord{\text{frobExponent}}\left(l, 1, o'\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : w \in \mathord{\text{S.pointsOver}}\left(c, \mathord{\text{i.stepBack}}\left(l\right), e, o, o'\right), \\
\mathord{\text{FrobGroup.φ}}^{l} \cdot w \in \mathord{\text{S.pointsOver}}\left(c, i, e, \mathord{\text{frobExponent}}\left(l, 0, o\right), \mathord{\text{frobExponent}}\left(l, 1, o'\right)\right)
\end{gathered}
$$

**Lean declaration (line 218)**

```lean
lemma phi_pow_smul_mem_pointsOver (hw : w ∈ S.pointsOver c (i.stepBack l) e o o') :
  FrobGroup.φ ^ l • w ∈ S.pointsOver c i e (frobExponent l 0 o) (frobExponent l 1 o')
```

## `wittPairing_constantAt_and_thirdPairing`

**Lemma**

For any parameter $i$, $\mathord{\text{letI}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{letI}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
lemma wittPairing_constantAt_and_thirdPairing
  i : letI B
```

## `SidePairing.isSafe_of_exponents`

> For paired sides let w, y lie over 0 with exponents o, o' at i, and let the third side have
> at σ^{−l}i a point over p^κ with antitone exponents o₂. If o(a,u) + o'(a,u') + [a ≥
> l]·o₂(a−l, −u−u'−1) > 0 for all jumps, then (zτw, y), (w, zτy) are safe for κ
> (`Lift.Pairing.IsSafe`; zτ is the unit `zTauUnit`).

**Lemma**

$\mathord{\text{IsSafe}}\left(P, \kappa, \mathord{\text{zTauUnit}} \cdot w, y\right)$ holds and $\mathord{\text{IsSafe}}\left(P, \kappa, w, \mathord{\text{zTauUnit}} \cdot y\right)$ holds.

$$
\mathord{\text{IsSafe}}\left(P, \kappa, \mathord{\text{zTauUnit}} \cdot w, y\right) \land \mathord{\text{IsSafe}}\left(P, \kappa, w, \mathord{\text{zTauUnit}} \cdot y\right)
$$

**Lean declaration (line 244)**

```lean
lemma SidePairing.isSafe_of_exponents : IsSafe P κ (zTauUnit • w) y ∧
  IsSafe P κ w (zTauUnit • y)
```

## `SidePairing.isSafe_smul_sub`

> Under the hypotheses of `Lift.KummerChart.PairingSide.SidePairing.isSafe_of_exponents` on the
> point of the third side, on y and on o, o': if x is a point of S at i with all gx − x of exponents
> o, then (gx − x, gy) is safe for κ, for every g in Γ'.

**Lemma**

$\mathord{\text{P.IsSafe}}\left(\kappa, g \cdot x - x, g \cdot y\right)$ holds.

$$
\mathord{\text{P.IsSafe}}\left(\kappa, g \cdot x - x, g \cdot y\right)
$$

**Lean declaration (line 265)**

```lean
lemma SidePairing.isSafe_smul_sub : P.IsSafe κ (g • x - x) (g • y)
```

## `SidePairing.scaledCupBounds_of_points_at_cuts`

> The walk. For paired sides, let σ^{−l(i)}i be the nearest cut before i. At each cut let the
> three sides have points over p^e c, p^{e'}c', p^κ, the third with antitone exponents, one
> side leading, with the stated inequalities. Then `Lift.Pairing.ScaledCupBounds` holds for E
> ≥ e + e' + κ.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 273)**

```lean
lemma SidePairing.scaledCupBounds_of_points_at_cuts (cut Q : _ → Prop) (l :
  k.Letter → ℕ) {o o' z z' : _ → _} (hl : ∀ i, IsLeast {a | 0 < a ∧ cut (i.stepBack a)} (l i)) (H :
  ∀ i, cut i → S.HasDeepPoint S' c i e cut (l i) o o' z (Q i) ∧ S'.HasDeepPoint S c' i e' cut (l i)
  o' o z (¬Q i) ∧ (P.thirdSide.pointsOver 1 i κ (z i) (z' i)).Nonempty
  ∧ ∀ a, Antitone (z i a)) {E} (he : e + e' + κ ≤ E := by omega) : P.ScaledCupBounds E c c' := by
  simp only [HasDeepPoint, Set.Nonempty, and_assoc, ← exists_and_right, ← exists_and_left] at H
  choose! v _ r' x' _ r x a s f b t f' K using H
  let d P i := ite ((P ⊓ cut) i) 0 (l i)
  have q i : (∀ P, cut (i.stepBack (d P i))) ∧ d ⊥ i = d ⊤ (k.letterFrob⁻¹ i) + 1 := by
    have z a : (k.letterFrob⁻¹ i).stepBack a = i.stepBack (a + 1) := rfl
    clear * - hl z; simp [d, IsLeast, lowerBounds, -pow_ite] at *
    grind [z (l i - 1), z 0, stepBack_zero]
  let u {L : JumpLattice O} (y : _ → L.Ambient) P := ∑ i,
    FrobGroup.φ ^ d P i • y (i.stepBack (d P i))
  have B i l a h : (Letter.stepBack i l).stepBack (a - l) =
    _ := congr($(pow_mul_pow_sub k.letterFrob h)⁻¹ i)
  replace a P i := phi_pow_smul_mem_pointsOver (a _ ((q i).1 P))
  replace b P i := phi_pow_smul_mem_pointsOver (b _ ((q i).1 P))
  have Y := by simpa [pointsOver, withExponents] using And.intro a b
  have F L y : FrobGroup.φ • @u L y ⊤ = u y ⊥ := by
    rw [smul_sum, ← Equiv.sum_comp k.letterFrob⁻¹]; simp [u, q, pow_succ', mul_smul]
  refine .of_isSafe _ (u x ⊤) (u x Q) (u x' ⊤) he ?_ ?_ ?_ fun g ↦ ⟨fun h ↦ ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓F, u, smul_sum, ← sum_sub_distrib]
  iterate 3 simp [Y, ← smul_sum, constantAt, sum_letterProj]
  all_goals refine isSafe_sum (by simp [sub_mem, gal_smul_mem_letterPart, Y]) fun i ↦ have c :=
      (hl i).1.2
    have G {j} m := P.isSafe_smul_sub (K (.stepBack i j) m) (a Q i)
      (sub_mem_kerWithExponents_of_pointsOver (b ⊤ i) (b ⊥ i))
    have T {j} m U V W H :=
      (P.isSafe_of_exponents (K (.stepBack i j) m) (sub_mem_kerWithExponents_of_pointsOver (a U i)
      (a V i)) (smul_sub_mem_kerWithExponents (b W i) g) H).2; ?_
  apply P.isSafe_smul_sub (K _ ((q i).1 ⊤)) (a ..) ⟨smul_sub_mem_withExponents (b ..).2.2.1
    h, by simpa [inv_smul_eq_iff] using (smul_sub_mem_kerWithExponents (b ⊤ i) h).2⟩
  clear * - B f q; grind
  all_goals by_cases hi : cut i <;> by_cases n : Q i <;> try simp [d, IsSafe, *]; done
  map_tacs [convert T (t i hi) ⊤ Q ⊤ _; apply G (s i hi); apply G c; convert T c Q ⊥ ⊥ _]
  all_goals clear * - f f' B c hi n; simp [d, *] <;> grind
```

## `pointsOver_nonempty_of_noMultipleNear`

> If p divides no nonzero integer within n of 0, ±b, and all steps from depth o to hi occur at
> E in this range, a point over p^κ c with exponents lo gives one over p^{κ+(8n+4)d} c of
> depth hi, exponents `Lift.KummerChart.JumpLattice.improvedExponent`.

**Lemma**

For any parameter $\mathord{\text{lo}}$, $o$, $n$, $b$, parameter of type $\mathord{\text{S.pointsOver}}\left(c, i, \kappa, \mathord{\text{lo}}, o\right).\mathord{\text{Nonempty}}$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{NoMultipleNear}}\left(p, n, b\right)$ $\mathord{\text{hs}}$, parameter $\mathord{\text{hi}}$, assuming For any parameter $a$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$, then For any parameter $y$, if $o\left(a, u\right)$ is less than or equal to $y$ and $y$ is less than $\mathord{\text{hi}}\left(a, u\right)$, then $a$ equals $0$ and $y$ belongs to $\mathord{\text{twoWindows}}\left(n, b\right) \cup \mathord{\text{twoWindows}}\left(n, -b\right)$ (denoted by $H$), $\mathord{\text{S.pointsOver}}\left(c, i, \kappa + \left(8 \cdot n + 4\right) \cdot \mathord{\text{differentExp}}, \mathord{\text{improvedExponent}}\left(\mathord{\text{lo}}, \mathord{\text{hi}}\right), \mathord{\text{hi}}\right).\mathord{\text{Nonempty}}$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{lo}}, o, n, b,\; \mathord{\text{hx}} : \mathord{\text{S.pointsOver}}\left(c, i, \kappa, \mathord{\text{lo}}, o\right).\mathord{\text{Nonempty}},\; \mathord{\text{hs}} : \mathord{\text{NoMultipleNear}}\left(p, n, b\right),\; \mathord{\text{hi}},\; H : \forall\, a,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow \left(\forall\, y,\quad o\left(a, u\right) \le y \Longrightarrow y < \mathord{\text{hi}}\left(a, u\right) \Longrightarrow a = 0 \land y \in \mathord{\text{twoWindows}}\left(n, b\right) \cup \mathord{\text{twoWindows}}\left(n, -b\right)\right), \\
\mathord{\text{S.pointsOver}}\left(c, i, \kappa + \left(8 \cdot n + 4\right) \cdot \mathord{\text{differentExp}}, \mathord{\text{improvedExponent}}\left(\mathord{\text{lo}}, \mathord{\text{hi}}\right), \mathord{\text{hi}}\right).\mathord{\text{Nonempty}}
\end{gathered}
$$

**Lean declaration (line 317)**

```lean
lemma pointsOver_nonempty_of_noMultipleNear {lo o n b} (hx : (S.pointsOver c i κ lo o).Nonempty)
  (hs : NoMultipleNear p n b) hi (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ y, o a u ≤ y → y < hi a u →
  a = 0 ∧ y ∈ twoWindows n b ∪ twoWindows n (-b)) : (S.pointsOver c i (κ + (8 * n + 4) *
  differentExp) (improvedExponent lo hi) hi).Nonempty
```

## `SidePairing.scaledCupBounds_of_killsCokernel`

> Paired sides, jump sets in opposite windows, p^κE^a kills for the three extensions, no non-zero
> multiple of p within 6(a+η+W) of 0, ±b_i. Let the sets miss [−a, 0), or: unramified, p ≥ 5, η ≥ 1,
> second sets in [−η, 0]. Then `Lift.Pairing.ScaledCupBounds` holds with any exponent
> H ≥ 3(κ + (48(a+η+W)+4)d), d = `differentExp`.
> 
> Rank-free exponents for crystalline classes at large weights.

**Lemma**

For any parameter of type $\forall\, i,\quad \mathord{\text{NoMultipleNear}}\left(p, 6 \cdot \left(a + \eta + W\right), b\left(i\right)\right)$ $\mathord{\text{hs}}$, parameter $c$, $c'$, assuming For any parameter $i$, $\mathord{\text{h.thirdSide.KillsCokernel}}\left(i, \kappa, a\right)$ holds and ($\mathord{\text{S.KillsCokernel}}\left(i, \kappa, a\right)$ holds and $\mathord{\text{S'.KillsCokernel}}\left(i, \kappa, a\right)$ holds) (denoted by $\mathord{\text{hK}}$) and For any parameter $i$, $\mathord{\text{IsInJumpWindow}}\left(\eta, -\varepsilon\left(i\right), b\left(i\right), W, \mathord{\text{S.U}}\left(i\right)\right)$ holds and $\mathord{\text{IsInJumpWindow}}\left(\eta, \varepsilon\left(i\right), b\left(i\right), W, \mathord{\text{S'.U}}\left(i\right)\right)$ holds (denoted by $\mathord{\text{hU}}$) and (For any parameter $i$, $u$, if ($u$ belongs to $\mathord{\text{S.U}}\left(i\right)$ or $u$ belongs to $\mathord{\text{S'.U}}\left(i\right)$), then $u$ does not belong to $\mathord{\text{Ico}}\left(-\uparrow a, 0\right)$) or ($\mathord{\text{IsUnramified}}$ holds and ($5$ is less than or equal to $p$ and ($1$ is less than or equal to $\eta$ and (For any parameter $i$, $\mathord{\text{S'.U}}\left(i\right)$ is contained in $\mathord{\text{.Icc}}\left(-\eta, 0\right)$)))) (denoted by $\mathord{\text{h₀}}$) and $3 \cdot \left(\kappa + \left(8 \cdot \left(6 \cdot \left(a + \eta + W\right)\right) + 4\right) \cdot \mathord{\text{differentExp}}\right)$ is less than or equal to $H$ (denoted by $\mathord{\text{hH}}$), $\mathord{\text{h.ScaledCupBounds}}\left(H, c, c'\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hK}} : \forall\, i,\quad \mathord{\text{h.thirdSide.KillsCokernel}}\left(i, \kappa, a\right) \land \mathord{\text{S.KillsCokernel}}\left(i, \kappa, a\right) \land \mathord{\text{S'.KillsCokernel}}\left(i, \kappa, a\right),\; \mathord{\text{hs}} : \forall\, i,\quad \mathord{\text{NoMultipleNear}}\left(p, 6 \cdot \left(a + \eta + W\right), b\left(i\right)\right),\; \mathord{\text{hU}} : \forall\, i,\quad \mathord{\text{IsInJumpWindow}}\left(\eta, -\varepsilon\left(i\right), b\left(i\right), W, \mathord{\text{S.U}}\left(i\right)\right) \land \mathord{\text{IsInJumpWindow}}\left(\eta, \varepsilon\left(i\right), b\left(i\right), W, \mathord{\text{S'.U}}\left(i\right)\right),\; \mathord{\text{h₀}} : \left(\forall\, i, u,\quad u \in \mathord{\text{S.U}}\left(i\right) \lor u \in \mathord{\text{S'.U}}\left(i\right) \Longrightarrow u \notin \mathord{\text{Ico}}\left(-\uparrow a, 0\right)\right) \lor \mathord{\text{IsUnramified}} \land 5 \le p \land 1 \le \eta \land \left(\forall\, i,\quad \mathord{\text{S'.U}}\left(i\right) \subseteq \mathord{\text{.Icc}}\left(-\eta, 0\right)\right),\; \mathord{\text{hH}} : 3 \cdot \left(\kappa + \left(8 \cdot \left(6 \cdot \left(a + \eta + W\right)\right) + 4\right) \cdot \mathord{\text{differentExp}}\right) \le H,\; c, c', \\
\mathord{\text{h.ScaledCupBounds}}\left(H, c, c'\right)
\end{gathered}
$$

**Lean declaration (line 331)**

```lean
lemma SidePairing.scaledCupBounds_of_killsCokernel (hK : ∀ i, h.thirdSide.KillsCokernel i κ a ∧
  S.KillsCokernel i κ a ∧ S'.KillsCokernel i κ a) (hs : ∀ i, NoMultipleNear p (6 * (a + η + W)) (b
  i)) (hU : ∀ i, IsInJumpWindow η (-ε i) (b i) W (S.U i) ∧ IsInJumpWindow η (ε i) (b i) W (S'.U i))
  (h₀ : (∀ i u, u ∈ S.U i ∨ u ∈ S'.U i → u ∉ Ico (-↑a) 0) ∨ IsUnramified ∧ 5 ≤ p ∧ 1 ≤ η ∧ ∀ i,
  S'.U i ⊆ .Icc (-η) 0) (hH : 3 * (κ + (8 * (6 * (a + η + W)) + 4) * differentExp) ≤ H) c c' :
  h.ScaledCupBounds H c c'
```

## `raiseExponent`

> The system of exponents obtained from o by raising the single value o(a, u) by 1.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 359)**

```lean
@[grind] def raiseExponent (o : ℕ → ℤ → ℤ) a u b v := o b v + ite (b = a ∧ v = u) 1 0

seal Finset.univ Finset.sum Finset.prod in
```

## `exists_comb_of_jumpMultiplicity_le`

> Unramified chart: if u has multiplicity ≤ n at the letter b steps before l and o_b(u) <
> o_b(v) for jumps v < u, any fn+1 elements of 𝒩 with exponents o have a ℤ_p-combination, one
> coefficient 1, in the sum of the `locKisinPart`s of `withExponents` l (o + 1 at E) and of
> `withExponents` l (`raiseExponent` o b u).

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{KummerChart}}\left(\Gamma\right)$ $k$, parameter $O$, parameter of type $\mathord{\text{JumpLattice}}\left(O\right)$ $L$, parameter $o$, parameter of type $\mathord{\text{IsUnramified}}$ $\mathord{\text{hk}}$, parameter $i$, $u$, $n$, parameter $b$, $l$, parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{k.f}} \cdot n + 1\right) \to \mathord{\text{kisinLoc}}$ $x$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and an instance of $\mathord{\text{GroupOverGp}}\left(p\right)$ is available and $\mathord{\text{L.jumpMultiplicity}}\left(i, u\right)$ is less than or equal to $n$ (denoted by $\mathord{\text{hn}}$) and $\mathord{\text{.stepBack}}\left(l, b\right)$ equals $i$ (denoted by $f$) and For any parameter $v$, if $v$ belongs to $\mathord{\text{L.U}}\left(i\right)$ and $v$ is less than $u$, then $o\left(b, u\right)$ is less than $o\left(b, v\right)$ (denoted by $\mathord{\text{ho}}$) and For any parameter $j$, $\uparrow x\left(j\right)$ belongs to $\mathord{\text{L.withExponents}}\left(l, o\right)$ (denoted by $X$), There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{ℤ\_}}\left[p\right]$ $c$, parameter $j$ such that $c\left(j\right)$ equals $1$ and $\sum_{j} c\left(j\right) \cdot x\left(j\right)$ belongs to $\mathord{\text{locKisinPart}}\left(\mathord{\text{L.withExponents}}\left(l, a, v \mapsto o\left(a, v\right) + \mathord{\text{ite}}\left(0 = a, 1, 0\right)\right)\right) \sqcup \mathord{\text{locKisinPart}}\left(\mathord{\text{withExponents}}\left(l, \mathord{\text{raiseExponent}}\left(o, b, u\right)\right)\right)$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; \left[\Gamma : \mathord{\text{GroupOverGp}}\left(p\right)\right],\; k : \mathord{\text{KummerChart}}\left(\Gamma\right),\; O,\; L : \mathord{\text{JumpLattice}}\left(O\right),\; o,\; \mathord{\text{hk}} : \mathord{\text{IsUnramified}},\; i, u, n,\; \mathord{\text{hn}} : \mathord{\text{L.jumpMultiplicity}}\left(i, u\right) \le n,\; b, l,\; f : \mathord{\text{.stepBack}}\left(l, b\right) = i,\; \mathord{\text{ho}} : \forall\, v,\quad v \in \mathord{\text{L.U}}\left(i\right) \Longrightarrow v < u \Longrightarrow o\left(b, u\right) < o\left(b, v\right),\; x : \mathord{\text{Fin}}\left(\mathord{\text{k.f}} \cdot n + 1\right) \to \mathord{\text{kisinLoc}},\; X : \forall\, j,\quad \uparrow x\left(j\right) \in \mathord{\text{L.withExponents}}\left(l, o\right), \\
\exists\, \mathord{\text{ᵉ}},\;c : \mathord{\text{\_}} \to \mathord{\text{ℤ\_}}\left[p\right],\;j,\quad c\left(j\right) = 1 \land \sum_{j} c\left(j\right) \cdot x\left(j\right) \in \mathord{\text{locKisinPart}}\left(\mathord{\text{L.withExponents}}\left(l, a, v \mapsto o\left(a, v\right) + \mathord{\text{ite}}\left(0 = a, 1, 0\right)\right)\right) \sqcup \mathord{\text{locKisinPart}}\left(\mathord{\text{withExponents}}\left(l, \mathord{\text{raiseExponent}}\left(o, b, u\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 366)**

```lean
lemma exists_comb_of_jumpMultiplicity_le {p} [ThePrime p] [Γ : GroupOverGp p] {k :
  KummerChart Γ} {O} {L : JumpLattice O} o (hk : IsUnramified) {i u n} (hn :
  L.jumpMultiplicity i u ≤ n) b l (f : .stepBack l b = i) (ho : ∀ v ∈ L.U i, v < u → o b u < o b v)
  (x : Fin (k.f * n + 1) → kisinLoc) (X : ∀ j, ↑(x j) ∈ L.withExponents l o) : ∃ᵉ (c :
  _ → ℤ_[p]) (j), c j = 1 ∧ ∑ j, c j • x j ∈ locKisinPart (L.withExponents l fun a v ↦
  o a v + ite (0 = a) 1 0) ⊔ locKisinPart (withExponents l (raiseExponent o b u))
```

## `JumpLattice.shiftedStd`

> The system of exponents obtained from the standard one of level l (0 for a < l, −u for a ≥
> l) by adding o(u) at the point a = 0.

**Abbreviation**

Given parameter of type $\mathbb{Z} \to \mathbb{Z}$ $o$, parameter $a$, $u$, define $\mathord{\text{JumpLattice.shiftedStd}}\left(o, a, u\right)$ as $\mathord{\text{stdExponent}}\left(l, a, u\right) + \mathord{\text{ite}}\left(0 = a, o\left(u\right), 0\right)$.

$$
\mathord{\text{JumpLattice.shiftedStd}}\left(o, a, u\right) = \mathord{\text{stdExponent}}\left(l, a, u\right) + \mathord{\text{ite}}\left(0 = a, o\left(u\right), 0\right)
$$

**Lean declaration (line 417)**

```lean
abbrev JumpLattice.shiftedStd (o : ℤ → ℤ) a u := stdExponent l a u + ite (0 = a) (o u) 0
```

## `JumpLattice.constantsModE`

> The Z_p-module of x in `Lift.KummerChart.JumpLattice.locLetterPart` l i such that every gx − x,
> g in Γ', has at i the standard exponents of level l raised by A at E.

**Definition**

Given natural number $A$, parameter $i$, define $\mathord{\text{JumpLattice.constantsModE}}\left(A, i\right)$ as $\mathord{\text{L.locLetterPart}}\left(l, i\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right) \sqcap \mathord{\text{invariantsMod}}\left(\mathord{\text{withExponents}}\left(i, \mathord{\text{shiftedStd}}\left(l, \mathord{\text{\_}} \mapsto A\right)\right)\right)$.

$$
\mathord{\text{JumpLattice.constantsModE}}\left(A, i\right) = \mathord{\text{L.locLetterPart}}\left(l, i\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right) \sqcap \mathord{\text{invariantsMod}}\left(\mathord{\text{withExponents}}\left(i, \mathord{\text{shiftedStd}}\left(l, \mathord{\text{\_}} \mapsto A\right)\right)\right)
$$

**Lean declaration (line 421)**

```lean
noncomputable def JumpLattice.constantsModE (A : ℕ) i := (L.locLetterPart l
  i).restrictScalars ℤ_[p] ⊓ invariantsMod (withExponents i (shiftedStd l fun _ ↦ A))
```

## `JumpLattice.coeff_mem_constantsModE`

> Let l > 0, s = w(s) + E·t(s) on S, w(s) ∈ Λ. Let v_a, c lie in Cs, the x in 𝒩 at i with
> exponents `Lift.KummerChart.stdExponent` l and all gx − x of exponents sd l A
> (`Lift.KummerChart.JumpLattice.shiftedStd`). If ∑ s_a v_a − f(E)c has exponents sd l o, o ≤ A, then
> ∑ w(tⁿs_a)v_a − f_n c lies in Cs, with exponents sd l o', o'(u) = A if o(u) > n, else 0.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 430)**

```lean
lemma JumpLattice.coeff_mem_constantsModE {l A : ℕ} {i : Letter} {o : ℤ → ℤ} (hl : 0 < l) {w : _ →
  WittFq k.f} {t} (e : ∀ s, s - w s = k.E * t s) {m} {v : Fin m → _} (hv : ∀ a,
  v a ∈ L.constantsModE l A i) {c} (hc : c ∈ L.constantsModE l A i) n (s : _ → _) (f : ℤ[X]) (ho :
  ∀ u, o u ≤ A) (H : ∑ a, s a • v a - aeval k.E f • c ∈ withExponents i (shiftedStd l o)) :
  let d := ∑ a, (w (t^[n] (s a)) : k.S) • v a - f.coeff n • c
  d ∈ L.constantsModE l A i ∧ d ∈ withExponents i (shiftedStd l (if o · ≤ n then 0 else A)) := by
  induction' n using Nat.caseStrongRecOn with n ih generalizing s f o <;> have K := by simpa [
    add_smul, mul_smul, ← smul_sum, add_sub_add_comm, ← smul_sub, Int.cast_smul_eq_zsmul] using
    (funext (eq_add_of_sub_eq <| e <| s ·) ▸ f.X_mul_divX_add ▸ H :)
  refine ⟨?a, mem_withExponents_of_le (mem_withExponents_of_deep (lo := shiftedStd l (1 ⊓ o ·))
    ((add_mem_cancel_left (by simpa using! (frobEUnit_zpow_mem_withExponents 0 1
    (sub_mem (sum_smul_mem _ _ fun a _ ↦ (hv a).1.2) (smul_mem _ _ hc.1.2))))).1
    (mem_withExponents_of_le K)) ?a.2)⟩
  exact sub_mem (sum_mem fun a _ ↦
    ⟨smul_mem (locLetterPart ..) _ (hv a).1, fun ⟨_, γ, rfl⟩ ↦ by simpa [fixes,
    S_smul, frobGroup_smul_smul, smul_sub] using (smul_mem _ _ ((hv a).2 ⟨_, γ, rfl⟩))⟩) (by bound)
  simpa using ih _ .refl _ f.divX ((sub_one_lt _).le.trans <| ho ·) (Eq.subst (by
    simp [inv_smul_eq_iff]; rfl) (frobEUnit_zpow_mem_withExponents 0 (-1)
    (sub_mem K (mem_withExponents_of_le (ih 0 bot_le _ _ ho H).2))))
```

## `JumpLattice.letterProj_mem_constantsModE`

> For l > 0, let x in φ^l M have form values in the field 𝒦₀ that are Γ'-invariant modulo t^A.
> Then its projection to i lies in φ^{l*}N, with depth A at E and the standard exponents of
> level l elsewhere.

**Lemma**

For any natural number $l$, parameter $i$, assuming $0$ is less than $l$ (denoted by $\mathord{\text{hl}}$) and $x$ belongs to $\mathord{\text{L.valueFieldPoints}}\left(\mathord{\text{frobKisinAinf}}\left(l\right)\right)$ and (For any parameter $\mu$, if $\mu$ belongs to $\mathord{\text{L.forms}}$, then For any parameter of type $\mathord{\text{k.Γ'}}$ $g$, $\mathord{\text{toGp}}\left(g\right) \cdot \mu\left(x\right) - \mu\left(x\right)$ belongs to $\mathord{\text{hodgeFil}}\left(A\right)$) (denoted by $H$), $\mathord{\text{L.letterProj}}\left(i, x\right)$ belongs to $\mathord{\text{L.constantsModE}}\left(l, A, i\right)$.

$$
\begin{gathered}
\forall\, l\in \mathbb{N},\; \mathord{\text{hl}} : 0 < l,\; i,\; H : x \in \mathord{\text{L.valueFieldPoints}}\left(\mathord{\text{frobKisinAinf}}\left(l\right)\right) \land \left(\forall\, \mu,\quad \mu \in \mathord{\text{L.forms}} \Longrightarrow \left(\forall\, g : \mathord{\text{k.Γ'}},\quad \mathord{\text{toGp}}\left(g\right) \cdot \mu\left(x\right) - \mu\left(x\right) \in \mathord{\text{hodgeFil}}\left(A\right)\right)\right), \\
\mathord{\text{L.letterProj}}\left(i, x\right) \in \mathord{\text{L.constantsModE}}\left(l, A, i\right)
\end{gathered}
$$

**Lean declaration (line 453)**

```lean
lemma JumpLattice.letterProj_mem_constantsModE {l : ℕ} (hl : 0 < l) i
    (H : x ∈ L.valueFieldPoints (frobKisinAinf l) ∧ ∀ μ ∈ L.forms, ∀ g : k.Γ', toGp g • μ x - μ x ∈
  hodgeFil A) : L.letterProj i x ∈ L.constantsModE l A i
```

## `PairingSide.pointsOver_nonempty_of_long_gap`

> Long gap, unramified chart, l > 0: if p^κ kills l letters before i, E^s kills at i, the
> jumps between are ≤ g, N = s + gΣ_{t<l} p^t < A ≤ p^l δ, 3 ≤ p^l, then a point over
> p^{κ+4δ}c has exponents min(A, −u−N), depth A at E, both standard elsewhere.

**Lemma**

For any natural number $l$, parameter of type $\mathord{\text{IsUnramified}}$ $\mathord{\text{hk}}$, natural number $\kappa$, $s$, $g$, $\delta$, $N$, parameter of type $\mathord{\text{S.KillsCokernel}}\left(\mathord{\text{i.stepBack}}\left(l\right), \kappa, 0\right)$ $\mathord{\text{hK}}$, parameter of type $\mathord{\text{S.KillsCokernel}}\left(i, 0, s\right)$ $\mathord{\text{hz}}$, parameter $c$, assuming $0$ is less than $l$ (denoted by $\mathord{\text{hl}}$) and $s + g \cdot \left(\sum_{t \in \mathord{\text{Finset.range}}\left(l\right)} p^{t}\right)$ equals $N$ (denoted by $\mathord{\text{hN}}$) and For any parameter $t$, if $t$ is less than $l$, then For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(t\right)\right)$, then $u$ is less than or equal to $g$ (denoted by $\mathord{\text{hg}}$) and $N$ is less than $A$ (denoted by $\mathord{\text{hA}}$) and $3 \cdot \mathord{\text{k.e}}$ is less than or equal to $p^{l}$ (denoted by $\mathord{\text{hq}}$) and $\mathord{\text{k.e}} \cdot A$ is less than or equal to $p^{l} \cdot \delta$ (denoted by $\mathord{\text{hδ}}$), $\mathord{\text{S.pointsOver}}\left(c, i, \kappa + 4 \cdot \delta, \mathord{\text{shiftedStd}}\left(l, u \mapsto \mathord{\text{min}}\left(A, -u - N\right)\right), \mathord{\text{shiftedStd}}\left(l, \mathord{\text{\_}} \mapsto A\right)\right).\mathord{\text{Nonempty}}$ holds.

$$
\begin{gathered}
\forall\, l\in \mathbb{N},\; \mathord{\text{hl}} : 0 < l,\; \mathord{\text{hk}} : \mathord{\text{IsUnramified}},\; \kappa, s, g, \delta, N\in \mathbb{N},\; \mathord{\text{hK}} : \mathord{\text{S.KillsCokernel}}\left(\mathord{\text{i.stepBack}}\left(l\right), \kappa, 0\right),\; \mathord{\text{hz}} : \mathord{\text{S.KillsCokernel}}\left(i, 0, s\right),\; \mathord{\text{hN}} : s + g \cdot \left(\sum_{t \in \mathord{\text{Finset.range}}\left(l\right)} p^{t}\right) = N,\; \mathord{\text{hg}} : \forall\, t,\quad t < l \Longrightarrow \left(\forall\, u,\quad u \in \mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(t\right)\right) \Longrightarrow u \le g\right),\; \mathord{\text{hA}} : N < A,\; \mathord{\text{hq}} : 3 \cdot \mathord{\text{k.e}} \le p^{l},\; \mathord{\text{hδ}} : \mathord{\text{k.e}} \cdot A \le p^{l} \cdot \delta,\; c, \\
\mathord{\text{S.pointsOver}}\left(c, i, \kappa + 4 \cdot \delta, \mathord{\text{shiftedStd}}\left(l, u \mapsto \mathord{\text{min}}\left(A, -u - N\right)\right), \mathord{\text{shiftedStd}}\left(l, \mathord{\text{\_}} \mapsto A\right)\right).\mathord{\text{Nonempty}}
\end{gathered}
$$

**Lean declaration (line 463)**

```lean
lemma PairingSide.pointsOver_nonempty_of_long_gap {l : ℕ} (hl : 0 < l) (hk :
  IsUnramified) {κ s g δ N : ℕ} (hK : S.KillsCokernel (i.stepBack l) κ 0) (hz : S.KillsCokernel i
  0 s) (hN : s + g * ∑ t ∈ Finset.range l, p ^ t = N) (hg : ∀ t < l, ∀ u ∈ S.U (i.stepBack t), u ≤
  g) (hA : N < A) (hq : 3 * k.e ≤ p ^ l) (hδ : k.e * A ≤ p ^ l * δ) c : (S.pointsOver c i
  (κ + 4 * δ) (shiftedStd l fun u ↦ min A (-u - N)) (shiftedStd l fun _ ↦ A)).Nonempty
```

## Lean context

```lean
open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice

namespace Lift.KummerChart.PairingSide

attribute [-simp] Equiv.Perm.coe_inv map_mul map_one smul_right_inj

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} {c : S.C} {i : Letter} (S : PairingSide O) (i : Letter) (S' : PairingSide O) (c' :
  S.C) (i' : Letter) (e : ℕ) (o₁ o' : ℕ → ℤ → ℤ)

variable {S S' : PairingSide O} {c : S.C} {i : Letter} {c' :
  S'.C} {l κ s e e' : ℕ} {o} {o' o₁ : ℕ → ℤ → ℤ} {o₂ o₃ x w y} {P : S.SidePairing S'} {n} (hK :
  n ∈ P.thirdSide.pointsOver 1 (i.stepBack l) κ o₂ o₃ ∧ ∀ a, Antitone (o₂ a)) (hx :
  x ∈ S.pointsOver c i e o₁ o) (hw : w ∈ S.kerWithExponents i o) (hy :
  y ∈ S'.kerWithExponents i o') (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ u' ∈ S'.U (i.stepBack a), 0 <
  frobExponent l 0 o₂ a (-u - u' - 1) + o a u + o' a u') (g : galMonoid) (I : Finset ((_ : ℕ) × ℤ))

include hx in

include hK hw hy H in

include hK hx hy H in

variable (h : S.SidePairing S') {a κ η H W : ℕ} {b : Letter → ℕ} {ε : Letter → ℤˣ} {i : Letter} {c :
  S.C}

end Lift.KummerChart.PairingSide

namespace Lift.KummerChart.JumpLattice

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule

end Lift.KummerChart.JumpLattice

namespace Lift.KummerChart

attribute [-instance] LieRinehartAlgebra.toIsScalarTower

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L : JumpLattice O} {x :
  L.Ambient} {l A : ℕ} {i : Letter} {o : ℤ → ℤ} {S : PairingSide O} (hl : 0 < l) (l : ℕ)

open algebraMap
```
