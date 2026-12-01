# Mathematical notes on `NamesAtSplitLevel.lean`

Source file `src/New/Seesaw/NamesAtSplitLevel.lean`

Declarations identified: 63.
Declarations shown in the original Lean: 22.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> Part of: Trading denominators at the level prime for a column operator (see
> New.Columns.TwistedHeckeType).
> 
> This file: Abstract lift laws mod N; Gauss-sum Hecke operator slides through a chain of lifts.
> Jointly invariant chain of lifts is a plain sum over tuples of classes. Translates with denominator
> N on a pair rewritten as named data modulo N.

## `IsSplitLevel`

> P is disjoint from its conjugate, each w in P has norm N and uniformiser N, and the places
> dividing N are exactly those of P ∪ P̄.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 25)**

```lean
class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) where
  star_notMem : ∀ w ∈ P, star w ∉ P
  q_eq : ∀ w ∈ P, w.q = N
  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)
  natCast_mem_iff w : ↑N ∈ w.1 ↔ w ∈ P ∨ star w ∈ P
```

## `residueOverN`

> For y in (ℤ/N)^P, the finite adele with component ỹ_w/N at w in P, ỹ_w the least
> non-negative representative, and 0 at the other places.

**Definition**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $P$, natural number $N$, parameter of type $P \to \mathord{\text{ZMod}}\left(N\right)$ $y$, define $\mathord{\text{residueOverN}}\left(E, P, N, y\right)$ as $\mathord{\text{adeleOfLocal}}\left(P, w \mapsto \frac{y\left(w\right).\mathord{\text{val}}}{N}\right)$.

$$
\mathord{\text{residueOverN}}\left(E, P, N, y\right) = \mathord{\text{adeleOfLocal}}\left(P, w \mapsto \frac{y\left(w\right).\mathord{\text{val}}}{N}\right)
$$

**Lean declaration (line 33)**

```lean
def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} {N : ℕ}
    (y : P → ZMod N) := adeleOfLocal P fun w ↦ (y w).val / N
```

## `residueOverN_apply`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 37)**

```lean
@[simp] lemma residueOverN_apply w : residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N :
  LocField w) else 0 := rfl
```

## `idem_mul_residueOverN`

**Lemma**

$\mathord{\text{idem}}\left(P\right) \cdot \mathord{\text{residueOverN}}\left(y\right)$ equals $\mathord{\text{residueOverN}}\left(y\right)$.

$$
\mathord{\text{idem}}\left(P\right) \cdot \mathord{\text{residueOverN}}\left(y\right) = \mathord{\text{residueOverN}}\left(y\right)
$$

**Lean declaration (line 41)**

```lean
lemma idem_mul_residueOverN : idem P * residueOverN y = residueOverN y
```

## `diagN`

> The element of GL_{n+1}(∏_{w∈P} E_w) equal to diag(1, …, 1, N) at the places of P lying in S
> and to the identity at the others.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 48)**

```lean
def diagN [Λ : IsSplitLevel P N] : GL (n ⊕ Unit) (LocProd P) :=
  diagGL (ite ·.isLeft 1 (MulEquiv.piUnits.symm fun w ↦ ite (↑w ∈ S) (.mk0 N NeZero.out) 1))
```

## `residueEquiv`

> For w in P, a ring isomorphism from the residue field of E_w, which has prime order N, to
> ℤ/N.

This declaration is shown in the original Lean. Expected ), found ‹.

**Lean declaration (line 56)**

```lean
def residueEquiv (w : P) :=
  (ZMod.ringEquivOfPrime (ResField w.1) ‹Fact _›.1 (by simp [← card_ResField, ← Λ.q_eq w])).symm
```

## `reduction`

> The ring homomorphism from the integral elements of ∏_{w∈P} E_w to (Z/N)^P reducing each
> component to its residue field, identified with Z/N.

**Definition**

define $\mathord{\text{reduction}}$ as $\mathord{\text{RingHom.pi}}\left(w \mapsto \mathord{\text{Λ.residueEquiv}}\left(w\right).\mathord{\text{toRingHom.comp}}\left(\mathord{\text{residueAt}}\left(w\right)\right)\right)$.

$$
\mathord{\text{reduction}} = \mathord{\text{RingHom.pi}}\left(w \mapsto \mathord{\text{Λ.residueEquiv}}\left(w\right).\mathord{\text{toRingHom.comp}}\left(\mathord{\text{residueAt}}\left(w\right)\right)\right)
$$

**Lean declaration (line 61)**

```lean
def reduction := RingHom.pi fun w ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)
```

## `reduction_eq_iff`

**Lemma**

For any parameter $x$, $c$, $\mathord{\text{Λ.reduction}}\left(x\right)$ equals $c$ if and only if (For any parameter $w$, $v\left(\frac{\mathord{\text{x.1}}\left(w\right) - c\left(w\right).\mathord{\text{val}}}{N}\right)$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, x, c, \\
\mathord{\text{Λ.reduction}}\left(x\right) = c \iff \left(\forall\, w,\quad v\left(\frac{\mathord{\text{x.1}}\left(w\right) - c\left(w\right).\mathord{\text{val}}}{N}\right) \le 1\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma reduction_eq_iff {x c} : Λ.reduction x = c ↔ ∀ w, v ((x.1 w - (c w).val) /
  N) ≤ 1
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLocalHom}}\left(\mathord{\text{Λ.reduction}}\right)$.

$$
\mathord{\text{IsLocalHom}}\left(\mathord{\text{Λ.reduction}}\right)
$$

**Lean declaration (line 69)**

```lean
instance : IsLocalHom Λ.reduction
```

## `inclGL`

> The inclusion of GL_n(O) in GL_n(∏_{w∈P} E_w), with O the ring of integral elements.

**Abbreviation**

Given type $E$, $n$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $P$, $n$ is a finite type, define $\mathord{\text{inclGL}}\left(E, n, P\right)$ as $\mathord{\text{map}}\left(\left(n := n\right), O\left(\left(F := \mathord{\text{LocProd}}\left(P\right)\right)\right).\mathord{\text{subtype}}\right)$.

$$
\mathord{\text{inclGL}}\left(E, n, P\right) = \mathord{\text{map}}\left(\left(n := n\right), O\left(\left(F := \mathord{\text{LocProd}}\left(P\right)\right)\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 72)**

```lean
abbrev inclGL {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} [Fintype n] :=
  map (n := n) (O (F := LocProd P)).subtype
```

## `reductionGL`

> Entrywise reduction modulo N: the homomorphism from GL_n(O) to GL_n((ℤ/N)^P), with O the
> ring of integral elements of ∏_{w∈P} E_w.

**Abbreviation**

define $\mathord{\text{reductionGL}}$ as $\mathord{\text{map}}\left(\left(n := n\right), \mathord{\text{Λ.reduction}}\right)$.

$$
\mathord{\text{reductionGL}} = \mathord{\text{map}}\left(\left(n := n\right), \mathord{\text{Λ.reduction}}\right)
$$

**Lean declaration (line 77)**

```lean
abbrev reductionGL := map (n := n) Λ.reduction
```

## `liftGL`

> A chosen set-theoretic section of the reduction map GL_n(O) → GL_n((ℤ/N)^P).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 80)**

```lean
abbrev liftGL := surjInv (GL_map_surjective (n := n) Λ.reduction fun y ↦ ⟨⟨(y · |>.val),
  fun _ _ ↦ _root_.natCast_mem ..⟩, by simp [reduction_eq_iff]⟩)
```

## `diagNInv`

> The invertible matrix u₀ of rank n + 1 over ∏_{w∈P} E_w that is diag(1, …, 1, N⁻¹) at every
> place of P.

**Abbreviation**

define $\mathord{\text{diagNInv}}$ as $\mathord{\text{Λ.diagN}}\left(n, P\right)^{-1}$.

$$
\mathord{\text{diagNInv}} = \mathord{\text{Λ.diagN}}\left(n, P\right)^{-1}
$$

**Lean declaration (line 87)**

```lean
abbrev diagNInv := (Λ.diagN n P)⁻¹
```

## `psiN`

> The value ψ_f(−ȷαᾱ y/N) for y in (ℤ/N)^P, with y/N the finite adele `residueOverN` y supported
> on P.

**Definition**

define $\mathord{\text{psiN}}$ as $\mathord{\text{stdLattice.psi₀}}\left(E, -\mathord{\text{residueOverN}}\left(y\right)\right)$.

$$
\mathord{\text{psiN}} = \mathord{\text{stdLattice.psi₀}}\left(E, -\mathord{\text{residueOverN}}\left(y\right)\right)
$$

**Lean declaration (line 91)**

```lean
def psiN := stdLattice.psi₀ E (-residueOverN y)
```

## `lastBasisVector`

> The last standard basis vector (0, …, 0, 1) of length n + 1 over the ring (ℤ/N)^P.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 94)**

```lean
abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1
```

## `exists_GL_last_col_and_row`

> Over a commutative ring R, every vector y of length n + 1 whose last entry is a unit is both
> the last column and the last row of some k(y) in GL_{n+1}(R).

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 98)**

```lean
lemma exists_GL_last_col_and_row {R} [CommRing R] : ∃ k : _ → GL (n ⊕ _) R, ∀ y,
  IsUnit (y (.inr ())) → (k y).1.col (.inr
  ()) = y ∧ (k y).1.row (.inr ()) = y := ⟨fun y ↦ let C := updateCol 1 (.inr ()) y
  if h : IsUnit (y (.inr ())) then mk'' (h.unit⁻¹ • C * Cᵀ) (by simpa [C, ← cramer_apply]) else 1,
    by simp_all [funext_iff, mul_apply, ↓inv_smul_eq_iff, mul_comm]⟩
```

## `fourierOp`

> The operator π(u₀) ∑_y `IsSplitLevel.psiN`(y_last) π(κ_y), over y mod N with unit last entry,
> κ_y a chosen integral invertible matrix with last row and last column ≡ y.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 106)**

```lean
def fourierOp := π.ρ diagNInv * ∑ y with IsUnit (y (.inr ())),
  psiN (y (.inr ())) • π.ρ (inclGL (liftGL (exists_GL_last_col_and_row.choose y)))
```

## `mirabolic`

> The group of integral invertible matrices over ∏_{w∈P} E_w whose last column is congruent to
> e₁ = (0, …, 0, 1) modulo N.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 111)**

```lean
def mirabolic := ((stabilizer (GL (n ⊕ Unit) _) (lastBasisVector : n ⊕ _ → P → ZMod N)).comap
  Λ.reductionGL).map inclGL
```

## `ramified`

> Ramified vectors: the φ lying, for each w ∈ P, in the image of 1 − π(x) for some integral
> unit scalar x ≡ 1 mod N at the other places of P.

**Definition**

define $\mathord{\text{ramified}}$ as $\left\{ \varphi \;\middle|\; \forall\, w,\quad \exists\, x : \mathord{\text{Oˣ}},\quad \left(\forall\, v,\quad v \ne w \Longrightarrow \mathord{\text{Λ.reduction}}\left(x, v\right) = 1\right) \land \varphi \in \left(1 - \mathord{\text{π.ρ}}\left(\mathord{\text{inclGL}}\left(\mathord{\text{scalar}}\left(\mathord{\text{\_}}, x\right)\right)\right)\right).\mathord{\text{range}} \right\}$.

$$
\mathord{\text{ramified}} = \left\{ \varphi \;\middle|\; \forall\, w,\quad \exists\, x : \mathord{\text{Oˣ}},\quad \left(\forall\, v,\quad v \ne w \Longrightarrow \mathord{\text{Λ.reduction}}\left(x, v\right) = 1\right) \land \varphi \in \left(1 - \mathord{\text{π.ρ}}\left(\mathord{\text{inclGL}}\left(\mathord{\text{scalar}}\left(\mathord{\text{\_}}, x\right)\right)\right)\right).\mathord{\text{range}} \right\}
$$

**Lean declaration (line 116)**

```lean
def ramified :=
  {φ | ∀ w, ∃ x : Oˣ, (∀ v ≠ w, Λ.reduction x v = 1) ∧ φ ∈ (1 - π.ρ (inclGL (scalar _ x))).range}
```

## `liftFn`

> The linear map sending a function f on matrices over (ℤ/N)^P to the function equal to f(S
> mod N) on integral matrices S over ∏_{w∈P} E_w and 0 elsewhere.

**Abbreviation**

define $\mathord{\text{liftFn}}$ as $\mathord{\text{liftIntegralFn}}\left(\left(m := n'\right), \left(n := n\right), \mathord{\text{Λ.reduction}}, \mathord{\text{seal}}, \mathord{\text{liftIntegralFn}}\right)$.

$$
\mathord{\text{liftFn}} = \mathord{\text{liftIntegralFn}}\left(\left(m := n'\right), \left(n := n\right), \mathord{\text{Λ.reduction}}, \mathord{\text{seal}}, \mathord{\text{liftIntegralFn}}\right)
$$

**Lean declaration (line 121)**

```lean
@[simps! -isSimp] abbrev liftFn := liftIntegralFn (m := n') (n := n) Λ.reduction

seal liftIntegralFn
```

## `lastRowDatum`

> The indicator function, on matrices S over ∏_{w∈P} E_w, of those S that are integral with
> last row congruent to the last basis vector modulo N.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 127)**

```lean
def lastRowDatum :=
  Λ.liftFn (n' := n' ⊕ _) (if · (.inr ()) = lastBasisVector (n := n) then 1 else 0)
```

## `lastColDatum`

> The indicator function, on matrices S over ∏_{w∈P} E_w, of those S that are integral with
> last column congruent to y modulo N.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 132)**

```lean
def lastColDatum y := Λ.liftFn fun T : Matrix n' (n ⊕ _) _ ↦ ite (Tᵀ (.inr ()) = y) 1 0
```

## `charDatum`

> The function on matrices S over ∏_{w∈P} E_w equal to `IsSplitLevel.psiN`(r·y) for integral S
> with last row r modulo N, and to 0 for non-integral S.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 136)**

```lean
def charDatum y := Λ.liftFn (n := n) (n' := n' ⊕ _) (psiN <| · (.inr ()) ⬝ᵥ y)
```

## `LiftLaw`

> Two rules for L: π'(b)L[f(b̄ · ā)]π(a) = L[f] for integral invertible a, b and functions f
> of residues, and π'(u₀)L[𝐞] = γL[𝐛]π(u₀), 𝐞 = `IsSplitLevel.lastRowDatum`, 𝐛 =
> `IsSplitLevel.lastColDatum` e₁.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 141)**

```lean
structure LiftLaw (L :
  (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π') (γ : ℂ) where
  integral_equivariant a b f φ : π'.ρ (inclGL b) (L (liftFn (f <|
    (reductionGL b).1 * · * (reductionGL a).1)) (π.ρ (inclGL a) φ)) = L (liftFn f) φ
  diagNInv_law φ : π'.ρ diagNInv (L lastRowDatum φ) =
    γ • L (lastColDatum lastBasisVector) (π.ρ diagNInv φ)
```

## `lastRowDatum_conj_u₀`

> For u₀ = diag(1, …, 1, N⁻¹): u₀⁻¹Su₀ is integral with last row ≡ e₁ mod N exactly when S is
> integral with last column ≡ e₁ mod N; that is, 𝐞(u₀⁻¹Su₀) = 𝐛(S) for the two indicator
> functions.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 161)**

```lean
lemma lastRowDatum_conj_u₀ (S : Matrix (n' ⊕ _) (n ⊕ _) (LocProd P)) : lastRowDatum
  ((Λ.diagNInv (n := n'))⁻¹.1 * S * Λ.diagNInv (n := n).1) = lastColDatum lastBasisVector S := by
  simp [diagNInv, diagN, ← map_inv, reduction_eq_iff, @funext_iff (_ ⊕ _), ↓mem_O_locProd,
    Λ.v_natCast, field, mul_left_comm, -WithZero.exp_neg]
  grind [mul_le_one', show exp (-1) ≤ 1 by tauto]
```

## `exists_inclGL_eq`

**Lemma**

For any parameter $f$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{LocProd}}\left(P\right)\right)$ $g$, assuming $\mathord{\text{Λ.liftFn}}\left(f, g\right)$ does not equal $0$ (denoted by $a$) and $\mathord{\text{liftFn}}\left(f, \uparrow g^{-1}\right)$ does not equal $0$ (denoted by $b$), There exists parameter $k$ such that $f\left(\mathord{\text{reductionGL}}\left(k\right).1\right)$ does not equal $0$ and $\mathord{\text{inclGL}}\left(k\right)$ equals $g$.

$$
\begin{gathered}
\forall\, f,\; g : \mathord{\text{GL}}\left(n, \mathord{\text{LocProd}}\left(P\right)\right),\; a : \mathord{\text{Λ.liftFn}}\left(f, g\right) \ne 0,\; b : \mathord{\text{liftFn}}\left(f, \uparrow g^{-1}\right) \ne 0, \\
\exists\, k,\quad f\left(\mathord{\text{reductionGL}}\left(k\right).1\right) \ne 0 \land \mathord{\text{inclGL}}\left(k\right) = g
\end{gathered}
$$

**Lean declaration (line 167)**

```lean
lemma exists_inclGL_eq {f} {g : GL n (LocProd P)} (a : Λ.liftFn f g ≠ 0) (b : liftFn f ↑g⁻¹ ≠ 0) :
    ∃ k, f (reductionGL k).1 ≠ 0 ∧ inclGL k = g
```

## `lastColDatum_ne_zero`

**Lemma**

For any parameter $g$, if $g$ belongs to $\mathord{\text{Λ.mirabolic}}\left(\left(n := n\right)\right)$, then $\mathord{\text{lastColDatum}}\left(\mathord{\text{lastBasisVector}}, \mathord{\text{g.1}}\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{Λ.mirabolic}}\left(\left(n := n\right)\right)\;\Longrightarrow \\
\mathord{\text{lastColDatum}}\left(\mathord{\text{lastBasisVector}}, \mathord{\text{g.1}}\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma lastColDatum_ne_zero {g} : g ∈ Λ.mirabolic (n := n) → lastColDatum lastBasisVector g.1 ≠ 0
```

## `mirabolic_fix_fourierOp`

> Let g lie in `IsSplitLevel.mirabolic` and let T be a linear endomorphism of π with π(a)Tπ(b)φ =
> φ whenever agb lies in `IsSplitLevel.mirabolic`. Then T fixes 𝖥φ, for 𝖥 = `IsSplitLevel.fourierOp`
> (Fourier transform followed by u₀).

**Lemma**

For any parameter of type $\pi \mathbin{\text{→ₗ}_{\mathbb{C}}} \pi$ $T$, parameter $g$, assuming $g$ belongs to $\mathord{\text{mirabolic}}$ (denoted by $G$) and For any parameter $a$, $b$, if $a \cdot g \cdot b$ belongs to $\mathord{\text{mirabolic}}$, then $\mathord{\text{π.ρ}}\left(a, T\left(\mathord{\text{π.ρ}}\left(b, \varphi\right)\right)\right)$ equals $\varphi$ (denoted by $h$), $T\left(\mathord{\text{fourierOp}}\left(\pi, \varphi\right)\right)$ equals $\mathord{\text{fourierOp}}\left(\pi, \varphi\right)$.

$$
\begin{gathered}
\forall\, T : \pi \mathbin{\text{→ₗ}_{\mathbb{C}}} \pi,\; g,\; G : g \in \mathord{\text{mirabolic}},\; h : \forall\, a, b,\quad a \cdot g \cdot b \in \mathord{\text{mirabolic}} \Longrightarrow \mathord{\text{π.ρ}}\left(a, T\left(\mathord{\text{π.ρ}}\left(b, \varphi\right)\right)\right) = \varphi, \\
T\left(\mathord{\text{fourierOp}}\left(\pi, \varphi\right)\right) = \mathord{\text{fourierOp}}\left(\pi, \varphi\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma mirabolic_fix_fourierOp (T : π →ₗ[ℂ] π) {g} (G : g ∈ mirabolic) (h : ∀ a b,
  a * g * b ∈ mirabolic → π.ρ a (T (π.ρ b φ)) = φ) : T (fourierOp π φ) = fourierOp π φ
```

## `liftFn_comp_eq_sum_smul`

**Lemma**

For any parameter $\iota$, parameter of type $\mathord{\text{\_}} \to \iota$ $r$, parameter of type $\iota \to \mathbb{C}$ $g$, assuming $\iota$ is a finite type, $L\left(\left(\mathord{\text{liftFn}}\left(\left(g \mathbin{<\!|} r\left(\mathord{\cdot}\right)\right)\right)\right), \varphi\right)$ equals $\sum_{y} g\left(y\right) \cdot L\left(\mathord{\text{liftFn}}\left(T \mapsto \mathord{\text{ite}}\left(r\left(T\right) = y, 1, 0\right)\right), \varphi\right)$.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; r : \mathord{\text{\_}} \to \iota,\; g : \iota \to \mathbb{C}, \\
L\left(\left(\mathord{\text{liftFn}}\left(\left(g \mathbin{<\!|} r\left(\mathord{\cdot}\right)\right)\right)\right), \varphi\right) = \sum_{y} g\left(y\right) \cdot L\left(\mathord{\text{liftFn}}\left(T \mapsto \mathord{\text{ite}}\left(r\left(T\right) = y, 1, 0\right)\right), \varphi\right)
\end{gathered}
$$

**Lean declaration (line 191)**

```lean
lemma liftFn_comp_eq_sum_smul {ι} [Fintype ι] (r : _ → ι) (g : ι → ℂ) :
    L (liftFn (g <| r ·)) φ = ∑ y, g y • L (liftFn fun T ↦ ite (r T = y) 1 0) φ
```

## `LiftLaw.eq_zero_of_smul_invariant`

**Lemma**

For any parameter $w$, parameter $f$, assuming $\varphi$ belongs to $\mathord{\text{ramified}}\left(\pi\right)$ (denoted by $h$) and For any parameter of type $P \to \mathord{\text{ZMod}}\left(N\right)$ $c$, if (For any parameter $t$, $y$, if $y\left(w\right)$ equals $0$, then $c \cdot t$ equals $y$ if and only if $t$ equals $y$), then For any parameter $T$, $f\left(c \cdot T\right)$ equals $f\left(T\right)$ (denoted by $a$), $L\left(\mathord{\text{liftFn}}\left(f\right), \varphi\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \varphi \in \mathord{\text{ramified}}\left(\pi\right),\; w,\; f,\; a : \forall\, c : P \to \mathord{\text{ZMod}}\left(N\right),\quad \left(\forall\, t, y,\quad y\left(w\right) = 0 \Longrightarrow \left(c \cdot t = y \iff t = y\right)\right) \Longrightarrow \left(\forall\, T,\quad f\left(c \cdot T\right) = f\left(T\right)\right), \\
L\left(\mathord{\text{liftFn}}\left(f\right), \varphi\right) = 0
\end{gathered}
$$

**Lean declaration (line 198)**

```lean
lemma LiftLaw.eq_zero_of_smul_invariant (h : φ ∈ ramified π) w {f} (a : ∀ c : P → ZMod N,
  (∀ t y, y w = 0 →
  (c * t = y ↔ t = y)) → ∀ T, f (c • T) = f T) : L (liftFn f) φ = 0
```

## `LiftLaw.inclGL_lastColDatum`

**Lemma**

For any parameter $k$, $y$, $\mathord{\text{π'.ρ}}\left(\mathord{\text{inclGL}}\left(k\right), L\left(\mathord{\text{lastColDatum}}\left(y\right), \varphi\right)\right)$ equals $L\left(\mathord{\text{lastColDatum}}\left(\mathord{\text{reductionGL}}\left(k\right) \cdot y\right), \varphi\right)$.

$$
\begin{gathered}
\forall\, k, y, \\
\mathord{\text{π'.ρ}}\left(\mathord{\text{inclGL}}\left(k\right), L\left(\mathord{\text{lastColDatum}}\left(y\right), \varphi\right)\right) = L\left(\mathord{\text{lastColDatum}}\left(\mathord{\text{reductionGL}}\left(k\right) \cdot y\right), \varphi\right)
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma LiftLaw.inclGL_lastColDatum k y : π'.ρ (inclGL k) (L (lastColDatum y) φ) =
  L (lastColDatum (reductionGL k • y)) φ
```

## `LiftLaw.u₀_charDatum_eq_fourierOp`

> For a law L with constant γ and ramified φ: π'(u₀)L[𝐜]φ = 𝖥L[𝐛]φ = γL[𝐛]𝖥φ. Here 𝖥 =
> `IsSplitLevel.fourierOp`, u₀ = diag(1, …, 1, N⁻¹), and 𝐛, 𝐜 are `IsSplitLevel.lastColDatum`,
> `IsSplitLevel.charDatum` at the last basis vector.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 212)**

```lean
lemma LiftLaw.u₀_charDatum_eq_fourierOp (h :
  φ ∈ ramified π) : let C := π'.ρ Λ.diagNInv (L (charDatum lastBasisVector) φ)
  C = fourierOp _ (L (lastColDatum lastBasisVector) φ) ∧ C =
    γ • L (lastColDatum lastBasisVector) (fourierOp π φ) := by
  let g (t : P → ZMod N) := ite (IsUnit t) (psiN t) 0
  erw [← H.diagNInv_law, liftFn_comp_eq_sum_smul, (sum_congr rfl fun t _ ↦ by simpa [g,
    Pi.isUnit_iff] using (fun w c ↦ .inr (H.eq_zero_of_smul_invariant h w (by aesop)))).trans
    (liftFn_comp_eq_sum_smul (· (.inr ()) (.inr ())) g : L _ φ = _).symm, liftFn_comp_eq_sum_smul
    (·ᵀ _) (g <| · _), and_iff_right, ← liftFn_comp_eq_sum_smul, liftFn_comp_eq_sum_smul (· _)
    (g <| · _)] <;> simp [g, H.inclGL_lastColDatum, -lastColDatum, sum_ite, surjInv_eq] <;>
    congr! 2 with y <;>
    (try rw [← H.integral_equivariant (liftGL (exists_GL_last_col_and_row.choose y)) 1]) <;>
    simp_all [surjInv_eq, exists_GL_last_col_and_row.choose_spec, ← (vecMul_injective_of_isUnit
    (exists_GL_last_col_and_row.choose y).isUnit).eq_iff (b := lastBasisVector)]
```

## `compUpTo_pairs_eq_smul`

> For composable laws L_j with constants γ_j and ramified φ, the chain of the p maps d_i u₀
> ∑_y L_{2i+1}[𝐜_y]L_{2i}[𝐛_y] sends φ to ∏_{i<p}(d_i o_i ∏_{l≤2i+1} γ_l) ·
> L_{2p−1}[𝐛]⋯L_0[𝐛]F^p φ, with F = `IsSplitLevel.fourierOp` and o_i the number of y non-zero at every
> w ∈ P.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 233)**

```lean
lemma compUpTo_pairs_eq_smul {X : ℕ → _} [∀ j, Fintype (X j)] (π : ∀ j, Rep ℂ (GL (X j ⊕ _)
  (LocProd P))) {L γ : ∀ j, _} (R : ∀ j, LiftLaw _ (π (j + 1)) (L j) (γ j)) {φ} {d : ℕ → ℂ} (h :
  φ ∈ ramified (π 0)) p : compUpTo (M := (π <| 2 * ·)) (d · • (π _).ρ diagNInv ∘ₗ ∑ y, L _
  (charDatum y) ∘ₗ L _ (lastColDatum y)) p φ = (∏ i ∈ range p, d i * #{y : X (2 * i + 1) ⊕ Unit →
  P → ZMod N | ∀ w, ∃ a, IsUnit (y a w)} • ∏ l ∈ range (2 * i + 2), γ l) • compUpTo
  (L · (lastColDatum lastBasisVector)) _ ((fourierOp _ ^ p) φ) := p.rec (by simp!) fun q ih ↦ by
  let B q ψ j := compUpTo (L · (lastColDatum lastBasisVector)) j ((fourierOp _ ^ q) ψ)
  have a j : B q φ j ∈ ramified _ := (h · |>.imp fun c ⟨a, ψ, r⟩ ↦ ⟨a, B q ψ j, by
    simpa [← r, B] using j.rec congr($((by simp [commute_iff_eq, mul_sum, sum_mul, ← map_mul,
      map_scalar, GeneralLinearGroup.scalar_commute] : Commute ((π _).ρ (inclGL (scalar _ c)))
      (fourierOp _)).pow_right q) ψ) fun j r ↦ .trans (r ▸ by simp! [← smul_eq_diagonal_mul,
      smul_eq_mul_diagonal]) ((R j).integral_equivariant (scalar _ c)⁻¹ (scalar _ c) ..)⟩)
  erw [prod_range_succ, mul_smul, mul_smul, smul_assoc, LinearMap.comp_apply, ih,
    map_smul _ _ (B ..), ← fun j ↦ (j.rec (by simp! [B, pow_succ']) fun j ih ↦ by
    erw [((R j).u₀_charDatum_eq_fourierOp (a j)).elim (·.symm.trans ·), ih]; simp! [B,
      prod_range_succ_comm] : fourierOp (π j) (B q φ j) = (∏ l ∈ range j, γ l) • B (q + 1) φ j),
    ← ((R _).u₀_charDatum_eq_fourierOp (a _)).1,
    ← sum_eq_card_nsmul fun y h ↦ .symm ?_, sum_filter_of_ne]; simp; rfl
  · intros; by_contra; simp_all [(R _).eq_zero_of_smul_invariant (a _) ‹_›, funext_iff]
  choose g r using (exists_GL_smul_single <| (mem_filter.1 h).2 ·)
  have ⟨k, c⟩ := (Pi.isUnit_iff.2 (g · (.inr ()) |>.isUnit)).map piRingEquiv.symm
  erw [show y = k • lastBasisVector by simp_all [funext_iff],
    ← (R _).integral_equivariant (liftGL k) 1, (R _).inclGL_lastColDatum]; simp [surjInv_eq]; rfl
```

## `chain`

> The chain of j theta lifts with data Φ_0, …, Φ_{j−1}: the composite linear map from smooth
> forms of stage 0 to smooth forms of stage j.

**Definition**

define $\mathord{\text{chain}}$ as $\mathord{\text{compUpTo}}\left(\left(k\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.lift}}\left(\Phi\left(\mathord{\text{\_}}\right)\right)\right)\right)$.

$$
\mathord{\text{chain}} = \mathord{\text{compUpTo}}\left(\left(k\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.lift}}\left(\Phi\left(\mathord{\text{\_}}\right)\right)\right)\right)
$$

**Lean declaration (line 269)**

```lean
def chain := compUpTo (k · |>.lift (Φ _))
```

## `chain_equivariant`

> Let φ be fixed by K_0 and a_i ∈ K_i for all i. Replacing each datum Φ_i by ω(a_i,
> a_{i+1})Φ_i turns the value at φ of the chain of j lifts into its right translate by a_j.

**Lemma**

For any parameter of type $\forall\, j,\quad K\left(j\right)$ $a$, parameter $\Phi$, $j$, assuming $\varphi$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\,\ldots, K\left(0\right)\right)$ (denoted by $h$), $\mathord{\text{chain}}\left(k, j \mapsto k\left(j\right).\omega\left(\left(a\left(j\right), a\left(\mathord{\text{\_}}\right).1\right), \Phi\left(j\right)\right), j, \varphi\right)$ equals $\mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\left(j\right).1, \mathord{\text{chain}}\left(k, \Phi, j, \varphi\right)\right)$.

$$
\begin{gathered}
\forall\, h : \varphi \in \mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\,\ldots, K\left(0\right)\right),\; a : \forall\, j,\quad K\left(j\right),\; \Phi, j, \\
\mathord{\text{chain}}\left(k, j \mapsto k\left(j\right).\omega\left(\left(a\left(j\right), a\left(\mathord{\text{\_}}\right).1\right), \Phi\left(j\right)\right), j, \varphi\right) = \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\left(j\right).1, \mathord{\text{chain}}\left(k, \Phi, j, \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 275)**

```lean
lemma chain_equivariant (h : φ ∈ levelSpace (algFormRep ..) (K 0)) (a : ∀ j, K j) Φ j :
  chain k (fun j ↦ (k j).ω
  (a j, (a _).1) (Φ j)) j φ = algFormRep _ _ (a j).1 (chain k Φ j φ)
```

## `chain₂`

> The chain of p pairs of theta lifts, the i-th pair with datum Φ_i in S_{2i} ⊗ S_{2i+1}: a
> linear map from forms of stage 0 to forms of stage 2p.

**Definition**

define $\mathord{\text{chain₂}}$ as $\mathord{\text{compUpTo}}\left(i \mapsto \mathord{\text{TensorChain.liftInPairs}}\left(\left(k\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.lift}}\right), i, \Phi\left(i\right)\right)\right)$.

$$
\mathord{\text{chain₂}} = \mathord{\text{compUpTo}}\left(i \mapsto \mathord{\text{TensorChain.liftInPairs}}\left(\left(k\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.lift}}\right), i, \Phi\left(i\right)\right)\right)
$$

**Lean declaration (line 281)**

```lean
def chain₂ := compUpTo fun i ↦ TensorChain.liftInPairs (k · |>.lift) i (Φ i)
```

## `twoKernelAction`

> The operator ω(a_{2i}, a_{2i+1}) ⊗ ω(a_{2i+1}, a_{2i+2}) on S_{2i} ⊗ S_{2i+1}, the data of
> two consecutive kernels.

**Definition**

Given parameter $i$, define $\mathord{\text{twoKernelAction}}\left(i\right)$ as $\mathord{\text{map}}\left(k\left(2 \cdot i\right).\omega\left(\left(a\left(\mathord{\text{\_}}\right), a\left(\mathord{\text{\_}}\right)\right)\right), k\left(2 \cdot i + 1\right).\omega\left(\left(a\left(\mathord{\text{\_}}\right), a\left(\mathord{\text{\_}}\right)\right)\right)\right)$.

$$
\mathord{\text{twoKernelAction}}\left(i\right) = \mathord{\text{map}}\left(k\left(2 \cdot i\right).\omega\left(\left(a\left(\mathord{\text{\_}}\right), a\left(\mathord{\text{\_}}\right)\right)\right), k\left(2 \cdot i + 1\right).\omega\left(\left(a\left(\mathord{\text{\_}}\right), a\left(\mathord{\text{\_}}\right)\right)\right)\right)
$$

**Lean declaration (line 285)**

```lean
def twoKernelAction i := map ((k (2 * i)).ω (a _, a _)) ((k (2 * i + 1)).ω (a _, a _))
```

## `chain₂_equivariant`

> Equivariance of the chain of p pairs of lifts: for a_j in G_j, moving the data t_i by
> ω(a_{2i}, a_{2i+1}) ⊗ ω(a_{2i+1}, a_{2i+2}) and right-translating φ by a_0 right-translates
> the output by a_{2p}.

**Lemma**

For any parameter $t$, $p$, $\varphi$, $\mathord{\text{chain₂}}\left(k, i \mapsto \mathord{\text{twoKernelAction}}\left(k, a, i, t\left(i\right)\right), p, \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\left(0\right), \varphi\right)\right)$ equals $\mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\left(\mathord{\text{\_}}\right), \mathord{\text{chain₂}}\left(k, t, p, \varphi\right)\right)$.

$$
\begin{gathered}
\forall\, t, p, \varphi, \\
\mathord{\text{chain₂}}\left(k, i \mapsto \mathord{\text{twoKernelAction}}\left(k, a, i, t\left(i\right)\right), p, \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\left(0\right), \varphi\right)\right) = \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\left(\mathord{\text{\_}}\right), \mathord{\text{chain₂}}\left(k, t, p, \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 290)**

```lean
lemma chain₂_equivariant t p φ : chain₂ k (fun i ↦ twoKernelAction k a i (t i)) p
  (algFormRep _ _ (a 0) φ) = algFormRep _ _ (a _) (chain₂ k t p φ)
```

## `exists_linear_chain_eq_pure`

**Lemma**

For any parameter $j$, $\varphi$, $g$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $\beta$ such that For any parameter $\Phi$, $\mathord{\text{chain}}\left(k, \Phi, j, \varphi\right).1\left(g\right)$ equals $\beta\left(\mathord{\text{TensorChain.pure}}\left(\Phi, j\right)\right)$.

$$
\begin{gathered}
\forall\, j, \varphi, g, \\
\exists\, \beta : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \forall\, \Phi,\quad \mathord{\text{chain}}\left(k, \Phi, j, \varphi\right).1\left(g\right) = \beta\left(\mathord{\text{TensorChain.pure}}\left(\Phi, j\right)\right)
\end{gathered}
$$

**Lean declaration (line 295)**

```lean
lemma exists_linear_chain_eq_pure j φ g : ∃ β : _ →ₗ[ℂ] _, ∀ Φ, (chain k Φ j φ).1 g =
  β (TensorChain.pure Φ j)
```

## `IsJointlyInvariant`

> Joint invariance: the tensor ∑_{x∈s} L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
> action of every tuple a with a_j ∈ K_j and a_j = 1 for j ≥ m.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 300)**

```lean
def IsJointlyInvariant {X} m s (L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M) (Φ : X → ∀ j, _) := ∀ a :
    ∀ j, K j, (∀ j ≥ m, a j = 1) → ∀ β : _ →ₗ[ℂ] _, ∑ x ∈ s, L x (β (TensorChain.pure (fun j ↦
  (k j).ω (a j, a (j + 1)) (Φ x j)) m)) = ∑ x ∈ s, L x (β (TensorChain.pure (Φ x) m))
```

## `IsJointlyInvariant.sum_chain_mem_nsmul`

> A jointly invariant combination of chains at free levels, applied to a K_0-fixed φ and
> evaluated at h, is a sum over tuples of classes of elements of A, provided A contains ∑ L_x
> v_x whenever the v_x have a property P that φ has and the kernels propagate.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 307)**

```lean
lemma IsJointlyInvariant.sum_chain_mem_nsmul {X m s L Φ} (H : IsJointlyInvariant k m s L Φ) (fr :
  ∀ j < m, ∀ g, classAut stdRatPoints (K j) g = ⊥) (hφ : φ ∈ levelSpace (algFormRep ..) (K 0)) (P :
  ∀ j, _ → _ → Prop) (hs : ∀ x ∈ s, ∀ j < m, ∀ g h v, P j g v → P _ h ((k j).jetMatrix ((k j).ω (g,
  h) (Φ x j)) v)) (hB : ∀ g, P 0 g (φ.1 g)) {h} {A : Set M} (hL : ∀ β : _ →ₗ[ℂ] _,
  let v (x : X) := β (TensorChain.pure (Φ x) m); (∀ x ∈ s, P m h (v x)) → ∑ x ∈ s, L x (v x) ∈ A) :
  ∑ x ∈ s, L x ((chain k (Φ x) m φ).1 h) ∈ (∏ j ∈ .range m, Nat.card (StdClasses (K j))) • A := by
  choose B hb using exists_linear_chain_eq_pure k
  induction' m with j ih; simpa [← hb, *] using hL (B 0 φ h)
  let T g β : TensorChain S j.succ →ₗ[ℂ] _ :=
    TensorProduct.lift ((k j).jetMatrix.compl₁₂ ((k j).ω (g, h)) β)
  have (g) β f : T g β (TensorChain.pure f _) = _ := TensorProduct.lift.tmul _ (TensorChain.pure ..)
  erw [Finset.prod_range_succ, mul_nsmul, ← classIntegral_sum _ (L · |>.toAddMonoidHom) (fun _ ↦ 1)
    (by simp) (by tauto)]
  refine classIntegral_mem_nsmul ?_ (fun a ha g ↦ ?_) fun _ ↦ ih (L := (L · ∘ₗ _)) (fun a _ β ↦ by
    simpa [*] using H a (by bound) (T ..)) ?_ ?_ fun β _ ↦ hL (T ..) ?_ <;> try tauto
  simpa [*, ← hb, ↓chain_equivariant] using
    H (Pi.mulSingle j ⟨a, ha⟩) (by simp_all [ne_of_gt]) (T g (B j φ g))
```

## `scalarFin_atPlace`

**Lemma**

For any parameter $\nu$, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, $\mathord{\text{scalarFin}}\left(n, \nu\right).\mathord{\text{atPlace}}\left(w\right).1$ equals $\mathord{\text{diagonal}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{ν.1}}\left(w\right)\right)$.

$$
\begin{gathered}
\forall\, \nu,\; w : \mathord{\text{FinPlace}}\left(E\right), \\
\mathord{\text{scalarFin}}\left(n, \nu\right).\mathord{\text{atPlace}}\left(w\right).1 = \mathord{\text{diagonal}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{ν.1}}\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 334)**

```lean
@[simp] lemma scalarFin_atPlace ν (w : FinPlace E) : ((scalarFin n ν).atPlace w).1 =
  diagonal fun _ ↦ ν.1 w
```

## `pairWeilFinite_scalarFin`

**Lemma**

For any parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $a$, $b$, parameter $\nu$, $\mathord{\text{ν'}}$, $\mathord{\text{pairWeilFinite}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, a, b, \left(\mathord{\text{scalarFin}}\left(n, \nu\right), \mathord{\text{scalarFin}}\left(n', \mathord{\text{ν'}}\right)\right)\right)$ equals $\mathord{\text{pairChar}}\left(\left(s := 1\right), \left(s' := 1\right), a, b, \left(\left(1, \mathord{\text{scalarFin}}\left(n, \nu\right)\right), 1, \mathord{\text{scalarFin}}\left(n', \mathord{\text{ν'}}\right)\right)\right) \cdot \mathord{\text{pairWeilFinite}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, 1, 1, \left(1, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \frac{\mathord{\text{ν'}}}{\nu}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, a, b : \mathord{\text{AutChar}}\left(E\right),\; \nu, \mathord{\text{ν'}}, \\
\mathord{\text{pairWeilFinite}}\left(\mathord{\text{stdSpace}}\,\ldots, \mathord{\text{stdSpace}}\,\ldots, a, b, \left(\mathord{\text{scalarFin}}\left(n, \nu\right), \mathord{\text{scalarFin}}\left(n', \mathord{\text{ν'}}\right)\right)\right) = \mathord{\text{pairChar}}\left(\left(s := 1\right), \left(s' := 1\right), a, b, \left(\left(1, \mathord{\text{scalarFin}}\left(n, \nu\right)\right), 1, \mathord{\text{scalarFin}}\left(n', \mathord{\text{ν'}}\right)\right)\right) \cdot \mathord{\text{pairWeilFinite}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, 1, 1, \left(1, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \frac{\mathord{\text{ν'}}}{\nu}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 337)**

```lean
lemma pairWeilFinite_scalarFin (a b : AutChar E) ν ν' : pairWeilFinite (stdSpace ..) (stdSpace ..) a
  b (scalarFin n ν, scalarFin n' ν') = pairChar (s := 1) (s' := 1) a b ((1, scalarFin n ν), 1,
  scalarFin n' ν') • pairWeilFinite _ _ 1 1 (1, scalarFin _ (ν' / ν))
```

## `translateSum`

> The operator τ_N = ∑_y ϱ_f(−y/N as last column) ⊗ ϱ_f(−ȳ/N as last row) on finite data of
> two consecutive Hom spaces, y over n'-vectors of residues mod N at P.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 345)**

```lean
def translateSum := ∑ y : n' → P → ZMod N, TensorProduct.map (((stdSpace E (n ⊕ Unit)).hom
  (stdSpace ..)).heisFinPart fun p ↦ ite p.2.isRight (-residueOverN (y p.1)) 0) (((stdSpace ..).hom
  (stdSpace E (m ⊕ Unit))).heisFinPart fun p ↦ ite p.1.isRight (-star (residueOverN (y p.2))) 0)
```

## `Space.projOnFinPart`

> The projection `Space.projOn` on the vectors that are vacua above S, restricted to an
> endomorphism of the finite part `Space.finitePart` of 𝒮(V).

**Abbreviation**

Given parameter $s$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, parameter $S$, define $\mathord{\text{Space.projOnFinPart}}\left(s, V, S\right)$ as $\mathord{\text{V.projOn}}\left(S\right).1.\mathord{\text{restrict}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{projOn\_mem\_finitePart}}\right)$.

$$
\mathord{\text{Space.projOnFinPart}}\left(s, V, S\right) = \mathord{\text{V.projOn}}\left(S\right).1.\mathord{\text{restrict}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{projOn\_mem\_finitePart}}\right)
$$

**Lean declaration (line 351)**

```lean
abbrev Space.projOnFinPart {s} (V : Space E n s) S := (V.projOn S).1.restrict fun _ ↦
  projOn_mem_finitePart
```

## `detCharAt`

> For a Hecke character χ, the character g ↦ ∏_{w∈P} χ_w(det g_w) |det g_w|^(−k/2) of
> GL_n(∏_{w∈P} E_w), with values in ℂ^×.

**Definition**

Given parameter $\chi$, natural number $k$, define $\mathord{\text{detCharAt}}\left(\chi, k\right)$ as $\mathord{\text{localChar}}\left(P, \chi, -k\right).\mathord{\text{toUnitHom.comp}}\left(\mathord{\text{det}}\left(\left(n := n\right)\right)\right)$.

$$
\mathord{\text{detCharAt}}\left(\chi, k\right) = \mathord{\text{localChar}}\left(P, \chi, -k\right).\mathord{\text{toUnitHom.comp}}\left(\mathord{\text{det}}\left(\left(n := n\right)\right)\right)
$$

**Lean declaration (line 358)**

```lean
def detCharAt χ (k : ℕ) := (localChar P χ (-k)).toUnitHom.comp (det (n := n))
```

## `embedGL`

> The homomorphism GL_n(∏_{w∈P} E_w) → finite adelic unitary group placing the w-component of
> a matrix at the split place w, for each w in P.

**Definition**

define $\mathord{\text{embedGL}}$ as $\mathord{\text{atSplits}}\left(\mathord{\text{star\_notMem}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{.pi}}\left(\left(\mathord{\text{map}} \mathbin{<\!|} \mathord{\text{Pi.evalRingHom}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{GL}}\left(n, \mathord{\text{LocProd}}\left(P\right)\right) \mathbin{\text{→*}} \mathord{\text{Gf}}\left(E, n\right)$.

$$
\mathord{\text{embedGL}} = \mathord{\text{atSplits}}\left(\mathord{\text{star\_notMem}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{.pi}}\left(\left(\mathord{\text{map}} \mathbin{<\!|} \mathord{\text{Pi.evalRingHom}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 366)**

```lean
def embedGL : GL n (LocProd P) →* Gf E n :=
  (atSplits star_notMem).comp (.pi (map <| Pi.evalRingHom _ ·))
```

## `atPlaces_embedGL`

**Lemma**

$\mathord{\text{atPlaces}}\left(P, \mathord{\text{embedGL}}\left(g\right)\right)$ equals $g$.

$$
\mathord{\text{atPlaces}}\left(P, \mathord{\text{embedGL}}\left(g\right)\right) = g
$$

**Lean declaration (line 370)**

```lean
@[simp] lemma atPlaces_embedGL : atPlaces P (embedGL g) =
  g
```

## `embedGL_mem_supportedOn`

**Lemma**

$\mathord{\text{embedGL}}\left(g\right)$ belongs to $\mathord{\text{supportedOn}}\left(n, P\right)$.

$$
\mathord{\text{embedGL}}\left(g\right) \in \mathord{\text{supportedOn}}\left(n, P\right)
$$

**Lean declaration (line 374)**

```lean
lemma embedGL_mem_supportedOn : embedGL g ∈ supportedOn n P
```

## `disjoint_star`

**Lemma**

$\mathord{\text{Set.IsConjDisjoint}}\left(\left(E := E\right), P\right)$ holds.

$$
\mathord{\text{Set.IsConjDisjoint}}\left(\left(E := E\right), P\right)
$$

**Lean declaration (line 383)**

```lean
lemma disjoint_star : Set.IsConjDisjoint (E := E) P
```

## `natCast_mem`

**Lemma**

For any parameter $w$, if $w$ belongs to $P$, then $\uparrow N$ belongs to $\mathord{\text{w.1}}$.

$$
\begin{gathered}
\forall\, w, \\
w \in P\;\Longrightarrow \\
\uparrow N \in \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 385)**

```lean
lemma natCast_mem : ∀ w ∈ P, ↑N ∈ w.1
```

## `mem_integralAbove_of_inclGL_eq`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, parameter $a$, assuming $\mathord{\text{inclGL}}\left(a\right)$ equals $\mathord{\text{atPlaces}}\left(P, g\right)$ (denoted by $e$), $g$ belongs to $\mathord{\text{integralAbove}}\left(n, N\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gf}}\left(E, n\right),\; a,\; e : \mathord{\text{inclGL}}\left(a\right) = \mathord{\text{atPlaces}}\left(P, g\right), \\
g \in \mathord{\text{integralAbove}}\left(n, N\right)
\end{gathered}
$$

**Lean declaration (line 387)**

```lean
lemma mem_integralAbove_of_inclGL_eq {g : Gf E n} {a} (e : inclGL a = atPlaces P g) :
  g ∈ integralAbove n N
```

## `reduction_eq_iff_idem_mul_mem`

**Lemma**

For any parameter $x$, $c$, $u$, assuming $\mathord{\text{x.1}}$ equals $\mathord{\text{evalPlaces}}\left(P, N \cdot u\right)$ (denoted by $e$), $\mathord{\text{reduction}}\left(x\right)$ equals $c$ if and only if $\mathord{\text{idem}}\left(P\right) \cdot \left(u - \mathord{\text{residueOverN}}\left(c\right)\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\begin{gathered}
\forall\, x, c, u,\; e : \mathord{\text{x.1}} = \mathord{\text{evalPlaces}}\left(P, N \cdot u\right), \\
\mathord{\text{reduction}}\left(x\right) = c \iff \mathord{\text{idem}}\left(P\right) \cdot \left(u - \mathord{\text{residueOverN}}\left(c\right)\right) \in \mathord{\text{Ô}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 395)**

```lean
lemma reduction_eq_iff_idem_mul_mem {x c u} (e : x.1 = evalPlaces P (N * u)) : reduction x = c ↔
  idem P * (u - residueOverN c) ∈ Ô E
```

## `exists_embedGL_scalar_eq_scalarFin`

> Assume `IsSplitLevel` P N, w ∈ P, and ν an integral norm-one finite adele equal to 1 off w, w̄.
> Then the scalar matrix ν comes, by `IsSplitLevel.embedGL`, from an integral unit scalar x of ∏_{P}
> E_v with x ≡ 1 at all v ≠ w.

**Lemma**

For any parameter $\nu$, parameter of type $P$ $w$, assuming $\uparrow \nu$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and (For any parameter $v$, if $v$ does not equal $\mathord{\text{w.1}}$ and $\mathord{\text{star}}\left(v\right)$ does not equal $w$, then $\mathord{\text{ν.1}}\left(v\right)$ equals $1$) (denoted by $a$), There exists parameter of type $\mathord{\text{Oˣ}}$ $x$ such that (For any parameter $v$, if $v$ does not equal $w$, then $\mathord{\text{h.reduction}}\left(x, v\right)$ equals $1$) and $\mathord{\text{h.embedGL}}\left(\mathord{\text{inclGL}}\left(\mathord{\text{scalar}}\left(n, x\right)\right)\right)$ equals $\mathord{\text{scalarFin}}\left(n, \nu\right)$.

$$
\begin{gathered}
\forall\, \nu,\; w : P,\; a : \uparrow \nu \in \mathord{\text{Ô}}\left(E\right) \land \left(\forall\, v,\quad v \ne \mathord{\text{w.1}} \Longrightarrow \mathord{\text{star}}\left(v\right) \ne w \Longrightarrow \mathord{\text{ν.1}}\left(v\right) = 1\right), \\
\exists\, x : \mathord{\text{Oˣ}},\quad \left(\forall\, v,\quad v \ne w \Longrightarrow \mathord{\text{h.reduction}}\left(x, v\right) = 1\right) \land \mathord{\text{h.embedGL}}\left(\mathord{\text{inclGL}}\left(\mathord{\text{scalar}}\left(n, x\right)\right)\right) = \mathord{\text{scalarFin}}\left(n, \nu\right)
\end{gathered}
$$

**Lean declaration (line 402)**

```lean
lemma exists_embedGL_scalar_eq_scalarFin {ν} (w : P) (a : ↑ν ∈ Ô E ∧ ∀ v ≠ w.1, star v ≠ w →
  ν.1 v = 1) : ∃ x : Oˣ, (∀ v ≠ w, h.reduction x v = 1) ∧ h.embedGL (inclGL (scalar n x)) =
  scalarFin n ν
```

## `name`

> The linear map sending a function on n'×n matrices over ∏_{w∈P} E_w to the operator it names
> (`Space.name`) on the finite part of Hom(I_n, I_{n'}).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 414)**

```lean
def name [h : IsSplitLevel P N] := (by apply LinearMap.mk₂ ℂ fun F v ↦
  ⟨_, name_mem_finitePart P (F ∘ (vecToMat · |>.map (evalPlaces P))) v.2⟩ <;> simp [Pi.add_comp,
  Pi.smul_comp] : _ →ₗ[ℂ] finitePart (hom (stdSpace E n) (stdSpace E n')) →ₗ[ℂ] finitePart _)
```

## `liftFn_eq_residueDatum`

**Lemma**

$\mathord{\text{h.liftFn}}\left(f\right) \circ \left(\mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\mathord{\text{evalPlaces}}\left(\mathord{\text{\_}}\right)\right)\right)$ equals $\mathord{\text{residueDatum}}\left(\mathord{\text{\_}}, T \mapsto f\left(\mathord{\text{of}}\left(i, j, w \mapsto \mathord{\text{residueEquiv}}\left(w, T\left(w, i, j\right)\right)\right)\right)\right)$.

$$
\mathord{\text{h.liftFn}}\left(f\right) \circ \left(\mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\mathord{\text{evalPlaces}}\left(\mathord{\text{\_}}\right)\right)\right) = \mathord{\text{residueDatum}}\left(\mathord{\text{\_}}, T \mapsto f\left(\mathord{\text{of}}\left(i, j, w \mapsto \mathord{\text{residueEquiv}}\left(w, T\left(w, i, j\right)\right)\right)\right)\right)
$$

**Lean declaration (line 419)**

```lean
lemma liftFn_eq_residueDatum : h.liftFn f ∘ (vecToMat · |>.map (evalPlaces _)) = residueDatum _
    fun T ↦ f (of fun i j w ↦ residueEquiv w (T w i j))
```

## `isSchwartzBruhat_liftFn`

**Typeclass instance**

provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(P, \left(\mathord{\text{h.liftFn}}\left(f\right) \circ \left(\mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\mathord{\text{evalPlaces}}\left(\mathord{\text{\_}}\right)\right)\right)\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(P, \left(\mathord{\text{h.liftFn}}\left(f\right) \circ \left(\mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\mathord{\text{evalPlaces}}\left(\mathord{\text{\_}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 423)**

```lean
instance isSchwartzBruhat_liftFn : IsSchwartzBruhat P (h.liftFn f ∘ (vecToMat · |>.map
  (evalPlaces _)))
```

## `pairWeilFinite_name`

> Let g, k be supported on P ∪ P̄ and f a function of residue matrices mod N. For every finite
> datum v, ω_{a,b}(g,k) sends the operator named by f applied to v to that named by S ↦
> f(k⁻¹Sg) applied to v, times explicit characters `IsSplitLevel.detCharAt` of g⁻¹ and k.

**Lemma**

For any parameter $k$, $v$, $\mathord{\text{pairWeilFinite}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a, b, \left(\mathord{\text{embedGL}}\left(g\right), \mathord{\text{h.embedGL}}\left(k\right)\right), \mathord{\text{name}}\left(\mathord{\text{liftFn}}\left(f\right), v\right)\right)$ equals $\left(\mathord{\text{detCharAt}}\left(\mathord{\text{b.spaceChar}}\left(\mathord{\text{card}}\left(n'\right)\right), \mathord{\text{card}}\left(n'\right), g\right)^{-1} \cdot \mathord{\text{detCharAt}}\left(\mathord{\text{a.spaceChar}}\left(\mathord{\text{card}}\left(n\right)\right), \mathord{\text{card}}\left(n\right), k\right)\right) \cdot \mathord{\text{h.name}}\left(\left(\mathord{\text{liftFn}}\left(f\right) \mathbin{<\!|} k^{-1}.1 \cdot \mathord{\cdot} \cdot \mathord{\text{g.1}}\right), v\right)$.

$$
\begin{gathered}
\forall\, k, v, \\
\mathord{\text{pairWeilFinite}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a, b, \left(\mathord{\text{embedGL}}\left(g\right), \mathord{\text{h.embedGL}}\left(k\right)\right), \mathord{\text{name}}\left(\mathord{\text{liftFn}}\left(f\right), v\right)\right) = \left(\mathord{\text{detCharAt}}\left(\mathord{\text{b.spaceChar}}\left(\mathord{\text{card}}\left(n'\right)\right), \mathord{\text{card}}\left(n'\right), g\right)^{-1} \cdot \mathord{\text{detCharAt}}\left(\mathord{\text{a.spaceChar}}\left(\mathord{\text{card}}\left(n\right)\right), \mathord{\text{card}}\left(n\right), k\right)\right) \cdot \mathord{\text{h.name}}\left(\left(\mathord{\text{liftFn}}\left(f\right) \mathbin{<\!|} k^{-1}.1 \cdot \mathord{\cdot} \cdot \mathord{\text{g.1}}\right), v\right)
\end{gathered}
$$

**Lean declaration (line 430)**

```lean
lemma pairWeilFinite_name k v : pairWeilFinite _ _ a b (embedGL g,
  h.embedGL k) (name (liftFn f) v) = ((detCharAt (b.spaceChar (card n')) (card n')
  g)⁻¹ * detCharAt (a.spaceChar (card n)) (card n) k) • h.name (liftFn f <| k⁻¹.1 * · * g.1) v
```

## `detCharAt_inclGL`

> Let χ(x) = a(x/x̄)υ(x)^(−i), with a(x/x̄) unramified at each w in P. Then
> ∏_{w∈P} χ_w(det g)·|det g|_w^(−k/2) = 1 for every k and every g in ∏_{w∈P} GL_n(O_w).

**Lemma**

For any parameter of type $\forall\, w,\quad w \in P \Longrightarrow \mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{a.baseChange.finPart}}, w\right)$ $c$, parameter $i$, $k$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, $\mathord{\text{detCharAt}}\left(\mathord{\text{a.spaceChar}}\left(i\right), k, \mathord{\text{inclGL}}\left(\left(P := P\right), g\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, c : \forall\, w,\quad w \in P \Longrightarrow \mathord{\text{CharUnramifiedAt}}\left(\mathord{\text{a.baseChange.finPart}}, w\right),\; i, k,\; g : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right), \\
\mathord{\text{detCharAt}}\left(\mathord{\text{a.spaceChar}}\left(i\right), k, \mathord{\text{inclGL}}\left(\left(P := P\right), g\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 441)**

```lean
lemma detCharAt_inclGL (c : ∀ w ∈ P, CharUnramifiedAt a.baseChange.finPart w) i k (g : GL n _) :
    detCharAt (a.spaceChar i) k (inclGL (P := P) g) = 1
```

## `norm_detCharAt_diagN_anti`

> Let P satisfy `IsSplitLevel`, ι : ℂ → ℂ_N be a ring map, k ≤ k′. At g = diag(1, …, 1, N) on S
> (of any ranks), the N-adic size of ι(∏_{w∈P} χ_w(det g)·|det g|_w^(−k/2)) does not increase
> from k to k′.

**Lemma**

For any parameter of type $\mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[N\right]$ $\iota$, parameter $\chi$, $k$, $k'$, assuming $k$ is less than or equal to $k'$ (denoted by $e$), $\left\lVert \iota\left(\mathord{\text{detCharAt}}\left(\chi, k', \mathord{\text{h.diagN}}\left(n, S\right)\right)\right) \right\rVert$ is less than or equal to $\left\lVert \iota\left(\mathord{\text{detCharAt}}\left(\chi, k, \mathord{\text{h.diagN}}\left(n', S\right)\right)\right) \right\rVert$.

$$
\begin{gathered}
\forall\, \iota : \mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[N\right],\; \chi, k, k',\; e : k \le k', \\
\left\lVert \iota\left(\mathord{\text{detCharAt}}\left(\chi, k', \mathord{\text{h.diagN}}\left(n, S\right)\right)\right) \right\rVert \le \left\lVert \iota\left(\mathord{\text{detCharAt}}\left(\chi, k, \mathord{\text{h.diagN}}\left(n', S\right)\right)\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 451)**

```lean
lemma norm_detCharAt_diagN_anti {ι : ℂ →+* ℂ_[N]} {χ k k'} (e : k ≤ k') :
    ‖ι (detCharAt χ k' (h.diagN n S))‖ ≤ ‖ι (detCharAt χ k (h.diagN n' S))‖
```

## `diagN_eq_sdiff_mul`

> For any finite set S of places, the element diag(1, …, 1, N) at all places of P is the
> product of its part at P ∖ S and its part at P ∩ S.

This declaration is shown in the original Lean. Expected ), found \.

**Lean declaration (line 460)**

```lean
lemma diagN_eq_sdiff_mul S : h.diagN n P =
  diagN n (P \ S) * diagN n S := by simp_all [diagN, ← map_mul, Pi.mul_def]
```

## `exists_sub_residueOverN_mem_iff`

> Let P satisfy `IsSplitLevel` for a prime N. For a finite adele z there is b in (ℤ/N)^P such
> that, for every y in (ℤ/N)^P, z − y/N is integral at P exactly when Nz is integral at P and
> y = b.

**Lemma**

For any parameter $z$, There exists parameter $b$ such that For any parameter of type $P \to \mathord{\text{ZMod}}\left(N\right)$ $y$, $\mathord{\text{idem}}\left(P\right) \cdot \left(z - \mathord{\text{residueOverN}}\left(y\right)\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$ if and only if ($\mathord{\text{idem}}\left(P\right) \cdot \left(N \cdot z\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and $b$ equals $y$).

$$
\begin{gathered}
\forall\, z, \\
\exists\, b,\quad \forall\, y : P \to \mathord{\text{ZMod}}\left(N\right),\quad \mathord{\text{idem}}\left(P\right) \cdot \left(z - \mathord{\text{residueOverN}}\left(y\right)\right) \in \mathord{\text{Ô}}\left(E\right) \iff \mathord{\text{idem}}\left(P\right) \cdot \left(N \cdot z\right) \in \mathord{\text{Ô}}\left(E\right) \land b = y
\end{gathered}
$$

**Lean declaration (line 467)**

```lean
lemma exists_sub_residueOverN_mem_iff z : ∃ b, ∀ y : P → ZMod N, idem P * (z - residueOverN y) ∈ Ô
  E ↔ idem P * (N * z) ∈ Ô E ∧ b = y
```

## `translateSum_eq_sum_name`

> Let P, S satisfy `IsSplitLevel` for N with P ∪ P̄ = S ∪ S̄, and u, u' be the projections
> `Space.projOn` S of v, v'. Then τ_N(u ⊗ u') at S is ∑_z (𝐛_z(·D) ⊗ v) ⊗ (𝐜_z(D'·) ⊗ v'),
> names at P, with D, D' = diag(1, …, 1, N) on P ∩ S, P ∖ S.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 479)**

```lean
lemma translateSum_eq_sum_name (h' : IsSplitLevel S N) v v' :
  translateSum n n' S N m (projOnFinPart _ S v ⊗ₜ projOnFinPart _ S v') = ∑ z, h.name (lastColDatum
  z <| · * (h.diagN n S).1) v ⊗ₜ h.name (charDatum z <| (h.diagN m (P \ S)).1 * ·) v' := by
  let j : 𝔸f E := idem P; let ε : 𝔸f E := idem S
  have a : ε * star ε = 0 ∧ j + star j = ε + star ε := by
    simp [j, ε, DFunLike.ext_iff]; grind [IsSplitLevel]
  have r (y : S → ZMod N) : let x := residueOverN y; (ε + star ε) * x = x ∧ (ε + star ε) * star x =
      star x ∧ star x * x = 0 := by grind
  apply Module.Flat.tensorProduct_mapIncl_injective_of_left
  refine .trans ?_ (.trans (congrArg (TensorProduct.map ((apply ℂ _ v.1).1 ∘ₗ Space.name _ P)
    ((apply ℂ _ v'.1).1 ∘ₗ Space.name _ P)) (?_ : ∑ y : n' → S → ZMod N, schrodingerAct P (fun p ↦
    ite p.2.isRight (-residueOverN (y p.1)) 0) (boxIndicator _ P) ⊗ₜ schrodingerAct P (fun p ↦
    ite p.1.isRight (-star (residueOverN
    (y p.2))) 0) (boxIndicator _ P) = ∑ z, _ ⊗ₜ _)) (by simp_rw [map_sum]; rfl))
  · simp [j, ε, translateSum, *, mul_comm (residueOverN _), projOn, finHeisOp, semichar,
      idem_conjClosure_eq_add_star,
      name_schrodingerAct_boxIndicator, ↓disjoint_star (N := N), Pi.smul_def, apply_ite]
  refine sub_eq_zero.1 (tensor_eq_zero_of_separating (f := .proj) funext _ fun T ↦
    funext fun R ↦ ?_)
  simp
  let p := 1 + ε * (N - 1)
  have k x : j * x ∈ Ô E ∧ j * star x ∈ Ô E ↔ ε * x ∈ Ô E ∧ ε * star x ∈ Ô E := by
    grind [IsSplitLevel, star_star, idem_mul_mem_Ô, v_star_apply]
  have e t s : ∃ b, ∀ y : S → ZMod N, j * (t - residueOverN y) ∈ Ô E ∧ j * (s - star
    (residueOverN y)) ∈ Ô E ↔ (j * (t * p) ∈ Ô E ∧ j * ((N + 1 - p) * s) ∈ Ô E) ∧ b = y := by
    let z := j * t + star (j * s); peel h'.exists_sub_residueOverN_mem_iff z with b y _
    obtain ⟨c, d⟩ := k (z - residueOverN y), k (p * z); simp [z, p] at c d
    grind [idem_mul_star h.disjoint_star]
  choose b e using fun i ↦ e (T (i, .inr ())) (R (.inr (), i))
  have : (diagN n S).1 = diagonal (evalPlaces P <| ite ·.isLeft 1 p) ∧ (diagN m (P \ S)).1 =
    diagonal (evalPlaces P <|
    ite ·.isLeft 1 (N + 1 - p)) := by simp +contextual [diagN, funext_iff, apply_ite, p, ε]
  simp [this, show ∀ x, evalPlaces P x ∈ O ↔ j * x ∈ Ô E by simp [j], ← map_mul, vecToMat,
    schrodingerAct, ← ite_and, mem_integralBox, -idem_mul_mem_Ô, ← AddChar.map_add_eq_mul,
    liftFn_apply, ← map_sum, sum_prod_type]
  clear * - h r e; rw [Fintype.sum_eq_single b fun y ↦ by have e i := e i (y i); grind]
  replace e i := e i (b i); repeat split
  generalize k : h.reduction _ = c
  apply psi₀_congr 0 (sub_mem (sum_mem (t := univ) fun i _ ↦ ((e i).2 (by simp [*])).elim mul_mem)
    ((reduction_eq_iff_idem_mul_mem (u := ∑ i,
    R (.inr (), i) * T (i, .inr ())) (by simp [-map_mul]; grind)).1 k))
  simp [← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib, ← sub_add, mul_sub]
  all_goals grind
```

## Lean context

```lean
noncomputable section

section

open Matrix Finset Function MulAction GeneralLinearGroup SemilocalField Valued WithZero MatMul Fint
  Ring

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] {P S :
  Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [Fintype n'] (y : P → ZMod N)

omit [WeilData E] [Fact N.Prime] in

omit [WeilData E] in

namespace IsSplitLevel

variable (n S) in

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P))) (π' :
  Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

omit [WeilData E] in

attribute [-simp] Subtype.forall Subtype.exists

variable {π} {π'} {φ : ↑π} {L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] ↑π →ₗ[ℂ] ↑π'}
  {γ : ℂ} (H : LiftLaw π π' L γ)

attribute [local simp] Units.smul_def smul_smul lastColDatum lastRowDatum fourierOp liftFn_apply
  mulVec_apply_eq_sum mul_apply_eq_vecMul

section

omit [WeilData E]

end

omit [WeilData E] in

include H

omit [WeilData E] in

omit [WeilData E] in

omit H

end IsSplitLevel

open Pointwise TensorProduct

variable {E : Type} {M : Type _} [Field E] [CMType E] [AddCommGroup M] [Module ℚ M]
  [Module ℂ M] {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → _} {K : ∀ j, _}
  {φ : AlgForm (E := E) (n 0) κ (e 0)}
  (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j)) [∀ j, IsLevel (K j)]
  (a : ∀ j, Gf E (n j)) (Φ : ∀ j, _)

attribute [local simp] Kernel.lift_equivariant Kernel.ω_ω chain compUpTo

end

open Matrix GeneralLinearGroup Fintype WeilData Finset Gf stdLattice Space ContinuousLinearMap
  SemilocalField NeZero

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] {m : Type} [Fintype m]

omit [WeilData E] in

variable (n n' P N m) in

namespace IsSplitLevel

variable [h : IsSplitLevel P N] (g : GL n (LocProd P))

attribute [local simp] mem_O_locProd idem_mul_mem_Ô detCharAt idem_apply ne dotProduct mul_sum

omit [WeilData E] [Fact N.Prime] in

omit [WeilData E] [Fact N.Prime] in

include h

section

omit [WeilData E] [Fact N.Prime]

end

omit [WeilData E] in

omit [WeilData E] in

variable (f : Matrix n' n _ → ℂ) (a b : AutChar E)

omit [WeilData E] in

omit [Fact N.Prime] h in

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

attribute [local grind .] idem_mul_residueOverN idem_mul_self star_mul'
```
