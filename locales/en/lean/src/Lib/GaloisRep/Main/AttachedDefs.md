# Mathematical notes on `AttachedDefs.lean`

Source file `src/Lib/GaloisRep/Main/AttachedDefs.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Definition of attached representation and statement of the main theorem.

## `Attached`

> ρ is continuous and semisimple, j is open, and for each η > 0, most Frobenii s at w have
> det(X − ρ(x)) coefficientwise within η of ιP_w whenever j(x) = s.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 16)**

```lean
def Attached {H} [Group H] [TopologicalSpace H] (ρ : H →* GL n (PadicAlgCl ℓ)) (j : H → Gal(Ω/E) :=
    by exact id) := Continuous ρ ∧ IsTraceNondeg ρ ∧ IsOpenMap j ∧ ∀ η > 0, ∀ᶠ y in mostFrobenii E,
  ∀ x, j x = y.frob → ∀ i, ‖((ρ x).1.charpoly - .map ιℓ.toRingHom (P y.w)).coeff i‖ ≤ η
```

## `SphericalCompat`

> Every eigenform f on the standard space has an attached r; if K_w fixes f, every attached r is
> unramified or crystalline at w, with the jumps of κ in rank N, and ιQ kills geometric Frobenius when
> f has Hecke polynomial Q at w.

**Definition of the proposition**

For any parameter $N$, $w$, For any parameter $P$, $\kappa$, $f$, if $f$ belongs to $\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{forms}}\left(\kappa\right)$ and $\mathord{\text{IsEigenform}}\left(f, P\right)$ holds, then (There exists parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right)$ $r$ such that $\mathord{\text{Attached}}\left(P, r\right)$ holds) and (For any parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right)$ $r$, if $\mathord{\text{Attached}}\left(P, r\right)$ holds and $f$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{rightRegular}}\left(\mathbb{C}\,\ldots\right), \mathord{\text{maxCompactAt}}\left(n, w\right), 1\right)$, then For any parameter $A$, if $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ holds, then $\mathord{\text{IsGoodAt}}\left(r, A\right)$ holds and ($\mathord{\text{HasJumpsAt}}\left(r, A, \mathord{\text{jumps}}\left(\kappa, N\right)\right)$ holds and (For any parameter $\mathord{\text{hw}}$, $Q$, if $\mathord{\text{HasHeckePolyAt}}\left(f, w, \mathord{\text{hw}}, Q\right)$ holds, then For any parameter $s$, if $\mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}, s^{-1}\right)$ holds, then $\mathord{\text{PolyKillsAt}}\left(r, A, s, \mathord{\text{Q.map}}\left(\mathord{\text{ιℓ.toRingHom}}\right)\right)$ holds))).

$$
\begin{gathered}
\forall\, N, w, \\
\forall\, P, \kappa, f, \\
f \in \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{forms}}\left(\kappa\right)\;\Longrightarrow \\
\mathord{\text{IsEigenform}}\left(f, P\right)\;\Longrightarrow \\
\left(\exists\, r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right),\quad \mathord{\text{Attached}}\left(P, r\right)\right) \land \left(\forall\, r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right),\quad \mathord{\text{Attached}}\left(P, r\right) \Longrightarrow f \in \mathord{\text{levelSpace}}\left(\mathord{\text{rightRegular}}\left(\mathbb{C}\,\ldots\right), \mathord{\text{maxCompactAt}}\left(n, w\right), 1\right) \Longrightarrow \left(\forall\, A,\quad \mathord{\text{IsPlaceOver}}\left(A, w\right) \Longrightarrow \mathord{\text{IsGoodAt}}\left(r, A\right) \land \mathord{\text{HasJumpsAt}}\left(r, A, \mathord{\text{jumps}}\left(\kappa, N\right)\right) \land \left(\forall\, \mathord{\text{hw}}, Q,\quad \mathord{\text{HasHeckePolyAt}}\left(f, w, \mathord{\text{hw}}, Q\right) \Longrightarrow \left(\forall\, s,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}, s^{-1}\right) \Longrightarrow \mathord{\text{PolyKillsAt}}\left(r, A, s, \mathord{\text{Q.map}}\left(\mathord{\text{ιℓ.toRingHom}}\right)\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
def SphericalCompat N w := ∀ ⦃P κ f⦄, f ∈ (stdSpace ..).forms κ → IsEigenform f P →
  (∃ r : GalRep ℓ E n, Attached P r) ∧ ∀ ⦃r : GalRep ℓ E n⦄, Attached P r → f ∈ levelSpace
  (rightRegular ℂ ..) (maxCompactAt n w) 1 → ∀ A, IsPlaceOver A w → IsGoodAt r A ∧
  HasJumpsAt r A (jumps κ N) ∧ ∀ hw Q,
  HasHeckePolyAt f w hw Q → ∀ s, IsFrob A w.q s⁻¹ → PolyKillsAt r A s (Q.map ιℓ.toRingHom)
```

## `isRoot_of_isRoot_charpoly`

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{Matrix}}\left(n, n, K\right)$ $M$, parameter $P$, $x$, assuming $K$ is a field and $\mathord{\text{Polynomial.aeval}}\left(M, P\right)$ equals $0$ (denoted by $h$), if $\mathord{\text{M.charpoly.IsRoot}}\left(x\right)$ holds, then $\mathord{\text{P.IsRoot}}\left(x\right)$ holds.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; M : \mathord{\text{Matrix}}\left(n, n, K\right),\; P, x,\; h : \mathord{\text{Polynomial.aeval}}\left(M, P\right) = 0, \\
\mathord{\text{M.charpoly.IsRoot}}\left(x\right)\;\Longrightarrow \\
\mathord{\text{P.IsRoot}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma isRoot_of_isRoot_charpoly {K} [Field K] {M : Matrix n n K} {P x} (h : Polynomial.aeval M P =
  0) : M.charpoly.IsRoot x → P.IsRoot x
```

## Lean context

```lean
variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} {n} [Field E] [NumberField E] [Algebra E Ω]
  [Fintype n] [NumberField.IsCMField E] (P : FinPlace E → _)

variable (E n) in

variable (E : Type) (n : _) [Field E] [CMType E] [Algebra E Ω] [Fintype n] in
```
