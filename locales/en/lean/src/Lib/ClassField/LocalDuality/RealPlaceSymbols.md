# Mathematical notes on `RealPlaceSymbols.lean`

Source file `src/Lib/ClassField/LocalDuality/RealPlaceSymbols.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles
> (known result; see Lib.ClassField.LocalDuality.CrystallineDuality).
> 
> Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
> (known result; see Lib.ClassField.Local.ArtinMapAtPlace).
> 
> This file: Invariant map Br(k) ≅ Q/Z of a henselian local field and its functoriality. Number of
> Kummer cocycles; finiteness of local 1-cocycles of finite modules. The local Artin map sends
> uniformisers to geometric Frobenius elements. Order bound for orthogonal cocycle groups, the
> inequality for local Tate duality. Complex conjugations; symbol of a totally positive element dies
> keeping real places real.

## `mem_zmultiples_of_resH2_eq_zero`

> Over a local field k, let V be open normal in Γ and β in H²(Γ, Ω^×) die on V, with nβ = 0 only
> for n divisible by [Γ : V]. Then every class that dies on V is a multiple of β.

**Lemma**

For any parameter $\beta$, $x$, assuming an instance of $\mathord{\text{V.Normal}}$ is available and $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \beta\right)$ equals $0$ (denoted by $b$) and For any parameter $n$, if $n \cdot \beta$ equals $0$, then $\mathord{\text{V.index}}$ divides $n$ (denoted by $H$) and $\mathord{\text{resH2}}\left(\mathord{\text{\_}}, V, x\right)$ equals $0$ (denoted by $a$), $x$ belongs to $\mathord{\text{AddSubgroup.zmultiples}}\left(\beta\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{V.Normal}}\right],\; \beta, x,\; b : \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \beta\right) = 0,\; H : \forall\, n,\quad n \cdot \beta = 0 \Longrightarrow \mathord{\text{V.index}} \mid n,\; a : \mathord{\text{resH2}}\left(\mathord{\text{\_}}, V, x\right) = 0, \\
x \in \mathord{\text{AddSubgroup.zmultiples}}\left(\beta\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma mem_zmultiples_of_resH2_eq_zero [V.Normal] {β x} (b : (unitsModule Γ).resH2 V β = 0) (H : ∀ n,
    n • β = 0 → V.index ∣ n) (a : resH2 _ V x = 0) : x ∈ AddSubgroup.zmultiples β
```

## `isClassOfInv_classOfInv`

> For a local field k, the map c = `classOfInv` from ℚ/ℤ to H²(Γ, Ω^×) is injective, and
> the symbol (χ, w) equals n·c(χ(φ)) for unramified χ, any Frobenius φ and any Γ-invariant w
> of order n.

**Lemma**

$\mathord{\text{IsClassOfInv}}\left(\Gamma, k, A, \mathord{\text{classOfInv}}\left(\Gamma, k, A\right)\right)$ holds.

$$
\mathord{\text{IsClassOfInv}}\left(\Gamma, k, A, \mathord{\text{classOfInv}}\left(\Gamma, k, A\right)\right)
$$

**Lean declaration (line 55)**

```lean
lemma isClassOfInv_classOfInv : IsClassOfInv Γ k A (classOfInv Γ k A)
```

## `pairMapH2_classOfInv`

> Let k, k' be local, j : Ω → Ω' equivariant along φ : Γ' → Γ, j⁻¹A' = A, q' = q^f, and ord w
> = 1, ord' j(w) = e for a Γ-fixed w. Then (φ, j) sends the class in H²(Γ, Ω^×) of invariant r
> to that of invariant ef·r.

**Lemma**

For any type $\mathord{\text{Γ'}}$, $k'$, $\mathord{\text{Ω'}}$, parameter $A'$, parameter of type $\mathord{\text{Γ'}} \to \mathord{\text{ₜ}} \cdot \Gamma$ $\varphi$, parameter of type $\Omega \mathbin{\text{→+*}} \mathord{\text{Ω'}}$ $j$, natural number $e$, $f$, parameter of type $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{H0}}$ $w$, parameter $r$, assuming $\mathord{\text{Γ'}}$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(\mathord{\text{Γ'}}\right)$ is available and $k'$ is a field and $\mathord{\text{Ω'}}$ is a field and an instance of $\mathord{\text{Algebra}}\left(k', \mathord{\text{Ω'}}\right)$ is available and an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Γ'}}, \mathord{\text{Ω'}}\right)$ is available and an instance of $\mathord{\text{IsLocalGalois}}\left(\mathord{\text{Γ'}}, k', A'\right)$ is available and $\mathord{\text{A'.comap}}\left(j\right)$ equals $A$ (denoted by $\mathord{\text{hA}}$) and For any parameter $g$, $x$, $j\left(\varphi\left(g\right) \cdot x\right)$ equals $g \cdot j\left(x\right)$ (denoted by $H$) and $\mathord{\text{ordRat}}\left(k, A, w\right)$ equals $1$ and $\mathord{\text{ordRat}}\left(k', A', \mathord{\text{Units.map}}\left(j\right).\mathord{\text{toAdditive}}\left(\mathord{\text{w.1}}\right)\right)$ equals $e$ (denoted by $\mathord{\text{he}}$) and $\mathord{\text{residueCard}}\left(k', A'\right)$ equals $\mathord{\text{residueCard}}\left(k, A\right)^{f}$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{pairMapH2}}\left(\varphi, \mathord{\text{Units.map}}\left(j\right).\mathord{\text{toAdditive.toIntLinearMap}}, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right)$ equals $\mathord{\text{classOfInv}}\left(\mathord{\text{\_}}, k', A', \left(e \cdot f\right) \cdot r\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{Γ'}}, k', \mathord{\text{Ω'}} : \mathord{\text{Type}},\; \left[\mathord{\text{Group}}\left(\mathord{\text{Γ'}}\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\mathord{\text{Γ'}}\right)\right],\; \left[\mathord{\text{Field}}\left(k'\right)\right],\; \left[\mathord{\text{Field}}\left(\mathord{\text{Ω'}}\right)\right],\; \left[\mathord{\text{Algebra}}\left(k', \mathord{\text{Ω'}}\right)\right],\; \left[\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Γ'}}, \mathord{\text{Ω'}}\right)\right],\; A',\; \left[L' : \mathord{\text{IsLocalGalois}}\left(\mathord{\text{Γ'}}, k', A'\right)\right],\; \varphi : \mathord{\text{Γ'}} \to \mathord{\text{ₜ}} \cdot \Gamma,\; j : \Omega \mathbin{\text{→+*}} \mathord{\text{Ω'}},\; \mathord{\text{hA}} : \mathord{\text{A'.comap}}\left(j\right) = A,\; H : \forall\, g, x,\quad j\left(\varphi\left(g\right) \cdot x\right) = g \cdot j\left(x\right),\; e, f\in \mathbb{N},\; w : \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{H0}},\; \mathord{\text{he}} : \mathord{\text{ordRat}}\left(k, A, w\right) = 1 \land \mathord{\text{ordRat}}\left(k', A', \mathord{\text{Units.map}}\left(j\right).\mathord{\text{toAdditive}}\left(\mathord{\text{w.1}}\right)\right) = e,\; \mathord{\text{hf}} : \mathord{\text{residueCard}}\left(k', A'\right) = \mathord{\text{residueCard}}\left(k, A\right)^{f},\; r, \\
\mathord{\text{pairMapH2}}\left(\varphi, \mathord{\text{Units.map}}\left(j\right).\mathord{\text{toAdditive.toIntLinearMap}}, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right) = \mathord{\text{classOfInv}}\left(\mathord{\text{\_}}, k', A', \left(e \cdot f\right) \cdot r\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma pairMapH2_classOfInv {Γ' k' Ω' : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k'] [Field Ω']
  [Algebra k' Ω'] [MulSemiringAction Γ' Ω'] {A'} [L' : IsLocalGalois Γ' k' A'] (φ : Γ' →ₜ* Γ) (j :
  Ω →+* Ω') (hA : A'.comap j = A) (H : ∀ g x, j (φ g • x) = g • j x) {e f : ℕ} {w :
  (unitsModule Γ).H0} (he : ordRat k A w = 1 ∧ ordRat k' A' ((Units.map j).toAdditive w.1) =
  e) (hf : residueCard k' A' = residueCard k A ^ f) r : (pairMapH2 φ (Units.map
  j).toAdditive.toIntLinearMap) (classOfInv Γ k A r) = classOfInv _ k' A' ((e * f) • r)
```

## `_root_.resH2_classOfInv`

> Restriction multiplies the invariant by the degree: for k local and V open in Γ with fixed
> field k'', the Brauer class `classOfInv` of r ∈ ℚ/ℤ for k restricts to the class of
> [Γ:V]·r for k''.

**Lemma**

For any parameter $r$, $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right)$ equals $\mathord{\text{classOfInv}}\left(\mathord{\text{\_}}, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{V.1}}\right), A, \mathord{\text{V.index}} \cdot r\right)$.

$$
\begin{gathered}
\forall\, r, \\
\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right) = \mathord{\text{classOfInv}}\left(\mathord{\text{\_}}, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{V.1}}\right), A, \mathord{\text{V.index}} \cdot r\right)
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma _root_.resH2_classOfInv {r} : (unitsModule Γ).resH2 V (classOfInv Γ k A r) = classOfInv _
  (fixedFieldOf V.1) A (V.index • r)
```

## `resH2_classOfInv_eq_zero`

**Lemma**

For any parameter $r$, assuming $\mathord{\text{V.index}} \cdot r$ equals $0$ (denoted by $h$), $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, r,\; h : \mathord{\text{V.index}} \cdot r = 0, \\
\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma resH2_classOfInv_eq_zero {r} (h : V.index • r = 0) : (unitsModule Γ).resH2 V
    (classOfInv Γ k A r) = 0
```

## `classOfInv_bijective`

> Brauer group of a local field, ℚ/ℤ ≅ Br(k): for a henselian local field k of characteristic
> 0 with absolute Galois group Γ, the map `classOfInv` from ℚ/ℤ to H²(Γ, Ω^×) is bijective.
> 
> Known result: Local class field theory: invariant of the Brauer group, Artin map, norms, tame
> symbol.

**Lemma**

$\mathord{\text{Bijective}}\left(\mathord{\text{classOfInv}}\left(\Gamma, k, A\right)\right)$ holds.

$$
\mathord{\text{Bijective}}\left(\mathord{\text{classOfInv}}\left(\Gamma, k, A\right)\right)
$$

**Lean declaration (line 106)**

```lean
lemma classOfInv_bijective : Bijective (classOfInv Γ k A)
```

## `exists_resH2_classOfInv_eq`

> For a local field k and an open subgroup V of its Galois group Γ, every class in H²(V, Ω^×)
> is the restriction of the class in H²(Γ, Ω^×) with invariant r, for some r in ℚ/ℤ.

**Lemma**

For any parameter $y$, There exists parameter $r$ such that $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right)$ equals $y$.

$$
\begin{gathered}
\forall\, y, \\
\exists\, r,\quad \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(V, \mathord{\text{classOfInv}}\left(\Gamma, k, A, r\right)\right) = y
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma exists_resH2_classOfInv_eq y : ∃ r, (unitsModule Γ).resH2 V (classOfInv Γ k A r) = y
```

## `card_kummer_cocycles`

> Kummer theory: for a local field k with integers O and n ≥ 1, the continuous 1-cocycles Γ →
> Ω^× killed by n, that is Z¹(Γ, μ_n), form a finite group of order n²·#(O/n).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 125)**

```lean
lemma card_kummer_cocycles (n : ℕ) [NeZero n] : let c := .card (n :
    Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker
  0 < c ∧ c = n ^ 2 * .card (_ ⧸ span {(n : valRingBelow k A)}) := by
  have s : Surjective (unitsModule Γ).coboundary := (hilbert90_unitsRep · |>.imp (by aesop))
  have ⟨a, b⟩ :=
    cokerKerIndex_local_units h n (.symm (.ofBijective _ (DiscreteUnits.ofBase_bijective Γ)))
  have H := cokerKerIndex_mul_of_exact _ _ (Submodule.subtype_injective _) (by
    simp [Exact, Subtype.ext_iff, funext_iff]) s a
  erw [b, cokerKerIndex, cokerKerIndex, LinearMap.range_eq_top.2 (·.exists_nsmul out),
    LinearMap.range_eq_top.2 (.of_comp
    ((funext (map_nsmul _ n)).subst (s.comp (·.exists_nsmul out)))), natCard_rootsOfUnity] at H
  qify [card_unique] at *; grind
```

## `finite_Z1_local`

> If k is a local field with absolute Galois group Γ (`IsLocalGalois`), then for every finite
> discrete Γ-module M over a commutative ring R, the module Z¹(Γ, M) of continuous 1-cocycles
> is finite.

**Lemma**

For any parameter $R$, parameter of type $\mathord{\text{DiscreteModule}}\left(R, \Gamma\right)$ $M$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{Finite}}\left(M\right)$ is available, $\mathord{\text{Finite}}\left(\mathord{\text{Z1}}\left(\mathord{\text{M.ρ}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; M : \mathord{\text{DiscreteModule}}\left(R, \Gamma\right),\; \left[\mathord{\text{Finite}}\left(M\right)\right], \\
\mathord{\text{Finite}}\left(\mathord{\text{Z1}}\left(\mathord{\text{M.ρ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma finite_Z1_local ⦃R⦄ [CommRing R] (M : DiscreteModule R Γ) [Finite M] : Finite (Z1 M.ρ)
```

## `IsLocalArtin.exists_frob_of_isUniformiser`

**Lemma**

For any type $\Gamma$, $k$, $\Omega$, parameter of type $\mathord{\text{ValuationSubring}}\left(\Omega\right)$ $A$, parameter of type $\mathord{\text{kˣ}}$ $\pi$, parameter $F$, parameter of type $\mathord{\text{IsLocalArtin}}\left(\Gamma, k, A, F\right)$ $\mathord{\text{hF}}$, parameter of type $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ $h$, assuming $\Gamma$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(\Gamma\right)$ is available and $k$ is a field and $\Omega$ is a field and an instance of $\mathord{\text{Algebra}}\left(k, \Omega\right)$ is available and an instance of $\mathord{\text{MulSemiringAction}}\left(\Gamma, \Omega\right)$ is available and an instance of $\mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right)$ is available, There exists parameter of type $\Gamma$ $\varphi$ such that $\mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(k, A\right), \varphi\right)$ holds and $F\left(\pi\right)$ equals $\varphi^{-1}$.

$$
\begin{gathered}
\forall\, \Gamma, k, \Omega : \mathord{\text{Type}},\; \left[\mathord{\text{Group}}\left(\Gamma\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(\Gamma\right)\right],\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{Field}}\left(\Omega\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, \Omega\right)\right],\; \left[\mathord{\text{MulSemiringAction}}\left(\Gamma, \Omega\right)\right],\; A : \mathord{\text{ValuationSubring}}\left(\Omega\right),\; \left[L : \mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right)\right],\; \pi : \mathord{\text{kˣ}},\; F,\; \mathord{\text{hF}} : \mathord{\text{IsLocalArtin}}\left(\Gamma, k, A, F\right),\; h : \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right), \\
\exists\, \varphi : \Gamma,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(k, A\right), \varphi\right) \land F\left(\pi\right) = \varphi^{-1}
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma IsLocalArtin.exists_frob_of_isUniformiser {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ]
  [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L :
  IsLocalGalois Γ k A] {π : kˣ} {F} (hF : IsLocalArtin Γ k A F) (h : IsUniformiser A π.1) : ∃ φ : Γ,
  IsFrob A (residueCard k A) φ ∧ F π = φ⁻¹
```

## `char_eq_zero_of_cyclicClass_eq_zero`

**Lemma**

For any parameter $\chi$, parameter $g$, assuming For any parameter of type $\mathord{\text{Additive}}\left(\mathord{\text{kˣ}}\right)$ $w$, $\mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{ofBase}}\left(\Gamma, \Omega, w\right)\right)$ equals $0$ (denoted by $h$), $\mathord{\text{χ.1}}\left(g\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \chi,\; h : \forall\, w : \mathord{\text{Additive}}\left(\mathord{\text{kˣ}}\right),\quad \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{ofBase}}\left(\Gamma, \Omega, w\right)\right) = 0,\; g, \\
\mathord{\text{χ.1}}\left(g\right) = 0
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma char_eq_zero_of_cyclicClass_eq_zero {χ} (h : ∀ w : Additive kˣ,
  cyclicClass _ χ (ofBase Γ Ω w) = 0) g : χ.1 g = 0
```

## `DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le`

> Let k be local, b : M × N → Ω^× equivariant, i·[Γ:U] act as the identity on M, and X, Y
> contain the coboundaries and a corestriction of each cocycle of X', Y'. If X' contains the
> cup product annihilator of Y' over U, then X contains that of Y.

**Lemma**

For any parameter $U$, $X$, $X'$, $Y$, $Y'$, integer $i$, parameter of type $\mathord{\text{HoldsCorestrictions}}\left(U, X', X\right)$ $g$, parameter of type $\mathord{\text{HoldsCorestrictions}}\left(U, Y', Y\right)$ $h$, parameter $b$, parameter $e$, assuming For any parameter of type $M$ $m$, $i \cdot \mathord{\text{U.index}} \cdot m$ equals $m$ (denoted by $c$) and $\mathord{\text{pairingAnnihilator}}\left(\left(\mathord{\text{cupProduct}}\left(\mathord{\text{unitsModule}}\left(\mathord{\text{\_}}\right), \mathord{\text{\_}}, \mathord{\text{\_}}, b, \left(e\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{flip}}, Y'\right)$ is less than or equal to $X'$ (denoted by $a$), $\mathord{\text{pairingAnnihilator}}\left(\mathord{\text{cupProduct}}\left(\mathord{\text{unitsModule}}\left(\Gamma\right), M, N, b, e\right).\mathord{\text{flip}}, Y\right)$ is less than or equal to $X$.

$$
\begin{gathered}
\forall\, U, X, X', Y, Y',\; i\in \mathbb{Z},\; g : \mathord{\text{HoldsCorestrictions}}\left(U, X', X\right),\; h : \mathord{\text{HoldsCorestrictions}}\left(U, Y', Y\right),\; c : \forall\, m : M,\quad i \cdot \mathord{\text{U.index}} \cdot m = m,\; b,\; e,\; a : \mathord{\text{pairingAnnihilator}}\left(\left(\mathord{\text{cupProduct}}\left(\mathord{\text{unitsModule}}\left(\mathord{\text{\_}}\right), \mathord{\text{\_}}, \mathord{\text{\_}}, b, \left(e\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{flip}}, Y'\right) \le X', \\
\mathord{\text{pairingAnnihilator}}\left(\mathord{\text{cupProduct}}\left(\mathord{\text{unitsModule}}\left(\Gamma\right), M, N, b, e\right).\mathord{\text{flip}}, Y\right) \le X
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le {U X X' Y Y'} {i : ℤ} (g :
  HoldsCorestrictions U X' X) (h : HoldsCorestrictions U Y' Y) (c : ∀ m : M, i • U.index • m =
  m) {b} e (a : pairingAnnihilator (cupProduct (unitsModule _) _ _ b (e ·)).flip Y' ≤ X') :
  pairingAnnihilator (cupProduct (unitsModule Γ) M N b e).flip Y ≤ X
```

## `card_mul_card_le_of_orthogonal`

> Let k be local, #(O/l) = l^d, and M finite, killed by l^r and fixed by Q, every g having
> some g^(l^i) in Q. Then groups X ⊂ Z¹(Hom(M, Ω^×)) and W ⊂ Z¹(M), orthogonal under the cup
> product, have #X·#W ≤ (#M)^(2+d).
> 
> Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
> cocycles.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 202)**

```lean
lemma card_mul_card_le_of_orthogonal {d} Q (hd : .card (_ ⧸ span {(l : valRingBelow k A)}) = l ^ d)
  (c : FiniteKilledFixedInj (l ^ r) Q 1 0 M) (p : ∀ g, ∃ i, g ^ l ^ i ∈ Q) : have := c.1; ∀ X W, X ≤
    pairingAnnihilator M.evalCup.flip W → Nat.card X * .card W ≤ .card M ^ (2 + d) := by
  obtain ⟨⟨⟨⟩, b⟩⟩ := (J.card_kummer_cocycles l).imp_left card_pos_iff.1, J.finite_Z1_local,
    (unitsModule Γ).continuous
  refine M.devissage_induction rfl ⊤ Q (by simpa) (fun M _ ⟨_, c, t,
    _⟩ X W h ↦ have := AddCommGroup.zmodModule c
    have e := Module.finBasis (ZMod l) M; ?_) (fun {_ _ _ ι π} s c H G X W h ↦ ?_) c
  grw [card_le_of_le h, card_pairingAnnihilator_mul_card _ (.ofBijective _ classOfInv_bijective),
    card_eq_one.2 (bot_unique fun y hy ↦ Subtype.ext (funext ?_)), mul_one, card_congr
    e.equivFun.toEquiv, card_fun, card_zmod, pow_right_comm, pow_add, ← hd, ← b, ← card_fun]
  exact card_le_card_of_injective (fun z j ↦ ⟨pairMapZ1 (.id _) ⟨⟨(· (e j)), by simp⟩, by simp⟩ (by
    simp [t]) z, by ext; simp [← map_nsmul, c]⟩) fun x y h ↦ by ext g : 3; exact (((((x.1 g).eqLocus
    _).toZModSubmodule l).eq_top_iff_forall_basis_mem e).2 fun j ↦ congr(($h j).1.1 g)).ge ⟨⟩
  exact (eq_zero_of_forall_hom_eq_zero <| (bijective_ofZMod_comp c).2.forall.2 fun j ↦
    char_eq_zero_of_cyclicClass_eq_zero (χ := ofZModCocycle l ⟨j ∘ y.1,
    y.2.imp (by fun_prop) (by simp_all)⟩) (fun x ↦ (exists_nsmul _ out).rec fun a u ↦ neg_eq_zero.1
    ((kummer_cup_eq_neg_cyclicClass u _ _ (by simp [t])).symm.trans (ext_iff.1 hy.1 ⟨fun g ↦ .mk'
    (fun m ↦ (j m).val • (unitsRep g a - a)) (by simp [ZMod.val_add, add_smul, ← nsmul_eq_mod_nsmul,
    smul_sub l, ← map_nsmul, u, DiscreteUnits.ext_iff]), .congr (by simp; fun_prop)
    (leftInverse_invFun coe_injective ∘' _), by simp [ext_iff, t, smul_sub]⟩))) ·)
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := c, c.of_isShortExact s
  grw [(π.cartierDualMap.card_eq_card_comap_mul_card_map (π := ι.cartierDualMap) ?_
    (.of_comp_of_mem_range ?_ (.imp (fun _ ↦ DFunLike.ext _ _) ∘ exists_extend _ · ∘ ?_)) X).trans
    (mul_comm ..), ι.card_eq_card_comap_mul_card_map s.1 s.2.1 W, mul_mul_mul_comm, G, H,
    s.card_eq_mul, mul_pow] <;> simp [s.2.2.forall, s.2.1 _, Injective, ext_iff, LE.le, (s.2.1 _).2,
    funext_iff, pairingAnnihilator, -Subtype.forall, -Subtype.exists] <;> exact fun _ o _ m ↦
    .trans congr(⟦$(by simp [ι.isIntertwining, π.isIntertwining])⟧) (h o _ m)
```

## `DiscreteModule.local_duality_card_dvd`

> Local field, M finite, [Γ:U] prime to #M. Let X' ⊂ Z¹(U, M^*), W' ⊂ Z¹(U, M) be orthogonal
> with #X'·#W' maximal among orthogonal pairs; let X, W contain the coboundaries and a
> corestriction of each member. Then #L^⊥·#L divides #W·#X for all L ⊂ Z¹(Γ, M^*).
> 
> Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
> cocycles.

**Lemma**

For any parameter $U$, $X$, $W$, $X'$, $W'$, parameter of type $\mathord{\text{M.cartierDual.HoldsCorestrictions}}\left(U, X', X\right)$ $\mathord{\text{hX}}$, parameter of type $\mathord{\text{M.HoldsCorestrictions}}\left(U, W', W\right)$ $\mathord{\text{hW}}$, parameter of type $\mathord{\text{Nat.card}}\left(M\right).\mathord{\text{Coprime}}\left(\mathord{\text{U.index}}\right)$ $c$, parameter $L$, assuming an instance of $\mathord{\text{Finite}}\left(M\right)$ is available and $W'$ is less than or equal to $\mathord{\text{pairingAnnihilator}}\left(\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{evalCup}}, X'\right)$ (denoted by $o$) and For any parameter $Y$, $Z$, if $Y$ is less than or equal to $\mathord{\text{pairingAnnihilator}}\left(\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{evalCup.flip}}, Z\right)$, then $\mathord{\text{Nat.card}}\left(Y\right) \cdot \mathord{\text{.card}}\left(Z\right)$ is less than or equal to $\mathord{\text{.card}}\left(X'\right) \cdot \mathord{\text{.card}}\left(W'\right)$ (denoted by $H$), $\mathord{\text{Nat.card}}\left(\mathord{\text{pairingAnnihilator}}\left(\mathord{\text{M.evalCup}}, L\right)\right) \cdot \mathord{\text{.card}}\left(L\right)$ divides $\mathord{\text{.card}}\left(W\right) \cdot \mathord{\text{.card}}\left(X\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(M\right)\right],\; U, X, W, X', W',\; \mathord{\text{hX}} : \mathord{\text{M.cartierDual.HoldsCorestrictions}}\left(U, X', X\right),\; \mathord{\text{hW}} : \mathord{\text{M.HoldsCorestrictions}}\left(U, W', W\right),\; c : \mathord{\text{Nat.card}}\left(M\right).\mathord{\text{Coprime}}\left(\mathord{\text{U.index}}\right),\; o : W' \le \mathord{\text{pairingAnnihilator}}\left(\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{evalCup}}, X'\right),\; H : \forall\, Y, Z,\quad Y \le \mathord{\text{pairingAnnihilator}}\left(\mathord{\text{M.restrictTo}}\left(U\right).\mathord{\text{evalCup.flip}}, Z\right) \Longrightarrow \mathord{\text{Nat.card}}\left(Y\right) \cdot \mathord{\text{.card}}\left(Z\right) \le \mathord{\text{.card}}\left(X'\right) \cdot \mathord{\text{.card}}\left(W'\right),\; L, \\
\mathord{\text{Nat.card}}\left(\mathord{\text{pairingAnnihilator}}\left(\mathord{\text{M.evalCup}}, L\right)\right) \cdot \mathord{\text{.card}}\left(L\right) \mid \mathord{\text{.card}}\left(W\right) \cdot \mathord{\text{.card}}\left(X\right)
\end{gathered}
$$

**Lean declaration (line 237)**

```lean
lemma DiscreteModule.local_duality_card_dvd [Finite M] {U X W X' W'} (hX :
  M.cartierDual.HoldsCorestrictions U X' X) (hW : M.HoldsCorestrictions U W' W) (c :
  (Nat.card M).Coprime U.index) (o : W' ≤ pairingAnnihilator (M.restrictTo U).evalCup X') (H :
  ∀ Y Z, Y ≤ pairingAnnihilator (M.restrictTo U).evalCup.flip Z → Nat.card Y * .card Z ≤ .card X' *
  .card W') L : Nat.card (pairingAnnihilator M.evalCup L) * .card L ∣ .card W * .card X
```

## `isTotallyPositive_of_isTotallyComplex`

**Lemma**

$\mathord{\text{IsTotallyPositive}}\left(x\right)$ holds.

$$
\mathord{\text{IsTotallyPositive}}\left(x\right)
$$

**Lean declaration (line 258)**

```lean
lemma isTotallyPositive_of_isTotallyComplex : IsTotallyPositive x
```

## `isReal_comp_algebraMap`

**Lemma**

For any parameter $j$, assuming For any parameter $x$, $j\left(c \cdot x\right)$ equals $\mathord{\text{star}}\left(j\left(x\right)\right)$ (denoted by $h$), $\mathord{\text{ComplexEmbedding.IsReal}}\left(\mathord{\text{.comp}}\left(j, \mathord{\text{algebraMap}}\left(K, \Omega\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, j,\; h : \forall\, x,\quad j\left(c \cdot x\right) = \mathord{\text{star}}\left(j\left(x\right)\right), \\
\mathord{\text{ComplexEmbedding.IsReal}}\left(\mathord{\text{.comp}}\left(j, \mathord{\text{algebraMap}}\left(K, \Omega\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 261)**

```lean
lemma isReal_comp_algebraMap {j} (h : ∀ x, j (c • x) = star (j x)) :
    ComplexEmbedding.IsReal (.comp j (algebraMap K Ω))
```

## `exists_isComplexConj`

**Lemma**

For any parameter of type $\mathord{\text{InfinitePlace}}\left(K\right)$ $w$, parameter of type $\mathord{\text{w.IsReal}}$ $h$, assuming an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available, There exists parameter of type $\Gamma$ $c$ such that $\mathord{\text{IsComplexConj}}\left(c\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField}}\left(K\right)\right],\; w : \mathord{\text{InfinitePlace}}\left(K\right),\; h : \mathord{\text{w.IsReal}}, \\
\exists\, c : \Gamma,\quad \mathord{\text{IsComplexConj}}\left(c\right)
\end{gathered}
$$

**Lean declaration (line 265)**

```lean
lemma exists_isComplexConj [NumberField K] {w : InfinitePlace K} (h : w.IsReal) : ∃ c : Γ,
  IsComplexConj c
```

## `IsComplexConj.mul_self`

**Lemma**

For any parameter of type $\mathord{\text{IsComplexConj}}\left(c\right)$ $h$, $c \cdot c$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsComplexConj}}\left(c\right), \\
c \cdot c = 1
\end{gathered}
$$

**Lean declaration (line 270)**

```lean
lemma IsComplexConj.mul_self (h : IsComplexConj c) :
    c * c = 1
```

## `IsTotallyPositive.exists_resH2_cyclicClass_eq_zero`

> For x ∈ K^× totally positive and a character χ, the symbol (χ, x) ∈ H²(Γ, Ω^×) restricts to
> zero on some open subgroup containing all complex conjugations.

**Lemma**

For any parameter $\chi$, parameter of type $\mathord{\text{Kˣ}}$ $x$, parameter of type $\mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right)$ $p$, There exists parameter of type $\mathord{\text{OpenSubgroup}}\left(\Gamma\right)$ $U$ such that (For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $c$ belongs to $U$) and $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(U, \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \chi,\; x : \mathord{\text{Kˣ}},\; p : \mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right), \\
\exists\, U : \mathord{\text{OpenSubgroup}}\left(\Gamma\right),\quad \left(\forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow c \in U\right) \land \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(U, \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \chi, \mathord{\text{ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 275)**

```lean
lemma IsTotallyPositive.exists_resH2_cyclicClass_eq_zero {χ} {x : Kˣ} (p : IsTotallyPositive x.1) :
  ∃ U : OpenSubgroup Γ, (∀ c, IsComplexConj c → c ∈ U) ∧ (unitsModule Γ).resH2 U
  (cyclicClass _ χ (ofBase Γ Ω (.ofMul x))) = 0
```

## `IsComplexConj.false_of_isTotallyComplex`

**Lemma**

For any parameter of type $\mathord{\text{IsComplexConj}}\left(c\right)$ $h$, assuming an instance of $\mathord{\text{IsTotallyComplex}}\left(K\right)$ is available, false.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsComplexConj}}\left(c\right),\; \left[t : \mathord{\text{IsTotallyComplex}}\left(K\right)\right], \\
\bot
\end{gathered}
$$

**Lean declaration (line 283)**

```lean
lemma IsComplexConj.false_of_isTotallyComplex (h : IsComplexConj c) [t : IsTotallyComplex K] :
    False
```

## `IsComplexConj.cycCharMod_eq_neg_one`

**Lemma**

For any parameter of type $\mathord{\text{IsComplexConj}}\left(c\right)$ $h$, parameter $N$, assuming $N$ is nonzero, $\mathord{\text{\_root\_.cycCharMod}}\left(\Omega, N, c\right)$ equals $-1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsComplexConj}}\left(c\right),\; N,\; \left[N\ne 0\right], \\
\mathord{\text{\_root\_.cycCharMod}}\left(\Omega, N, c\right) = -1
\end{gathered}
$$

**Lean declaration (line 287)**

```lean
lemma IsComplexConj.cycCharMod_eq_neg_one (h : IsComplexConj c) {N} [NeZero N] :
  _root_.cycCharMod Ω N c = -1
```

## `IsComplexConj.cycChar_eq_neg_one`

> If σ ∈ Γ acts as a complex conjugation on the algebraically closed field Ω of characteristic
> zero, then the ℓ-adic cyclotomic character takes the value −1 at σ.

**Lemma**

For any parameter of type $\mathord{\text{IsComplexConj}}\left(c\right)$ $h$, parameter $l$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(l\right)\right)$ is available, $\mathord{\text{\_root\_.cycChar}}\left(\Omega, l, c\right)$ equals $-1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsComplexConj}}\left(c\right),\; l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(l\right)\right)\right], \\
\mathord{\text{\_root\_.cycChar}}\left(\Omega, l, c\right) = -1
\end{gathered}
$$

**Lean declaration (line 295)**

```lean
lemma IsComplexConj.cycChar_eq_neg_one (h : IsComplexConj c) l [Fact (Nat.Prime l)] :
  _root_.cycChar Ω l c = -1
```

## Lean context

```lean
namespace IsLocalGalois

open Function DiscreteModule Subgroup QZChar QuotientGroup QZ Classical DiscreteUnits AddMonoidHom

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] (V : OpenSubgroup Γ) {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

attribute [-simp] map_smul

open Nat HasEnoughRootsOfUnity NeZero LinearMap CommGroup Ideal

variable {A : ValuationSubring Ω} [h : IsLocalGalois Γ k A]

include h

end IsLocalGalois

open QuotientGroup Units QZChar Complex NeZero NumberField DiscreteUnits

section

open DiscreteUnits DFunLike DiscreteModule QZChar NeZero QZ Ideal AddSubgroup IsLocalGalois Nat
  Function

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [J : IsLocalGalois Γ k A] {l r : ℕ}
  [Fact l.Prime] {R S} [CommRing R] [CommRing S] {M : DiscreteModule R Γ} {N : DiscreteModule S Γ}

end

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] {K' : Type} [Field K'] [t :
  IsTotallyComplex K'] (x : K') {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G :
  IsProGalois Γ K Ω]

variable (Γ) in

include K in

omit [TopologicalSpace Γ] in

omit [TopologicalSpace Γ] in
```
