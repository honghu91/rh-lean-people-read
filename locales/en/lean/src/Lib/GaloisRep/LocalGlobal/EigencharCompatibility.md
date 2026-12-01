# Mathematical notes on `EigencharCompatibility.lean`

Source file `src/Lib/GaloisRep/LocalGlobal/EigencharCompatibility.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Local-global compatibility at tame level, away from and at l (known result; see
> Lib.GaloisRep.LocalGlobal.LabelCompatibility).
> 
> This file: Local-global compatibility for sorted tame Iwahori eigencharacters at split places.

## `IsIwahoriEigen.apply_eq_one_of_principal_unit`

**Lemma**

For any parameter $y$, assuming $v\left(\mathord{\text{y.1}} - 1\right)$ is less than $1$ (denoted by $h$), $\mathord{\text{normAbsChar.prod}}\left(\mathord{\text{.pi}}\left(\xi\right), y\right)$ equals $1$.

$$
\begin{gathered}
\forall\, y,\; h : v\left(\mathord{\text{y.1}} - 1\right) < 1, \\
\mathord{\text{normAbsChar.prod}}\left(\mathord{\text{.pi}}\left(\xi\right), y\right) = 1
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma IsIwahoriEigen.apply_eq_one_of_principal_unit {y} (h : v (y.1 - 1) < 1) :
  normAbsChar.prod (.pi ξ) y = 1
```

## `IsIwahoriEigen.char_pow_q_sub_one_eq_one`

**Lemma**

For any parameter $y$, assuming $v\left(\mathord{\text{y.1}}\right)$ equals $1$ (denoted by $h$), $\mathord{\text{normAbsChar.prod}}\left(\mathord{\text{.pi}}\left(\xi\right), y^{\mathord{\text{w.q}} - 1}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, y,\; h : v\left(\mathord{\text{y.1}}\right) = 1, \\
\mathord{\text{normAbsChar.prod}}\left(\mathord{\text{.pi}}\left(\xi\right), y^{\mathord{\text{w.q}} - 1}\right) = 1
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma IsIwahoriEigen.char_pow_q_sub_one_eq_one y (h : v y.1 = 1) : normAbsChar.prod (.pi ξ)
  (y ^ (w.q - 1)) = 1
```

## `Attached.local_global_of_eigencharacter`

> Let r be attached to an eigenform f (Weil data) with Iwahori eigencharacter ∏
> ξ_i(t_i)|t_i|^{N−i} at split w, |ξ_1(ϖ)| ≥ … ≥ |ξ_N(ϖ)|. Above w, r has finite type and the
> jumps of κ, and ∏(X − ιξ_i(x)) kills each s of degree k ≥ 0 with Artin preimage x of order
> k.
> 
> Known result: Local-global compatibility at tame level, away from and at l.

**Lemma**

For any parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right)$ $r$, parameter of type $\mathord{\text{ClosurePlace}}$ $A$, parameter of type $\mathord{\text{IsEigenform}}\left(\mathord{\text{f.1}}, P\right)$ $\mathord{\text{he}}$, parameter of type $\mathord{\text{Attached}}\left(P, r\right)$ $\mathord{\text{hr}}$, parameter of type $\mathord{\text{Antitone}}\left(\left(\left\lVert \xi\left(\mathord{\cdot}, \mathord{\text{uniformizer}}\left(w\right)\right) \mathbin{|\!>} \mathord{\text{.1}} \right\rVert\right)\right)$ $\mathord{\text{hs}}$, parameter of type $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ $\mathord{\text{hA}}$, parameter of type $\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A\right)$ $s$, parameter $x$, natural number $k$, parameter of type $\mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}^{k}, \mathord{\text{s.1}}^{-1}\right)$ $\mathord{\text{hQ}}$, assuming an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and $\mathord{\text{localArtin}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, A, w, x\right)$ equals $s$ (denoted by $\mathord{\text{hx}}$) and $v\left(\mathord{\text{x.1}}\right)$ equals $\mathord{\text{.exp}}\left(-k\right)$ (denoted by $\mathord{\text{hv}}$), $\mathord{\text{IsFiniteTypeAt}}\left(r, A\right)$ holds and ($\mathord{\text{HasJumpsAt}}\left(r, A, \mathord{\text{jumps}}\left(\kappa, \mathord{\text{card}}\left(n\right)\right)\right)$ holds and $\mathord{\text{PolyKillsAt}}\left(r, A, \mathord{\text{s.1}}, \prod_{i} \left(X - C\left(\mathord{\text{ιℓ}}\left(\xi\left(i, x\right)\right)\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right),\; A : \mathord{\text{ClosurePlace}},\; \mathord{\text{he}} : \mathord{\text{IsEigenform}}\left(\mathord{\text{f.1}}, P\right),\; \mathord{\text{hr}} : \mathord{\text{Attached}}\left(P, r\right),\; \mathord{\text{hs}} : \mathord{\text{Antitone}}\left(\left(\left\lVert \xi\left(\mathord{\cdot}, \mathord{\text{uniformizer}}\left(w\right)\right) \mathbin{|\!>} \mathord{\text{.1}} \right\rVert\right)\right),\; \mathord{\text{hA}} : \mathord{\text{IsPlaceOver}}\left(A, w\right),\; s : \mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A\right),\; x,\; k\in \mathbb{N},\; \mathord{\text{hQ}} : \mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}^{k}, \mathord{\text{s.1}}^{-1}\right),\; \mathord{\text{hx}} : \mathord{\text{localArtin}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, A, w, x\right) = s,\; \mathord{\text{hv}} : v\left(\mathord{\text{x.1}}\right) = \mathord{\text{.exp}}\left(-k\right), \\
\mathord{\text{IsFiniteTypeAt}}\left(r, A\right) \land \mathord{\text{HasJumpsAt}}\left(r, A, \mathord{\text{jumps}}\left(\kappa, \mathord{\text{card}}\left(n\right)\right)\right) \land \mathord{\text{PolyKillsAt}}\left(r, A, \mathord{\text{s.1}}, \prod_{i} \left(X - C\left(\mathord{\text{ιℓ}}\left(\xi\left(i, x\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma Attached.local_global_of_eigencharacter [Nonempty n] [WeilData E]
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A :
  ClosurePlace} (he : IsEigenform f.1 P) (hr : Attached P r) (hs : Antitone (‖ξ · (uniformizer
  w) |>.1‖)) (hA : IsPlaceOver A w) (s : decompGroup _ A) x (k : ℕ) (hQ : IsFrob A (w.q ^ k) s.1⁻¹)
  (hx : localArtin Gal(Ω/E) A w x = s) (hv : v x.1 = .exp (-k)) : IsFiniteTypeAt r A ∧
  HasJumpsAt r A (jumps κ (card n)) ∧ PolyKillsAt r A s.1 (∏ i, (X - C (ιℓ (ξ i x))))
```

## Lean context

```lean
open Algebra QZChar ComplexOrder Fintype Ideal MonoidHom Polynomial QuotientGroup Set Subgroup
  Valued WithZero

attribute [local simp] Pi.mulSingle_apply Subring.mem_centralizer_iff Units.ext_iff funext_iff
  heckeGL norm_locField_eq_q_zpow coe_normAbsChar_locField

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E n} [Field E] [CMType E] {w} [Fintype n] {κ P ξ} {hw :
  _ ≠ w} {f : (stdSpace E n).forms κ} (H :
  IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)

include H
```
