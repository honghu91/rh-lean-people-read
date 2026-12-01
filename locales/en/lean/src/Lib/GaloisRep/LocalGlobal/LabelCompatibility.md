# Mathematical notes on `LabelCompatibility.lean`

Source file `src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Local-global compatibility at tame level, away from and at l. It is treated at
> split places only, for sorted tame Iwahori eigencharacters and for depth-zero types induced from a
> squarefree type and characters of the determinant. It is stated as polynomials killing Weil or
> inertia elements, without local Langlands, and is reduced to the spherical case by cyclic base
> change. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties (2001);
> Taylor, Yoshida, J. Amer. Math. Soc. 20 (2007); Barnet-Lamb, Gee, Geraghty, Taylor, Local-global
> compatibility for l = p, II (2014), Thm 1.1.
> 
> This file: Compatibility on inertia for squarefree depth-zero types induced with characters of the
> determinant.

## `Attached.isLabelledAt`

> Let r be attached to an eigenform f (standard space, Weil data) with label c, χ_l, t_l at
> split w, T injective. Above w, r has finite type, the jumps of κ, and `IsLabelledAt`
> holds for c∏(X − x_{χ_l})^{t_l}, with determinants away from ℓ.
> 
> Known result: Local-global compatibility at tame level, away from and at l.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, parameter $E$, $n$, parameter $\kappa$, $f$, $P$, parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right)$ $r$, parameter $w$, $A$, $\mathord{\text{hw}}$, $K$, parameter $T$, parameter $s$, $d$, $c$, parameter of type $\mathord{\text{Fin}}\left(s\right) \to \mathord{\text{MulChar}}\left(\mathord{\text{ResField}}\left(w\right), \mathbb{C}\right)$ $\chi$, parameter $t$, parameter of type $\mathord{\text{IsEigenform}}\left(f, P\right)$ $\mathord{\text{he}}$, parameter of type $\mathord{\text{Attached}}\left(P, r\right)$ $\mathord{\text{hr}}$, parameter of type $\mathord{\text{HasProductLabel}}\left(f, \mathord{\text{hw}}, T, d, c, \chi, t\right)$ $h$, parameter of type $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ $\mathord{\text{hA}}$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available and $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and $n$ is a finite type and $K$ is a field and an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ResField}}\left(w\right), K\right)$ is available and an instance of $\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $f$ belongs to $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{forms}}\left(\kappa\right)$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{IsFiniteTypeAt}}\left(r, A\right)$ holds and ($\mathord{\text{HasJumpsAt}}\left(r, A, \mathord{\text{jumps}}\left(\kappa, \mathord{\text{Fintype.card}}\left(n\right)\right)\right)$ holds and $\mathord{\text{IsLabelledAt}}\left(A, T, \mathord{\text{d.factorial}}, s, Q \mapsto \mathord{\text{PolyKillsAt}}\left(r, A, s, Q\right) \land \left(\mathord{\text{A.valuation}}\left(\mathord{\text{ℓ}}\right) = 1 \to r\left(s\right).1.\mathord{\text{det}} = \mathord{\text{Q.roots.prod}}\right), c \cdot \left(\prod_{l} \left(X - C\left(\mathord{\text{charName}}\left(T, \chi\left(l\right)\right).1\right)\right)^{t\left(l\right)}\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; E, n,\; \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \kappa, f, P,\; r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, n\right),\; w, A, \mathord{\text{hw}}, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{Algebra}}\left(\mathord{\text{ResField}}\left(w\right), K\right)\right],\; T,\; \left[\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)\right],\; s, d, c,\; \chi : \mathord{\text{Fin}}\left(s\right) \to \mathord{\text{MulChar}}\left(\mathord{\text{ResField}}\left(w\right), \mathbb{C}\right),\; t,\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \mathord{\text{hf}} : f \in \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{forms}}\left(\kappa\right),\; \mathord{\text{he}} : \mathord{\text{IsEigenform}}\left(f, P\right),\; \mathord{\text{hr}} : \mathord{\text{Attached}}\left(P, r\right),\; h : \mathord{\text{HasProductLabel}}\left(f, \mathord{\text{hw}}, T, d, c, \chi, t\right),\; \mathord{\text{hA}} : \mathord{\text{IsPlaceOver}}\left(A, w\right), \\
\mathord{\text{IsFiniteTypeAt}}\left(r, A\right) \land \mathord{\text{HasJumpsAt}}\left(r, A, \mathord{\text{jumps}}\left(\kappa, \mathord{\text{Fintype.card}}\left(n\right)\right)\right) \land \mathord{\text{IsLabelledAt}}\left(A, T, \mathord{\text{d.factorial}}, s, Q \mapsto \mathord{\text{PolyKillsAt}}\left(r, A, s, Q\right) \land \left(\mathord{\text{A.valuation}}\left(\mathord{\text{ℓ}}\right) = 1 \to r\left(s\right).1.\mathord{\text{det}} = \mathord{\text{Q.roots.prod}}\right), c \cdot \left(\prod_{l} \left(X - C\left(\mathord{\text{charName}}\left(T, \chi\left(l\right)\right).1\right)\right)^{t\left(l\right)}\right)\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma Attached.isLabelledAt {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E n} [Nonempty n] [Field E] [CMType E]
  [EmbeddedNumberField E] [Fintype n] {κ f P} {r :
  GalRep ℓ E n} {w A hw K} [Field K] [Algebra (ResField w) K] {T} [IsFaithfulMulChar K T] {s
  d c} {χ : Fin s → MulChar (ResField w) ℂ} {t} [WeilData E] (hf : f ∈ (stdSpace E n).forms κ) (he :
  IsEigenform f P) (hr : Attached P r) (h : HasProductLabel f hw T d c χ t) (hA : IsPlaceOver A w) :
  IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (Fintype.card n)) ∧
  IsLabelledAt A T d.factorial (fun s Q ↦ PolyKillsAt r A s Q ∧ (A.valuation
  ℓ = 1 → (r s).1.det = Q.roots.prod)) (c * ∏ l, (X - C (charName T (χ l)).1) ^ t l)
```

## Lean context

```lean
open NumberField Polynomial Ideal Finset Function Module Fin QZChar Fint

attribute [local simp] roots_prod prod_eq_zero_iff X_ne_C Polynomial.map_prod Units.ext_iff
  prod_ofFn prod_univ_add sum_univ_add Subtype.ext_iff Multiset.prod_nsmul roots_mul
```
