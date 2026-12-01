# Mathematical notes on `SeedRepresentation.lean`

Source file `src/Lib/GaloisRep/Main/SeedRepresentation.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Galois representation from geometry for odd-rank forms of cuspidal type and free
> weights.

## `exists_rep_of_cuspidal_type`

> Let E ⊃ ℚ(√−d) be stably unramified, f of odd rank with polynomials P off S, of cuspidal type
> at w₀ ∈ S above ℓ, with free jumps at v ∉ S ∪ S̄ over w₀'s split prime u; let w' lie over a split
> prime, u if w' ∣ ℓ. Some continuous r has characteristic polynomial ιP_w at most Frobenii,
> and `SphericalClause` at w' if w', w̄' ∉ S.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, $E$, $a$, $d$, parameter of type $\mathord{\text{Odd}}\left(a\right)$ $\mathord{\text{ha}}$, parameter $\kappa$, $f$, parameter $S$, $P$, parameter of type $\mathord{\text{IsSphericalOff}}\left(S, f, P\right)$ $\mathord{\text{hP}}$, parameter $\mathord{\text{w₀}}$, $v$, parameter of type $\mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w₀.below}}\left(\mathord{\text{\_}}\right)\right)$ $\mathord{\text{hu}}$, parameter $\chi$, parameter of type $\mathord{\text{IsCuspidalType}}\left(\mathord{\text{localCongruence}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, 0\right), \chi\right)$ $\mathord{\text{hty}}$, parameter of type $\Omega \mathbin{\text{→+*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)$ $\varepsilon$, parameter of type $\mathord{\text{Fin}}\left(a\right) \to \mathbb{Z}$ $e$, parameter of type $\mathord{\text{FreeInts}}\left(e\right)$ $\mathord{\text{he}}$, parameter $w'$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{HasQuadSubfield}}\left(d, E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and $f$ belongs to $\mathord{\text{stdSpace}}\left(E, \mathord{\text{Fin}}\left(a\right)\right).\mathord{\text{forms}}\left(\kappa\right)$ (denoted by $\mathord{\text{hf}}$) and $\mathord{\text{w₀}}$ belongs to $S$ (denoted by $\mathord{\text{hS}}$) and For any parameter $j$, $\mathord{\text{rightRegular}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{atSplit}}\left(\mathord{\text{hu.star\_ne}}, \mathord{\text{j.1}}\right), f\right)$ equals $\chi\left(j\right) \cdot f$ (denoted by $\mathord{\text{hχ}}$) and $v$ does not belong to $S$ and ($\mathord{\text{star}}\left(v\right)$ does not belong to $S$ and $\mathord{\text{v.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right)$ equals $\mathord{\text{w₀.below}}\left(\mathord{\text{\_}}\right)$) (denoted by $\mathord{\text{hv}}$) and $\mathord{\text{placeOfEmb}}\left(\mathord{\text{ε.comp}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)$ equals $v$ (denoted by $\mathord{\text{hσ}}$) and For any parameter $i$, $e\left(i\right)$ belongs to $\mathord{\text{jumps}}\left(\kappa, a, \mathord{\text{.comp}}\left(\mathord{\text{ιℓ.symm}}, \mathord{\text{ε.comp}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)\right)$ (denoted by $\mathord{\text{he'}}$) and $\mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w'.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right)$ holds and (if $\uparrow \mathord{\text{ℓ}}$ belongs to $\mathord{\text{w'.1}}$, then $\mathord{\text{w'.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right)$ equals $\mathord{\text{w₀.below}}\left(\mathord{\text{\_}}\right)$) (denoted by $\mathord{\text{hw'}}$), There exists parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, \mathord{\text{Fin}}\left(a\right)\right)$ $r$ such that $\mathord{\text{Continuous}}\left(r\right)$ holds and ((For any parameter $\mathord{\text{ᶠ}}$, $y$, $\mathord{\text{in}}$, $\mathord{\text{mostFrobenii}}$, $E$, $r\left(\mathord{\text{y.frob}}\right).1.\mathord{\text{charpoly}}$ equals $P\left(\mathord{\text{y.w}}\right).\mathord{\text{map}}\left(\mathord{\text{ιℓ}}\right)$) and (if ($w'$ does not belong to $S$ and $\mathord{\text{star}}\left(w'\right)$ does not belong to $S$), then $\mathord{\text{SphericalClause}}\left(r, \mathord{\text{Eq}}, \mathord{\text{jumps}}\left(\kappa, a\right), w', P\left(w'\right).\mathord{\text{map}}\left(\mathord{\text{ιℓ}}\right)\right)$ holds)).

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}, E, a, d,\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; \left[\mathord{\text{HasQuadSubfield}}\left(d, E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \mathord{\text{ha}} : \mathord{\text{Odd}}\left(a\right),\; \kappa, f,\; \mathord{\text{hf}} : f \in \mathord{\text{stdSpace}}\left(E, \mathord{\text{Fin}}\left(a\right)\right).\mathord{\text{forms}}\left(\kappa\right),\; S, P,\; \mathord{\text{hP}} : \mathord{\text{IsSphericalOff}}\left(S, f, P\right),\; \mathord{\text{w₀}}, v,\; \mathord{\text{hS}} : \mathord{\text{w₀}} \in S,\; \mathord{\text{hu}} : \mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w₀.below}}\left(\mathord{\text{\_}}\right)\right),\; \chi,\; \mathord{\text{hty}} : \mathord{\text{IsCuspidalType}}\left(\mathord{\text{localCongruence}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, 0\right), \chi\right),\; \mathord{\text{hχ}} : \forall\, j,\quad \mathord{\text{rightRegular}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{atSplit}}\left(\mathord{\text{hu.star\_ne}}, \mathord{\text{j.1}}\right), f\right) = \chi\left(j\right) \cdot f,\; \mathord{\text{hv}} : v \notin S \land \mathord{\text{star}}\left(v\right) \notin S \land \mathord{\text{v.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right) = \mathord{\text{w₀.below}}\left(\mathord{\text{\_}}\right),\; \varepsilon : \Omega \mathbin{\text{→+*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right),\; \mathord{\text{hσ}} : \mathord{\text{placeOfEmb}}\left(\mathord{\text{ε.comp}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right) = v,\; e : \mathord{\text{Fin}}\left(a\right) \to \mathbb{Z},\; \mathord{\text{he}} : \mathord{\text{FreeInts}}\left(e\right),\; \mathord{\text{he'}} : \forall\, i,\quad e\left(i\right) \in \mathord{\text{jumps}}\left(\kappa, a, \mathord{\text{.comp}}\left(\mathord{\text{ιℓ.symm}}, \mathord{\text{ε.comp}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)\right),\; w',\; \mathord{\text{hw'}} : \mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w'.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right) \land \left(\uparrow \mathord{\text{ℓ}} \in \mathord{\text{w'.1}} \to \mathord{\text{w'.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right) = \mathord{\text{w₀.below}}\left(\mathord{\text{\_}}\right)\right), \\
\exists\, r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, \mathord{\text{Fin}}\left(a\right)\right),\quad \mathord{\text{Continuous}}\left(r\right) \land \left(\forall\, \mathord{\text{ᶠ}}, y, \mathord{\text{in}}, \mathord{\text{mostFrobenii}}, E,\quad r\left(\mathord{\text{y.frob}}\right).1.\mathord{\text{charpoly}} = P\left(\mathord{\text{y.w}}\right).\mathord{\text{map}}\left(\mathord{\text{ιℓ}}\right)\right) \land \left(w' \notin S \land \mathord{\text{star}}\left(w'\right) \notin S \Longrightarrow \mathord{\text{SphericalClause}}\left(r, \mathord{\text{Eq}}, \mathord{\text{jumps}}\left(\kappa, a\right), w', P\left(w'\right).\mathord{\text{map}}\left(\mathord{\text{ιℓ}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma exists_rep_of_cuspidal_type {ℓ E a d} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E]
  [EmbeddedNumberField E] [HasQuadSubfield d E] [StablyUnram E] (ha : Odd a) {κ f} (hf :
  f ∈ (stdSpace E (Fin a)).forms κ) {S P} (hP : IsSphericalOff S f P) {w₀ v}
  (hS : w₀ ∈ S) (hu : IsSplitPrimeToDisc (w₀.below _)) {χ} (hty : IsCuspidalType
  (localCongruence _ _ 0) χ) (hχ : ∀ j, rightRegular ℂ _ _ (atSplit hu.star_ne j.1) f =
  χ j • f) (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below _)
  {ε : Ω →+* PadicAlgCl ℓ} (hσ : placeOfEmb (ε.comp (algebraMap ..)) = v) {e : Fin a → ℤ}
  (he : FreeInts e) (he' : ∀ i, e i ∈ jumps κ a (.comp ιℓ.symm (ε.comp (algebraMap ..)))) w' (hw' :
  IsSplitPrimeToDisc (w'.below (QuadField d)) ∧ (↑ℓ ∈ w'.1 → w'.below (QuadField d) = w₀.below _)) :
  ∃ r : GalRep ℓ E (Fin a), Continuous r ∧ (∀ᶠ y in mostFrobenii E, (r y.frob).1.charpoly = (P
  y.w).map ιℓ) ∧ (w' ∉ S ∧ star w' ∉ S → SphericalClause r Eq (jumps κ a) w' ((P w').map ιℓ))
```

## Lean context

```lean
open IsLocalization Subgroup

attribute [local grind =] mem_star_place star_natCast star_star below_star

attribute [local simp] Function.uncurry mul_assoc starRingEnd_apply
```
