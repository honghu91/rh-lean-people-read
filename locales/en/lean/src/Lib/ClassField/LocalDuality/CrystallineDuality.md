# Mathematical notes on `CrystallineDuality.lean`

Source file `src/Lib/ClassField/LocalDuality/CrystallineDuality.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
> cocycles. Only the inequality is proved, not perfectness or the Euler characteristic formula. It is
> proved outright when Galois acts through a p-group (Kummer theory, dévissage), and otherwise it
> descends by a Sylow argument from a largest orthogonal pair, supplied by crystalline cocycles of a
> twist. Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne,
> Arithmetic Duality Theorems (2nd ed. 2006), I 2.3, 2.8.
> 
> This file: Dual crystalline lattices have complementary cocycle counts; index form of the local
> duality inequality.

## `exists_perfect_pairing`

> Let R be a discrete valuation ring, finite and free over ℤ_ℓ, and L a lattice over R. For
> some ℤ_ℓ-linear form f on R, the map φ ↦ f ∘ φ is a bijection from Hom_R(L, R) onto
> Hom_{ℤ_ℓ}(L, ℤ_ℓ).

**Lemma**

There exists parameter of type $\mathord{\text{Dual}}\left(\mathord{\text{\_}}, R\right)$ $f$ such that $\mathord{\text{Bijective}}\left(\mathord{\text{restrictScalarsₗ}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], R, L, R, \mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right).\mathord{\text{compr₂}}\left(f\right)\right)$ holds.

$$
\exists\, f : \mathord{\text{Dual}}\left(\mathord{\text{\_}}, R\right),\quad \mathord{\text{Bijective}}\left(\mathord{\text{restrictScalarsₗ}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], R, L, R, \mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right).\mathord{\text{compr₂}}\left(f\right)\right)
$$

**Lean declaration (line 26)**

```lean
lemma exists_perfect_pairing : ∃ f : Dual _ R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R
    ℤ_[ℓ]).compr₂ f)
```

## `IsPotCrys.index_mul_index_dual`

> Let L, L' be potentially crystalline lattices in perfect equivariant duality with values in
> ℤ_ℓ(1), Γ open of index n in G_ℓ. The orders of the images mod ℓ^m of Z_f(L') and Z_f(L) have
> product ℓ^{m d (n+2)}, d the ℤ_ℓ-rank of L.
> 
> Known result: Bloch–Kato finite local condition: rank formula and size of its annihilator.

**Lemma**

For any parameter $m$, $\mathord{\text{pPowMultiples}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right), m\right).\mathord{\text{index}} \cdot \mathord{\text{pPowMultiples}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L'.ρ}}\right), m\right).\mathord{\text{index}}$ equals $\left(\left(\mathord{\text{ℓ}}^{m}\right)^{\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], L\right)}\right)^{2 + \mathord{\text{𝒥.toGp.range.index}}}$.

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{pPowMultiples}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right), m\right).\mathord{\text{index}} \cdot \mathord{\text{pPowMultiples}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L'.ρ}}\right), m\right).\mathord{\text{index}} = \left(\left(\mathord{\text{ℓ}}^{m}\right)^{\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], L\right)}\right)^{2 + \mathord{\text{𝒥.toGp.range.index}}}
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma IsPotCrys.index_mul_index_dual m : (pPowMultiples (crysCocycles L.ρ) m).index * (pPowMultiples
  (crysCocycles L'.ρ) m).index = ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index)
```

## `IsPotCrys.relIndex_dvd_of_orthogonal`

> Local duality: L, L' potentially crystalline, perfectly paired by b into ℤ_ℓ(1), Γ → G_ℓ an open
> embedding, A the image of Z_f(L) in V = L/ℓ^m. If A and S consist of continuous cocycles whose cup
> products with H bound in ℚ̄_ℓ^×, then [S : S∩A] divides [Z_f(L') : H∩Z_f(L')].

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{DiscreteModule}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], \Gamma\right)$ $V$, parameter of type $L \mathbin{\text{→+}} V$ $q$, parameter of type $\mathord{\text{IsLinearMap}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], q\right)$ $l$, parameter of type $\mathord{\text{Surjective}}\left(q\right)$ $o$, parameter of type $\mathord{\text{AddSubgroup}}\left(\Gamma \to \mathord{\text{\_}}\right)$ $H$, $S$, assuming an instance of $\mathord{\text{IsTopologicalGroup}}\left(\Gamma\right)$ is available and an instance of $\mathord{\text{Finite}}\left(V\right)$ is available and For any parameter $g$, $x$, $q\left(\mathord{\text{L.ρ}}\left(g, x\right)\right)$ equals $\mathord{\text{V.ρ}}\left(g, q\left(x\right)\right)$ (denoted by $\mathord{\text{e₀}}$) and $\mathord{\text{q.ker}}$ equals $\mathord{\text{pPowMultiples}}\left(L, m\right)$ (denoted by $k$) and $\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right).\mathord{\text{toAddSubgroup.map}}\left(\mathord{\text{q.compLeft}}\left(\Gamma\right)\right).\mathord{\text{carrier}} \cup S$ is contained in $\mathord{\text{Z1}}\left(\mathord{\text{V.ρ}}\right)$ (denoted by $\mathord{\text{hZ}}$) and For any parameter $s$, if $s$ belongs to $\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right).\mathord{\text{toAddSubgroup.map}}\left(\mathord{\text{q.compLeft}}\left(\Gamma\right)\right).\mathord{\text{carrier}} \cup S$, then There exists parameter $a$ such that $q \circ a$ equals $s$ and (For any parameter $c$, if $c$ belongs to $H$, then $x \mapsto \mathord{\text{zmodPowToUnits}}\left(m, \mathord{\text{.mk''}}\left(b\left(\mathord{\text{L'.ρ}}\left(\mathord{\text{x.1}}, c\left(\mathord{\text{x.2}}\right)\right), a\left(\mathord{\text{x.1}}\right)\right)\right)\right)$ belongs to $\mathord{\text{B2}}\left(\mathord{\text{unitsRep.comp}}\left(\mathord{\text{toGp}}\right)\right)$) (denoted by $\mathord{\text{hH}}$), $\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right).\mathord{\text{toAddSubgroup.map}}\left(\mathord{\text{q.compLeft}}\left(\Gamma\right)\right).\mathord{\text{relIndex}}\left(S\right)$ divides $\mathord{\text{H.relIndex}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L'.ρ}}\right).\mathord{\text{toAddSubgroup}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTopologicalGroup}}\left(\Gamma\right)\right],\; m,\; V : \mathord{\text{DiscreteModule}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], \Gamma\right),\; \left[\mathord{\text{Finite}}\left(V\right)\right],\; q : L \mathbin{\text{→+}} V,\; l : \mathord{\text{IsLinearMap}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], q\right),\; \mathord{\text{e₀}} : \forall\, g, x,\quad q\left(\mathord{\text{L.ρ}}\left(g, x\right)\right) = \mathord{\text{V.ρ}}\left(g, q\left(x\right)\right),\; o : \mathord{\text{Surjective}}\left(q\right),\; k : \mathord{\text{q.ker}} = \mathord{\text{pPowMultiples}}\left(L, m\right),\; H, S : \mathord{\text{AddSubgroup}}\left(\Gamma \to \mathord{\text{\_}}\right),\; \mathord{\text{hZ}} : \mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right).\mathord{\text{toAddSubgroup.map}}\left(\mathord{\text{q.compLeft}}\left(\Gamma\right)\right).\mathord{\text{carrier}} \cup S \subseteq \mathord{\text{Z1}}\left(\mathord{\text{V.ρ}}\right),\; \mathord{\text{hH}} : \forall\, s,\quad s \in \mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right).\mathord{\text{toAddSubgroup.map}}\left(\mathord{\text{q.compLeft}}\left(\Gamma\right)\right).\mathord{\text{carrier}} \cup S \Longrightarrow \left(\exists\, a,\quad q \circ a = s \land \left(\forall\, c,\quad c \in H \Longrightarrow \left(x \mapsto \mathord{\text{zmodPowToUnits}}\left(m, \mathord{\text{.mk''}}\left(b\left(\mathord{\text{L'.ρ}}\left(\mathord{\text{x.1}}, c\left(\mathord{\text{x.2}}\right)\right), a\left(\mathord{\text{x.1}}\right)\right)\right)\right)\right) \in \mathord{\text{B2}}\left(\mathord{\text{unitsRep.comp}}\left(\mathord{\text{toGp}}\right)\right)\right)\right), \\
\mathord{\text{crysCocycles}}\left(\mathord{\text{L.ρ}}\right).\mathord{\text{toAddSubgroup.map}}\left(\mathord{\text{q.compLeft}}\left(\Gamma\right)\right).\mathord{\text{relIndex}}\left(S\right) \mid \mathord{\text{H.relIndex}}\left(\mathord{\text{crysCocycles}}\left(\mathord{\text{L'.ρ}}\right).\mathord{\text{toAddSubgroup}}\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma IsPotCrys.relIndex_dvd_of_orthogonal [IsTopologicalGroup Γ]
    {m} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q :
  L →+ V} (l : IsLinearMap ℤ_[ℓ] q) (e₀ : ∀ g x, q (L.ρ g x) = V.ρ g (q x)) (o : Surjective q) (k :
  q.ker = pPowMultiples L m) {H S : AddSubgroup (Γ → _)} (hZ : ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).carrier ∪ S ⊆ Z1 V.ρ) (hH : ∀ s ∈ ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).carrier ∪ S, ∃ a, q ∘ a = s ∧ ∀ c ∈ H, (fun x ↦ zmodPowToUnits m (.mk'' (b
  (L'.ρ x.1 (c x.2)) (a x.1)))) ∈ B2 (unitsRep.comp toGp)) : ((crysCocycles L.ρ).toAddSubgroup.map
  (q.compLeft Γ)).relIndex S ∣ H.relIndex (crysCocycles L'.ρ).toAddSubgroup
```

## Lean context

```lean
open Lift Module LE Submodule Function crysCocycles NeZero AddSubgroup Multiset Topology Nat Algebra
  LinearMap IsDiscreteValuationRing PadicInt MulAction Equiv DFunLike IsLocalGalois

variable {ℓ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  [TopologicalSpace Γ] {L L' : GalLattice R Γ} [𝒥 : OverGp Γ ℓ] (hj :
  IsOpenEmbedding 𝒥.toGp) (h : IsPotCrys L.ρ) (h' : IsPotCrys L'.ρ) (b :
  L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (hb : ∀ g x y, b (L'.ρ g x) (L.ρ g y) = χ g • b x y)

omit [TopologicalSpace Γ] [OverGp Γ ℓ] in

include h h' hb

omit [TopologicalSpace Γ] in

include hj
```
