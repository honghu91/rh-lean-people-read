# Mathematical notes on `ClosedClasses.lean`

Source file `src/Lib/Cohomology/Etale/ClosedClasses.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Closed classes of functors: stable under bijections, finite unions and exact functors.

## `IsClosedClass.of_bijective`

**Lemma**

For any parameter of type $\mathord{\text{IsClosedClass}}\left(P\right)$ $\mathord{\text{hP}}$, parameter of type $E \longrightarrow Y$ $g$, parameter of type $\mathord{\text{AllBijective}}\left(\left(g\left(\mathord{\cdot}\right)\right)\right)$ $h$, if $P\left(\mathord{\text{freeAb}}\left(E\right)\right)$ holds, then $P\left(\mathord{\text{freeAb}}\left(Y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hP}} : \mathord{\text{IsClosedClass}}\left(P\right),\; g : E \longrightarrow Y,\; h : \mathord{\text{AllBijective}}\left(\left(g\left(\mathord{\cdot}\right)\right)\right), \\
P\left(\mathord{\text{freeAb}}\left(E\right)\right)\;\Longrightarrow \\
P\left(\mathord{\text{freeAb}}\left(Y\right)\right)
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma IsClosedClass.of_bijective (hP : IsClosedClass P) (g : E ⟶ Y) (h : AllBijective (g ·)) :
  P (freeAb E) → P (freeAb Y)
```

## `IsClosedClass.freeAb_iSup`

> Let P satisfy `IsClosedClass` and S be a set of subfunctors of Y closed under intersection,
> with ℤ[V] in P for all V in S. Then ℤ[⋃ U_i] is in P for every finite family U_i in S.

**Lemma**

For any parameter of type $\mathord{\text{IsClosedClass}}\left(P\right)$ $c$, parameter of type $\mathord{\text{Set}}\left(\mathord{\text{Subfunctor}}\left(Y\right)\right)$ $S$, parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $U$, assuming For any parameter $V$, if $V$ belongs to $S$, then $P\left(\mathord{\text{freeAb}}\left(\mathord{\text{V.toFunctor}}\right)\right)$ holds and (For any parameter $W$, if $W$ belongs to $S$, then $V \sqcap W$ belongs to $S$) (denoted by $h$) and an instance of $\mathord{\text{Finite}}.\{\text{1}\}\left(\iota\right)$ is available and For any parameter $i$, $U\left(i\right)$ belongs to $S$ (denoted by $H$), $P\left(\mathord{\text{freeAb}}\left(\mathord{\text{iSup}}\left(U\right).\mathord{\text{toFunctor}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, c : \mathord{\text{IsClosedClass}}\left(P\right),\; S : \mathord{\text{Set}}\left(\mathord{\text{Subfunctor}}\left(Y\right)\right),\; h : \forall\, V,\quad V \in S \Longrightarrow P\left(\mathord{\text{freeAb}}\left(\mathord{\text{V.toFunctor}}\right)\right) \land \left(\forall\, W,\quad W \in S \Longrightarrow V \sqcap W \in S\right),\; \iota,\; \left[\mathord{\text{Finite}}.\{\text{1}\}\left(\iota\right)\right],\; U : \iota \to \mathord{\text{\_}},\; H : \forall\, i,\quad U\left(i\right) \in S, \\
P\left(\mathord{\text{freeAb}}\left(\mathord{\text{iSup}}\left(U\right).\mathord{\text{toFunctor}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma IsClosedClass.freeAb_iSup (c : IsClosedClass P) (S : Set (Subfunctor Y)) (h : ∀ V ∈ S,
  P (freeAb V.toFunctor) ∧ ∀ W ∈ S, V
  ⊓ W ∈ S) {ι} [Finite.{1} ι] {U : ι → _} (H : ∀ i, U i ∈ S) : P (freeAb (iSup U).toFunctor)
```

## `IsClosedClass.comap`

> If a property P of functors C → Ab holds for 0 and, in short exact sequences whose first
> term has P, holds for the middle term iff for the last, then N ↦ P(ΦN) has the same two
> features, for Φ exact.

**Lemma**

For any parameter of type $\mathord{\text{IsClosedClass}}\left(P\right)$ $h$, parameter of type $\mathord{\text{AbFunctor}}\left(D\right) \mathbin{\text{⥤}} \mathord{\text{\_}}$ $\Phi$, assuming an instance of $\mathord{\text{IsExactFunctor}}\left(\Phi\right)$ is available, $\mathord{\text{IsClosedClass}}\left(\left(P \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsClosedClass}}\left(P\right),\; \Phi : \mathord{\text{AbFunctor}}\left(D\right) \mathbin{\text{⥤}} \mathord{\text{\_}},\; \left[\mathord{\text{IsExactFunctor}}\left(\Phi\right)\right], \\
\mathord{\text{IsClosedClass}}\left(\left(P \mathbin{<\!|} \Phi\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma IsClosedClass.comap (h : IsClosedClass P) (Φ : AbFunctor D ⥤ _) [IsExactFunctor Φ] :
  IsClosedClass (P <| Φ ·)
```

## Lean context

```lean
open CategoryTheory ShortComplex Subfunctor Splitting Equiv

variable {C D} [Category C] [Category D] {P : AbFunctor C → _} {E Y : C ⥤ Type 1}
```
