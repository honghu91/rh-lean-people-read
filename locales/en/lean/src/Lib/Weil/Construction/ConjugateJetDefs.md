# Mathematical notes on `ConjugateJetDefs.lean`

Source file `src/Lib/Weil/Construction/ConjugateJetDefs.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> Part of: Galois action on CM theta functions and on the finite Weil representation (known result;
> see Lib.CM.Reciprocity.SemilinearWeilLaw).
> 
> This file: Definition of tight frames in the unimodular lattice, with multiplicities. Definition:
> orthogonality relation between translates of the vacuum and of a finite vector. Relation: jets of
> one vector are Galois conjugates of those of another.

## `finiteImage`

> The finite image of γ in E^n: the finite adelic vector α⁻¹γ, with α the idele of the Weil
> data.

This declaration is shown in the original Lean. Unsupported term ‹.

**Lean declaration (line 17)**

```lean
noncomputable def finiteImage := (‹WeilData E›.α⁻¹.1 • Algebra.linearMap E (𝔸f E)).compLeft I
```

## `IsTightFrame`

> The w_i lie in the lattice E ∩ αÔ and, taken m_i times, form a tight frame of length M: ∑
> m_i σ(w_i)·conj(τ(w_i)) = Mδ_{στ} for σ, τ in the CM type.

**Definition of the proposition**

For any parameter of type $I \to \mathbb{N}$ $m$, natural number $M$, (For any parameter $i$, $\mathord{\text{finiteImage}}\left(w, i\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$) and (For any parameter $\sigma$, $\tau$, $\sum_{i} m\left(i\right) \cdot \left(\Phi\left(\sigma, w\left(i\right)\right) \cdot \mathord{\text{starRingEnd}}\left(\mathbb{C}, \Phi\left(\tau, w\left(i\right)\right)\right)\right)$ equals $\mathord{\text{ite}}\left(\sigma = \tau, \uparrow M, 0\right)$).

$$
\begin{gathered}
\forall\, m : I \to \mathbb{N},\; M\in \mathbb{N}, \\
\left(\forall\, i,\quad \mathord{\text{finiteImage}}\left(w, i\right) \in \mathord{\text{Ô}}\left(E\right)\right) \land \left(\forall\, \sigma, \tau,\quad \sum_{i} m\left(i\right) \cdot \left(\Phi\left(\sigma, w\left(i\right)\right) \cdot \mathord{\text{starRingEnd}}\left(\mathbb{C}, \Phi\left(\tau, w\left(i\right)\right)\right)\right) = \mathord{\text{ite}}\left(\sigma = \tau, \uparrow M, 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
def IsTightFrame (m : I → ℕ) (M : ℕ) := (∀ i, finiteImage w i ∈ Ô E) ∧ ∀ σ τ, ∑ i, m i *
    (Φ σ (w i) * starRingEnd ℂ (Φ τ (w i))) = ite (σ = τ) ↑M 0
```

## `IsTightFrame.repeat_vectors`

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 24)**

```lean
lemma IsTightFrame.repeat_vectors {m M} (h : IsTightFrame w m M) : IsTightFrame (fun x : Σ i,
  Fin (m i) ↦ w x.1) 1 M := by simp_all [IsTightFrame, finiteImage, Fintype.sum_sigma]
```

## `Space.VacuumExpansion`

> Orthogonality data for F: N^{2fn} > 0 finite vectors x_j with δx_j integral (f infinite
> places, rank n), and m ∈ ℕ with ∑_j m·ℓ(ϱ(αx_j)vac)·ϱ(−αx_j)F = N^{2fn}·ℓ(F)·vac for all
> linear forms ℓ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 30)**

```lean
structure Space.VacuumExpansion {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] {s} (V :
  Space E n s) (δ : E) (N F) where
  (Index) [fintypeIndex : Fintype Index] [nonempty : Nonempty Index] (shift : Index → n →
    𝔸f E) (multiplier : ℕ) mul_shift_mem j i : δ * shift j i ∈ Ô E
  card_dvd : Fintype.card Index = N ^ (2 * Fintype.card (NumberField.InfinitePlace E × n))
  sum_eq (ℓ : _ →ₗ[ℂ] ℂ) : ∑ j, (multiplier * ℓ (V.ϱ (finVec (shift j)) V.vacElem)) • V.ϱ (finVec
    (-shift j)) F = (Fintype.card Index * ℓ F) • V.vacElem
```

## `Space.IsJetConjugate`

> The series T_t f with σ applied to its coefficients equals T_{t'} f' with the places of its
> variables renamed by π⁻¹.

**Definition of the proposition**

For any type $n$, parameter $s$, parameter of type $\mathord{\text{Space}}\left(I, n, s\right)$ $V$, parameter $\sigma$, parameter of type $\mathord{\text{Equiv.Perm}}\left(\mathord{\text{\_}}\right)$ $\pi$, parameter $t$, $t'$, $f$, $f'$, assuming $I$ is a field and an instance of $\mathord{\text{CMType}}\left(I\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(I\right)$ is available and $n$ is a finite type, $\mathord{\text{V.jetSeries}}\left(t, f\right).\mathord{\text{map}}\left(\sigma\right)$ equals $\mathord{\text{V.jetSeries}}\left(t', f'\right).\mathord{\text{rename}}\left(\mathord{\text{.map}}\left(\mathord{\text{π.symm}}, \mathord{\text{id}}\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(I\right)\right],\; \left[\mathord{\text{CMType}}\left(I\right)\right],\; \left[\mathord{\text{WeilData}}\left(I\right)\right],\; n : \mathord{\text{Type}},\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; s,\; V : \mathord{\text{Space}}\left(I, n, s\right),\; \sigma,\; \pi : \mathord{\text{Equiv.Perm}}\left(\mathord{\text{\_}}\right),\; t, t', f, f', \\
\mathord{\text{V.jetSeries}}\left(t, f\right).\mathord{\text{map}}\left(\sigma\right) = \mathord{\text{V.jetSeries}}\left(t', f'\right).\mathord{\text{rename}}\left(\mathord{\text{.map}}\left(\mathord{\text{π.symm}}, \mathord{\text{id}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
abbrev Space.IsJetConjugate [Field I] [CMType I] [WeilData I] {n : Type} [Fintype n] {s} {V :
  Space I n s} σ (π : Equiv.Perm _) t t' f f' := (V.jetSeries t f).map σ =
  (V.jetSeries t' f').rename (.map π.symm id)
```

## `Space.constantCoeff_jetSeries`

**Lemma**

For any parameter $s$, parameter of type $\mathord{\text{Space}}\left(E, I, s\right)$ $V$, parameter $t$, $f$, $\mathord{\text{V.jetSeries}}\left(t, f\right).\mathord{\text{constantCoeff}}$ equals $\mathord{\text{V.θ}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, s,\; V : \mathord{\text{Space}}\left(E, I, s\right),\; t, f, \\
\mathord{\text{V.jetSeries}}\left(t, f\right).\mathord{\text{constantCoeff}} = \mathord{\text{V.θ}}\left(\mathord{\text{V.projReal}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
@[simp] lemma Space.constantCoeff_jetSeries {s} {V : Space E I s} t f :
    (V.jetSeries t f).constantCoeff = V.θ (V.projReal f)
```

## Lean context

```lean
variable {E I : Type} [Field E] [CMType E] [WeilData E] (w : I → E) [Fintype I]
```
