# Mathematical notes on `CongruenceStep.lean`

Source file `src/Lib/Shimura/CongruenceRelation/CongruenceStep.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: the pointwise step of the Eichler–Shimura congruence relation for GU(1,n−1) at a
> split place. Only the geometric step is treated, namely that at each geometric point of the special
> fibre the Frobenius-twisted Hecke neighbour of a subspace depends only on its sum with one fixed
> non-zero subspace. No ordinary locus is used, and the Möbius sum is taken with the model. Source:
> Wedhorn, Congruence relations on some Shimura varieties, J. reine angew. Math. 524 (2000) 43–71; for
> the method, Katz–Mazur 1985 ch. 13, Harris–Taylor 2001 III.4; for Weisner's theorem, Stanley, EC1
> Cor. 3.9.3.
> 
> This file: Frobenius-twisted reduced Hecke neighbours of A depend only on A + W, some W ≠ 0.

## `UniversalFamily.congruence_step`

> Let β = (1 + √−d₀)/2, let z and its Hecke neighbours z·g_A (A ⊆ k_wⁿ a subspace) have
> V-points s, α(A), and let V → k be onto an algebraically closed field, with s reducing above
> a safe, good split place w of norm q. Then for some subspace W ≠ 0, Frob_q^{n−dim A} of the
> reduction of α(A) depends only on A + W.
> 
> Known result: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise
> step.

**Lemma**

For any parameter $E$, $k$, $d$, $\mathord{\text{d₀}}$, parameter $D$, $R$, parameter of type $\mathord{\text{UniversalFamily}}\left(D, R\right)$ $U$, parameter of type $\mathord{\text{ValuationSubring}}\left(\mathbb{C}\right)$ $V$, parameter of type $\mathord{\text{ModuliPoint}}\left(E, \mathord{\text{D.Index}}, d\right)$ $z$, parameter $s$, parameter of type $\mathord{\text{U.family.IsPointOf}}\left(1, z, s\right)$ $o$, parameter of type $\mathord{\text{SplitFinPlace}}\left(E\right)$ $w$, parameter of type $V \mathbin{\text{→+*}} k$ $\pi$, parameter of type $\Uparrow \pi.\mathord{\text{Surjective}}$ $\mathord{\text{hπ}}$, parameter of type $\mathord{\text{ThetaObject}}\left(\mathord{\text{U.family}}, \mathord{\text{\_}}\right)$ $\mathord{\text{x₀}}$, parameter of type $\mathord{\text{x₀.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\pi\right), s \gg \mathord{\text{hom}}\left(\mathord{\text{\_}}\right)\right)$ $\mathord{\text{b₀}}$, parameter of type $\mathord{\text{D.IsGoodAt}}\left(\mathord{\text{w.1.1}}\right)$ $\mathord{\text{hw}}$, parameter of type $\mathord{\text{IsSafe}}\left(\mathord{\text{D.𝔑}}, w\right)$ $\mathord{\text{hG}}$, parameter $l$, parameter of type $\mathord{\text{Submodule}}\,\ldots \to \mathord{\text{\_}}$ $m$, $\alpha$, parameter of type $\forall\, A,\quad \mathord{\text{U.family.IsPointOf}}\left(1, \mathord{\text{z.act}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{heckeIsogeny\_mem\_GUPlus}}\left(w, A\right) \right\rangle, 1\right), \alpha\left(A\right)\right)$ $S$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and an instance of $\mathord{\text{HasQuadSubfield}}\left(\mathord{\text{d₀}}, E\right)$ is available and $\mathord{\text{D.β}}$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{c₀}}\left(\mathord{\text{d₀}}\right)\right)$ (denoted by $\mathord{\text{hβ}}$) and $k$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and $\mathord{\text{w.1.1}}$ equals $\mathord{\text{RingHom.ker}}\left(\mathord{\text{x₀.baseHom}}\right)$ (denoted by $\mathord{\text{hk}}$) and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and an instance of $\mathord{\text{CharP}}\left(k, l\right)$ is available and For any parameter $A$, $l^{m\left(A\right)}$ equals $\mathord{\text{w.1.q}}^{\mathord{\text{D.rank}} - \mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right), A\right)}$ (denoted by $\mathord{\text{hq}}$), There exists parameter $W$ such that $W$ does not equal $\bot$ and $\left(A \mapsto \mathord{\text{specMap}}\left(\mathord{\text{iterateFrobenius}}\left(\mathord{\text{\_}}, l, m\left(A\right)\right).\mathord{\text{comp}}\left(\pi\right)\right) \gg \alpha\left(A\right)\right).\mathord{\text{FactorsThrough}}\left(\left(\mathord{\cdot} \sqcup W\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E, k, d, \mathord{\text{d₀}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; D, R,\; \left[\mathord{\text{HasQuadSubfield}}\left(\mathord{\text{d₀}}, E\right)\right],\; U : \mathord{\text{UniversalFamily}}\left(D, R\right),\; \mathord{\text{hβ}} : \mathord{\text{D.β}} = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{c₀}}\left(\mathord{\text{d₀}}\right)\right),\; V : \mathord{\text{ValuationSubring}}\left(\mathbb{C}\right),\; z : \mathord{\text{ModuliPoint}}\left(E, \mathord{\text{D.Index}}, d\right),\; s,\; o : \mathord{\text{U.family.IsPointOf}}\left(1, z, s\right),\; w : \mathord{\text{SplitFinPlace}}\left(E\right),\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \pi : V \mathbin{\text{→+*}} k,\; \mathord{\text{hπ}} : \Uparrow \pi.\mathord{\text{Surjective}},\; \mathord{\text{x₀}} : \mathord{\text{ThetaObject}}\left(\mathord{\text{U.family}}, \mathord{\text{\_}}\right),\; \mathord{\text{b₀}} : \mathord{\text{x₀.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\pi\right), s \gg \mathord{\text{hom}}\left(\mathord{\text{\_}}\right)\right),\; \mathord{\text{hk}} : \mathord{\text{w.1.1}} = \mathord{\text{RingHom.ker}}\left(\mathord{\text{x₀.baseHom}}\right),\; \mathord{\text{hw}} : \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{w.1.1}}\right),\; \mathord{\text{hG}} : \mathord{\text{IsSafe}}\left(\mathord{\text{D.𝔑}}, w\right),\; l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \left[\mathord{\text{CharP}}\left(k, l\right)\right],\; m, \alpha : \mathord{\text{Submodule}}\,\ldots \to \mathord{\text{\_}},\; \mathord{\text{hq}} : \forall\, A,\quad l^{m\left(A\right)} = \mathord{\text{w.1.q}}^{\mathord{\text{D.rank}} - \mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right), A\right)},\; S : \forall\, A,\quad \mathord{\text{U.family.IsPointOf}}\left(1, \mathord{\text{z.act}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{heckeIsogeny\_mem\_GUPlus}}\left(w, A\right) \right\rangle, 1\right), \alpha\left(A\right)\right), \\
\exists\, W,\quad W \ne \bot \land \left(A \mapsto \mathord{\text{specMap}}\left(\mathord{\text{iterateFrobenius}}\left(\mathord{\text{\_}}, l, m\left(A\right)\right).\mathord{\text{comp}}\left(\pi\right)\right) \gg \alpha\left(A\right)\right).\mathord{\text{FactorsThrough}}\left(\left(\mathord{\cdot} \sqcup W\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma UniversalFamily.congruence_step {E k d d₀} [Field E] [CMBase E] {D R} [HasQuadSubfield d₀ E]
  (U : UniversalFamily D R) (hβ : D.β = algebraMap _ _ (c₀ d₀)) {V : ValuationSubring ℂ} {z :
  ModuliPoint E D.Index d} {s} (o : U.family.IsPointOf 1 z s) {w : SplitFinPlace E} [Field k]
  [IsAlgClosed k] {π : V →+* k} (hπ : (⇑π).Surjective) {x₀ : ThetaObject U.family _}
  (b₀ : x₀.IsPullbackAlong (specMap π) (s ≫ hom _)) (hk : w.1.1 = RingHom.ker x₀.baseHom) (hw :
  D.IsGoodAt w.1.1) (hG : IsSafe D.𝔑 w) {l} [Fact l.Prime] [CharP k l] {m α : Submodule .. →
  _} (hq : ∀ A, l ^ m A = w.1.q ^ (D.rank - finrank (ResField w.1) A)) (S : ∀ A,
  U.family.IsPointOf 1 (z.act ⟨_, heckeIsogeny_mem_GUPlus w A⟩ 1) (α A)) : ∃ W ≠ ⊥,
  (fun A ↦ specMap ((iterateFrobenius _ l (m A)).comp π) ≫ α A).FactorsThrough (· ⊔ W)
```

## Lean context

```lean
open Matrix _root_.Module ThetaObject AddSubgroup AlgebraicGeometry CategoryTheory FiniteField
  IsGroupBaseChange QuadField NumberField Pic CartesianMonoidalCategory Category Over
```
