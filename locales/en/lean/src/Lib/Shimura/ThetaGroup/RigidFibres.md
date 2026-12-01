# Mathematical notes on `RigidFibres.lean`

Source file `src/Lib/Shimura/ThetaGroup/RigidFibres.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: the theta group of an ample line bundle, with the span of sections, K(L) and
> symmetric theta structures. Here it is stated for a given system of coordinates with a Heisenberg
> law of odd order over a local ring. Spanning of the sections is proved by reduction from the complex
> numbers, not by Riemann–Roch, and only the consequences for K(L) and uniqueness are drawn. Source:
> D. Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W.
> Shin, Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
> base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).
> 
> This file: Theta coordinates span the sections on fibres of a modelled abelian scheme.

## `ThetaObject.TorusModel.isRigid_pullback`

> Rigidity of geometric fibres: if an object y over a valuation ring O with fraction field ℂ
> is modelled on a complex torus, every pull-back of y along a homomorphism from O to an
> algebraically closed field satisfies `ThetaObject.IsRigid`.
> 
> Known result: Theta group of an ample line bundle: span of sections, K(L), symmetric theta
> structures.

**Lemma**

For any parameter $E$, $O$, $W$, parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, parameter $Z$, $\tau$, parameter of type $\mathord{\text{ThetaFamily}}\left(D, Z, \tau\right)$ $X$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{Spec}}\left(\left\langle O \right\rangle\right)\right)$ $y$, parameter $g$, $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, W\right)$ $Y$, parameter of type $\mathord{\text{y.TorusModel}}\left(Y\right)$ $a$, parameter $k$, parameter of type $O \mathbin{\text{→+*}} k$ $\chi$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right)$ $\mathord{\text{x₀}}$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and $O$ is a commutative ring and an instance of $\mathord{\text{ValuativeArc}}\left(O\right)$ is available and an instance of $\mathord{\text{FinComplexSpace}}\left(W\right)$ is available and $k$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and $\mathord{\text{specMap}}\left(\chi\right) \gg y$ equals $\mathord{\text{x₀}}$ (denoted by $h$), $\mathord{\text{x₀.IsRigid}}$ holds.

$$
\begin{gathered}
\forall\, E, O, W,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; \left[\mathord{\text{CommRing}}\left(O\right)\right],\; \left[\mathord{\text{ValuativeArc}}\left(O\right)\right],\; \left[\mathord{\text{FinComplexSpace}}\left(W\right)\right],\; D : \mathord{\text{PEL}}\left(E\right),\; Z, \tau,\; X : \mathord{\text{ThetaFamily}}\left(D, Z, \tau\right),\; y : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{Spec}}\left(\left\langle O \right\rangle\right)\right),\; g, \mathord{\text{ℓ}},\; Y : \mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, W\right),\; a : \mathord{\text{y.TorusModel}}\left(Y\right),\; k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \chi : O \mathbin{\text{→+*}} k,\; \mathord{\text{x₀}} : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right),\; h : \mathord{\text{specMap}}\left(\chi\right) \gg y = \mathord{\text{x₀}}, \\
\mathord{\text{x₀.IsRigid}}
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma ThetaObject.TorusModel.isRigid_pullback {E O W} [Field E] [CMBase E] [CommRing O]
    [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z τ} {X : ThetaFamily D Z τ} {y :
  ThetaObject X (Spec ⟨O⟩)} {g ℓ} {Y : PeriodMap D g ℓ W} (a :
  y.TorusModel Y) {k} [Field k] [IsAlgClosed k] (χ : O →+* k) {x₀ : ThetaObject X _}
  (h : specMap χ ≫ y = x₀) : x₀.IsRigid
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry Submodule LineBundle Set Nat IsLocalRing Spec

attribute [local simp] H0_smul ValuativeArc.genericPt_eq

attribute [local simp ←] Over.comp_left map_nsmul
```
