# Mathematical notes on `EqualRankConstant.lean`

Source file `src/Lib/SiegelWeil/StrongApproximation/EqualRankConstant.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Strong approximation for isotropic unitary groups. It is stated here for functions
> on the full unitary group, where invariance under rational points, a split place, the compact group
> and the torus of a hyperbolic plane forces constancy. The proof uses unipotent radicals and rational
> quasi-reflections. Source: M. Kneser, Starke Approximation in algebraischen Gruppen I, J. reine
> angew. Math. 218 (1965); G. Shimura, Arithmetic of unitary groups, Ann. of Math. 79 (1964); survey
> A. Rapinchuk, MSRI Publ. 61 (2013).
> 
> This file: Automorphic function invariant at a split place, compact group and torus is constant.

## `IsAutFunction.apply_eq_apply_one`

> Let D be continuous on [U(W)], W split along a line, right invariant under points supported
> on S ∪ S̄ (S nonempty) and integral points off S. If invariance under the radical makes D on
> the Levi independent of the torus, then D is constant.
> 
> Known result: Strong approximation for isotropic unitary groups.

**Lemma**

For any type $E$, $n$, $m$, parameter $s$, $\mathord{\text{s₀}}$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $W$, parameter of type $\mathord{\text{Space}}\left(E, m, \mathord{\text{s₀}}\right)$ $\mathord{\text{W₀}}$, parameter of type $\mathord{\text{W.Splitting}}\left(\mathord{\text{W₀}}, \mathord{\text{Unit}}\right)$ $H$, parameter $S$, $D$, parameter of type $\mathord{\text{IsAutFunction}}\left(W, D\right)$ $\mathord{\text{hD}}$, parameter of type $\mathord{\text{S.Nonempty}}$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{HasLevel}}\left(D, \mathord{\text{supportedOn}}\left(n, S\right)\right)$ $\mathord{\text{on}}$, parameter of type $\mathord{\text{HasLevel}}\left(D, \mathord{\text{Kf}}\left(E, n\right) \sqcap \mathord{\text{Gf.trivialOn}}\left(n, S\right)\right)$ $\mathord{\text{hK}}$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $n$ is a finite type and $m$ is a finite type and if (For any parameter $c$, $z$, $g$, $D\left(\mathord{\text{H.radicalElt}}\left(c, z\right) \cdot g\right)$ equals $D\left(g\right)$), then There exists parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $F$ such that For any parameter $t$, $g$, $D\left(\mathord{\text{H.levi}}\left(\left(t, g\right)\right)\right)$ equals $F\left(g\right)$ (denoted by $h$), For any parameter $g$, $D\left(g\right)$ equals $D\left(1\right)$.

$$
\begin{gathered}
\forall\, E, n, m : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; s, \mathord{\text{s₀}},\; W : \mathord{\text{Space}}\left(E, n, s\right),\; \mathord{\text{W₀}} : \mathord{\text{Space}}\left(E, m, \mathord{\text{s₀}}\right),\; H : \mathord{\text{W.Splitting}}\left(\mathord{\text{W₀}}, \mathord{\text{Unit}}\right),\; S, D,\; \mathord{\text{hD}} : \mathord{\text{IsAutFunction}}\left(W, D\right),\; \mathord{\text{hS}} : \mathord{\text{S.Nonempty}},\; \mathord{\text{on}} : \mathord{\text{HasLevel}}\left(D, \mathord{\text{supportedOn}}\left(n, S\right)\right),\; \mathord{\text{hK}} : \mathord{\text{HasLevel}}\left(D, \mathord{\text{Kf}}\left(E, n\right) \sqcap \mathord{\text{Gf.trivialOn}}\left(n, S\right)\right),\; h : \left(\forall\, c, z, g,\quad D\left(\mathord{\text{H.radicalElt}}\left(c, z\right) \cdot g\right) = D\left(g\right)\right) \to \left(\exists\, F : \mathord{\text{\_}} \to \mathbb{C},\quad \forall\, t, g,\quad D\left(\mathord{\text{H.levi}}\left(\left(t, g\right)\right)\right) = F\left(g\right)\right), \\
\forall\, g, \\
D\left(g\right) = D\left(1\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma IsAutFunction.apply_eq_apply_one {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype m] {s s₀} {W : Space E n s} {W₀ : Space E m s₀} (H : W.Splitting W₀ Unit) {S D} (hD :
  IsAutFunction W D) (hS : S.Nonempty) (on : HasLevel D (supportedOn n S)) (hK :
  HasLevel D (Kf E n ⊓ Gf.trivialOn n S)) (h : (∀ c z g,
  D (H.radicalElt c z * g) = D g) → ∃ F : _ → ℂ, ∀ t g, D (H.levi (t, g)) = F g) : ∀ g, D g = D 1
```

## Lean context

```lean
open Matrix WeilData Space Splitting G Gf MulAction MatMul Set

attribute [local simp] smul_smul Prod.map

attribute [-simp] Algebra.smul_mul_assoc
```
