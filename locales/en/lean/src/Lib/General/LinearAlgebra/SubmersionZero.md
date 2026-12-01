# Mathematical notes on `SubmersionZero.lean`

Source file `src/Lib/General/LinearAlgebra/SubmersionZero.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> General lemmas of real and complex analysis (textbook or folklore).
> 
> This file: Separating forms separate U ⊗ V; ultrametric bound on Mx; vanishing via submersion.

## `tensor_eq_zero_of_separating`

> Over a principal ideal domain R, with V torsion-free: if linear forms f_i on U have common
> kernel 0, so do the maps f_i ⊗ 1 : U ⊗ V → V.

**Lemma**

For any parameter $U$, $V$, parameter $R$, $\iota$, parameter of type $\iota \to \mathord{\text{Module.Dual}}\left(R, U\right)$ $f$, parameter $Z$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(U\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(V\right)$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and an instance of $\mathord{\text{IsPrincipalIdealRing}}\left(R\right)$ is available and an instance of $\mathord{\text{Module}}\left(R, U\right)$ is available and an instance of $\mathord{\text{Module}}\left(R, V\right)$ is available and an instance of $\mathord{\text{Module.IsTorsionFree}}\left(R, V\right)$ is available and For any parameter $a$, if (For any parameter $i$, $f\left(i, a\right)$ equals $0$), then $a$ equals $0$ (denoted by $\mathord{\text{hf}}$) and For any parameter $i$, $\mathord{\text{TensorProduct.lift}}\left(\mathord{\text{.lsmul}}\left(R, V\right) \circ \mathord{\text{ₗ}}\left(f, i\right), Z\right)$ equals $0$ (denoted by $h$), $Z$ equals $0$.

$$
\begin{gathered}
\forall\, U, V,\; \left[\mathord{\text{AddCommGroup}}\left(U\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(V\right)\right],\; R, \iota,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; \left[\mathord{\text{IsPrincipalIdealRing}}\left(R\right)\right],\; \left[\mathord{\text{Module}}\left(R, U\right)\right],\; \left[\mathord{\text{Module}}\left(R, V\right)\right],\; \left[\mathord{\text{Module.IsTorsionFree}}\left(R, V\right)\right],\; f : \iota \to \mathord{\text{Module.Dual}}\left(R, U\right),\; \mathord{\text{hf}} : \forall\, a,\quad \left(\forall\, i,\quad f\left(i, a\right) = 0\right) \Longrightarrow a = 0,\; Z,\; h : \forall\, i,\quad \mathord{\text{TensorProduct.lift}}\left(\mathord{\text{.lsmul}}\left(R, V\right) \circ \mathord{\text{ₗ}}\left(f, i\right), Z\right) = 0, \\
Z = 0
\end{gathered}
$$

**Lean declaration (line 11)**

```lean
lemma tensor_eq_zero_of_separating {U V} [AddCommGroup U] [AddCommGroup V] {R ι} [CommRing R]
  [IsDomain R] [IsPrincipalIdealRing R] [Module R U] [Module R V] [Module.IsTorsionFree R V]
  {f : ι → Module.Dual R U} (hf : ∀ {a}, (∀ i, f i a = 0) → a = 0) Z
  (h : ∀ i, TensorProduct.lift (.lsmul R V ∘ₗ f i) Z = 0) : Z = 0
```

## `norm_mulVec_le`

> Over an ultrametric normed field, if c ≥ 0 bounds the absolute values of all entries of a
> matrix M, then ‖Mx‖ ≤ c‖x‖ in the sup norm for every vector x.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 23)**

```lean
lemma norm_mulVec_le {K l m} [NormedField K] [IsUltrametricDist K] [Fintype l] [Fintype m]
    {M : Matrix l m K} {c} (h : ∀ i j, ‖M i j‖ ≤ c) x (o : 0 ≤ c := by simp) : ‖M.mulVec x‖ ≤
    c * ‖x‖ := by simp [*, pi_norm_le_iff_of_nonneg, mul_le_mul, mul_nonneg, norm_le_pi_norm,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg, M.mulVec_apply_eq_sum]
```

## `eq_zero_of_submersion`

> Let G be entire on a complex Banach space F, and f: E → F strictly differentiable at a with
> surjective derivative. If G∘f vanishes near a, then G = 0.

**Lemma**

For any parameter $E$, $F$, parameter $G$, $f$, parameter of type $E \mathbin{\text{→L}_{\mathbb{C}}} F$ $f'$, parameter $a$, parameter of type $\mathord{\text{AnalyticOnNhd}}\left(\mathbb{C}, G, \mathord{\text{.univ}}\right)$ $\mathord{\text{hG}}$, parameter of type $\mathord{\text{HasStrictFDerivAt}}\left(f, f', a\right)$ $\mathord{\text{hf}}$, parameter $y$, assuming an instance of $\mathord{\text{NormedAddCommGroup}}\left(E\right)$ is available and an instance of $\mathord{\text{NormedSpace}}\left(\mathbb{C}, E\right)$ is available and an instance of $\mathord{\text{CompleteSpace}}\left(E\right)$ is available and an instance of $\mathord{\text{NormedAddCommGroup}}\left(F\right)$ is available and an instance of $\mathord{\text{NormedSpace}}\left(\mathbb{C}, F\right)$ is available and an instance of $\mathord{\text{CompleteSpace}}\left(F\right)$ is available and $\mathord{\text{f'.range}}$ equals $\top$ (denoted by $h$) and For any parameter $\mathord{\text{ᶠ}}$, $x$, $\mathord{\text{in}}$, $\mathord{\text{nhds}}$, $a$, $G\left(f\left(x\right)\right)$ equals $\left(0 : \mathbb{C}\right)$ (denoted by $\mathord{\text{h0}}$), $G\left(y\right)$ equals $0$.

$$
\begin{gathered}
\forall\, E, F,\; \left[\mathord{\text{NormedAddCommGroup}}\left(E\right)\right],\; \left[\mathord{\text{NormedSpace}}\left(\mathbb{C}, E\right)\right],\; \left[\mathord{\text{CompleteSpace}}\left(E\right)\right],\; \left[\mathord{\text{NormedAddCommGroup}}\left(F\right)\right],\; \left[\mathord{\text{NormedSpace}}\left(\mathbb{C}, F\right)\right],\; \left[\mathord{\text{CompleteSpace}}\left(F\right)\right],\; G, f,\; f' : E \mathbin{\text{→L}_{\mathbb{C}}} F,\; a,\; \mathord{\text{hG}} : \mathord{\text{AnalyticOnNhd}}\left(\mathbb{C}, G, \mathord{\text{.univ}}\right),\; \mathord{\text{hf}} : \mathord{\text{HasStrictFDerivAt}}\left(f, f', a\right),\; h : \mathord{\text{f'.range}} = \top,\; \mathord{\text{h0}} : \forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{nhds}}, a,\quad G\left(f\left(x\right)\right) = \left(0 : \mathbb{C}\right),\; y, \\
G\left(y\right) = 0
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma eq_zero_of_submersion {E F} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {G f} {f' : E →L[ℂ] F} {a}
    (hG : AnalyticOnNhd ℂ G .univ) (hf : HasStrictFDerivAt f f' a) (h : f'.range = ⊤)
    (h0 : ∀ᶠ x in nhds a, G (f x) = (0 : ℂ)) y : G y = 0
```
