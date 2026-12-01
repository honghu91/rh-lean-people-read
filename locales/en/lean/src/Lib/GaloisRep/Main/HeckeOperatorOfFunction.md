# Mathematical notes on `HeckeOperatorOfFunction.lean`

Source file `src/Lib/GaloisRep/Main/HeckeOperatorOfFunction.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
> (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).
> 
> This file: Hecke polynomial coefficients, monic of degree n; jumps are distinct. Left translation;
> operators attached to test functions and their products with Hecke operators.

## `coeff_heckePoly`

**Lemma**

For any parameter $R$, parameter $q$, $N$, $t$, $j$, assuming $R$ is a commutative ring, $\mathord{@}\mathord{\text{heckePoly}}\left(R, \mathord{\text{\_}}, q, N, t\right).\mathord{\text{coeff}}\left(j\right)$ equals $\left(\mathord{\text{ite}}\left(j \le N, \left(-1\right)^{N - j} \cdot q^{\left(N - j\right).\mathord{\text{choose}}\left(2\right)}, 0\right) : \mathbb{Z}\right) \cdot t\left(N - j\right)$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; q, N, t, j, \\
\mathord{@}\mathord{\text{heckePoly}}\left(R, \mathord{\text{\_}}, q, N, t\right).\mathord{\text{coeff}}\left(j\right) = \left(\mathord{\text{ite}}\left(j \le N, \left(-1\right)^{N - j} \cdot q^{\left(N - j\right).\mathord{\text{choose}}\left(2\right)}, 0\right) : \mathbb{Z}\right) \cdot t\left(N - j\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
@[simp] lemma coeff_heckePoly {R} [CommRing R] q N t j : (@heckePoly R _ q N t).coeff j =
    (ite (j ≤ N) ((-1) ^ (N - j) * q ^ (N - j).choose 2) 0 : ℤ) * t (N - j)
```

## `HasHeckePolyAt.isMonicOfDegree`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right) \to M \to \mathbb{C}$ $f$, parameter $w$, $\mathord{\text{hw}}$, $P$, assuming $f$ does not equal $0$ (denoted by $\mathord{\text{hf}}$), if $\mathord{\text{HasHeckePolyAt}}\left(f, w, \mathord{\text{hw}}, P\right)$ holds, then $\mathord{\text{P.IsMonicOfDegree}}\left(\mathord{\text{Fintype.card}}\left(n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f : \mathord{\text{Gf}}\left(E, n\right) \to M \to \mathbb{C},\; \mathord{\text{hf}} : f \ne 0,\; w, \mathord{\text{hw}}, P, \\
\mathord{\text{HasHeckePolyAt}}\left(f, w, \mathord{\text{hw}}, P\right)\;\Longrightarrow \\
\mathord{\text{P.IsMonicOfDegree}}\left(\mathord{\text{Fintype.card}}\left(n\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma HasHeckePolyAt.isMonicOfDegree {f : Gf E n → M → ℂ} (hf : f ≠ 0) {w hw P} :
  HasHeckePolyAt f w hw P → P.IsMonicOfDegree (Fintype.card n)
```

## `Weight.nodup_jumps`

**Lemma**

For any type $E$, parameter of type $\mathord{\text{Weight}}\left(E\right)$ $\kappa$, parameter $N$, $\sigma$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $\mathord{\text{jumps}}\left(\kappa, N, \sigma\right).\mathord{\text{Nodup}}$ holds.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \kappa : \mathord{\text{Weight}}\left(E\right),\; N, \sigma, \\
\mathord{\text{jumps}}\left(\kappa, N, \sigma\right).\mathord{\text{Nodup}}
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma Weight.nodup_jumps {E : Type} [Field E] [CMType E] (κ : Weight E) N σ : (jumps κ N σ).Nodup
```

## `leftTranslation`

> The left regular representation of G on functions G → ℂ: (g·F)(x) = F(g⁻¹x).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 35)**

```lean
def leftTranslation : Representation ℂ G (G → ℂ) :=
  ⟨⟨fun g ↦ .funLeft _ _ (g⁻¹ * ·), by aesop⟩, by aesop⟩
```

## `IsOperatorOf`

> The function f is right K-invariant and nonzero on finitely many cosets gK, and T is the
> operator Σ_{g ∈ G/K} f(g)π(g) on the K-fixed vectors.

**Definition of the proposition**

For any parameter $f$, There exists parameter $a$ such that $f$ equals $\left(\left(\mathord{\text{cosetFn}}\left(K, a, \mathord{\cdot}\right) : G \to \mathord{\text{\_}}\right)\right)$ and (For any parameter $v$, $T\left(v\right)$ equals $\mathord{\text{π.asAlgebraHom}}\left(a, v\right)$).

$$
\begin{gathered}
\forall\, f, \\
\exists\, a,\quad f = \left(\left(\mathord{\text{cosetFn}}\left(K, a, \mathord{\cdot}\right) : G \to \mathord{\text{\_}}\right)\right) \land \left(\forall\, v,\quad T\left(v\right) = \mathord{\text{π.asAlgebraHom}}\left(a, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
def IsOperatorOf f := ∃ a, f = (cosetFn K a · : G → _) ∧ ∀ v, T v = π.asAlgebraHom a v
```

## `indicator_subgroup_mul_left`

**Lemma**

For any parameter $k$, $g$, if $k$ belongs to $K$, then $\mathord{\text{indicator}}\left(K, 1, k \cdot g\right)$ equals $\left(\mathord{\text{indicator}}\left(K, 1, g\right) : \mathbb{C}\right)$.

$$
\begin{gathered}
\forall\, k, g, \\
k \in K\;\Longrightarrow \\
\mathord{\text{indicator}}\left(K, 1, k \cdot g\right) = \left(\mathord{\text{indicator}}\left(K, 1, g\right) : \mathbb{C}\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma indicator_subgroup_mul_left {k g} : k ∈ K → indicator K 1 (k * g) =
  (indicator K 1 g : ℂ)
```

## `IsOperatorOf.heckeFun_mul`

**Lemma**

For any parameter $\varphi$, $a$, $s$, parameter of type $\mathord{\text{HasFiniteCosets}}\left(J, F\right)$ $\mathord{\text{hF}}$, assuming $\varphi$ equals $\mathord{\text{heckeFun}}\left(\mathord{\text{leftTranslation.comp}}\left(a\right), J, F, f\right)$ (denoted by $e$), if $\mathord{\text{IsOperatorOf}}\left(\pi, K, T, f\right)$ holds, then $\mathord{\text{IsOperatorOf}}\left(\pi, K, \mathord{\text{heckeFun}}\left(\mathord{\text{π.comp}}\left(a\right), J, F\right).\mathord{\text{restrict}}\left(s\right) \cdot T, \varphi\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi, a, s,\; \mathord{\text{hF}} : \mathord{\text{HasFiniteCosets}}\left(J, F\right),\; e : \varphi = \mathord{\text{heckeFun}}\left(\mathord{\text{leftTranslation.comp}}\left(a\right), J, F, f\right), \\
\mathord{\text{IsOperatorOf}}\left(\pi, K, T, f\right)\;\Longrightarrow \\
\mathord{\text{IsOperatorOf}}\left(\pi, K, \mathord{\text{heckeFun}}\left(\mathord{\text{π.comp}}\left(a\right), J, F\right).\mathord{\text{restrict}}\left(s\right) \cdot T, \varphi\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma IsOperatorOf.heckeFun_mul {φ a s} (hF : HasFiniteCosets J F) (e : φ =
  heckeFun (leftTranslation.comp a) J F f) : IsOperatorOf π K T f →
  IsOperatorOf π K ((heckeFun (π.comp a) J F).restrict s * T) φ
```

## Lean context

```lean
open Polynomial Finset Set

variable {E n M : Type} [Field E] [CMType E] [Fintype n]

variable {G G' W : Type _} [Group G] [Group G'] [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ G W) (K : Subgroup G) {J : Subgroup G'} {f : G → ℂ} {F : G' → ℂ}
  (T : Module.End ℂ (levelSpace π K))

attribute [local simp] indicator mul_mem_cancel_left mul_assoc heckeFun_sum

variable {π K T}
```
