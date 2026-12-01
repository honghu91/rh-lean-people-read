# Mathematical notes on `Model.lean`

Source file `src/Lib/Weil/Construction/Model.lean`

Declarations identified: 43.
Declarations shown in the original Lean: 17.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: L¹ (Feichtinger) space of vacuum coefficients, Heisenberg representation, reproducing
> formula, Schur's lemma.

## `IsVacuum.integrable_mul_kernel`

**Lemma**

For any parameter $x$, parameter $f$, if $\mathord{\text{Integrable}}\left(f, \mu\right)$ holds, then $\mathord{\text{Integrable}}\left(y \mapsto f\left(y\right) \cdot \left(\mathord{\text{H.β}}\left(y, x\right) \cdot e\left(x - y\right)\right), \mu\right)$ holds.

$$
\begin{gathered}
\forall\, x,\; f, \\
\mathord{\text{Integrable}}\left(f, \mu\right)\;\Longrightarrow \\
\mathord{\text{Integrable}}\left(y \mapsto f\left(y\right) \cdot \left(\mathord{\text{H.β}}\left(y, x\right) \cdot e\left(x - y\right)\right), \mu\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma IsVacuum.integrable_mul_kernel x {f} : Integrable f μ → Integrable (fun y ↦
  f y * (H.β y x * e (x - y))) μ
```

## `IsVacuum.modelSubmodule`

> The complex subspace of integrable functions v on W satisfying the reproducing identity v(x)
> = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 29)**

```lean
def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) := by
  use! {v | Integrable v μ ∧ ∀ x, ∫ y, v y * (H.β y x * e (x - y)) ∂μ = v x} <;> simp_all
    [add_mul, integrable_mul_kernel, mul_assoc, Integrable.smul]
```

## `IsVacuum.Model`

> The space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), as a type; it carries the
> L¹ norm.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 35)**

```lean
def IsVacuum.Model := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{he.Model}}, \mathord{\text{\_}} \mapsto W \to \mathbb{C}\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{he.Model}}, \mathord{\text{\_}} \mapsto W \to \mathbb{C}\right)
$$

**Lean declaration (line 39)**

```lean
instance : CoeFun he.Model fun _ ↦ W → ℂ
```

## `IsVacuum.toL1`

> The complex-linear map sending a function in the reproducing space to its class in L¹(W, μ).

This declaration is shown in the original Lean. Unsupported term ₁.

**Lean declaration (line 42)**

```lean
def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ := by use! (·.2.1.toL1) <;> tauto
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{he.Model}}\right)$.

$$
\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{he.Model}}\right)
$$

**Lean declaration (line 44)**

```lean
instance : NormedAddCommGroup he.Model
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{NormedSpace}}\left(\mathbb{C}, \mathord{\text{he.Model}}\right)$.

$$
\mathord{\text{NormedSpace}}\left(\mathbb{C}, \mathord{\text{he.Model}}\right)
$$

**Lean declaration (line 47)**

```lean
instance : NormedSpace ℂ he.Model
```

## `add_apply`

**Lemma**

$\left(v + w\right)\left(x\right)$ equals $v\left(x\right) + w\left(x\right)$.

$$
\left(v + w\right)\left(x\right) = v\left(x\right) + w\left(x\right)
$$

**Lean declaration (line 57)**

```lean
@[simp] lemma add_apply : (v + w) x = v x + w x
```

## `smul_apply`

**Lemma**

For any parameter $c$, $\left(c \cdot v\right)\left(x\right)$ equals $c \cdot v\left(x\right)$.

$$
\begin{gathered}
\forall\, c, \\
\left(c \cdot v\right)\left(x\right) = c \cdot v\left(x\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
@[simp] lemma smul_apply c : (c • v) x = c * v x
```

## `zero_apply`

**Lemma**

$\left(0 : \mathord{\text{Model}}\left(H\right)\right)\left(x\right)$ equals $0$.

$$
\left(0 : \mathord{\text{Model}}\left(H\right)\right)\left(x\right) = 0
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma zero_apply : (0 : Model H) x = 0
```

## `ext`

**Lemma**

For any parameter of type $\mathord{\text{Model}}\left(H\right)$ $v$, $w$, if (For any parameter $x$, $v\left(x\right)$ equals $w\left(x\right)$), then $v$ equals $w$.

$$
\begin{gathered}
\forall\, v, w : \mathord{\text{Model}}\left(H\right), \\
\left(\forall\, x,\quad v\left(x\right) = w\left(x\right)\right)\;\Longrightarrow \\
v = w
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
@[ext] lemma ext {v w : Model H} : (∀ x, v x = w x) → v = w
```

## `norm_eq`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 65)**

```lean
lemma norm_eq : ‖v‖ = ∫ x, ‖v x‖ ∂μ := L1.norm_of_fun_eq_integral_norm v.2.1
```

## `norm_apply_le`

**Lemma**

$\left\lVert v\left(x\right) \right\rVert$ is less than or equal to $\left\lVert v \right\rVert$.

$$
\left\lVert v\left(x\right) \right\rVert \le \left\lVert v \right\rVert
$$

**Lean declaration (line 70)**

```lean
@[local simp] lemma norm_apply_le : ‖v x‖ ≤ ‖v‖
```

## `continuous`

**Lemma**

$\mathord{\text{Continuous}}\left(v\right)$ holds.

$$
\mathord{\text{Continuous}}\left(v\right)
$$

**Lean declaration (line 77)**

```lean
@[fun_prop] lemma continuous : Continuous v
```

## `heisRep`

> The Heisenberg representation on the reproducing space of the vacuum e, in which y in W acts
> by the L¹ isometry sending v to x ↦ β(y,x)v(x−y).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 82)**

```lean
def heisRep : H.Rep (Model H) :=
  let ρ y : _ →ₗᵢ[ℂ] _ := by
    use! fun v ↦ ⟨fun x ↦ H.β y x * v (x - y), (v.2.1.comp_sub_right y).mono
      (by fun_prop) (by simp), fun x ↦ (integral_add_right_eq_self _ y).symm.trans (by
      simp [↓← v.2.2 (x - _), ← integral_const_mul, sub_eq_add_neg]; ac_nf)⟩
    iterate 2 solve_by_elim [ext, mul_add, mul_left_comm]
    simp [↓norm_eq, coe, integral_sub_right_eq_self fun _ ↦ ‖_‖]
  ⟨(ρ · |>.toContinuousLinearMap), by
    simp [↓he.ext_iff, ↓smul_apply, ρ, coe, sub_eq_add_neg]; grind,
    (ρ · |>.2), continuous_prod_of_continuous_lipschitzWith' _ _ (ρ · |>.lipschitz) fun v ↦
    have h (w : Model H) := w.2.1.norm
    .of_at fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 (by
      simpa [norm_map, integral_sub, h, ← norm_eq, neg_add_eq_sub] using ((continuous_of_dominated
      (fun t ↦ ((h (ρ t v)).sub (h (-ρ a v + ρ t v))).1) (by simp [(abs_norm_sub_norm_le ..).trans])
      (h (-ρ a v)) (.of_forall (by simp [↓add_apply, ρ, coe]; fun_prop))).tendsto a).const_sub ‖v‖)⟩
```

## `heisOp`

> For x in W, the Heisenberg operator on the reproducing space of the vacuum: it sends v to
> the function z ↦ β(x,z) v(z−x).

**Abbreviation**

define $\mathord{\text{heisOp}}$ as $\mathord{\text{heisRep.ρ}}\left(x\right)$ with values of type $\mathord{\text{Model}}\left(H\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{Model}}\left(H\right)$.

$$
\mathord{\text{heisOp}} = \mathord{\text{heisRep.ρ}}\left(x\right)
$$

**Lean declaration (line 100)**

```lean
abbrev heisOp : Model H →L[ℂ] Model H := heisRep.ρ x
```

## `vacElem`

> The function e itself, viewed as an element of the reproducing space it defines.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 103)**

```lean
def vacElem : Model H := ⟨e, he.6, by simpa [he.2] using he.5 0⟩
```

## `modelEval`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 105)**

```lean
def modelEval : Model H →L[ℂ] ℂ := mkContinuous (by use! (· x) <;> simp) 1 (by simp [coe])
```

## `kernelIntegral`

> For σ an isometric ring endomorphism of ℂ and strongly continuous linear contractions K(y):
> X → Y, the bounded σ-semilinear map v ↦ (x ↦ ∫ σ(v(y)) K(y)x dμ(y)) on the reproducing
> space.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 110)**

```lean
def kernelIntegral (σ : ℂ →+* ℂ) [RingHomIsometric σ] (K : W → X →L[ℂ] Y) (hK : ∀ x,
  Continuous (K · x)) (hC : ∀ y x, ‖K y x‖ ≤ ‖x‖) : Model H →SL[σ] X →L[ℂ] Y :=
  have hi (v : Model H) x := (v.2.1.smul_const x).mono ((σ.isometry.continuous.comp'
    (continuous v)).fun_smul (hK x)).aestronglyMeasurable (by simp_all)
  mkContinuous₂ (by apply mk₂'ₛₗ _ _ fun v x ↦ ∫ y, σ (v y) • K y x ∂μ <;>
    simp_all [add_smul, ← integral_smul, mul_comm]) 1
    (id fun v ↦ by simp_all [norm_eq, ← integral_mul_const, v.2.1.norm.mul_const])
```

## `modelInner`

> The bounded sesquilinear form on the reproducing space sending (v, w) to ∫ conj(v) w dμ,
> conjugate-linear in the first argument.

This declaration is shown in the original Lean. Unsupported term ⋆.

**Lean declaration (line 120)**

```lean
def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ :=
  kernelIntegral _ modelEval continuous norm_apply_le
```

## `valueAt_apply`

**Lemma**

$\mathord{\text{modelEval}}\left(x, v\right)$ equals $v\left(x\right)$.

$$
\mathord{\text{modelEval}}\left(x, v\right) = v\left(x\right)
$$

**Lean declaration (line 123)**

```lean
@[simp] lemma valueAt_apply : modelEval x v = v x
```

## `vacElem_apply`

**Lemma**

$\mathord{\text{he.vacElem}}\left(x\right)$ equals $e\left(x\right)$.

$$
\mathord{\text{he.vacElem}}\left(x\right) = e\left(x\right)
$$

**Lean declaration (line 125)**

```lean
@[simp] lemma vacElem_apply : he.vacElem x = e x
```

## `heisOp_apply`

**Lemma**

For any parameter $y$, $\mathord{\text{heisOp}}\left(y, v, x\right)$ equals $\mathord{\text{H.β}}\left(y, x\right) \cdot v\left(x - y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{heisOp}}\left(y, v, x\right) = \mathord{\text{H.β}}\left(y, x\right) \cdot v\left(x - y\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
@[simp] lemma heisOp_apply y : heisOp y v x = H.β y x * v (x - y)
```

## `integrable_norm_sq`

**Lemma**

$\mathord{\text{Integrable}}\left(\left(\left\lVert v\left(\mathord{\cdot}\right) \right\rVert^{2}\right), \mu\right)$ holds.

$$
\mathord{\text{Integrable}}\left(\left(\left\lVert v\left(\mathord{\cdot}\right) \right\rVert^{2}\right), \mu\right)
$$

**Lean declaration (line 134)**

```lean
lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ
```

## `modelInner_apply`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 138)**

```lean
@[local simp] lemma modelInner_apply : modelInner v w = ∫ x, conj (v x) * w x ∂μ := rfl
```

## `conj_modelInner`

**Lemma**

$\mathord{\text{conj}}\left(\mathord{\text{modelInner}}\left(v, w\right)\right)$ equals $\mathord{\text{modelInner}}\left(w, v\right)$.

$$
\mathord{\text{conj}}\left(\mathord{\text{modelInner}}\left(v, w\right)\right) = \mathord{\text{modelInner}}\left(w, v\right)
$$

**Lean declaration (line 141)**

```lean
lemma conj_modelInner : conj (modelInner v w) =
  modelInner w v
```

## `modelInner_heisOp`

**Lemma**

$\mathord{\text{modelInner}}\left(\mathord{\text{heisOp}}\left(x, v\right), \mathord{\text{heisOp}}\left(x, w\right)\right)$ equals $\mathord{\text{modelInner}}\left(v, w\right)$.

$$
\mathord{\text{modelInner}}\left(\mathord{\text{heisOp}}\left(x, v\right), \mathord{\text{heisOp}}\left(x, w\right)\right) = \mathord{\text{modelInner}}\left(v, w\right)
$$

**Lean declaration (line 144)**

```lean
lemma modelInner_heisOp : modelInner (heisOp x v) (heisOp x w) = modelInner v w
```

## `modelInner_heisOp_vacElem`

> Reproducing property: for v in the reproducing space of a vacuum e and x in W, the inner
> product ⟨ρ(x)vac, v⟩ equals v(x).

**Lemma**

$\mathord{\text{modelInner}}\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{vacElem}}\right), v\right)$ equals $v\left(x\right)$.

$$
\mathord{\text{modelInner}}\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{vacElem}}\right), v\right) = v\left(x\right)
$$

**Lean declaration (line 149)**

```lean
@[simp] lemma modelInner_heisOp_vacElem : modelInner (heisOp x vacElem) v = v x
```

## `modelInner_self`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 153)**

```lean
lemma modelInner_self : modelInner v v = ∫ x, ‖v x‖ ^ 2 ∂μ := by simp [RCLike.conj_mul]; norm_cast
```

## `eq_zero_of_modelInner_self`

**Lemma**

For any parameter $v$, assuming $\mathord{\text{he.modelInner}}\left(v, v\right)$ equals $0$ (denoted by $h$), $v$ equals $0$.

$$
\begin{gathered}
\forall\, v,\; h : \mathord{\text{he.modelInner}}\left(v, v\right) = 0, \\
v = 0
\end{gathered}
$$

**Lean declaration (line 156)**

```lean
lemma eq_zero_of_modelInner_self {v} (h : he.modelInner v v = 0) : v = 0
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{CompleteSpace}}\left(\mathord{\text{he.Model}}\right)$.

$$
\mathord{\text{CompleteSpace}}\left(\mathord{\text{he.Model}}\right)
$$

**Lean declaration (line 162)**

```lean
instance : CompleteSpace he.Model
```

## `Rep.integrated`

> For a Heisenberg representation R on a Banach space X, the bounded bilinear map (v, f) ↦ ∫
> v(y) R(y)f dμ(y), v in the reproducing space, f in X.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 176)**

```lean
def Rep.integrated := he.kernelIntegral (.id _) R.ρ (by fun_prop) (by simp)
```

## `Rep.integrated_apply`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 179)**

```lean
lemma Rep.integrated_apply : R.integrated v f = ∫ y, v y • R.ρ y f ∂μ := rfl
```

## `Rep.map_integrated_eq_integral`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 182)**

```lean
lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y, v y • T (R.ρ y f) ∂μ := by
  erw [← T.integral_comp_comm (v.2.1.smul_bdd ‖f‖ (by fun_prop) _)] <;> simp
```

## `Rep.integrated_heisOp`

**Lemma**

$\mathord{\text{R.integrated}}\left(\mathord{\text{he.heisOp}}\left(x, v\right), f\right)$ equals $\mathord{\text{R.ρ}}\left(x, \mathord{\text{R.integrated}}\left(v, f\right)\right)$.

$$
\mathord{\text{R.integrated}}\left(\mathord{\text{he.heisOp}}\left(x, v\right), f\right) = \mathord{\text{R.ρ}}\left(x, \mathord{\text{R.integrated}}\left(v, f\right)\right)
$$

**Lean declaration (line 185)**

```lean
@[simp] lemma Rep.integrated_heisOp : R.integrated (he.heisOp x v) f = R.ρ x (R.integrated v f)
```

## `Rep.map_integrated`

**Lemma**

For any parameter of type $\mathord{\text{H.Rep}}\left(Y\right)$ $R'$, assuming For any parameter $y$, $f$, $T\left(\mathord{\text{R.ρ}}\left(y, f\right)\right)$ equals $\mathord{\text{R'.ρ}}\left(y, T\left(f\right)\right)$ (denoted by $\mathord{\text{hT}}$), $T\left(\mathord{\text{R.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{R'.integrated}}\left(v, T\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, R' : \mathord{\text{H.Rep}}\left(Y\right),\; \mathord{\text{hT}} : \forall\, y, f,\quad T\left(\mathord{\text{R.ρ}}\left(y, f\right)\right) = \mathord{\text{R'.ρ}}\left(y, T\left(f\right)\right), \\
T\left(\mathord{\text{R.integrated}}\left(v, f\right)\right) = \mathord{\text{R'.integrated}}\left(v, T\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ y f, T (R.ρ y f) = R'.ρ y (T f)) : T (R.integrated v
  f) = R'.integrated v (T f)
```

## `integrated_apply_eq_integral`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 195)**

```lean
lemma integrated_apply_eq_integral (R : H.Rep (Model H)) : R.integrated v w x = ∫ y,
  v y * R.ρ y w x ∂μ := R.map_integrated_eq_integral (modelEval x) ..
```

## `integrated_vacElem`

**Lemma**

$\mathord{\text{he.heisRep.integrated}}\left(v, \mathord{\text{vacElem}}\right)$ equals $v$.

$$
\mathord{\text{he.heisRep.integrated}}\left(v, \mathord{\text{vacElem}}\right) = v
$$

**Lean declaration (line 198)**

```lean
lemma integrated_vacElem : he.heisRep.integrated v vacElem = v
```

## `map_eq_integral`

> For a bounded linear map T from the reproducing space to a complex Banach space and any v in
> that space, Tv = ∫ v(y) T(ρ(y)vac) dμ(y).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 203)**

```lean
lemma map_eq_integral (T : Model H →L[ℂ] Y) : T v = ∫ y, v y •
  T (heisOp y vacElem) ∂μ := by rw [← Rep.map_integrated_eq_integral, integrated_vacElem]
```

## `hom_ext`

> Two bounded linear maps from the reproducing space to a complex Banach space that agree on
> all translates ρ(y)vac, y in W, are equal.

**Lemma**

For any parameter of type $\mathord{\text{Model}}\left(H\right) \mathbin{\text{→L}_{\mathbb{C}}} Y$ $L$, $L'$, assuming For any parameter $y$, $L\left(\mathord{\text{heisOp}}\left(y, \mathord{\text{vacElem}}\right)\right)$ equals $L'\left(\mathord{\text{heisOp}}\left(y, \mathord{\text{vacElem}}\right)\right)$ (denoted by $h$), $L$ equals $L'$.

$$
\begin{gathered}
\forall\, L, L' : \mathord{\text{Model}}\left(H\right) \mathbin{\text{→L}_{\mathbb{C}}} Y,\; h : \forall\, y,\quad L\left(\mathord{\text{heisOp}}\left(y, \mathord{\text{vacElem}}\right)\right) = L'\left(\mathord{\text{heisOp}}\left(y, \mathord{\text{vacElem}}\right)\right), \\
L = L'
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma hom_ext {L L' : Model H →L[ℂ] Y} (h : ∀ y, L (heisOp y vacElem) = L' (heisOp y vacElem)) : L =
  L'
```

## `integrated_eq_smul`

> For v, w in the reproducing space of a vacuum e, with its Heisenberg representation ϱ, one
> has v ⊗ w = ∫ v(y) ϱ(y)w dμ(y) = w(0)·v.

**Lemma**

$\mathord{\text{he.heisRep.integrated}}\left(v, w\right)$ equals $w\left(0\right) \cdot v$.

$$
\mathord{\text{he.heisRep.integrated}}\left(v, w\right) = w\left(0\right) \cdot v
$$

**Lean declaration (line 213)**

```lean
@[simp] lemma integrated_eq_smul : he.heisRep.integrated v w =
  w 0 • v
```

## `exists_lift`

> A bounded continuous K: W → X, X Banach, yields a bounded linear L from the reproducing
> space to X with M∘L = N whenever bounded linear M, N into the Banach space Y satisfy M(K(y))
> = N(ρ(y)vac) for all y.

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{Continuous}}\left(K\right)$ $\mathord{\text{hK}}$, parameter $C$, assuming For any parameter $y$, $\left\lVert K\left(y\right) \right\rVert$ is less than or equal to $C$ (denoted by $\mathord{\text{hC}}$), There exists parameter of type $\mathord{\text{Model}}\left(H\right) \mathbin{\text{→L}_{\mathbb{C}}} X$ $L$ such that For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} Y$ $M$, $N$, if (For any parameter $y$, $M\left(K\left(y\right)\right)$ equals $N\left(\mathord{\text{heisOp}}\left(y, \mathord{\text{vacElem}}\right)\right)$), then For any parameter $v$, $M\left(L\left(v\right)\right)$ equals $N\left(v\right)$.

$$
\begin{gathered}
\forall\, K,\; \mathord{\text{hK}} : \mathord{\text{Continuous}}\left(K\right),\; C,\; \mathord{\text{hC}} : \forall\, y,\quad \left\lVert K\left(y\right) \right\rVert \le C, \\
\exists\, L : \mathord{\text{Model}}\left(H\right) \mathbin{\text{→L}_{\mathbb{C}}} X,\quad \forall\, M, N : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} Y,\quad \left(\forall\, y,\quad M\left(K\left(y\right)\right) = N\left(\mathord{\text{heisOp}}\left(y, \mathord{\text{vacElem}}\right)\right)\right) \Longrightarrow \left(\forall\, v,\quad M\left(L\left(v\right)\right) = N\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 220)**

```lean
lemma exists_lift {K} (hK : Continuous K) {C} (hC : ∀ y, ‖K y‖ ≤ C) :
    ∃ L : Model H →L[ℂ] X, ∀ M N : _ →L[ℂ] Y, (∀ y, M (K y) = N (heisOp y vacElem)) → ∀ v, M (L v) =
  N v
```

## `integral_form_eq_mul_modelInner`

> Uniqueness of the invariant form: if B_z are bounded sesquilinear forms on the reproducing
> space, z ↦ B_z(v,w) is integrable and ∫B_z dν is invariant under all ρ(x), then ∫B_z(v,w) dν
> = (∫B_z(vac,vac) dν)·⟨v,w⟩.

This declaration is shown in the original Lean. Unsupported term ⋆.

**Lean declaration (line 229)**

```lean
lemma integral_form_eq_mul_modelInner [LocallyCompactSpace W] {Z m} {ν : @Measure Z m} (B : Z →
  Model H →L⋆[ℂ] _ →L[ℂ] ℂ) (hi : ∀ v w, Integrable (B · v w) ν) (hB : ∀ x f g, ∫ z,
  B z (heisOp x f) (heisOp x g) ∂ν = ∫ z, B z f g ∂ν) v w : ∫ z, B z v w ∂ν = (∫ z,
  B z vacElem vacElem ∂ν) * modelInner v w := have k v := strongIntegral_apply _ _ (hi v)
  have h x f := by simpa using hB x (heisOp (-x) f)
  have t u := strongIntegral_apply _ (fun z ↦
    innerSLFlip ℂ 1 ∘SL (B z).flip u) (hi · _ |>.inner_const _)
  k .. ▸ congr($(hom_ext (L' := (_ : ℂ) • _) fun y ↦ star_injective (by
    rw [k, h, ← k, map_eq_integral, ← integral_neg_eq_self]
    simpa [*, he.3, he.4, conj_modelInner, mul_comm, ← integral_conj] using
      (heisRep.map_integrated_eq_integral _ vacElem (heisOp (-y) v)).symm.trans (t ..))) w)
```

## Lean context

```lean
noncomputable section

open MeasureTheory ComplexConjugate Subtype LinearMap DFunLike

namespace Heisenberg

variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] (H : Heisenberg W) [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] {μ : Measure W}
  [μ.IsAddHaarMeasure] {e : W → ℂ} [he : IsVacuum H μ e] {X : Type _} [NormedAddCommGroup X]
  [NormedSpace ℂ X] {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

attribute [local simp] mul_le_of_le_one_right norm_smul mul_le_mul add_left add_right integral_add
  norm_integral_le_of_norm_le Integrable.norm smul_smul

omit [μ.IsAddHaarMeasure] in

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

end

omit [μ.IsAddHaarMeasure] in

section

omit [μ.IsAddHaarMeasure]

end

attribute [irreducible] heisRep

omit [μ.IsAddHaarMeasure] in

omit [μ.IsAddHaarMeasure] in

omit [μ.IsAddHaarMeasure] in

omit [μ.IsAddHaarMeasure] in

omit [μ.IsAddHaarMeasure] in

end IsVacuum

variable {H} [CompleteSpace X] (R : H.Rep X) (T : X →L[ℂ] Y) (x : W)
  (v : Heisenberg.IsVacuum.Model H) (w : Heisenberg.IsVacuum.Model H) (f : X) [CompleteSpace Y]

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in

omit [μ.IsAddHaarMeasure] in

omit [μ.IsAddHaarMeasure] in

namespace IsVacuum

omit [μ.IsAddHaarMeasure] in
```
