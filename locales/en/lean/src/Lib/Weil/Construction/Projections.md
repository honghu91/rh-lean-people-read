# Mathematical notes on `Projections.lean`

Source file `src/Lib/Weil/Construction/Projections.lean`

Declarations identified: 41.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Lattice vacuum projections at finite places and their interaction with the Weil
> action.

## `heisRep_left_rho`

**Lemma**

$\mathord{\text{V.heisRep.left}}\left(\mathord{\text{adelicSum}}\left(E, s\right)\right).\rho\left(y\right)$ equals $\mathord{\text{V.ϱ}}\left(\mathord{\text{realVec}}\left(y\right)\right)$.

$$
\mathord{\text{V.heisRep.left}}\left(\mathord{\text{adelicSum}}\left(E, s\right)\right).\rho\left(y\right) = \mathord{\text{V.ϱ}}\left(\mathord{\text{realVec}}\left(y\right)\right)
$$

**Lean declaration (line 18)**

```lean
@[simp] lemma heisRep_left_rho : (V.heisRep.left (adelicSum E s)).ρ y =
  V.ϱ (realVec y)
```

## `heisRep_right_rho`

**Lemma**

$\mathord{\text{V.heisRep.right}}\left(\mathord{\text{adelicSum}}\left(E, s\right)\right).\rho\left(y\right)$ equals $\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(y\right)\right)$.

$$
\mathord{\text{V.heisRep.right}}\left(\mathord{\text{adelicSum}}\left(E, s\right)\right).\rho\left(y\right) = \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(y\right)\right)
$$

**Lean declaration (line 26)**

```lean
lemma heisRep_right_rho : (V.heisRep.right (adelicSum E s)).ρ y =
  V.ϱ (finVec y)
```

## `rho_finVec`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 29)**

```lean
lemma rho_finVec : V.ϱ (finVec x) (V.ϱ (finVec y) f) = psi₀ E (half * star y ⬝ᵥ x) • V.ϱ
  (finVec (x + y)) f := by simp [← heisRep_right_rho, stdLattice.finHeis]
```

## `finHeisOp_finHeisOp`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 32)**

```lean
lemma finHeisOp_finHeisOp : V.finHeisOp x (V.finHeisOp y f) = psi₀ E (star traceOneAdele * star y ⬝ᵥ
  x) • V.finHeisOp (x + y) f := by simp [↓rho_finVec, ← semichar_add]; ac_rfl
```

## `dataInner_finHeisOp`

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.finHeisOp}}\left(x, f\right), \mathord{\text{V.finHeisOp}}\left(x, f'\right)\right)$ equals $\mathord{\text{V.dataInner}}\left(f, f'\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.finHeisOp}}\left(x, f\right), \mathord{\text{V.finHeisOp}}\left(x, f'\right)\right) = \mathord{\text{V.dataInner}}\left(f, f'\right)
$$

**Lean declaration (line 35)**

```lean
lemma dataInner_finHeisOp : V.dataInner (V.finHeisOp x f) (V.finHeisOp x f') =
  V.dataInner f f'
```

## `semichar_ne_zero`

**Lemma**

$\mathord{\text{semichar}}\left(\left(x : n \to \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ does not equal $0$.

$$
\mathord{\text{semichar}}\left(\left(x : n \to \mathord{\text{𝔸f}}\left(E\right)\right)\right) \ne 0
$$

**Lean declaration (line 38)**

```lean
@[simp] lemma semichar_ne_zero : semichar (x : n → 𝔸f E) ≠ 0
```

## `ϱ_swap`

**Lemma**

$\mathord{\text{V.ϱ}}\left(x, \mathord{\text{V.ϱ}}\left(y, f\right)\right)$ equals $\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right)^{2} \cdot \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.ϱ}}\left(x, f\right)\right)$.

$$
\mathord{\text{V.ϱ}}\left(x, \mathord{\text{V.ϱ}}\left(y, f\right)\right) = \mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right)^{2} \cdot \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.ϱ}}\left(x, f\right)\right)
$$

**Lean declaration (line 40)**

```lean
lemma ϱ_swap : V.ϱ x (V.ϱ y f) = (adelicHeis E s).β x y ^ 2 • V.ϱ y (V.ϱ x f)
```

## `rho_integrated`

**Lemma**

For any parameter $y$, assuming For any parameter $i$, $y\left(i\right).1$ equals $0$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.ϱ}}\left(y, f\right)\right)$.

$$
\begin{gathered}
\forall\, y,\; \mathord{\text{hy}} : \forall\, i,\quad y\left(i\right).1 = 0, \\
\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V.integrated}}\left(v, \mathord{\text{V.ϱ}}\left(y, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma rho_integrated {y} (hy : ∀ i, (y i).1 = 0) : V.ϱ y (V.integrated v f) = V.integrated v
  (V.ϱ y f)
```

## `integrated_realHeisOp`

**Lemma**

$\mathord{\text{V.integrated}}\left(\mathord{\text{realHeisOp}}\left(y, v\right), f\right)$ equals $\mathord{\text{V.ϱ}}\left(\mathord{\text{realVec}}\left(y\right), \mathord{\text{V.integrated}}\left(v, f\right)\right)$.

$$
\mathord{\text{V.integrated}}\left(\mathord{\text{realHeisOp}}\left(y, v\right), f\right) = \mathord{\text{V.ϱ}}\left(\mathord{\text{realVec}}\left(y\right), \mathord{\text{V.integrated}}\left(v, f\right)\right)
$$

**Lean declaration (line 46)**

```lean
lemma integrated_realHeisOp : V.integrated (realHeisOp y v) f =
  V.ϱ (realVec y) (V.integrated v f)
```

## `rho_integrated_realCoord`

**Lemma**

$\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V.integrated}}\left(\mathord{\text{realHeisOp}}\left(\mathord{\text{realCoord}}\left(y\right), v\right), \left(\mathord{\text{V.ϱ}}\left(\left(0, y\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right), f\right)\right)\right)$.

$$
\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V.integrated}}\left(\mathord{\text{realHeisOp}}\left(\mathord{\text{realCoord}}\left(y\right), v\right), \left(\mathord{\text{V.ϱ}}\left(\left(0, y\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right), f\right)\right)\right)
$$

**Lean declaration (line 49)**

```lean
lemma rho_integrated_realCoord : V.ϱ y (V.integrated v f) =
  V.integrated (realHeisOp (realCoord y) v) (V.ϱ (0, y · |>.2) f)
```

## `exists_rho_integrated_eq`

**Lemma**

There exists parameter $w$ such that For any parameter $f$, $\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V.integrated}}\left(w, \mathord{\text{V.finHeisOp}}\left(\mathord{\text{finCoord}}\left(y\right), f\right)\right)$.

$$
\exists\, w,\quad \forall\, f,\quad \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V.integrated}}\left(w, \mathord{\text{V.finHeisOp}}\left(\mathord{\text{finCoord}}\left(y\right), f\right)\right)
$$

**Lean declaration (line 53)**

```lean
lemma exists_rho_integrated_eq : ∃ w, ∀ f, V.ϱ y (V.integrated v f) =
  V.integrated w (V.finHeisOp (finCoord y) f)
```

## `_root_.mulVec_finVec`

**Lemma**

For any parameter $\mathord{\text{n₁}}$, parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{n₁}}, \mathord{\text{𝔸}}\left(E\right)\right)$ $m$, parameter $y$, assuming $\mathord{\text{n₁}}$ is a finite type, $m \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, y\right)$ equals $\mathord{\text{finVec}}\left(\left(\mathord{\text{m.map}}\left(\left(\mathord{\cdot}.2\right)\right) \cdot \mathord{\text{ᵥ}}\left(y\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{n₁}},\; \left[\mathord{\text{Fintype}}\left(\mathord{\text{n₁}}\right)\right],\; m : \mathord{\text{Matrix}}\left(n, \mathord{\text{n₁}}, \mathord{\text{𝔸}}\left(E\right)\right),\; y, \\
m \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, y\right) = \mathord{\text{finVec}}\left(\left(\mathord{\text{m.map}}\left(\left(\mathord{\cdot}.2\right)\right) \cdot \mathord{\text{ᵥ}}\left(y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma _root_.mulVec_finVec {n₁} [Fintype n₁] (m : Matrix n n₁ (𝔸 E)) y : m *ᵥ finVec y = finVec
    (m.map (·.2) *ᵥ y)
```

## `omega_finHeisOp`

**Lemma**

$\mathord{\text{V.ω}}\left(g, \mathord{\text{V.finHeisOp}}\left(x, f\right)\right)$ equals $\mathord{\text{V.finHeisOp}}\left(\mathord{\text{g.2}} \cdot \mathord{\text{ᵥ}}\left(x\right), \mathord{\text{V.ω}}\left(g, f\right)\right)$.

$$
\mathord{\text{V.ω}}\left(g, \mathord{\text{V.finHeisOp}}\left(x, f\right)\right) = \mathord{\text{V.finHeisOp}}\left(\mathord{\text{g.2}} \cdot \mathord{\text{ᵥ}}\left(x\right), \mathord{\text{V.ω}}\left(g, f\right)\right)
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma omega_finHeisOp : V.ω g (V.finHeisOp x f) =
  V.finHeisOp (g.2 *ᵥ x) (V.ω g f)
```

## `idem_univ`

**Lemma**

$\mathord{\text{idem}}\left(\mathord{\text{univ}}\right)$ equals $\left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{idem}}\left(\mathord{\text{univ}}\right) = \left(1 : \mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 65)**

```lean
@[simp] lemma idem_univ : idem univ = (1 : 𝔸f E)
```

## `_root_.Gf.mulVec_mem_integralBox`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, parameter $x$, assuming For any parameter $w$, if $w$ belongs to $S$, then $\mathord{\text{atPlace}}\left(w, g\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$ (denoted by $h$), $\mathord{\text{g.1.1}} \cdot \mathord{\text{ᵥ}}\left(x\right)$ belongs to $\mathord{\text{integralBox}}\left(n, S\right)$ if and only if $x$ belongs to $\mathord{\text{integralBox}}\left(n, S\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gf}}\left(E, n\right),\; h : \forall\, w,\quad w \in S \Longrightarrow \mathord{\text{atPlace}}\left(w, g\right) \in \mathord{\text{Kw}}\,\ldots,\; x, \\
\mathord{\text{g.1.1}} \cdot \mathord{\text{ᵥ}}\left(x\right) \in \mathord{\text{integralBox}}\left(n, S\right) \iff x \in \mathord{\text{integralBox}}\left(n, S\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma _root_.Gf.mulVec_mem_integralBox (g : Gf E n) (h : ∀ w ∈ S, atPlace w g ∈ Kw ..) {x} :
  g.1.1 *ᵥ x ∈ integralBox n S ↔ x ∈ integralBox n S
```

## `map_projOn`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 73)**

```lean
lemma map_projOn {f} {F : _ → _} (h : ∀ y ∈ stdLattice E n, L (V.finHeisOp (idem S.conjClosure • y)
  f) = F y := by tauto) : L (V.projOn S f) = ∫ y in stdLattice E n, F y ∂latticeMeasure E n := by
  erw [← setIntegral_congr_fun (by simp) h, strongIntegral_apply _ _ fun _ ↦ ?_,
    L.integral_comp_comm] <;>
    exact isCompact_stdLattice.integrableOn _ (by simp; fun_prop [finVec, semichar])
```

## `projOn_ϱ`

**Lemma**

For any parameter $y$, parameter $f$, assuming For any parameter $i$, For any parameter $w$, if $w$ belongs to $\mathord{\text{S.conjClosure}}$, then $y\left(i\right).2\left(w\right)$ equals $0$ (denoted by $h$), $\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.ϱ}}\left(y, f\right)\right)$ equals $\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.projOn}}\left(S, f\right)\right)$.

$$
\begin{gathered}
\forall\, y,\; h : \forall\, i,\quad \forall\, w,\quad w \in \mathord{\text{S.conjClosure}} \Longrightarrow y\left(i\right).2\left(w\right) = 0,\; f, \\
\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.ϱ}}\left(y, f\right)\right) = \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.projOn}}\left(S, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
@[simp] lemma projOn_ϱ {y} (h : ∀ i, ∀ w ∈ S.conjClosure, (y i).2 w = 0) f : V.projOn S (V.ϱ y f) =
  V.ϱ y (V.projOn S f)
```

## `projOn_integrated`

**Lemma**

$\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.projOn}}\left(S, f\right)\right)$.

$$
\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V.integrated}}\left(v, \mathord{\text{V.projOn}}\left(S, f\right)\right)
$$

**Lean declaration (line 83)**

```lean
@[simp] lemma projOn_integrated : V.projOn S (V.integrated v f) =
  V.integrated v (V.projOn S f)
```

## `integrated_integrated`

**Lemma**

$\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.integrated}}\left(w, f\right)\right)$ equals $w\left(0\right) \cdot \mathord{\text{V.integrated}}\left(v, f\right)$.

$$
\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.integrated}}\left(w, f\right)\right) = w\left(0\right) \cdot \mathord{\text{V.integrated}}\left(v, f\right)
$$

**Lean declaration (line 86)**

```lean
@[simp] lemma integrated_integrated : V.integrated v (V.integrated w f) = w 0 • V.integrated v
  f
```

## `omega_integrated`

> For g = (g_∞, g_f) in the adelic unitary group, ω(g)(v⊗f) = (ω(g_∞)v) ⊗ ω(g_f)f, where g_∞
> acts on the real datum v in the Fock model.

**Lemma**

$\mathord{\text{V.ω}}\left(g, \mathord{\text{V.integrated}}\left(v, f\right)\right)$ equals $\mathord{\text{V.integrated}}\left(\mathord{\text{realWeil}}\left(\mathord{\text{blockU}}\left(\mathord{\text{g.1}}\right), v\right), \mathord{\text{V.ω}}\left(\mathord{\text{g.2}}, f\right)\right)$.

$$
\mathord{\text{V.ω}}\left(g, \mathord{\text{V.integrated}}\left(v, f\right)\right) = \mathord{\text{V.integrated}}\left(\mathord{\text{realWeil}}\left(\mathord{\text{blockU}}\left(\mathord{\text{g.1}}\right), v\right), \mathord{\text{V.ω}}\left(\mathord{\text{g.2}}, f\right)\right)
$$

**Lean declaration (line 91)**

```lean
lemma omega_integrated : V.ω g (V.integrated v f) = V.integrated (realWeil (blockU g.1) v)
  (V.ω g.2 f)
```

## `dataInner_vacElem_smul_vacElem`

> For f in 𝒮(V), ⟨vac, f⟩vac = P^∞P^all f, where P^∞ = `Space.projReal` is the projection on
> real vacua and P^all is `Space.projOn` for the set of all finite places.

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, f\right) \cdot \mathord{\text{V.vacElem}}$ equals $\mathord{\text{V.projReal}}\left(\mathord{\text{V.projOn}}\left(\mathord{\text{univ}}, f\right)\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, f\right) \cdot \mathord{\text{V.vacElem}} = \mathord{\text{V.projReal}}\left(\mathord{\text{V.projOn}}\left(\mathord{\text{univ}}, f\right)\right)
$$

**Lean declaration (line 100)**

```lean
lemma dataInner_vacElem_smul_vacElem : V.dataInner V.vacElem f • V.vacElem =
  V.projReal (V.projOn univ f)
```

## `integrated_finHeisOp`

**Lemma**

$\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right)$ equals $\mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)$.

$$
\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right) = \mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)
$$

**Lean declaration (line 106)**

```lean
lemma integrated_finHeisOp : V.integrated v (V.finHeisOp y f) =
  V.finHeisOp y (V.integrated v f)
```

## `finHeisOp_comm`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 111)**

```lean
lemma finHeisOp_comm : V.finHeisOp x (V.finHeisOp y f) =
  psi₀ E (star y ⬝ᵥ x) • V.finHeisOp y (V.finHeisOp x f) := by simp [finHeisOp_finHeisOp,
  add_comm, star_dotProduct x, ← star_mul', -star_mul, psi₀_star, ← map_add_eq_mul]; grind
```

## `finHeisOp_add`

**Lemma**

For any parameter $x$, $y$, if $x$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$ and $y$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$, then For any parameter $f$, $\mathord{\text{V.finHeisOp}}\left(x + y, f\right)$ equals $\mathord{\text{V.finHeisOp}}\left(x, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
x \in \mathord{\text{stdLattice}}\left(E, n\right)\;\Longrightarrow \\
y \in \mathord{\text{stdLattice}}\left(E, n\right)\;\Longrightarrow \\
\forall\, f, \\
\mathord{\text{V.finHeisOp}}\left(x + y, f\right) = \mathord{\text{V.finHeisOp}}\left(x, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
@[local simp] lemma finHeisOp_add {x y} : x ∈ stdLattice E n → y ∈ stdLattice E n → ∀ f,
  V.finHeisOp (x + y) f = V.finHeisOp x (V.finHeisOp y f)
```

## `map_projOn_eq_const`

**Lemma**

For any parameter $f$, $c$, if (For any parameter $y$, if $y$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$, then $L\left(\mathord{\text{V.finHeisOp}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y, f\right)\right)$ equals $c$), then $L\left(\mathord{\text{V.projOn}}\left(S, f\right)\right)$ equals $c$.

$$
\begin{gathered}
\forall\, f, c, \\
\left(\forall\, y,\quad y \in \mathord{\text{stdLattice}}\left(E, n\right) \Longrightarrow L\left(\mathord{\text{V.finHeisOp}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y, f\right)\right) = c\right)\;\Longrightarrow \\
L\left(\mathord{\text{V.projOn}}\left(S, f\right)\right) = c
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma map_projOn_eq_const {f c} : (∀ y ∈ stdLattice E n, L (V.finHeisOp (idem S.conjClosure • y)
  f) = c) → L (V.projOn S f) = c
```

## `finHeisOp_projOn`

**Lemma**

For any parameter $y$, parameter $f$, assuming $y$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{V.finHeisOp}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y, \mathord{\text{V.projOn}}\left(S, f\right)\right)$ equals $\mathord{\text{V.projOn}}\left(S, f\right)$.

$$
\begin{gathered}
\forall\, y,\; \mathord{\text{hy}} : y \in \mathord{\text{stdLattice}}\left(E, n\right),\; f, \\
\mathord{\text{V.finHeisOp}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y, \mathord{\text{V.projOn}}\left(S, f\right)\right) = \mathord{\text{V.projOn}}\left(S, f\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma finHeisOp_projOn {y} (hy : y ∈ stdLattice E n) f :
  V.finHeisOp (idem S.conjClosure • y) (V.projOn S f) = V.projOn S f
```

## `dataInner_projOn`

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.projOn}}\left(S, f\right), f'\right)$ equals $\mathord{\text{V.dataInner}}\left(f, \mathord{\text{V.projOn}}\left(S, f'\right)\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.projOn}}\left(S, f\right), f'\right) = \mathord{\text{V.dataInner}}\left(f, \mathord{\text{V.projOn}}\left(S, f'\right)\right)
$$

**Lean declaration (line 126)**

```lean
lemma dataInner_projOn : V.dataInner (V.projOn S f) f' = V.dataInner f (V.projOn S f')
```

## `finHeisOp_vacElem`

**Lemma**

For any parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, parameter $y$, assuming $y$ belongs to $\mathord{\text{stdLattice}}\,\ldots$ (denoted by $h$), $\mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.vacElem}}\right)$ equals $\mathord{\text{V.vacElem}}$.

$$
\begin{gathered}
\forall\, V : \mathord{\text{Space}}\left(E, n, s\right),\; y,\; h : y \in \mathord{\text{stdLattice}}\,\ldots, \\
\mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.vacElem}}\right) = \mathord{\text{V.vacElem}}
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
@[simp] lemma finHeisOp_vacElem {V : Space E n s} {y} (h : y ∈ stdLattice ..) :
  V.finHeisOp y V.vacElem = V.vacElem
```

## `projOn_vacElem`

**Lemma**

$\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.vacElem}}\right)$ equals $\mathord{\text{V.vacElem}}$.

$$
\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.vacElem}}\right) = \mathord{\text{V.vacElem}}
$$

**Lean declaration (line 136)**

```lean
@[simp] lemma projOn_vacElem : V.projOn S V.vacElem = V.vacElem
```

## `projReal_vacElem`

**Lemma**

$\mathord{\text{V.projReal}}\left(\mathord{\text{V.vacElem}}\right)$ equals $\mathord{\text{V.vacElem}}$.

$$
\mathord{\text{V.projReal}}\left(\mathord{\text{V.vacElem}}\right) = \mathord{\text{V.vacElem}}
$$

**Lean declaration (line 139)**

```lean
@[simp] lemma projReal_vacElem : V.projReal V.vacElem = V.vacElem
```

## `dataInner_omega_left`

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.ω}}\left(g, f\right), f'\right)$ equals $\mathord{\text{V.dataInner}}\left(f, \mathord{\text{V.ω}}\left(g^{-1}, f'\right)\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.ω}}\left(g, f\right), f'\right) = \mathord{\text{V.dataInner}}\left(f, \mathord{\text{V.ω}}\left(g^{-1}, f'\right)\right)
$$

**Lean declaration (line 142)**

```lean
lemma dataInner_omega_left : V.dataInner (V.ω g f) f' =
  V.dataInner f (V.ω g⁻¹ f')
```

## `projOn_finHeisOp`

**Lemma**

For any parameter $y$, $\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right)$ equals $\mathord{\text{boxIndicator}}\left(n, \mathord{\text{S.conjClosure}}, y\right) \cdot \mathord{\text{V.finHeisOp}}\left(y, f\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right) = \mathord{\text{boxIndicator}}\left(n, \mathord{\text{S.conjClosure}}, y\right) \cdot \mathord{\text{V.finHeisOp}}\left(y, f\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma projOn_finHeisOp y : V.projOn S (V.finHeisOp y f) =
  boxIndicator n S.conjClosure y • V.finHeisOp y f
```

## `projOn_val`

> The operator P^S = `Space.projOn` S multiplies the coefficient function c(y) of an
> element of 𝒮(V) by the indicator that the finite part of y lies in αÔ^n at all places of S ∪
> S̄.

**Lemma**

For any parameter $f$, $y$, $\mathord{\text{V.projOn}}\left(S, f\right).1\left(y\right)$ equals $\mathord{\text{boxIndicator}}\left(n, \mathord{\text{S.conjClosure}}, \mathord{\text{finCoord}}\left(y\right)\right) \cdot \mathord{\text{f.1}}\left(y\right)$.

$$
\begin{gathered}
\forall\, f, y, \\
\mathord{\text{V.projOn}}\left(S, f\right).1\left(y\right) = \mathord{\text{boxIndicator}}\left(n, \mathord{\text{S.conjClosure}}, \mathord{\text{finCoord}}\left(y\right)\right) \cdot \mathord{\text{f.1}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma projOn_val f y : (V.projOn S f).1 y = boxIndicator n S.conjClosure (finCoord y) * f.1 y
```

## `projOn_empty`

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 162)**

```lean
lemma projOn_empty f : V.projOn ∅ f = f := IsVacuum.ext (by simp [projOn_val])
```

## `projOn_union`

**Lemma**

For any parameter $S'$, parameter $f$, $\mathord{\text{V.projOn}}\left(S \cup S', f\right)$ equals $\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.projOn}}\left(S', f\right)\right)$.

$$
\begin{gathered}
\forall\, S',\; f, \\
\mathord{\text{V.projOn}}\left(S \cup S', f\right) = \mathord{\text{V.projOn}}\left(S, \mathord{\text{V.projOn}}\left(S', f\right)\right)
\end{gathered}
$$

**Lean declaration (line 164)**

```lean
lemma projOn_union {S'} f : V.projOn (S ∪ S') f = V.projOn S (V.projOn S' f)
```

## `ω_projOn`

> If g in G has component in GL_n(O_w) at every place w of S, then ω(g) commutes with P^S =
> `Space.projOn` S.

**Lemma**

For any parameter of type $G\left(E, s\right)$ $g$, parameter $f$, assuming For any parameter $w$, if $w$ belongs to $S$, then $\mathord{\text{g.2.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$ (denoted by $h$), $\mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)$ equals $\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.ω}}\left(g, f\right)\right)$.

$$
\begin{gathered}
\forall\, g : G\left(E, s\right),\; h : \forall\, w,\quad w \in S \Longrightarrow \mathord{\text{g.2.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots,\; f, \\
\mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right) = \mathord{\text{V.projOn}}\left(S, \mathord{\text{V.ω}}\left(g, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma ω_projOn {g : G E s} (h : ∀ w ∈ S, g.2.atPlace w ∈ Kw ..) f :
    V.ω g (V.projOn S f) = V.projOn S (V.ω g f)
```

## `ext_integrated`

> Let P^S f = f (`Space.projOn`), and let L be a bounded linear map from 𝒮(V) to a complex Banach
> space Y killing v_P ⊗ ϱ_f(y)vac (`Space.finHeisOp`) for all polynomials P and all finite y zero
> above S ∪ S̄. Then L(f) = 0.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} Y$ $L$, assuming For any parameter $P$, $y$, if (For any parameter $i$, For any parameter $w$, if $w$ belongs to $\mathord{\text{S.conjClosure}}$, then $y\left(i, w\right)$ equals $0$), then $L\left(\mathord{\text{V.integrated}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.vacElem}}\right)\right)\right)$ equals $0$ (denoted by $H$), $L\left(f\right)$ equals $0$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} Y,\; H : \forall\, P, y,\quad \left(\forall\, i,\quad \forall\, w,\quad w \in \mathord{\text{S.conjClosure}} \Longrightarrow y\left(i, w\right) = 0\right) \Longrightarrow L\left(\mathord{\text{V.integrated}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.vacElem}}\right)\right)\right) = 0, \\
L\left(f\right) = 0
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma ext_integrated {L : _ →L[ℂ] Y} (H : ∀ P y, (∀ i, ∀ w ∈ S.conjClosure, y i w = 0) →
  L (V.integrated (polyVector _ P)
  (V.finHeisOp y V.vacElem)) = 0) : L f = 0
```

## `projOn_ω`

> If g in G_f is supported on S ∪ S̄ and P^S f = f, where P^S = `Space.projOn` S, then P^S
> ω(g)f = Δ_f(g⁻¹)⁻¹ f.

**Lemma**

$\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.ω}}\left(g, f\right)\right)$ equals $\mathord{\text{finMultiplier}}\left(g^{-1}\right)^{-1} \cdot f$.

$$
\mathord{\text{V.projOn}}\left(S, \mathord{\text{V.ω}}\left(g, f\right)\right) = \mathord{\text{finMultiplier}}\left(g^{-1}\right)^{-1} \cdot f
$$

**Lean declaration (line 194)**

```lean
@[local simp] lemma projOn_ω : V.projOn S (V.ω g f) = (finMultiplier g⁻¹)⁻¹ • f
```

## `ω_of_mem_Kf`

> If the finite unitary g is supported on S ∪ S̄ and stabilises the standard lattice, and P^S
> f = f, then ω(g)f = f.

**Lemma**

assuming $g$ belongs to $\mathord{\text{Kf}}\,\ldots$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{V.ω}}\left(g, f\right)$ equals $f$.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : g \in \mathord{\text{Kf}}\,\ldots, \\
\mathord{\text{V.ω}}\left(g, f\right) = f
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma ω_of_mem_Kf (hk : g ∈ Kf ..) : V.ω g f = f
```

## `omega_vacElem`

**Lemma**

$\mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)$ equals $\mathord{\text{finMultiplier}}\left(g\right) \cdot \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(\mathord{\text{univ}}, \mathord{\text{V.ω}}\left(\uparrow g^{-1}, \mathord{\text{V.vacElem}}\right)\right)\right)$.

$$
\mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right) = \mathord{\text{finMultiplier}}\left(g\right) \cdot \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(\mathord{\text{univ}}, \mathord{\text{V.ω}}\left(\uparrow g^{-1}, \mathord{\text{V.vacElem}}\right)\right)\right)
$$

**Lean declaration (line 210)**

```lean
lemma omega_vacElem : V.ω g V.vacElem =
  finMultiplier g • V.ω g (V.projOn univ (V.ω ↑g⁻¹ V.vacElem))
```

## `omega_vacElem_sum`

> For g in G_f, ω(g)vac equals Δ_f(g)|Δ_f(g)|⁻² times the sum of ϱ_f(gy)vac over coset
> representatives y of Ô^n ∩ g⁻¹Ô^n in Ô^n, where ϱ_f = `Space.finHeisOp`.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 215)**

```lean
lemma omega_vacElem_sum : V.ω g V.vacElem = (finMultiplier g / ‖finMultiplier g‖ ^ 2) • ∑ᶠ q :
  _ ⧸ ((stdLattice E n).comap g.1.1.mulVecLin).addSubgroupOf (stdLattice E n), V.finHeisOp (g *ᵥ
  q.out.1) V.vacElem := by erw [omega_vacElem, map_projOn, setIntegral_eq_finsum (L := (stdLattice E
  n).comap g.1.1.mulVecLin) isCompact_stdLattice (isOpen_stdLattice.preimage (by continuity))
  (add_left_surjective · |>.forall.2 _), latticeMeasure_inter_eq_glMultiplier] <;> simp_all
  [finMultiplier, division_def, ← Complex.coe_smul]
```

## Lean context

```lean
namespace Space

open MeasureTheory Matrix Set AddChar Prod Heisenberg Rep Gf Circle stdLattice _root_.Sum
  OrthogonalSum Set.Sum IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n}
  [Fintype n] {s} (V : Space E n s) {S : Set (FinPlace E)} {Y} [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y] (g x y v w f f') (L : 𝒮 V →L[ℂ] Y)

attribute [local simp] IsOpen.measurableSet isOpen_stdLattice fst_sum snd_sum Measure.real
  mem_integralBox finVec idem_mul_self smul_smul idem_apply smul_mem_stdLattice idem_mul_mem_Ô
  realVec rep_apply_apply stdForm finMultiplier_ne_zero finMultiplier_inv weilMultiplier
  realMultiplier stdAddChar ω_ϱ finHeisOp

omit [Fintype n] in

omit [WeilData E] in

omit [WeilData E] in

attribute [-simp] finHeisOp

variable {g f} (hg : g ∈ supportedOn n S) (h : V.projOn S f = f)

include h in

include h

include hg

omit h hg
```
