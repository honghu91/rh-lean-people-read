# Mathematical notes on `HeckeString.lean`

Source file `src/New/Selmer/HeckeString.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Strings of roots of Hecke polynomials, from the eigenvalue 1 of a Galois representation.
> 
> Part of: Ties hold on forms and weak lifts do not move (see New.Patching.OnePrimeTie).
> 
> This file: Weak lifts: Hecke polynomial is the string times a factor integral after normalising.

## `exists_integral_multiple_eval_one`

> Let B be monic, C integral, AB ≡ C ≡ A'B coefficientwise modulo the maximal ideal of the
> integers of ℚ̄_ℓ, and ‖A'(1)‖ ≥ 1. Then A divides an integral polynomial e with e(1) = 1.

**Lemma**

For any parameter of type $\mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\left[X\right]$ $A$, $A'$, $B$, $C$, parameter of type $\mathord{\text{B.Monic}}$ $m$, assuming For any parameter $i$, $\left\lVert \mathord{\text{C.coeff}}\left(i\right) \right\rVert$ is less than or equal to $1$ (denoted by $z$) and For any parameter $i$, $\left\lVert \left(A \cdot B - C\right).\mathord{\text{coeff}}\left(i\right) \right\rVert$ is less than $1$ (denoted by $a$) and For any parameter $i$, $\left\lVert \mathord{\text{C.coeff}}\left(i\right) - \left(A' \cdot B\right).\mathord{\text{coeff}}\left(i\right) \right\rVert$ is less than $1$ (denoted by $h$) and $1$ is less than or equal to $\left\lVert \mathord{\text{eval}}\left(1, A'\right) \right\rVert$ (denoted by $u$), There exists parameter $e$ such that $A$ divides $\mathord{\text{.map}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right).\mathord{\text{subtype}}, e\right)$ and $\mathord{\text{e.eval}}\left(1\right)$ equals $1$.

$$
\begin{gathered}
\forall\, A, A', B, C : \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\left[X\right],\; m : \mathord{\text{B.Monic}},\; z : \forall\, i,\quad \left\lVert \mathord{\text{C.coeff}}\left(i\right) \right\rVert \le 1,\; a : \forall\, i,\quad \left\lVert \left(A \cdot B - C\right).\mathord{\text{coeff}}\left(i\right) \right\rVert < 1,\; h : \forall\, i,\quad \left\lVert \mathord{\text{C.coeff}}\left(i\right) - \left(A' \cdot B\right).\mathord{\text{coeff}}\left(i\right) \right\rVert < 1,\; u : 1 \le \left\lVert \mathord{\text{eval}}\left(1, A'\right) \right\rVert, \\
\exists\, e,\quad A \mid \mathord{\text{.map}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right).\mathord{\text{subtype}}, e\right) \land \mathord{\text{e.eval}}\left(1\right) = 1
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma exists_integral_multiple_eval_one {A A' B C : (PadicAlgCl ℓ)[X]} (m : B.Monic) (z :
  ∀ i, ‖C.coeff i‖ ≤ 1) (a : ∀ i, ‖(A * B - C).coeff i‖ < 1) (h : ∀ i, ‖C.coeff i - (A' * B).coeff
  i‖ < 1) (u : 1 ≤ ‖eval 1 A'‖) : ∃ e, A ∣ .map (intQpBar ℓ).subtype e ∧ e.eval 1 = 1
```

## `exists_eventually_no_eigenvalue_one`

> Let T be a continuous function from the Galois group to n × n matrices, T(δ_i) = y^i A, and
> y^j − 1 a unit for 1 ≤ j ≤ 4n + 2. For some i, ‖det(1 − T(φ))‖ ≥ 1 for all φ near δ_i.

**Lemma**

For any parameter of type $\mathord{\text{AbsGal}}\left(D\right) \to \mathord{\text{Matrix}}\left(n, n, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$ $T$, parameter of type $\mathord{\text{Continuous}}\left(T\right)$ $c$, parameter of type $\mathbb{N} \to \mathord{\text{\_}}$ $\delta$, parameter of type $\mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)$ $y$, parameter $A$, assuming For any parameter $i$, $T\left(\delta\left(i\right)\right)$ equals $y^{i} \cdot A$ (denoted by $h$) and For any parameter $j$, if $j$ belongs to $\mathord{\text{Set.Icc}}\left(1, 4 \cdot \mathord{\text{card}}\left(n\right) + 2\right)$, then $\left\lVert y^{j} - 1 \right\rVert$ equals $1$ (denoted by $\mathord{\text{hy}}$), There exists parameter $i$ such that For any parameter $\mathord{\text{ᶠ}}$, $\varphi$, $\mathord{\text{in}}$, $\mathord{\text{nhds}}$, parameter $\delta$, $i$, $1$ is less than or equal to $\left\lVert T\left(\varphi\right).\mathord{\text{charpoly.eval}}\left(1\right) \right\rVert$.

$$
\begin{gathered}
\forall\, T : \mathord{\text{AbsGal}}\left(D\right) \to \mathord{\text{Matrix}}\left(n, n, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right),\; c : \mathord{\text{Continuous}}\left(T\right),\; \delta : \mathbb{N} \to \mathord{\text{\_}},\; y : \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right),\; A,\; h : \forall\, i,\quad T\left(\delta\left(i\right)\right) = y^{i} \cdot A,\; \mathord{\text{hy}} : \forall\, j,\quad j \in \mathord{\text{Set.Icc}}\left(1, 4 \cdot \mathord{\text{card}}\left(n\right) + 2\right) \Longrightarrow \left\lVert y^{j} - 1 \right\rVert = 1, \\
\exists\, i,\quad \forall\, \mathord{\text{ᶠ}}, \varphi, \mathord{\text{in}}, \mathord{\text{nhds}},\;\delta, i,\quad 1 \le \left\lVert T\left(\varphi\right).\mathord{\text{charpoly.eval}}\left(1\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma exists_eventually_no_eigenvalue_one {T : AbsGal D → Matrix n n (PadicAlgCl ℓ)} (c : Continuous
  T) (δ : ℕ → _) {y : PadicAlgCl ℓ} {A} (h : ∀ i, T (δ i) = y ^ i • A) (hy : ∀ j ∈ Set.Icc 1
  (4 * card n + 2), ‖y ^ j - 1‖ = 1) : ∃ i, ∀ᶠ φ in nhds (δ i), 1 ≤ ‖(T φ).charpoly.eval 1‖
```

## `isRoot_hecke_string`

> Let every g have eigenvalue 1 on the normalised representation of the eigenform f. At a
> split w ∤ ℓ of prime norm q where f has Hecke polynomial S, the numbers ν q^i, i < n − r,
> are roots of S, ν = `AutChar.frobValue` of `AuxPair.a`.

**Lemma**

For any parameter $w$, $\mathord{\text{hw}}$, $S$, $i$, parameter of type $\mathord{\text{HasHeckePolyAt}}\left(\mathord{\text{f.1}}, w, \mathord{\text{hw}}, S\right)$ $\mathord{\text{hS}}$, assuming $\uparrow \mathord{\text{ℓ}}$ does not belong to $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hℓ}}$), if $i$ is less than $\mathord{\text{O.rankDiff}}$, then $\mathord{\text{S.IsRoot}}\left(\mathord{\text{O.a.frobValue}}\left(r, w\right) \cdot \mathord{\text{w.q}}^{i}\right)$ holds.

$$
\begin{gathered}
\forall\, w, \mathord{\text{hw}}, S, i,\; \mathord{\text{hℓ}} : \uparrow \mathord{\text{ℓ}} \notin \mathord{\text{w.1}},\; \mathord{\text{hS}} : \mathord{\text{HasHeckePolyAt}}\left(\mathord{\text{f.1}}, w, \mathord{\text{hw}}, S\right), \\
i < \mathord{\text{O.rankDiff}}\;\Longrightarrow \\
\mathord{\text{S.IsRoot}}\left(\mathord{\text{O.a.frobValue}}\left(r, w\right) \cdot \mathord{\text{w.q}}^{i}\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma isRoot_hecke_string {w hw S i} (hℓ : ↑ℓ ∉ w.1) (hS : HasHeckePolyAt f.1 w hw S) :
  i < O.rankDiff → S.IsRoot (O.a.frobValue r w * w.q ^ i)
```

## `eventually_heckePoly_eq_string_mul`

> Let the normalised representation u of an eigenform have integral characteristic polynomials,
> all with root 1. At generic geometric Frobenii σ (`mostFrobenii`): if char
> u(σ) ≡ S·∏_{i<n−r}(X − cyc(σ)^{−i}) with ‖S(1)‖ ≥ 1, the rescaled Hecke polynomial is
> ∏_{i<n−r}(X − q^i)·T, and ιT divides an integral e with e(1) = 1.

**Lemma**

assuming For any parameter $g$, $i$, $\left\lVert \mathord{\text{normalisedRep}}\left(O, \mathord{\text{x.galRep}}, g\right).1.\mathord{\text{charpoly.coeff}}\left(i\right) \right\rVert$ is less than or equal to $1$ (denoted by $z$), For any parameter $\mathord{\text{ᶠ}}$, $y$, $\mathord{\text{in}}$, $\mathord{\text{mostFrobenii}}$, $\mathord{\text{\_}}$, For any parameter $S$, if $1$ is less than or equal to $\left\lVert \mathord{\text{eval}}\left(1, S\right) \right\rVert$ and (For any parameter $i$, $\left\lVert \mathord{\text{normalisedRep}}\left(O, \mathord{\text{x.galRep}}, \mathord{\text{y.frob}}\right).1.\mathord{\text{charpoly.coeff}}\left(i\right) - \mathord{\text{coeff}}\left(S \cdot \left(\prod_{i \in \mathord{\text{.range}}\left(\mathord{\text{O.rankDiff}}\right)} \left(X - C\left(\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{y.frob}}\right)^{i}\right)\right)\right), i\right) \right\rVert$ is less than $1$), then There exists parameter $e$ such that $\mathord{\text{HasRootString}}\left(\mathord{\text{x.heckePolyAt}}\left(\mathord{\text{y.w}}\right), \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{EllAdicIntegers}}, \mathord{\text{\_}}\right), e\right), \mathord{\text{y.w.q}}, \mathord{\text{ιℓ.symm}}\left(\mathord{\text{chiOneInv}}\left(O, \mathord{\text{y.frob}}\right).1\right)^{-1}, \mathord{\text{O.rankDiff}}\right)$ holds and $\mathord{\text{e.eval}}\left(1\right)$ equals $1$.

$$
\begin{gathered}
\forall\, z : \forall\, g, i,\quad \left\lVert \mathord{\text{normalisedRep}}\left(O, \mathord{\text{x.galRep}}, g\right).1.\mathord{\text{charpoly.coeff}}\left(i\right) \right\rVert \le 1, \\
\forall\, \mathord{\text{ᶠ}}, y, \mathord{\text{in}}, \mathord{\text{mostFrobenii}}, \mathord{\text{\_}}, \\
\forall\, S, \\
1 \le \left\lVert \mathord{\text{eval}}\left(1, S\right) \right\rVert\;\Longrightarrow \\
\left(\forall\, i,\quad \left\lVert \mathord{\text{normalisedRep}}\left(O, \mathord{\text{x.galRep}}, \mathord{\text{y.frob}}\right).1.\mathord{\text{charpoly.coeff}}\left(i\right) - \mathord{\text{coeff}}\left(S \cdot \left(\prod_{i \in \mathord{\text{.range}}\left(\mathord{\text{O.rankDiff}}\right)} \left(X - C\left(\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{y.frob}}\right)^{i}\right)\right)\right), i\right) \right\rVert < 1\right)\;\Longrightarrow \\
\exists\, e,\quad \mathord{\text{HasRootString}}\left(\mathord{\text{x.heckePolyAt}}\left(\mathord{\text{y.w}}\right), \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{EllAdicIntegers}}, \mathord{\text{\_}}\right), e\right), \mathord{\text{y.w.q}}, \mathord{\text{ιℓ.symm}}\left(\mathord{\text{chiOneInv}}\left(O, \mathord{\text{y.frob}}\right).1\right)^{-1}, \mathord{\text{O.rankDiff}}\right) \land \mathord{\text{e.eval}}\left(1\right) = 1
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma eventually_heckePoly_eq_string_mul (z : ∀ g i, ‖(normalisedRep O x.galRep g).1.charpoly.coeff
  i‖ ≤ 1) : ∀ᶠ y in mostFrobenii _, ∀ S, 1 ≤ ‖eval 1 S‖ → (∀ i, ‖(normalisedRep O x.galRep
  y.frob).1.charpoly.coeff i - coeff (S * ∏ i ∈ .range O.rankDiff, (X
  - C (cycInv ℓ _ _ y.frob ^ i))) i‖ < 1) → ∃ e, HasRootString (x.heckePolyAt y.w) (.map (algebraMap
  EllAdicIntegers _) e) y.w.q (ιℓ.symm (chiOneInv O y.frob).1)⁻¹ O.rankDiff ∧ e.eval 1 = 1
```

## Lean context

```lean
open Matrix Polynomial Fintype ComplexOrder IsUltrametricDist NormedField

variable {ℓ} [ThePrime ℓ] {P} {D : Data P} {r n} [Fintype n]

variable [PadicIso ℓ] [Fintype r] [Nonempty n] {O : AuxPair D.E r n} {x : Isotypic (stdSpace _
  n) (O.κ, O.detExp)} {f} (hf : f ∈ x.1) (h₀ : f ≠ 0) (h : ∀ g,
  (normalisedRep O x.galRep g).1.charpoly.IsRoot 1)

include hf h₀ h
```
