# Mathematical notes on `SphericalHecke.lean`

Source file `src/Lib/Weil/Unramified/SphericalHecke.lean`

Declarations identified: 39.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
> (known result; see Lib.General.LinearAlgebra.ColumnLattices).
> 
> This file: Spherical Hecke operators at split places commute, are adjoint, and are simultaneously
> diagonalisable. Weights, Hecke polynomials, eigenforms, labels and expected Hodge-Tate jumps. Hecke
> polynomial at a split place, as operator; spherical eigenvectors. Lifts of finite reductions to K;
> action of normalising finite group on level vectors.

## `maxCompactAt`

> The subgroup of K₀ of elements whose components away from w and w̄ are 1.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 22)**

```lean
noncomputable abbrev maxCompactAt := Kf .. ⊓ supportedOn n {w}
```

## `heckeSplit`

> The Hecke operator T_{w,j} at a split place w: the operator of the double coset of diag(ϖ
> 1_j, 1), GL_n(E_w) acting through `atSplit`.

**Definition**

define $\mathord{\text{heckeSplit}}$ as $\mathord{\text{heckeGL}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right)\right), j\right)$.

$$
\mathord{\text{heckeSplit}} = \mathord{\text{heckeGL}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right)\right), j\right)
$$

**Lean declaration (line 26)**

```lean
noncomputable def heckeSplit := heckeGL (π.comp (atSplit hw)) j
```

## `sphericalAt`

> For a representation π of G_f, the vectors spherical at w: those fixed by all elements of K₀
> whose components away from w and w̄ are 1.

**Abbreviation**

Given parameter $w$, define $\mathord{\text{sphericalAt}}\left(w\right)$ as $\mathord{\text{levelSpace}}\left(\pi, \mathord{\text{maxCompactAt}}\left(n, w\right)\right)$.

$$
\mathord{\text{sphericalAt}}\left(w\right) = \mathord{\text{levelSpace}}\left(\pi, \mathord{\text{maxCompactAt}}\left(n, w\right)\right)
$$

**Lean declaration (line 30)**

```lean
noncomputable abbrev sphericalAt w := levelSpace π (maxCompactAt n w)
```

## `FinPlace.IsSplit.star`

**Lemma**

if $\mathord{\text{w.IsSplit}}$ holds, then $\mathord{\text{Star.star}}\left(w\right).\mathord{\text{IsSplit}}$ holds.

$$
\begin{gathered}
\mathord{\text{w.IsSplit}}\;\Longrightarrow \\
\mathord{\text{Star.star}}\left(w\right).\mathord{\text{IsSplit}}
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma FinPlace.IsSplit.star : w.IsSplit → (Star.star w).IsSplit
```

## `Gf.supportedOn_star`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 37)**

```lean
lemma Gf.supportedOn_star : supportedOn n {star w} = supportedOn n {w} := by aesop
```

## `levelSpace_le_sphericalAt`

> For a finite set S of places containing neither w nor w̄, every vector of π fixed by the
> elements of K₀ with component 1 at all places of S is spherical at w.

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $S$, if $w$ does not belong to $S$ and $\mathord{\text{star}}\left(w\right)$ does not belong to $S$, then $\mathord{\text{levelSpace}}\left(\pi, \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{trivialOn}}\left(n, S\right)\right)$ is less than or equal to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right), \\
w \notin S\;\Longrightarrow \\
\mathord{\text{star}}\left(w\right) \notin S\;\Longrightarrow \\
\mathord{\text{levelSpace}}\left(\pi, \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{trivialOn}}\left(n, S\right)\right) \le \mathord{\text{sphericalAt}}\left(\pi, w\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma levelSpace_le_sphericalAt {S : Finset _} : w ∉ S → star w ∉ S →
  levelSpace π (Kf .. ⊓ trivialOn n S) ≤ sphericalAt π w
```

## `mem_sphericalAt_iff`

**Lemma**

$v$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ if and only if $v$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right)\right), \mathord{\text{Kw}}\,\ldots\right)$.

$$
v \in \mathord{\text{sphericalAt}}\left(\pi, w\right) \iff v \in \mathord{\text{levelSpace}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right)\right), \mathord{\text{Kw}}\,\ldots\right)
$$

**Lean declaration (line 44)**

```lean
lemma mem_sphericalAt_iff : v ∈ sphericalAt π w ↔ v ∈ levelSpace (π.comp (atSplit hw)) (Kw ..)
```

## `map_heckeSplit`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 47)**

```lean
lemma map_heckeSplit (L : W →ₛₗ[σ] W') (hL : ∀ g ∈ supportedOn n {w}, L (π g v) =
  π' g (L v) := by tauto) : L (heckeSplit π hw j v) = heckeSplit (A :=
  A) π' hw j (L v) := by simp [heckeSplit, heckeGL, heckeFun_sum, map_indicator, *]
```

## `heckeSplit_comm_of_trivialOn`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 51)**

```lean
@[local simp] lemma heckeSplit_comm_of_trivialOn {g} (hg : g ∈ trivialOn n {w}) :
  π g (heckeSplit π hw j v) = heckeSplit π hw j (π g v)
  := map_heckeSplit _ _ _ fun _ h ↦ congr($((commute_supportedOn_trivialOn h hg).map π) v).symm
```

## `heckeSplit_star`

> For w split and v fixed by the maximal compact group at w, w̄, T_{w̄,j} v is the action on
> v, through GL_n(E_w) at w, of the function g ↦ indicator of the double coset of diag(ϖ 1_j,
> 1) at g⁻¹.

**Lemma**

$\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw.star}}, j, v\right)$ equals $\mathord{\text{heckeFun}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right)\right), \mathord{\text{Kw}}\,\ldots, \left(\mathord{\text{basicDoubleCoset}}\left(n, w, j\right).\mathord{\text{indicator}}\left(1, \mathord{\cdot}^{-1}\right)\right), v\right)$.

$$
\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw.star}}, j, v\right) = \mathord{\text{heckeFun}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}\right)\right), \mathord{\text{Kw}}\,\ldots, \left(\mathord{\text{basicDoubleCoset}}\left(n, w, j\right).\mathord{\text{indicator}}\left(1, \mathord{\cdot}^{-1}\right)\right), v\right)
$$

**Lean declaration (line 60)**

```lean
lemma heckeSplit_star : heckeSplit π hw.star j v =
  heckeFun (π.comp (atSplit hw)) (Kw ..) ((basicDoubleCoset n w j).indicator 1
  ·⁻¹) v
```

## `heckeSplit_dual`

**Lemma**

For any parameter $\mathord{\text{ϖ}}$, if $\mathord{\text{Valued.v}}\left(\mathord{\text{ϖ.1}}\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$ and $\mathord{\text{Fintype.card}}\left(n\right)$ equals $i + j$, then $\pi\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, \mathord{\text{.scalar}}\left(n, \mathord{\text{ϖ}}\right)\right), \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw.star}}, i, v\right)\right)$ equals $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ϖ}}, \\
\mathord{\text{Valued.v}}\left(\mathord{\text{ϖ.1}}\right) = \mathord{\text{.exp}}\left(-1\right)\;\Longrightarrow \\
\mathord{\text{Fintype.card}}\left(n\right) = i + j\;\Longrightarrow \\
\pi\left(\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, \mathord{\text{.scalar}}\left(n, \mathord{\text{ϖ}}\right)\right), \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw.star}}, i, v\right)\right) = \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma heckeSplit_dual {ϖ} : Valued.v ϖ.1 = .exp (-1) → Fintype.card n = i + j →
  π (atSplit hw (.scalar n ϖ)) (heckeSplit π hw.star i v) = heckeSplit π hw j v
```

## `heckeSplit_comm_of_atPlace_mem`

**Lemma**

For any parameter $g$, assuming $\mathord{\text{g.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, \pi\left(g, v\right)\right)$ equals $\pi\left(g, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right)\right)$.

$$
\begin{gathered}
\forall\, g,\; \mathord{\text{hg}} : \mathord{\text{g.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots, \\
\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, \pi\left(g, v\right)\right) = \pi\left(g, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma heckeSplit_comm_of_atPlace_mem {g} (hg : g.atPlace w ∈ Kw ..) : heckeSplit π hw j (π g v) =
  π g (heckeSplit π hw j v)
```

## `heckeSplit_adjoint`

> The adjoint of T_{w,j} is T_{w̄,j}: for w split, v, v' fixed by the part of K₀ at w, w̄, and
> B a G_f-invariant pairing, σ-semilinear in the first variable, B(T_{w,j}v, v') = B(v,
> T_{w̄,j}v').

**Lemma**

assuming $v'$ belongs to $\mathord{\text{sphericalAt}}\left(\mathord{\text{π'}}, w\right)$ (denoted by $\mathord{\text{hv'}}$) and For any parameter $g$, $x$, $y$, $B\left(\pi\left(g, x\right), \mathord{\text{π'}}\left(g, y\right)\right)$ equals $B\left(x, y\right)$ (denoted by $\mathord{\text{hB}}$), $B\left(\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right), v'\right)$ equals $B\left(v, \mathord{\text{heckeSplit}}\left(\left(A := A\right), \mathord{\text{π'}}, \mathord{\text{hw.star}}, j, v'\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hv'}} : v' \in \mathord{\text{sphericalAt}}\left(\mathord{\text{π'}}, w\right),\; \mathord{\text{hB}} : \forall\, g, x, y,\quad B\left(\pi\left(g, x\right), \mathord{\text{π'}}\left(g, y\right)\right) = B\left(x, y\right), \\
B\left(\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right), v'\right) = B\left(v, \mathord{\text{heckeSplit}}\left(\left(A := A\right), \mathord{\text{π'}}, \mathord{\text{hw.star}}, j, v'\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma heckeSplit_adjoint (hv' : v' ∈ sphericalAt π' w) (hB : ∀ g x y, B (π g x) (π' g y) = B x y) :
    B (heckeSplit π hw j v) v' = B v (heckeSplit (A := A) π' hw.star j v')
```

## `heckeSplit_mem_levelSpace`

> Let w be split, v spherical at w, K a subgroup of K₀ and χ a character of K. Then T_{w,j} maps
> v, of level (K, χ), to a vector of level (K, χ).

**Lemma**

For any parameter $K$, $\chi$, assuming $K$ is less than or equal to $\mathord{\text{Kf}}\,\ldots$ (denoted by $\mathord{\text{hK}}$) and $v$ belongs to $\mathord{\text{levelSpace}}\left(\pi, K, \chi\right)$ (denoted by $h$), $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right)$ belongs to $\mathord{\text{levelSpace}}\left(\pi, K, \chi\right)$.

$$
\begin{gathered}
\forall\, K, \chi,\; \mathord{\text{hK}} : K \le \mathord{\text{Kf}}\,\ldots,\; h : v \in \mathord{\text{levelSpace}}\left(\pi, K, \chi\right), \\
\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, j, v\right) \in \mathord{\text{levelSpace}}\left(\pi, K, \chi\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma heckeSplit_mem_levelSpace {K χ} (hK : K ≤ Kf ..) (h : v ∈ levelSpace π K χ) :
  heckeSplit π hw j v ∈ levelSpace π K χ
```

## `heckeSplit_comm`

> For split places w and u and a vector v fixed by the maximal compact groups at w, w̄ and at
> u, ū, the Hecke operators commute on v: T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v.

**Lemma**

assuming $v$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, u\right)$ (denoted by $\mathord{\text{hv'}}$), $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hu}}, j, v\right)\right)$ equals $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hu}}, j, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, v\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hv'}} : v \in \mathord{\text{sphericalAt}}\left(\pi, u\right), \\
\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hu}}, j, v\right)\right) = \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hu}}, j, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma heckeSplit_comm (hv' : v ∈ sphericalAt π u) : heckeSplit π hw i (heckeSplit π hu j v) =
  heckeSplit π hu j (heckeSplit π hw i v)
```

## `IsUnitary.le_span_hecke_eigenvectors`

> Spectral theorem for Hecke operators: in a unitary representation of G_f, a
> finite-dimensional subspace U that is spherical at a conjugation-stable set of split places
> w and stable under all T_{w,j} there is spanned by joint eigenvectors of these operators.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 106)**

```lean
lemma IsUnitary.le_span_hecke_eigenvectors [Module ℂ W] {π B} (hB : IsUnitary π B) {p} (hp : ∀ w,
  p w → w.IsSplit ∧ p (star w)) {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w : FinPlace E,
  p w → U ≤ levelSpace π (maxCompactAt n w)) (h : ∀ w h j, ∀ x ∈ U,
  heckeSplit π (hp w h).1 j x ∈ U) : U ≤ .span ℂ {x ∈ U | ∃ c : Subtype p × ℕ
  → ℂ, ∀ i, heckeSplit π (hp _ i.1.2).1 i.2 x = c i • x} := U.comap_subtype_eq_top.1 (Not.imp_symm
  (exists_eigenvector_of_commute _ (fun i ↦ h _ (hp _ i.1.2).2 i.2) (by grind [heckeSplit_comm,
  IsConcreteLE.le_iff])) fun ⟨c, H, _⟩ ↦ H fun x a ↦ Submodule.subset_span ⟨x.2, star c,
    fun ⟨⟨w, o⟩, i⟩
  ↦ ((by simpa using a :) _ o i).elim (·.rec (by simp) (fun _ r x s ↦ sub_eq_zero.1 ((hB.1 _ ·
  |>.1.ne).mtr (by simp [heckeSplit_adjoint _ i B _ (hU w o _) hB.2, heckeSplit_comm, ↓hU _ _ _,
  hp w o, *, by simpa [sub_eq_iff_eq_add] using r _ s]; ring))) x)⟩)
```

## `Weight`

> Weights: at each infinite place of E, the number of columns of each height of a Young
> diagram, and an integer exponent of the determinant.

**Abbreviation**

Given type $E$, $E$ is a field, define $\mathord{\text{Weight}}\left(E\right)$ as $\left(\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{N} \to \mathbb{N}\right) \times \left(\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z}\right)$.

$$
\mathord{\text{Weight}}\left(E\right) = \left(\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{N} \to \mathbb{N}\right) \times \left(\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z}\right)
$$

**Lean declaration (line 120)**

```lean
abbrev Weight (E : Type) [Field E] := (InfinitePlace E → ℕ → ℕ) × (InfinitePlace E → ℤ)
```

## `heckePoly`

> For natural numbers q, N and a sequence t in a commutative ring, the polynomial Σ_{j=0}^{N}
> (−1)^j q^{j(j−1)/2} t_j X^{N−j}.

**Definition**

Given type $R$, $R$ is a commutative ring, natural number $q$, $N$, parameter of type $\mathbb{N} \to R$ $t$, define $\mathord{\text{heckePoly}}\left(R, q, N, t\right)$ as $\sum_{j \in \mathord{\text{.range}}\left(N + 1\right)} C\left(\left(-1\right)^{j} \cdot q^{\mathord{\text{j.choose}}\left(2\right)} \cdot t\left(j\right)\right) \cdot X^{N - j}$.

$$
\mathord{\text{heckePoly}}\left(R, q, N, t\right) = \sum_{j \in \mathord{\text{.range}}\left(N + 1\right)} C\left(\left(-1\right)^{j} \cdot q^{\mathord{\text{j.choose}}\left(2\right)} \cdot t\left(j\right)\right) \cdot X^{N - j}
$$

**Lean declaration (line 124)**

```lean
noncomputable def heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) := ∑ j ∈ .range (N + 1), C
    ((-1) ^ j * q ^ j.choose 2 * t j) * X ^ (N - j)
```

## `HasHeckePolyAt`

> At the split place w, K_w fixes f, each Hecke operator T_{w,j} acts on f by a scalar t_j,
> and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}.

**Definition of the proposition**

For any parameter $w$, parameter of type $\mathbb{C}\left[X\right]$ $P$, assuming $\mathord{\text{\_}}$ does not equal $w$ (denoted by $\mathord{\text{hw}}$), $f$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{rightRegular}}\left(\mathbb{C}\,\ldots\right), \mathord{\text{maxCompactAt}}\left(n, w\right)\right)$ and (There exists parameter $t$ such that $P$ equals $\mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{Fintype.card}}\left(n\right), t\right)$ and (For any parameter $j$, $\mathord{\text{heckeSplit}}\left(\mathord{\text{rightRegular}}\left(\mathbb{C}\,\ldots\right), \mathord{\text{hw}}, j, f\right)$ equals $t\left(j\right) \cdot f$)).

$$
\begin{gathered}
\forall\, w,\; \mathord{\text{hw}} : \mathord{\text{\_}} \ne w,\; P : \mathbb{C}\left[X\right], \\
f \in \mathord{\text{levelSpace}}\left(\mathord{\text{rightRegular}}\left(\mathbb{C}\,\ldots\right), \mathord{\text{maxCompactAt}}\left(n, w\right)\right) \land \left(\exists\, t,\quad P = \mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{Fintype.card}}\left(n\right), t\right) \land \left(\forall\, j,\quad \mathord{\text{heckeSplit}}\left(\mathord{\text{rightRegular}}\left(\mathbb{C}\,\ldots\right), \mathord{\text{hw}}, j, f\right) = t\left(j\right) \cdot f\right)\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
def HasHeckePolyAt w (hw : _ ≠ w) (P : ℂ[X]) :=
  f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt n w) ∧ ∃ t, P = heckePoly w.q
  (Fintype.card n) t ∧ ∀ j, heckeSplit (rightRegular ℂ ..) hw j f = t j • f
```

## `IsEigenform`

> f is an eigenform for the system P: f ≠ 0, and almost all places w of prime norm are split
> with f of Hecke polynomial P(w) there (`HasHeckePolyAt`).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 137)**

```lean
def IsEigenform (P : _ → _) := f ≠ 0 ∧ ∀ᶠ w in .cofinite, w.q.Prime → ∃ hw,
  HasHeckePolyAt f w hw (P w)
```

## `IsSphericalOff`

> f is nonzero, fixed by the integral points trivial at S, and has Hecke polynomial P(w) at
> every split w with w, w̄ ∉ S.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $S$, parameter $f$, parameter of type $\mathord{\text{FinPlace}}\left(E\right) \to \mathord{\text{\_}}$ $P$, $f$ does not equal $0$ and ((For any parameter $k$, if $k$ belongs to $\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{Gf.trivialOn}}\left(n, S\right)$, then $\mathord{\text{rightRegular}}\left(\mathbb{C}, \mathord{\text{\_}}, M \to \mathbb{C}, k, f\right)$ equals $f$) and (For any parameter $w$, $\mathord{\text{hw}}$, if $w$ does not belong to $S$ and $\mathord{\text{star}}\left(w\right)$ does not belong to $S$, then $\mathord{\text{HasHeckePolyAt}}\left(f, w, \mathord{\text{hw}}, P\left(w\right)\right)$ holds)).

$$
\begin{gathered}
\forall\, S : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right),\; f,\; P : \mathord{\text{FinPlace}}\left(E\right) \to \mathord{\text{\_}}, \\
f \ne 0 \land \left(\forall\, k,\quad k \in \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{Gf.trivialOn}}\left(n, S\right) \Longrightarrow \mathord{\text{rightRegular}}\left(\mathbb{C}, \mathord{\text{\_}}, M \to \mathbb{C}, k, f\right) = f\right) \land \left(\forall\, w, \mathord{\text{hw}},\quad w \notin S \Longrightarrow \mathord{\text{star}}\left(w\right) \notin S \Longrightarrow \mathord{\text{HasHeckePolyAt}}\left(f, w, \mathord{\text{hw}}, P\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
def IsSphericalOff (S : Finset _) f (P : FinPlace E → _) := f ≠ 0 ∧ (∀ k ∈ Kf .. ⊓ Gf.trivialOn n S,
  rightRegular ℂ _ (M → ℂ) k f = f) ∧ ∀ w hw, w ∉ S → star w ∉ S → HasHeckePolyAt f w hw (P w)
```

## `HasLabel`

> At the split place w, GL_n(O_w) translates f through GL_n(k_w), and the element Σ Ξ̄(x) x of
> the group algebra does not kill f.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 147)**

```lean
def HasLabel {w} (hw : _ ≠ w) (Ξ : _ → ℂ) :=
  (∀ k, reduceGL k = 1 → rightRegular ℂ _ _ (atSplit hw k.1) f = f) ∧ ∑ᶠ x,
  star (Ξ x) • rightRegular ℂ _ _ (atSplit hw (Function.surjInv reduceGL_surjective x).1) f ≠ 0
```

## `jumps`

> The multiset, over 1 ≤ j ≤ N, of j − 1 − λ_j if σ = Φ_v, else λ_j + N − j; v the place of σ,
> λ_j = κ.2 v + ∑_{j≤h<N} κ.1 v h.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 153)**

```lean
noncomputable def jumps {E : Type} [Field E] [CMType E] (κ : Weight E) N σ :=
  (Multiset.range N).map fun j ↦ let u := κ.2 (.mk σ) + ∑ h ∈ .Ioo j N, κ.1 (.mk σ) h + (N - 1 - j)
  ite (σ = Φ (.mk σ)) (N - 1 - u) u
```

## `heckePolyEval`

> For a sequence t_i in a complex vector space and X ∈ ℂ, the sum ∑_{i=0}^{n} (−X)^i
> q^{binom(i,2)} t_i, with q the norm of w.

**Definition**

define $\mathord{\text{heckePolyEval}}$ as $\sum_{i \in \mathord{\text{.range}}\left(\mathord{\text{Fintype.card}}\left(n\right) + 1\right)} \left(\left(-X\right)^{i} \cdot \mathord{\text{w.q}}^{\mathord{\text{i.choose}}\left(2\right)}\right) \cdot t\left(i\right)$.

$$
\mathord{\text{heckePolyEval}} = \sum_{i \in \mathord{\text{.range}}\left(\mathord{\text{Fintype.card}}\left(n\right) + 1\right)} \left(\left(-X\right)^{i} \cdot \mathord{\text{w.q}}^{\mathord{\text{i.choose}}\left(2\right)}\right) \cdot t\left(i\right)
$$

**Lean declaration (line 162)**

```lean
noncomputable def heckePolyEval := ∑ i ∈ .range (Fintype.card n + 1),
  ((-X) ^ i * w.q ^ i.choose 2) • t i
```

## `heckePolyOp`

> The Hecke polynomial at w as an operator on π: X ↦ ∑_{i=0}^{n} (−X)^i q^{binom(i,2)}
> T_{w,i}, with q the norm of w.

**Definition**

define $\mathord{\text{heckePolyOp}}$ as $\mathord{\text{heckePolyEval}}\left(n, w, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}\right)\right)$.

$$
\mathord{\text{heckePolyOp}} = \mathord{\text{heckePolyEval}}\left(n, w, \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}\right)\right)
$$

**Lean declaration (line 170)**

```lean
noncomputable def heckePolyOp := heckePolyEval n w (heckeSplit π hw)
```

## `IsSphericalWith`

> The vector y is fixed by the part of K₀ above w and w̄, and the Hecke polynomial
> `heckePolyOp` at each X ∈ ℂ acts on it by p(X).

**Definition of the proposition**

For any parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $p$, parameter $y$, $y$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ and (For any parameter $T$, $\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, T, y\right)$ equals $p\left(T\right) \cdot y$).

$$
\begin{gathered}
\forall\, p : \mathord{\text{\_}} \to \mathbb{C},\; y, \\
y \in \mathord{\text{sphericalAt}}\left(\pi, w\right) \land \left(\forall\, T,\quad \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, T, y\right) = p\left(T\right) \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
def IsSphericalWith (p : _ → ℂ) y := y ∈ sphericalAt π w ∧ ∀ T, heckePolyOp π hw T y = p T • y
```

## `levelSpace_levelOf_apply`

**Lemma**

For any parameter $v$, parameter $k$, parameter of type $H$ $x$, assuming $v$ belongs to $\mathord{\text{levelSpace}}\left(\pi, \mathord{\text{\_}}, \mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots\right)\right)$ (denoted by $\mathord{\text{hv}}$) and $\mathord{\text{Kf.reduceFamily}}\left(w, k\right)$ equals $\mathord{\text{x.1}}$ (denoted by $e$), $\pi\left(k, v\right)$ equals $\chi\left(x\right) \cdot v$.

$$
\begin{gathered}
\forall\, v,\; \mathord{\text{hv}} : v \in \mathord{\text{levelSpace}}\left(\pi, \mathord{\text{\_}}, \mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots\right)\right),\; k,\; x : H,\; e : \mathord{\text{Kf.reduceFamily}}\left(w, k\right) = \mathord{\text{x.1}}, \\
\pi\left(k, v\right) = \chi\left(x\right) \cdot v
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma levelSpace_levelOf_apply {v} (hv : v ∈ levelSpace π _ (χ.comp (levelOf.reduction ..))) k (x :
  H) (e : Kf.reduceFamily w k = x.1) : π k v = χ x • v
```

## `liftResidue`

> For distinct places w_i, none conjugate to another or itself, a chosen element of K₀
> supported above the w_i and their conjugates whose reductions modulo the w_i are s.

**Definition**

define $\mathord{\text{liftResidue}}$ as $\mathord{\text{exists\_reduceFamily\_eq}}\left(s\right).\mathord{\text{choose}}$.

$$
\mathord{\text{liftResidue}} = \mathord{\text{exists\_reduceFamily\_eq}}\left(s\right).\mathord{\text{choose}}
$$

**Lean declaration (line 189)**

```lean
@[local grind] noncomputable def liftResidue := (exists_reduceFamily_eq s).choose
```

## `liftResidue_mem_supportedOn`

**Lemma**

$\mathord{\text{liftResidue}}\left(s\right).1$ belongs to $\mathord{\text{Gf.supportedOn}}\left(n, \mathord{\text{.range}}\left(w\right)\right)$.

$$
\mathord{\text{liftResidue}}\left(s\right).1 \in \mathord{\text{Gf.supportedOn}}\left(n, \mathord{\text{.range}}\left(w\right)\right)
$$

**Lean declaration (line 191)**

```lean
lemma liftResidue_mem_supportedOn : (liftResidue s).1 ∈ Gf.supportedOn n (.range w)
```

## `reduceFamily_liftResidue`

> Let E be a CM field and w_i finitely many distinct finite places with w̄_i ≠ w_j for all i,
> j. For s in ∏_i GL_n(k_{w_i}), the element `liftResidue` of K₀ attached to s has reductions
> modulo the w_i equal to s.

**Lemma**

$\mathord{\text{Kf.reduceFamily}}\left(w, \mathord{\text{liftResidue}}\left(s\right)\right)$ equals $s$.

$$
\mathord{\text{Kf.reduceFamily}}\left(w, \mathord{\text{liftResidue}}\left(s\right)\right) = s
$$

**Lean declaration (line 196)**

```lean
@[local simp] lemma reduceFamily_liftResidue : Kf.reduceFamily w (liftResidue s) = s
```

## `apply_liftResidue_eq`

**Lemma**

For any parameter of type $\mathord{\text{levelSpace}}\left(\pi, \mathord{\text{\_}}, \mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots\right)\right)$ $v$, parameter $k$, parameter $s$, assuming $\mathord{\text{Kf.reduceFamily}}\left(w, k\right)$ equals $s$ (denoted by $e$), $\pi\left(\mathord{\text{liftResidue}}\left(s\right).1, v\right)$ equals $\pi\left(k, v\right)$.

$$
\begin{gathered}
\forall\, v : \mathord{\text{levelSpace}}\left(\pi, \mathord{\text{\_}}, \mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots\right)\right),\; k,\; s,\; e : \mathord{\text{Kf.reduceFamily}}\left(w, k\right) = s, \\
\pi\left(\mathord{\text{liftResidue}}\left(s\right).1, v\right) = \pi\left(k, v\right)
\end{gathered}
$$

**Lean declaration (line 198)**

```lean
lemma apply_liftResidue_eq (v : levelSpace π _ (χ.comp (levelOf.reduction ..))) k {s} (e :
  Kf.reduceFamily w k = s) : π (liftResidue s).1 v =
  π k v
```

## `levelRep`

> For φ : S → ∏ GL_n(k_{w_i}) normalising H and fixing χ, the representation s ↦ π(`liftResidue`
> φ(s)) of S on vectors of level `levelOf` w H and character χ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 205)**

```lean
noncomputable def levelRep {S} [Group S] (φ : S →* _) (h : ∀ s (x : H), ∃ hx, χ ⟨(φ s)⁻¹ * x * φ s,
    hx⟩ = χ x) : Representation A S (levelSpace π _ (χ.comp (levelOf.reduction ..))) :=
  ⟨⟨fun s ↦ (π (liftResidue (φ s))).restrict fun v hv g ↦ by erw [← map_smul, ← (h ..).2,
  ← levelSpace_levelOf_apply hv ((liftResidue (φ s))⁻¹ * ⟨_,
  levelOf_le_Kf g.2⟩ * _)] <;> aesop, by ext; simp [apply_liftResidue_eq _ 1]⟩,
  by intros; ext; simpa using! apply_liftResidue_eq _ (_ * _) (by simp)⟩
```

## `isSphericalWith_of_heckeSplit`

**Lemma**

For any parameter $t$, assuming $y$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ (denoted by $\mathord{\text{hy}}$) and For any parameter $i$, $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, y\right)$ equals $t\left(i\right) \cdot y$ (denoted by $h$), $\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, \mathord{\text{heckePolyEval}}\left(n, w, t\right), y\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : y \in \mathord{\text{sphericalAt}}\left(\pi, w\right),\; t,\; h : \forall\, i,\quad \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, y\right) = t\left(i\right) \cdot y, \\
\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, \mathord{\text{heckePolyEval}}\left(n, w, t\right), y\right)
\end{gathered}
$$

**Lean declaration (line 220)**

```lean
lemma isSphericalWith_of_heckeSplit (hy : y ∈ sphericalAt π w) {t} (h : ∀ i, heckeSplit π hw i y =
  t i • y) : IsSphericalWith π hw (heckePolyEval n w t) y
```

## `IsSphericalWith.smul`

**Lemma**

For any complex number $a$, parameter of type $\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, p, y\right)$ $h$, $\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, p, a \cdot y\right)$ holds.

$$
\begin{gathered}
\forall\, a\in \mathbb{C},\; h : \mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, p, y\right), \\
\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, p, a \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
lemma IsSphericalWith.smul {a : ℂ} (h : IsSphericalWith π hw p y) :
  IsSphericalWith π hw p (a • y)
```

## `map_heckePolyOp`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 226)**

```lean
lemma map_heckePolyOp T (hL : ∀ g ∈ Gf.supportedOn n {w}, L (π g y) = π' g (L y) := by tauto) :
    L (heckePolyOp π hw T y) = heckePolyOp π' hw (σ T) (L y) := by simp [map_heckeSplit _ _ L hL]
```

## `heckePolyOp_adjoint`

> Let w be split and B a G_f-invariant pairing of π and π', σ-semilinear in the first
> variable. On vectors spherical at w, the adjoint of the Hecke polynomial H_w(X) is
> H_{w̄}(σX): B(H_w(X)y, z) = B(y, H_{w̄}(σX)z).

**Lemma**

For any parameter of type $\mathord{\text{w.IsSplit}}$ $\mathord{\text{hw}}$, parameter $Z$, parameter $z$, parameter of type $W \mathbin{\text{→ₛₗ}_{\sigma}} W' \mathbin{\text{→ₗ}_{\mathbb{C}}} Z$ $B$, parameter $X$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(Z\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, Z\right)$ is available and $y$ belongs to $\mathord{\text{sphericalAt}}\left(\pi, w\right)$ (denoted by $\mathord{\text{hy}}$) and $z$ belongs to $\mathord{\text{sphericalAt}}\left(\mathord{\text{π'}}, w\right)$ (denoted by $\mathord{\text{hz}}$) and For any parameter $g$, $x$, $y$, $B\left(\pi\left(g, x\right), \mathord{\text{π'}}\left(g, y\right)\right)$ equals $B\left(x, y\right)$ (denoted by $\mathord{\text{hB}}$), $B\left(\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, X, y\right), z\right)$ equals $B\left(y, \mathord{\text{heckePolyOp}}\left(\mathord{\text{π'}}, \mathord{\text{hw.star}}, \sigma\left(X\right), z\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \mathord{\text{w.IsSplit}},\; Z,\; \left[\mathord{\text{AddCommGroup}}\left(Z\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, Z\right)\right],\; z,\; B : W \mathbin{\text{→ₛₗ}_{\sigma}} W' \mathbin{\text{→ₗ}_{\mathbb{C}}} Z,\; \mathord{\text{hy}} : y \in \mathord{\text{sphericalAt}}\left(\pi, w\right),\; \mathord{\text{hz}} : z \in \mathord{\text{sphericalAt}}\left(\mathord{\text{π'}}, w\right),\; \mathord{\text{hB}} : \forall\, g, x, y,\quad B\left(\pi\left(g, x\right), \mathord{\text{π'}}\left(g, y\right)\right) = B\left(x, y\right),\; X, \\
B\left(\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, X, y\right), z\right) = B\left(y, \mathord{\text{heckePolyOp}}\left(\mathord{\text{π'}}, \mathord{\text{hw.star}}, \sigma\left(X\right), z\right)\right)
\end{gathered}
$$

**Lean declaration (line 232)**

```lean
lemma heckePolyOp_adjoint (hw : w.IsSplit) {Z} [AddCommGroup Z] [Module ℂ Z] {z} (B :
  W →ₛₗ[σ] W' →ₗ[ℂ] Z) (hy : y ∈ sphericalAt π w) (hz : z ∈ sphericalAt π' w) (hB : ∀ g x y,
  B (π g x) (π' g y) = B x y) X : B (heckePolyOp π hw X y) z =
  B y (heckePolyOp π' hw.star (σ X) z)
```

## `sum_coeff_invOfUnit_smul_eq`

> Let Q be a polynomial over R with Q(0) = 1, r ∈ s. If ∑_{i∈t} U^i b_i = Q(U)∑_{i∈s} U^i a_i
> for all complex U, then a_r is the coefficient of X^r in the power series Q(X)⁻¹∑_{i∈t} X^i
> b_i.

**Lemma**

For any parameter $R$, $V$, parameter of type $\mathbb{N} \to V$ $a$, $b$, parameter $s$, $t$, $r$, parameter of type $R\left[X\right]$ $Q$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(R, \mathbb{C}\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(V\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, V\right)$ is available and $\mathord{\text{Q.coeff}}\left(0\right)$ equals $1$ (denoted by $\mathord{\text{hQ}}$) and $r$ belongs to $s$ (denoted by $h$) and For any complex number $U$, $\sum_{i \in t} U^{i} \cdot b\left(i\right)$ equals $\mathord{\text{Q.aeval}}\left(U\right) \cdot \left(\sum_{i \in s} U^{i} \cdot a\left(i\right)\right)$ (denoted by $H$), $\sum_{i \in t} \mathord{\text{algebraMap}}\left(R, \mathbb{C}, \mathord{\text{coeff}}\left(r, \mathord{\text{invOfUnit}}\left(Q, 1\right) \cdot \mathord{\text{.X}}^{i}\right)\right) \cdot b\left(i\right)$ equals $a\left(r\right)$.

$$
\begin{gathered}
\forall\, R, V,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, \mathbb{C}\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(V\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, V\right)\right],\; a, b : \mathbb{N} \to V,\; s, t, r,\; Q : R\left[X\right],\; \mathord{\text{hQ}} : \mathord{\text{Q.coeff}}\left(0\right) = 1,\; h : r \in s,\; H : \forall\, U\in \mathbb{C},\quad \sum_{i \in t} U^{i} \cdot b\left(i\right) = \mathord{\text{Q.aeval}}\left(U\right) \cdot \left(\sum_{i \in s} U^{i} \cdot a\left(i\right)\right), \\
\sum_{i \in t} \mathord{\text{algebraMap}}\left(R, \mathbb{C}, \mathord{\text{coeff}}\left(r, \mathord{\text{invOfUnit}}\left(Q, 1\right) \cdot \mathord{\text{.X}}^{i}\right)\right) \cdot b\left(i\right) = a\left(r\right)
\end{gathered}
$$

**Lean declaration (line 240)**

```lean
lemma sum_coeff_invOfUnit_smul_eq {R V} [CommRing R] [Algebra R ℂ] [AddCommGroup V] [Module ℂ V] {a
  b : ℕ → V} {s t r} {Q : R[X]} (hQ : Q.coeff 0 = 1) (h : r ∈ s) (H : ∀ U : ℂ, ∑ i ∈ t, U ^ i • b i
  = Q.aeval U • ∑ i ∈ s, U ^ i • a i) : ∑ i ∈ t, algebraMap R ℂ (coeff r (invOfUnit Q 1 * .X ^ i)) •
  b i = a r
```

## `heckeSplit_mem_of_heckePolyOp`

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{\_}}\right)$ $N$, parameter $i$, assuming For any parameter $T$, $\mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, T\right)$ belongs to $N$ (denoted by $h$), $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i\right)$ belongs to $N$.

$$
\begin{gathered}
\forall\, N : \mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{\_}}\right),\; h : \forall\, T,\quad \mathord{\text{heckePolyOp}}\left(\pi, \mathord{\text{hw}}, T\right) \in N,\; i, \\
\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i\right) \in N
\end{gathered}
$$

**Lean declaration (line 248)**

```lean
lemma heckeSplit_mem_of_heckePolyOp (N : Submodule ℂ _) (h : ∀ T, heckePolyOp π hw T ∈ N) i :
  heckeSplit π hw i ∈ N
```

## `exists_heckeSplit_eq_smul`

> At a split place w, for every p there are scalars t_i such that each vector y with Hecke
> eigensystem p at w satisfies T_{w,i} y = t_i y for all i.

**Lemma**

For any parameter $p$, There exists parameter of type $\mathbb{N} \to \mathbb{C}$ $t$ such that For any parameter $y$, if $\mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, p, y\right)$ holds, then For any parameter $i$, $\mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, y\right)$ equals $t\left(i\right) \cdot y$.

$$
\begin{gathered}
\forall\, p, \\
\exists\, t : \mathbb{N} \to \mathbb{C},\quad \forall\, y,\quad \mathord{\text{IsSphericalWith}}\left(\pi, \mathord{\text{hw}}, p, y\right) \Longrightarrow \left(\forall\, i,\quad \mathord{\text{heckeSplit}}\left(\pi, \mathord{\text{hw}}, i, y\right) = t\left(i\right) \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 255)**

```lean
lemma exists_heckeSplit_eq_smul p : ∃ t : ℕ → ℂ, ∀ y, IsSphericalWith π hw p y → ∀ i,
  heckeSplit π hw i y = t i • y
```

## Lean context

```lean
section

open Matrix NumberField Gf Set RingHom Polynomial

variable {n A W W' E : Type*} [Fintype n] [Field E] [NumberField E] [IsCMField E] [CommRing A]
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W'] {w u : FinPlace E}
  (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W} (hw : w.IsSplit)
  (hu : _ ≠ u) (i : ℕ) (j : ℕ)

variable (n w) in

variable {π} {σ : A →+* A} {Z : Type _} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z)
  {v' : W'} (hv : v ∈ sphericalAt π w)

include hv

omit hv

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] (f : Gf E n → M → ℂ)

variable (n : Type _) {W E : Type _} [Fintype n] [AddCommGroup W] [Module ℂ W] [Field E]
  [NumberField E] (w : FinPlace E) (t : ℕ → W) (X : ℂ)

variable {n} [NumberField.IsCMField E] (π : Representation ℂ (Gf E n) W) {w : FinPlace E} (hw :
  _ ≠ w)

end

variable {n ι A W E : Type*} [Fintype n] [Field E] [NumberField E] [NumberField.IsCMField E]
  {w : ι → FinPlace E} [CommRing A] [AddCommGroup W] [Module A W] {π : Representation A (Gf E n) W}
  {H : Subgroup (∀ i, GL n (ResField (w i)))} {χ : H →* A}

variable [Finite ι] [IsConjApart w] (s : ∀ i, GL n (ResField (w i)))

variable (π χ) in

open Finset PowerSeries Polynomial Classical NumberField

variable {E n W W' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [AddCommGroup W]
  [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] {π : Representation ℂ (Gf E n) W} {w : FinPlace E}
  {p : ℂ → ℂ} {y : W} {π' : Representation ℂ (Gf E n) W'} {hw : _ ≠ w} {σ : ℂ →+* ℂ}
  (L : W →ₛₗ[σ] W')

attribute [local simp] heckeGL heckePolyOp heckePolyEval IsSphericalWith mul_smul
```
