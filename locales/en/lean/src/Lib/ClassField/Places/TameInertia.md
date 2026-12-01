# Mathematical notes on `TameInertia.lean`

Source file `src/Lib/ClassField/Places/TameInertia.lean`

Declarations identified: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Structure of tame inertia: acts through roots of uniformiser, Frobenius acts by q.

## `valuation_smul_div_sub_one_lt_one`

**Lemma**

For any parameter $w$, assuming $A\left(w\right)$ equals $1$ (denoted by $v$), $A\left(\frac{s \cdot w}{w} - 1\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, w,\; v : A\left(w\right) = 1, \\
A\left(\frac{s \cdot w}{w} - 1\right) < 1
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma valuation_smul_div_sub_one_lt_one {w} (v : A w = 1) : A (s • w / w - 1) < 1
```

## `inertia_fixes_root_of_unit`

> Let s lie in the inertia group of A and let n be a unit of A. If w^n is a unit of A fixed by
> s, then s·w / w = 1.

**Lemma**

For any parameter $w$, $u$, assuming $w^{n}$ equals $u$ (denoted by $r$) and $\mathord{\text{A.valuation}}\left(u\right)$ equals $1$ (denoted by $v$) and $s \cdot u$ equals $u$ (denoted by $e$), $s \cdot w$ equals $w$.

$$
\begin{gathered}
\forall\, w, u,\; r : w^{n} = u,\; v : \mathord{\text{A.valuation}}\left(u\right) = 1,\; e : s \cdot u = u, \\
s \cdot w = w
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma inertia_fixes_root_of_unit {w u} (r : w ^ n = u) (v : A.valuation u = 1) (e : s • u = u) :
  s • w = w
```

## `ne_zero_of_tame_root`

**Lemma**

$y$ does not equal $0$ and $n$ is nonzero.

$$
y \ne 0 \land n\ne 0
$$

**Lean declaration (line 32)**

```lean
lemma ne_zero_of_tame_root : y ≠ 0 ∧ NeZero n
```

## `smul_root_eq_ratio_mul`

**Lemma**

For any parameter $b$, assuming $b^{n}$ equals $\mathord{\text{algebraMap}}\left(k, \Omega, \pi\right)$ (denoted by $\mathord{\text{hb}}$), $s \cdot b$ equals $\frac{s \cdot y}{y} \cdot b$.

$$
\begin{gathered}
\forall\, b,\; \mathord{\text{hb}} : b^{n} = \mathord{\text{algebraMap}}\left(k, \Omega, \pi\right), \\
s \cdot b = \frac{s \cdot y}{y} \cdot b
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma smul_root_eq_ratio_mul {b} (hb : b ^ n = algebraMap k Ω π) : s • b = s • y / y * b
```

## `inertia_pow_smul_div`

**Lemma**

For any parameter $i$, assuming an instance of $\mathord{\text{SMulCommClass}}\left(\Gamma, k, \Omega\right)$ is available, $\frac{s^{i} \cdot y}{y}$ equals $\frac{s \cdot y}{y}^{i}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{SMulCommClass}}\left(\Gamma, k, \Omega\right)\right],\; i, \\
\frac{s^{i} \cdot y}{y} = \frac{s \cdot y}{y}^{i}
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma inertia_pow_smul_div [SMulCommClass Γ k Ω]
    i : s ^ i • y / y = (s • y / y) ^ i
```

## `IsLocalGalois.exists_valuation_pow_inertia_index`

**Lemma**

assuming $y$ does not equal $0$ (denoted by $\mathord{\text{\_}}$), There exists integer $d$ such that $A\left(y\right)^{\mathord{\text{stabilizer}}\left(\mathord{\text{inertiaGroup}}\left(\Gamma, A\right), y\right).\mathord{\text{index}}}$ equals $\mathord{\text{valuationVia}}\left(k, A, \pi\right)^{d}$.

$$
\begin{gathered}
\forall\, \mathord{\text{\_}} : y \ne 0, \\
\exists\, d\in \mathbb{Z},\quad A\left(y\right)^{\mathord{\text{stabilizer}}\left(\mathord{\text{inertiaGroup}}\left(\Gamma, A\right), y\right).\mathord{\text{index}}} = \mathord{\text{valuationVia}}\left(k, A, \pi\right)^{d}
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma IsLocalGalois.exists_valuation_pow_inertia_index (_ : y ≠ 0) : ∃ d : ℤ,
  A y ^ (stabilizer (inertiaGroup Γ A) y).index = valuationVia k A π ^
  d
```

## `exists_inertia_smul_eq_of_orbit_subset`

> Over a local field with uniformiser π, let x^n have the valuation of π and let the inertia
> orbit of x lie in a set T of at most n elements. Then every y in T is in that orbit.

**Lemma**

For any parameter $x$, $y$, $T$, $n$, assuming $\#T$ is less than or equal to $n$ (denoted by $\mathord{\text{hn}}$) and $\mathord{\text{valuationVia}}\left(k, A, \pi\right)$ equals $A\left(x\right)^{n}$ (denoted by $\mathord{\text{hx}}$) and For any parameter of type $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ $g$, $\mathord{\text{g.1}} \cdot x$ belongs to $T$ (denoted by $h$) and $y$ belongs to $T$ (denoted by $\mathord{\text{hy}}$), There exists parameter $g$ such that $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ and $g \cdot x$ equals $y$.

$$
\begin{gathered}
\forall\, x, y, T, n,\; \mathord{\text{hn}} : \#T \le n,\; \mathord{\text{hx}} : \mathord{\text{valuationVia}}\left(k, A, \pi\right) = A\left(x\right)^{n},\; h : \forall\, g : \mathord{\text{inertiaGroup}}\left(\Gamma, A\right),\quad \mathord{\text{g.1}} \cdot x \in T,\; \mathord{\text{hy}} : y \in T, \\
\exists\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \land g \cdot x = y
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma exists_inertia_smul_eq_of_orbit_subset {x y T n} (hn : #T ≤ n) (hx : valuationVia k A π =
  A x ^ n) (h : ∀ g : inertiaGroup Γ A, g.1 • x ∈ T) (hy : y ∈ T) : ∃ g ∈ inertiaGroup Γ A, g • x =
  y
```

## `IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`

**Lemma**

For any parameter $x$, $y$, $n$, assuming $0$ is less than $n$ (denoted by $\mathord{\text{hn}}$) and $x^{n}$ equals $\mathord{\text{algebraMap}}\left(k, \Omega, \pi\right)$ (denoted by $\mathord{\text{hx}}$) and $y^{n}$ equals $x^{n}$ (denoted by $\mathord{\text{hy}}$), There exists parameter $g$ such that $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ and $g \cdot x$ equals $y$.

$$
\begin{gathered}
\forall\, x, y, n,\; \mathord{\text{hn}} : 0 < n,\; \mathord{\text{hx}} : x^{n} = \mathord{\text{algebraMap}}\left(k, \Omega, \pi\right),\; \mathord{\text{hy}} : y^{n} = x^{n}, \\
\exists\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \land g \cdot x = y
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma IsLocalGalois.exists_inertia_smul_eq_of_pow_eq {x y n} (hn : 0 < n) (hx : x ^ n =
  algebraMap k Ω π) (hy : y ^ n = x ^ n) : ∃ g ∈ inertiaGroup Γ A, g • x =
  y
```

## `IsLocalGalois.tame_inertia`

> Let n be a unit of A, yⁿ a uniformiser of k, f on inertia with open kernel and fⁿ = 1. Then
> f kills the stabiliser of y, f(s) generates the image if sy/y has order n, and f(φsφ⁻¹) =
> f(s)^q for a q-Frobenius φ.
> 
> Known result: Hilbert ramification theory for infinite Galois extensions; ideles and ideal
> classes.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \mathbin{\text{→*}} P$ $f$, parameter of type $\mathord{\text{f.ker.IsOpen}}$ $\mathord{\text{hf}}$, assuming $P$ is a monoid and For any parameter $g$, $f\left(g\right)^{n}$ equals $1$ (denoted by $\mathord{\text{hP}}$), $\mathord{\text{stabilizer}}\left(\mathord{\text{\_}}, y\right)$ is less than or equal to $\mathord{\text{f.ker}}$ and (For any parameter $s$, (if $\mathord{\text{IsPrimitiveRoot}}\left(\frac{s \cdot y}{y}, n\right)$ holds, then For any parameter $g$, There exists parameter $i$ such that $f\left(g\right)$ equals $f\left(s\right)^{i}$) and (For any parameter $q$, $\varphi$, if $\mathord{\text{IsFrob}}\left(A, q, \varphi\right)$ holds, then There exists parameter $h$ such that $f\left(\left\langle \varphi \cdot s \cdot \varphi^{-1}, h \right\rangle\right)$ equals $f\left(s\right)^{q}$)).

$$
\begin{gathered}
\forall\, P,\; \left[\mathord{\text{Monoid}}\left(P\right)\right],\; f : \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \mathbin{\text{→*}} P,\; \mathord{\text{hf}} : \mathord{\text{f.ker.IsOpen}},\; \mathord{\text{hP}} : \forall\, g,\quad f\left(g\right)^{n} = 1, \\
\mathord{\text{stabilizer}}\left(\mathord{\text{\_}}, y\right) \le \mathord{\text{f.ker}} \land \left(\forall\, s,\quad \left(\mathord{\text{IsPrimitiveRoot}}\left(\frac{s \cdot y}{y}, n\right) \Longrightarrow \left(\forall\, g,\quad \exists\, i,\quad f\left(g\right) = f\left(s\right)^{i}\right)\right) \land \left(\forall\, q, \varphi,\quad \mathord{\text{IsFrob}}\left(A, q, \varphi\right) \Longrightarrow \left(\exists\, h,\quad f\left(\left\langle \varphi \cdot s \cdot \varphi^{-1}, h \right\rangle\right) = f\left(s\right)^{q}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma IsLocalGalois.tame_inertia {P} [Monoid P] (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen)
  (hP : ∀ g, f g ^ n = 1) : stabilizer _ y ≤ f.ker ∧ ∀ s, (IsPrimitiveRoot (s • y / y) n → ∀ g, ∃ i,
  f g = f s ^ i) ∧ ∀ q φ, IsFrob A q φ → ∃ h, f ⟨φ * s * φ⁻¹, h⟩ = f s ^ q
```

## Lean context

```lean
open Polynomial IsSepClosed MulAction Subgroup Set QuotientGroup Finset

variable {Γ k Ω} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A :
  ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.1) {s} (hs : s ∈ inertiaGroup Γ A) {n : ℕ}
  (hn : A.valuation n = 1) {y} (hy : y ^ n = algebraMap k Ω π)

section

include hs

include hn

include hy

omit hs in

end

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

include hn hy
```
