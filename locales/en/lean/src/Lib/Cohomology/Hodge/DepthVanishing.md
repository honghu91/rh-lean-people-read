# Mathematical notes on `DepthVanishing.lean`

Source file `src/Lib/Cohomology/Hodge/DepthVanishing.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
> symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).
> 
> This file: Local cohomology vanishes below the depth; Zariski descent for Hodge tests.

## `someUnitLocus`

> For a pair c = (A,M) and a family (f_i) in A, the subfunctor of h_c of morphisms whose ring
> map sends some f_i to a unit.

**Definition**

Given parameter of type $\iota \to \mathord{\text{c.baseAlg}}$ $f$, define $\mathord{\text{someUnitLocus}}\left(f\right)$ as $\left\langle \mathord{\text{\_}} \mapsto \left\{ y \;\middle|\; \exists\, i,\quad \mathord{\text{IsUnit}}\left(\mathord{\text{y.1.1}}\left(f\left(i\right)\right)\right) \right\}, a, \mathord{\text{\_}} \mapsto \mathord{\text{.imp}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{.map}}\left(\mathord{\text{a.1.1}}\right)\right) \right\rangle$ with values of type $\mathord{\text{Subfunctor}}\left(\mathord{\text{reprBy}}\left(c\right)\right)$.

$$
\mathord{\text{someUnitLocus}}\left(f\right) = \left\langle \mathord{\text{\_}} \mapsto \left\{ y \;\middle|\; \exists\, i,\quad \mathord{\text{IsUnit}}\left(\mathord{\text{y.1.1}}\left(f\left(i\right)\right)\right) \right\}, a, \mathord{\text{\_}} \mapsto \mathord{\text{.imp}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{.map}}\left(\mathord{\text{a.1.1}}\right)\right) \right\rangle
$$

**Lean declaration (line 15)**

```lean
def someUnitLocus (f : ι → c.baseAlg) : Subfunctor (reprBy c) :=
    ⟨fun _ ↦ {y | ∃ i, IsUnit (y.1.1 (f i))}, fun a _ ↦ .imp fun _ ↦ .map a.1.1⟩
```

## `depth_vanishing`

> Depth vanishing (Rees, Grothendieck): suppose each H^n(M) is I-power torsion elementwise,
> and each M-regular r is regular on H^n(M) once H^m(M/rM) = 0 for m < n. Then H^n(M) = 0 if I
> contains a weakly M-regular sequence longer than n.

**Lemma**

For any parameter of type $\mathbb{N} \to \mathord{\text{\_}} \to \mathord{\text{ModuleCat}}\left(k\right)$ $H$, parameter $I$, $l$, parameter of type $\forall\, n,\;M : \mathord{\text{ModuleCat}}\left(k\right),\;r : k,\quad \mathord{\text{IsSMulRegular}}\left(M, r\right) \Longrightarrow \left(\forall\, m,\quad m < n \Longrightarrow \mathord{\text{Subsingleton}}\left(H\left(m, \mathord{\text{.of}}\left(k, \mathord{\text{QuotSMulTop}}\left(r, M\right)\right)\right)\right)\right) \Longrightarrow \mathord{\text{IsSMulRegular}}\left(H\left(n, M\right), r\right)$ $\mathord{\text{hδ}}$, parameter of type $\mathord{\text{ModuleCat}}\left(k\right)$ $M$, parameter of type $\mathord{\text{IsWeaklyRegular}}\left(M, l\right)$ $h$, assuming For any parameter $n$, $M$, $x$, $I$ is less than or equal to $\mathord{\text{torsionOf}}\left(k, H\left(n, M\right), x\right).\mathord{\text{radical}}$ (denoted by $\mathord{\text{hI}}$) and $\mathord{\text{ofList}}\left(l\right)$ is less than or equal to $I$ (denoted by $\mathord{\text{hl}}$) and $n$ is less than $\mathord{\text{l.length}}$ (denoted by $\mathord{\text{hn}}$), $\mathord{\text{Subsingleton}}\left(H\left(n, M\right)\right)$ holds.

$$
\begin{gathered}
\forall\, H : \mathbb{N} \to \mathord{\text{\_}} \to \mathord{\text{ModuleCat}}\left(k\right),\; I, l,\; \mathord{\text{hI}} : \forall\, n, M, x,\quad I \le \mathord{\text{torsionOf}}\left(k, H\left(n, M\right), x\right).\mathord{\text{radical}},\; \mathord{\text{hδ}} : \forall\, n,\;M : \mathord{\text{ModuleCat}}\left(k\right),\;r : k,\quad \mathord{\text{IsSMulRegular}}\left(M, r\right) \Longrightarrow \left(\forall\, m,\quad m < n \Longrightarrow \mathord{\text{Subsingleton}}\left(H\left(m, \mathord{\text{.of}}\left(k, \mathord{\text{QuotSMulTop}}\left(r, M\right)\right)\right)\right)\right) \Longrightarrow \mathord{\text{IsSMulRegular}}\left(H\left(n, M\right), r\right),\; \mathord{\text{hl}} : \mathord{\text{ofList}}\left(l\right) \le I,\; \mathord{\text{hn}} : n < \mathord{\text{l.length}},\; M : \mathord{\text{ModuleCat}}\left(k\right),\; h : \mathord{\text{IsWeaklyRegular}}\left(M, l\right), \\
\mathord{\text{Subsingleton}}\left(H\left(n, M\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma depth_vanishing (H : ℕ → _ → ModuleCat k) {I l} (hI : ∀ n M x, I ≤
    (torsionOf k (H n M) x).radical) (hδ : ∀ n (M : ModuleCat k) (r : k), IsSMulRegular M r → (∀ m <
    n, Subsingleton (H m (.of k (QuotSMulTop r M)))) → IsSMulRegular (H n M) r) (hl : ofList l ≤ I)
    (hn : n < l.length) (M : ModuleCat k) (h : IsWeaklyRegular M l) : Subsingleton (H n M)
```

## `DepthVanishing.subsingleton_of_isWeaklyRegular`

> For a pair c = (A,M) and finitely many f_i in A whose ideal contains a weakly A-regular
> sequence l, the cohomology with coefficients ⋀M of h_c relative to the locus where some f_i
> is a unit vanishes below the length of l.

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{IsWeaklyRegular}}\left(\mathord{\text{c.baseAlg}}, l\right)$ $h$, assuming $\mathord{\text{ofList}}\left(l\right)$ is less than or equal to $\mathord{\text{span}}\left(\mathord{\text{.range}}\left(f\right)\right)$ (denoted by $\mathord{\text{hl}}$) and $n$ is less than $\mathord{\text{l.length}}$ (denoted by $\mathord{\text{hn}}$), $\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{someUnitLocus}}\left(f\right)\right), \mathord{\text{hodgeCoeff}}, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, l,\; \mathord{\text{hl}} : \mathord{\text{ofList}}\left(l\right) \le \mathord{\text{span}}\left(\mathord{\text{.range}}\left(f\right)\right),\; \mathord{\text{hn}} : n < \mathord{\text{l.length}},\; h : \mathord{\text{IsWeaklyRegular}}\left(\mathord{\text{c.baseAlg}}, l\right), \\
\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{someUnitLocus}}\left(f\right)\right), \mathord{\text{hodgeCoeff}}, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma DepthVanishing.subsingleton_of_isWeaklyRegular l (hl : ofList l ≤ span (.range f)) (hn :
  n < l.length) (h : IsWeaklyRegular c.baseAlg l) :
  Subsingleton (H (relFreeAb (someUnitLocus f)) hodgeCoeff n)
```

## `isCohomEquiv_someUnitLocus`

**Lemma**

assuming $\mathord{\text{span}}\left(\mathord{\text{.range}}\left(f\right)\right)$ equals $\top$ (denoted by $h$), $\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{hodgeCoeff}}, \mathord{\text{freeAb.map}}\left(\mathord{\text{someUnitLocus}}\left(f\right).\iota\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{span}}\left(\mathord{\text{.range}}\left(f\right)\right) = \top, \\
\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{hodgeCoeff}}, \mathord{\text{freeAb.map}}\left(\mathord{\text{someUnitLocus}}\left(f\right).\iota\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma isCohomEquiv_someUnitLocus (h : span (.range f) = ⊤) : IsCohomEquiv hodgeCoeff
  (freeAb.map (someUnitLocus f).ι)
```

## `hodge_vanishing_along_diagonal`

> For a pair c = (R, M) over k and étale coordinates x_1, …, x_{2d} on R, the cohomology of
> h_c with coefficients ⋀M and supports in the common zeros of the x_i − x_{d+i} vanishes in
> degrees below d.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{c.baseAlg}}$ $x$, parameter of type $\mathord{\text{polyEval}}\left(x\right).\mathord{\text{Etale}}$ $\mathord{\text{hx}}$, assuming $n$ is less than $d$ (denoted by $\mathord{\text{hn}}$), $\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{someUnitLocus}}\left(x \circ \mathord{\text{castAdd}}\left(d\right) - x \circ \mathord{\text{natAdd}}\left(d\right)\right)\right), \mathord{\text{hodgeCoeff}}, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, x : \mathord{\text{\_}} \to \mathord{\text{c.baseAlg}},\; \mathord{\text{hx}} : \mathord{\text{polyEval}}\left(x\right).\mathord{\text{Etale}},\; \mathord{\text{hn}} : n < d, \\
\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{someUnitLocus}}\left(x \circ \mathord{\text{castAdd}}\left(d\right) - x \circ \mathord{\text{natAdd}}\left(d\right)\right)\right), \mathord{\text{hodgeCoeff}}, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma hodge_vanishing_along_diagonal {x : _ → c.baseAlg} (hx : (polyEval x).Etale) (hn : n < d) :
  Subsingleton (H (relFreeAb (someUnitLocus (x ∘ castAdd d - x ∘ natAdd d))) hodgeCoeff n)
```

## `hasZariskiDescent_hodgeCoeff`

> Open covers are dense for Hodge cohomology: the coefficients (A,M) ↦ ⋀_A M satisfy Zariski
> descent `HasZariskiDescent` for the rings A ⊕ M.

**Lemma**

$\mathord{\text{HasZariskiDescent}}\left(\mathord{@}\mathord{\text{HodgeTest.sqZeroExt}}\left(k, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right), \mathord{\text{hodgeCoeff}}\right)$ holds.

$$
\mathord{\text{HasZariskiDescent}}\left(\mathord{@}\mathord{\text{HodgeTest.sqZeroExt}}\left(k, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right), \mathord{\text{hodgeCoeff}}\right)
$$

**Lean declaration (line 98)**

```lean
lemma hasZariskiDescent_hodgeCoeff : HasZariskiDescent (@HodgeTest.sqZeroExt k _ ⋙ forget₂ _ _)
  hodgeCoeff
```

## Lean context

```lean
open Localization CategoryTheory Fin Function Ideal IsLocalizedModule LinearMap MvPolynomial RingHom
  ConcreteCategory CategoryTheory.Functor IsLocalization.Away RingTheory.Sequence

variable {k ι : Type} [CommRing k] {c : HodgeTest k} {n} [Fintype ι] {f : ι → c.baseAlg} {d}
```
