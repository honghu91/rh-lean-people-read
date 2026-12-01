# Mathematical notes on `ChainLemma.lean`

Source file `src/Lib/LocalGL/Tadic/ChainLemma.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Satake parameters of unitary unramified representations of GL_n come in strings.
> There is no classification here, and for a spherical Hecke eigenvector in a smooth unitary
> representation, a root c with cq not a root has |c|² ≥ q^(N-2), so |c|² q^k = q^N forces c, …,
> cq^(k-1) to be roots. The same count makes the vector orthogonal to the image of a polynomial in U
> when a string divides. Source: Tadić, Classification of unitary representations in irreducible
> representations of general linear group (non-archimedean case), Ann. ENS 19 (1986); Bernstein,
> P-invariant distributions on GL(N), LNM 1041 (1983) for the inequality at the ends of segments.
> 
> Known result: Exponents, U-operators and spherical vectors at pro-p Iwahori level, and conjugacy in
> I t I. The setting here is GL_n at pro-p Iwahori level with tame characters, and eigenforms of the
> operators U_t on fixed vectors replace Jacquet modules. No regularity is assumed, ties between roots
> are allowed, and conjugacy is twisted by an isometric automorphism of the field. Source: Casselman,
> The unramified principal series of p-adic groups I, Compositio 40 (1980), Prop. 2.4, 2.5, 3.6;
> Haines–Kottwitz–Prasad, Iwahori–Hecke algebras (arXiv math/0309168) §1;
> Görtz–Haines–Kottwitz–Reuman, Compositio 146 (2010), Thm 1.1.5 (conjugacy in I t I).
> 
> This file: An unramified exponent with sorted roots is non-zero on spherical vectors. Chain lemma:
> spherical vector orthogonal to a polynomial in U; strings of Satake roots.

## `IsExponent.eq_zero_of_eq_zero_on_spherical`

> Let (`torusChar` θ, l) be an exponent of a smooth ρ with l ≠ 0, all θ_i unramified and |θ_i(ϖ)|
> non-increasing in i, ϖ a uniformiser. Then l does not vanish identically on the vectors fixed by
> GL_N(𝒪[F]).
> 
> Known result: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t
> I.

**Lemma**

For any parameter $F$, parameter $N$, parameter of type $\mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), F\right)\right)$ $\rho$, parameter $\mathord{\text{ϖ}}$, $\theta$, $l$, $x$, parameter of type $\mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta\right), l\right)$ $\mathord{\text{hl}}$, parameter of type $\mathord{\text{Antitone}}\left(i \mapsto \left\lVert \theta\left(i, \mathord{\text{ϖ}}\right).1 \right\rVert\right)$ $\mathord{\text{hs}}$, assuming $F$ is a field and an instance of $\mathord{\text{Valued}}\left(F, \mathord{\text{\_}}\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{𝒪}}\left[F\right]\right)$ is available and an instance of $\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)$ is available and $v\left(\mathord{\text{ϖ.1}}\right)$ equals $\mathord{\text{WithZero.exp}}\left(-1\right)$ (denoted by $\mathord{\text{hϖ}}$) and For any parameter $y$, if $v\left(\mathord{\text{y.1}}\right)$ equals $1$, then For any parameter $i$, $\theta\left(i, y\right).1$ equals $1$ (denoted by $\mathord{\text{hu}}$) and For any parameter $y$, if $y$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{𝒪}}\left[F\right]\right)\right)$, then $l\left(y\right)$ equals $0$ (denoted by $H$), $l\left(x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{Valued}}\left(F, \mathord{\text{\_}}\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(\mathord{\text{𝒪}}\left[F\right]\right)\right],\; N,\; \rho : \mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), F\right)\right),\; \left[\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)\right],\; \mathord{\text{ϖ}}, \theta, l, x,\; \mathord{\text{hϖ}} : v\left(\mathord{\text{ϖ.1}}\right) = \mathord{\text{WithZero.exp}}\left(-1\right),\; \mathord{\text{hl}} : \mathord{\text{IsExponent}}\left(\rho, \mathord{\text{torusChar}}\left(\theta\right), l\right),\; \mathord{\text{hu}} : \forall\, y,\quad v\left(\mathord{\text{y.1}}\right) = 1 \Longrightarrow \left(\forall\, i,\quad \theta\left(i, y\right).1 = 1\right),\; \mathord{\text{hs}} : \mathord{\text{Antitone}}\left(i \mapsto \left\lVert \theta\left(i, \mathord{\text{ϖ}}\right).1 \right\rVert\right),\; H : \forall\, y,\quad y \in \mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{𝒪}}\left[F\right]\right)\right) \Longrightarrow l\left(y\right) = 0, \\
l\left(x\right) = 0
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma IsExponent.eq_zero_of_eq_zero_on_spherical {F} [Field F] [Valued F _] [CompactSpace 𝒪[F]] {N}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ θ l x} (hϖ : v ϖ.1 = WithZero.exp (-1)) (hl :
  IsExponent ρ (torusChar θ) l) (hu : ∀ y, v y.1 = 1 → ∀ i, (θ i y).1 = 1) (hs :
  Antitone fun i ↦ ‖(θ i ϖ).1‖) (H : ∀ y ∈ levelSpace ρ.ρ (intGL _ 𝒪[F]), l y = 0) : l x = 0
```

## `HasRootString`

> P(dX) equals (X − 1)(X − q)⋯(X − q^{t−1}) times a divisor of the polynomial e.

**Definition of the proposition**

For any parameter of type $\mathbb{C}\left[X\right]$ $P$, $e$, parameter $q$, $d$, $t$, There exists parameter $S$ such that $\mathord{\text{P.comp}}\left(C\left(d\right) \cdot X\right)$ equals $\left(\prod_{i \in \mathord{\text{range}}\left(t\right)} \left(X - C\left(q^{i}\right)\right)\right) \cdot S$ and $S$ divides $e$.

$$
\begin{gathered}
\forall\, P, e : \mathbb{C}\left[X\right],\; q, d, t, \\
\exists\, S,\quad \mathord{\text{P.comp}}\left(C\left(d\right) \cdot X\right) = \left(\prod_{i \in \mathord{\text{range}}\left(t\right)} \left(X - C\left(q^{i}\right)\right)\right) \cdot S \land S \mid e
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
def HasRootString (P e : ℂ[X]) q d t := ∃ S, P.comp (C d * X) =
  (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e
```

## `chain_lemma`

> Chain lemma. Let x ≠ 0 be a spherical eigenvector with Hecke polynomial P in a smooth
> unitary representation of GL_N(E_w), U the operator of diag(ϖ,1,…,1). A root c with P(qc) ≠
> 0 has |c|² ≥ q^(N−2); if P = ∏_{i≤k}(X − cq^i)·R, c ≠ 0, then x ⊥ (U − cq^k)R(U)y for
> pro-p-Iwahori-fixed y.
> 
> Known result: Satake parameters of unitary unramified representations of GL_n come in strings.

**Lemma**

For any parameter $\mathord{\text{ϖ}}$, assuming $v\left(\mathord{\text{ϖ.1}}\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$ (denoted by $\mathord{\text{hϖ}}$), (For any parameter $c$, if $\mathord{\text{P.IsRoot}}\left(c\right)$ holds and it is not the case that $\mathord{\text{P.IsRoot}}\left(\mathord{\text{w.q}} \cdot c\right)$ holds, then $\frac{\mathord{\text{w.q}}^{N}}{\mathord{\text{w.q}}^{2}}$ is less than or equal to $\left\lVert c \right\rVert^{2}$) and (For any parameter $d$, if $d$ does not equal $0$, then For any parameter $k$, $R$, if $\mathord{\text{HasRootString}}\left(P, R, \mathord{\text{w.q}}, d^{-1}, k + 1\right)$ holds, then For any parameter $y$, if $y$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right)$, then $B\left(x, \mathord{\text{aeval}}\left(\mathord{\text{heckeCoset}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \mathord{\text{diagGL}}\left(\mathord{\text{mulSingle}}\left(0, \mathord{\text{ϖ}}\right)\right)\right), \left(\left(X - C\left(\left(\mathord{\text{w.q}}^{k} : \mathbb{C}\right)\right)\right) \cdot R\right).\mathord{\text{comp}}\left(C\left(d\right) \cdot X\right), y\right)\right)$ equals $0$).

$$
\begin{gathered}
\forall\, \mathord{\text{ϖ}},\; \mathord{\text{hϖ}} : v\left(\mathord{\text{ϖ.1}}\right) = \mathord{\text{.exp}}\left(-1\right), \\
\left(\forall\, c,\quad \mathord{\text{P.IsRoot}}\left(c\right) \Longrightarrow \neg \mathord{\text{P.IsRoot}}\left(\mathord{\text{w.q}} \cdot c\right) \Longrightarrow \frac{\mathord{\text{w.q}}^{N}}{\mathord{\text{w.q}}^{2}} \le \left\lVert c \right\rVert^{2}\right) \land \left(\forall\, d,\quad d \ne 0 \Longrightarrow \left(\forall\, k, R,\quad \mathord{\text{HasRootString}}\left(P, R, \mathord{\text{w.q}}, d^{-1}, k + 1\right) \Longrightarrow \left(\forall\, y,\quad y \in \mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right) \Longrightarrow B\left(x, \mathord{\text{aeval}}\left(\mathord{\text{heckeCoset}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \mathord{\text{diagGL}}\left(\mathord{\text{mulSingle}}\left(0, \mathord{\text{ϖ}}\right)\right)\right), \left(\left(X - C\left(\left(\mathord{\text{w.q}}^{k} : \mathbb{C}\right)\right)\right) \cdot R\right).\mathord{\text{comp}}\left(C\left(d\right) \cdot X\right), y\right)\right) = 0\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma chain_lemma {ϖ} (hϖ : v ϖ.1 = .exp (-1)) : (∀ c, P.IsRoot c → ¬P.IsRoot (w.q * c) →
  w.q ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2) ∧ ∀ d ≠ 0, ∀ k R, HasRootString P R w.q d⁻¹ (k + 1) →
  ∀ y ∈ levelSpace ρ.ρ proIwahori, B x (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
  (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0
```

## `isRoot_string_of_norm`

> Let x ≠ 0 be a spherical Hecke eigenvector in a smooth unitary representation of GL_N(E_w),
> with Hecke polynomial P. If P(c) = 0 and |c|² q^k = q^N, then c, cq, …, cq^(k−1) are all
> roots of P.
> 
> Known result: Satake parameters of unitary unramified representations of GL_n come in strings.

**Lemma**

For any parameter $c$, $k$, parameter of type $\mathord{\text{P.IsRoot}}\left(c\right)$ $\mathord{\text{hc}}$, parameter $i$, assuming $\left\lVert c \right\rVert^{2} \cdot \mathord{\text{w.q}}^{k}$ equals $\mathord{\text{w.q}}^{N}$ (denoted by $h$) and $i$ is less than $k$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{P.IsRoot}}\left(c \cdot \mathord{\text{w.q}}^{i}\right)$ holds.

$$
\begin{gathered}
\forall\, c, k,\; \mathord{\text{hc}} : \mathord{\text{P.IsRoot}}\left(c\right),\; h : \left\lVert c \right\rVert^{2} \cdot \mathord{\text{w.q}}^{k} = \mathord{\text{w.q}}^{N},\; i,\; \mathord{\text{hi}} : i < k, \\
\mathord{\text{P.IsRoot}}\left(c \cdot \mathord{\text{w.q}}^{i}\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma isRoot_string_of_norm {c k} (hc : P.IsRoot c) (h : ‖c‖ ^ 2 * w.q ^ k = w.q ^ N) {i} (hi :
  i < k) : P.IsRoot (c * w.q ^ i)
```

## Lean context

```lean
open WithZero Valued Finset Equiv Pi Function Complex ComplexOrder Module Polynomial

attribute [local simp] mulSingle_apply normAbsChar mulSingle_comp_equiv update_apply

variable {E} [Field E] [NumberField E] {w : FinPlace E} {N} [NeZero N] {ρ : Rep ℂ (GL (Fin N)
  (LocField w))} [IsSmoothRep ρ.ρ] {B x P} {t : ℕ → ℂ} (hB : IsUnitary ρ.ρ B) (hx : x ∈ levelSpace
  ρ.ρ (Kw ..)) (h0 : x ≠ 0) (e : P = heckePoly w.q N t) (ht : ∀ j, heckeGL ρ.ρ j x = t j • x)

include hB hx h0 e ht
```
