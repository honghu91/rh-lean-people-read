# Mathematical notes on `CyclotomicRamification.lean`

Source file `src/Lib/ClassField/Places/CyclotomicRamification.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Cyclotomic p-power tower of Q_p is totally ramified; inertia hits each cyclotomic
> value.

## `exists_cyclotomicGp_eq_of_isClosed`

> Let S ⊆ G_p be closed and a a natural number. If each primitive p^{k+1}-th root of unity ζ,
> k ≥ 0, is sent to ζ^a by some element of S, then some g in S has cyclotomic character a.

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{IsClosed}}\left(S\right)$ $\mathord{\text{hS}}$, assuming For any parameter $k$, $\zeta$, if $\mathord{\text{IsPrimitiveRoot}}\left(\zeta, p^{k + 1}\right)$ holds, then There exists parameter $g$ such that $g$ belongs to $S$ and $g\left(\zeta\right)$ equals $\zeta^{a}$ (denoted by $H$), There exists parameter $g$ such that $g$ belongs to $S$ and $\mathord{\text{cyclotomicGp}}\left(g\right).1$ equals $a$.

$$
\begin{gathered}
\forall\, S,\; \mathord{\text{hS}} : \mathord{\text{IsClosed}}\left(S\right),\; H : \forall\, k, \zeta,\quad \mathord{\text{IsPrimitiveRoot}}\left(\zeta, p^{k + 1}\right) \Longrightarrow \left(\exists\, g,\quad g \in S \land g\left(\zeta\right) = \zeta^{a}\right), \\
\exists\, g,\quad g \in S \land \mathord{\text{cyclotomicGp}}\left(g\right).1 = a
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma exists_cyclotomicGp_eq_of_isClosed {S} (hS : IsClosed S) (H : ∀ k ζ,
  IsPrimitiveRoot ζ (p ^ (k + 1)) → ∃ g ∈ S, g ζ =
  ζ ^ a) : ∃ g ∈ S, (cyclotomicGp g).1 = a
```

## `exists_inertia_cyclotomicGp_eq`

> Every natural number a prime to p is the value of the cyclotomic character at some element
> of the inertia group of G_p; that is, ℚ_p(μ_{p^∞}) is totally ramified.

**Lemma**

For any parameter of type $\mathord{\text{p.Coprime}}\left(a\right)$ $c$, There exists parameter $g$ such that $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right)$ and $\mathord{\text{cyclotomicGp}}\left(g\right).1$ equals $a$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{p.Coprime}}\left(a\right), \\
\exists\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right) \land \mathord{\text{cyclotomicGp}}\left(g\right).1 = a
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma exists_inertia_cyclotomicGp_eq (c : p.Coprime a) : ∃ g ∈ inertiaGroup _ (intQpBar p),
  (cyclotomicGp g).1 = a
```

## Lean context

```lean
variable {p} [ThePrime p] (a : ℕ)
```
