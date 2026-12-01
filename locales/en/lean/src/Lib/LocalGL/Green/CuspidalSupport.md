# Mathematical notes on `CuspidalSupport.lean`

Source file `src/Lib/LocalGL/Green/CuspidalSupport.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Cuspidal class functions vanish unless the characteristic polynomial is a prime power.

## `charpoly_eq_pow_of_isNilpotent`

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Irreducible}}\left(P\right)$ $\mathord{\text{hP}}$, parameter of type $\mathord{\text{Monic}}\left(P\right)$ $\mathord{\text{hm}}$, parameter of type $\mathord{\text{IsNilpotent}}\left(\mathord{\text{aeval}}\left(g, P\right)\right)$ $h$, $\mathord{\text{charpoly}}\left(g\right)$ equals $P^{\frac{\mathord{\text{finrank}}\left(k, V\right)}{\mathord{\text{P.natDegree}}}}$.

$$
\begin{gathered}
\forall\, P,\; \mathord{\text{hP}} : \mathord{\text{Irreducible}}\left(P\right),\; \mathord{\text{hm}} : \mathord{\text{Monic}}\left(P\right),\; h : \mathord{\text{IsNilpotent}}\left(\mathord{\text{aeval}}\left(g, P\right)\right), \\
\mathord{\text{charpoly}}\left(g\right) = P^{\frac{\mathord{\text{finrank}}\left(k, V\right)}{\mathord{\text{P.natDegree}}}}
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma charpoly_eq_pow_of_isNilpotent {P} (hP : Irreducible P) (hm : Monic P) (h :
  IsNilpotent (aeval g P)) : charpoly g = P ^ (finrank k V / P.natDegree)
```

## `Hall.IsCuspidal.exists_charpoly_eq_pow`

> Over a finite field k, if F is cuspidal (`Hall.IsCuspidal`) and does not vanish at the class
> of an endomorphism g, then the characteristic polynomial of g is a power of an irreducible
> polynomial.

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{IsCuspidal}}\left(F\right)$ $h$, assuming $F\left(\mathord{\text{simClassOf}}\left(g\right)\right)$ does not equal $0$ (denoted by $\mathord{\text{hF}}$), There exists parameter $P$, $j$ such that $\mathord{\text{Irreducible}}\left(P\right)$ holds and $\mathord{\text{charpoly}}\left(g\right)$ equals $P^{j}$.

$$
\begin{gathered}
\forall\, F,\; h : \mathord{\text{IsCuspidal}}\left(F\right),\; \mathord{\text{hF}} : F\left(\mathord{\text{simClassOf}}\left(g\right)\right) \ne 0, \\
\exists\, P, j,\quad \mathord{\text{Irreducible}}\left(P\right) \land \mathord{\text{charpoly}}\left(g\right) = P^{j}
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma Hall.IsCuspidal.exists_charpoly_eq_pow {F} (h : IsCuspidal F) (hF : F (simClassOf g) ≠ 0) :
  ∃ P j, Irreducible P ∧ charpoly g =
  P ^ j
```

## `greenCuspidal_congr`

**Lemma**

For any parameter $K$, parameter $\eta$, $\mathord{\text{η'}}$, parameter $a$, assuming $K$ is a field and an instance of $\mathord{\text{Algebra}}\left(k, K\right)$ is available and For any parameter $z$, if ($\mathord{\text{g.charpoly.aroots}}\left(K\right)$ equals $\mathord{\text{.map}}\left(\left(z^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right), \mathord{\text{.range}}\left(\mathord{\text{finrank}}\left(k, V\right)\right)\right)$ and $z^{\mathord{\text{.card}}\left(k\right)^{\mathord{\text{finrank}}\left(k, V\right)}}$ equals $z$), then $a \cdot \eta\left(z\right)$ equals $\mathord{\text{η'}}\left(z\right)$ (denoted by $h$), $\mathord{\text{greenCuspidal}}\left(k, \mathord{\text{η'}}, \mathord{\text{simClassOf}}\left(g\right)\right)$ equals $a \cdot \mathord{\text{greenCuspidal}}\left(k, \eta, \mathord{\text{simClassOf}}\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, K\right)\right],\; \eta, \mathord{\text{η'}},\; a,\; h : \forall\, z,\quad \mathord{\text{g.charpoly.aroots}}\left(K\right) = \mathord{\text{.map}}\left(\left(z^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right), \mathord{\text{.range}}\left(\mathord{\text{finrank}}\left(k, V\right)\right)\right) \land z^{\mathord{\text{.card}}\left(k\right)^{\mathord{\text{finrank}}\left(k, V\right)}} = z \Longrightarrow a \cdot \eta\left(z\right) = \mathord{\text{η'}}\left(z\right), \\
\mathord{\text{greenCuspidal}}\left(k, \mathord{\text{η'}}, \mathord{\text{simClassOf}}\left(g\right)\right) = a \cdot \mathord{\text{greenCuspidal}}\left(k, \eta, \mathord{\text{simClassOf}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma greenCuspidal_congr {K} [Field K] [Algebra k K] η η' {a} (h : ∀ z, g.charpoly.aroots K =
  .map (z ^ .card k ^ ·) (.range (finrank k V)) ∧ z ^ .card k ^ finrank k V = z → a * η z = η' z) :
  greenCuspidal k η' (simClassOf g) = a * greenCuspidal k η (simClassOf g)
```

## Lean context

```lean
open Hall LinearMap Module Polynomial StableSubspace Submodule

variable {k V} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] {g : End k V}

omit [Finite k] in
```
