# Mathematical notes on `TangentNakayama.lean`

Source file `src/Lib/General/Algebra/TangentNakayama.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).

## `exists_mem_colon_of_tangent`

> Nakayama in tangent form: let x : S → V be a section of a finite type V-algebra, φ : V → k a
> field point, I ⊆ ker x. If every k[ε]-point over φ lifting φ∘x that kills I kills ker x,
> some b with b·ker x ⊆ I has φ(x(b)) ≠ 0.

**Lemma**

For any parameter $V$, $S$, $k$, parameter of type $S \mathbin{\text{→ₐ}_{V}} V$ $x$, parameter $o$, parameter $I$, assuming $V$ is a commutative ring and $S$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(V, S\right)$ is available and an instance of $\mathord{\text{FiniteType}}\left(V, S\right)$ is available and $k$ is a field and an instance of $\mathord{\text{Algebra}}\left(V, k\right)$ is available and $\mathord{\text{ofId}}\left(V, k\right).\mathord{\text{comp}}\left(x\right)$ equals $o$ (denoted by $e$) and $I$ is less than or equal to $\mathord{\text{ker}}\left(x\right)$ (denoted by $\mathord{\text{hI}}$) and For any parameter of type $S \mathbin{\text{→ₐ}_{V}} k\left[\varepsilon\right]$ $w$, if (For any parameter $s$, $w\left(s\right).\mathord{\text{fst}}$ equals $o\left(s\right)$) and $I$ is less than or equal to $\mathord{\text{ker}}\left(w\right)$, then For any parameter $s$, $w\left(s\right).\mathord{\text{snd}}$ equals $0$ (denoted by $h$), There exists parameter $b$ such that $b$ belongs to $\mathord{\text{I.colon}}\left(\mathord{\text{ker}}\left(x\right)\right)$ and $o\left(b\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, V, S, k,\; \left[\mathord{\text{CommRing}}\left(V\right)\right],\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; \left[\mathord{\text{Algebra}}\left(V, S\right)\right],\; \left[\mathord{\text{FiniteType}}\left(V, S\right)\right],\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{Algebra}}\left(V, k\right)\right],\; x : S \mathbin{\text{→ₐ}_{V}} V,\; o,\; e : \mathord{\text{ofId}}\left(V, k\right).\mathord{\text{comp}}\left(x\right) = o,\; I,\; \mathord{\text{hI}} : I \le \mathord{\text{ker}}\left(x\right),\; h : \forall\, w : S \mathbin{\text{→ₐ}_{V}} k\left[\varepsilon\right],\quad \left(\forall\, s,\quad w\left(s\right).\mathord{\text{fst}} = o\left(s\right)\right) \Longrightarrow I \le \mathord{\text{ker}}\left(w\right) \Longrightarrow \left(\forall\, s,\quad w\left(s\right).\mathord{\text{snd}} = 0\right), \\
\exists\, b,\quad b \in \mathord{\text{I.colon}}\left(\mathord{\text{ker}}\left(x\right)\right) \land o\left(b\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
lemma exists_mem_colon_of_tangent {V S k} [CommRing V] [CommRing S] [Algebra V S] [FiniteType V S]
    [Field k] [Algebra V k] {x : S →ₐ[V] V} {o} (e : (ofId V k).comp x = o) {I}
    (hI : I ≤ ker x) (h : ∀ w : S →ₐ[V] k[ε], (∀ s, (w s).fst = o s) → I ≤ ker w →
    ∀ s, (w s).snd = 0) : ∃ b ∈ I.colon (ker x), o b ≠ 0
```

## Lean context

```lean
open DualNumber Module RingHom Algebra FinitePresentation Ideal Quotient TrivSqZeroExt
```
