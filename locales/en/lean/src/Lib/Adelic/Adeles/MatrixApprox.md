# Mathematical notes on `MatrixApprox.lean`

Source file `src/Lib/Adelic/Adeles/MatrixApprox.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
> (known result; see Lib.Adelic.Adeles.OneSidedPoisson).
> 
> This file: Additive strong approximation omitting finite places; density at infinite places.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Infinite}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$.

$$
\mathord{\text{Infinite}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)
$$

**Lean declaration (line 12)**

```lean
instance : Infinite (FinPlace E)
```

## `idemAdele`

> The idempotent adele with component 1 at the finite places in S, and 0 at the other finite
> places and at all infinite places.

**Abbreviation**

Given parameter $S$, define $\mathord{\text{idemAdele}}\left(S\right)$ as $\left(\left(0, \mathord{\text{idem}}\left(S\right)\right) : \mathord{\text{𝔸}}\left(E\right)\right)$.

$$
\mathord{\text{idemAdele}}\left(S\right) = \left(\left(0, \mathord{\text{idem}}\left(S\right)\right) : \mathord{\text{𝔸}}\left(E\right)\right)
$$

**Lean declaration (line 17)**

```lean
noncomputable abbrev idemAdele S := ((0, idem S) : 𝔸 E)
```

## `strong_approximation`

> Strong approximation: for a nonempty set S of finite places, the sums of an element of E and an
> adele vanishing at infinity and at the finite places outside S are dense in the adeles.
> 
> Known result: strong approximation.

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{S.Nonempty}}$ $h$, parameter $x$, $x$ belongs to $\mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.coprod}}, \mathord{\text{.mul}}\left(\mathord{\text{idemAdele}}\left(S\right)\right)\right).\mathord{\text{range.topologicalClosure}}$.

$$
\begin{gathered}
\forall\, S,\; h : \mathord{\text{S.Nonempty}},\; x, \\
x \in \mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.coprod}}, \mathord{\text{.mul}}\left(\mathord{\text{idemAdele}}\left(S\right)\right)\right).\mathord{\text{range.topologicalClosure}}
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma strong_approximation {S} (h : S.Nonempty) x : x ∈ (toAdele (E := E).toAddMonoidHom.coprod
  (.mul (idemAdele S))).range.topologicalClosure
```

## `denseRange_Φ`

**Lemma**

$\mathord{\text{DenseRange}}\left(\left(\mathord{\text{.pi}}\left(\Phi\right) : E \mathbin{\text{→+*}} \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\left(\mathord{\text{.pi}}\left(\Phi\right) : E \mathbin{\text{→+*}} \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 35)**

```lean
lemma denseRange_Φ : DenseRange (.pi Φ : E →+* _)
```

## `denseRange_rat_matrix_add`

> Strong approximation for matrices: for a nonempty set S of finite places and x in GL_n(𝔸),
> the matrices x⁻¹A + B, with A rational and B adelic, supported on S, are dense in the n × m
> adelic matrices.

**Lemma**

For any type $E$, $m$, $n$, parameter $S$, parameter of type $\mathord{\text{S.Nonempty}}$ $h$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸}}\left(E\right)\right)$ $x$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $n$ is a finite type, $\mathord{\text{DenseRange}}\left(p : \mathord{\text{Matrix}}\left(n, m, E\right) \times \mathord{\text{\_}} \mapsto x^{-1}.1 \cdot \mathord{\text{p.1.map}}\left(\mathord{\text{toAdele}}\right) + \mathord{\text{idemAdele}}\left(\left(E := E\right), S\right) \cdot \mathord{\text{p.2}}\right)$ holds.

$$
\begin{gathered}
\forall\, E, m, n : \mathord{\text{Type*}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; S,\; h : \mathord{\text{S.Nonempty}},\; x : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸}}\left(E\right)\right), \\
\mathord{\text{DenseRange}}\left(p : \mathord{\text{Matrix}}\left(n, m, E\right) \times \mathord{\text{\_}} \mapsto x^{-1}.1 \cdot \mathord{\text{p.1.map}}\left(\mathord{\text{toAdele}}\right) + \mathord{\text{idemAdele}}\left(\left(E := E\right), S\right) \cdot \mathord{\text{p.2}}\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma denseRange_rat_matrix_add {E m n : Type*} [Field E] [CMType E] [Fintype n] {S} (h :
  S.Nonempty) (x : GL n (𝔸 E)) : DenseRange fun p : Matrix n m E × _ ↦ x⁻¹.1 * p.1.map toAdele +
  idemAdele (E := E) S • p.2
```

## Lean context

```lean
open Set QuotientAddGroup Rat MeasureTheory IsDualFamily

variable {E} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [PlaceEmbedding E]
```
