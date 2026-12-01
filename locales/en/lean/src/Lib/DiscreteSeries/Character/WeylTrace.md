# Mathematical notes on `WeylTrace.lean`

Source file `src/Lib/DiscreteSeries/Character/WeylTrace.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Weyl character and dimension formulas for U(n) and products of unitary groups (known
> result; see Lib.DiscreteSeries.Character.KTypeMultiplicity).
> 
> This file: Weyl character formula at regular semisimple elements of products of GL_n.

## `det_zpow_add`

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(a\right) \to \mathbb{C}$ $r$, parameter of type $\mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(a\right), \mathbb{C}\right)$ $g$, parameter of type $\forall\, i,\quad \mathord{\text{g.1.charpoly.IsRoot}}\left(r\left(i\right)\right)$ $h$, parameter $d$, parameter of type $\mathord{\text{\_}} \to \mathbb{Z}$ $k$, $\mathord{\text{Matrix.of}}\left(i, j \mapsto r\left(i\right)^{d + k\left(j\right)}\right).\mathord{\text{det}}$ equals $\mathord{\text{Finset.univ.prod}}\left(r\right)^{d} \cdot \left(\mathord{\text{Matrix.of}}\left(\left(r\left(\mathord{\cdot}\right)^{k\left(\mathord{\cdot}\right)}\right)\right)\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, r : \mathord{\text{Fin}}\left(a\right) \to \mathbb{C},\; g : \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(a\right), \mathbb{C}\right),\; h : \forall\, i,\quad \mathord{\text{g.1.charpoly.IsRoot}}\left(r\left(i\right)\right),\; d,\; k : \mathord{\text{\_}} \to \mathbb{Z}, \\
\mathord{\text{Matrix.of}}\left(i, j \mapsto r\left(i\right)^{d + k\left(j\right)}\right).\mathord{\text{det}} = \mathord{\text{Finset.univ.prod}}\left(r\right)^{d} \cdot \left(\mathord{\text{Matrix.of}}\left(\left(r\left(\mathord{\cdot}\right)^{k\left(\mathord{\cdot}\right)}\right)\right)\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma det_zpow_add {r : Fin a → ℂ} {g : GL (Fin a) ℂ} (h : ∀ i, g.1.charpoly.IsRoot (r i)) d
    (k : _ → ℤ) : (Matrix.of fun i j ↦ r i ^ (d + k j)).det = Finset.univ.prod r ^ d * (Matrix.of
  (r · ^ k ·)).det
```

## `trace_weylRep`

> Weyl's character formula: if each g_v in GL_a(ℂ) has distinct eigenvalues x_{v,i}, the trace
> of `weylRep` κ e at g times ∏_v det(x_{v,i}^j) equals ∏_v det(x_{v,i}^(e_v + λ_{v,a−1−j} +
> j)), with 0 ≤ i, j < a and λ the weight `diagramWeight` of κ.
> 
> Known result: Weyl character and dimension formulas for U(n) and products of unitary groups.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 23)**

```lean
lemma trace_weylRep κ e {g : ι → GL (Fin a) ℂ} {x : ι → Fin a ↪ ℂ}
    (hg : ∀ v i, (g v).1.charpoly.IsRoot
    (x v i)) : (weylRep κ e g).trace * ∏ v, (Matrix.vandermonde (x v)).det = ∏ v, Matrix.det
    (.of fun i j : Fin a ↦ x v i ^ (e v + ↑(diagramWeight (rankAt (Fin a)) κ (v, j.rev) + j))) := by
  choose h hh using (isConj_diagonal_of_isRoot_charpoly <| hg ·)
  rw [← mul_inv_cancel_right g h, map_mul, Matrix.trace_mul_comm, ← map_mul]
  simpa [weylRep, ← (hh _).eq, mul_assoc, Units.smul_def, det_zpow_add (hg _)] using .inl
    (weyl_character 1 _)
```

## Lean context

```lean
variable {a} {ι : Type} [Fintype ι]
```
