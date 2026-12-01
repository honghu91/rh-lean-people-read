# Mathematical notes on `HeckePolyEval.lean`

Source file `src/Lib/Adelic/CuspForms/HeckePolyEval.lean`

Declarations identified: 1.

> Set-up used by: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular
> forms.
> 
> This file: Two normalisations of the Hecke polynomial are reciprocal to each other.

## `eval_heckePoly`

**Lemma**

For any parameter $E$, $n$, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, parameter $t$, parameter $x$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and $n$ is a finite type and $x$ does not equal $0$ (denoted by $h$), $\mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{Fintype.card}}\left(n\right), t\right).\mathord{\text{eval}}\left(x\right)$ equals $x^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \mathord{\text{heckePolyEval}}\left(n, w, t, x^{-1}\right)$.

$$
\begin{gathered}
\forall\, E, n,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; w : \mathord{\text{FinPlace}}\left(E\right),\; t,\; x,\; h : x \ne 0, \\
\mathord{\text{heckePoly}}\left(\mathord{\text{w.q}}, \mathord{\text{Fintype.card}}\left(n\right), t\right).\mathord{\text{eval}}\left(x\right) = x^{\mathord{\text{Fintype.card}}\left(n\right)} \cdot \mathord{\text{heckePolyEval}}\left(n, w, t, x^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 8)**

```lean
lemma eval_heckePoly {E n} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) t {x} (h :
  x ≠ 0) : (heckePoly w.q (Fintype.card n) t).eval x = x ^ Fintype.card n * heckePolyEval n w t
  x⁻¹
```
