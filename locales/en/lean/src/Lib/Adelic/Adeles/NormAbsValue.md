# Mathematical notes on `NormAbsValue.lean`

Source file `src/Lib/Adelic/Adeles/NormAbsValue.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: The adelic norm preserves the modulus; valuation of the local norm.

## `finIdeleAbs_adeleNorm`

> For number fields L/K, the norm preserves the module of finite ideles: |N_{L/K}(y)| = |y|
> for every finite idele y of L.

**Lemma**

For any parameter $y$, $\mathord{\text{finIdeleAbs}}\left(\mathord{\text{.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), y\right)\right)$ equals $\mathord{\text{finIdeleAbs}}\left(y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{finIdeleAbs}}\left(\mathord{\text{.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), y\right)\right) = \mathord{\text{finIdeleAbs}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma finIdeleAbs_adeleNorm y : finIdeleAbs (.map (adeleNorm K L) y) = finIdeleAbs y
```

## `norm_localNorm`

**Lemma**

For any parameter $y$, $\left\lVert \mathord{\text{localNorm}}\left(K, w, y\right).1 \right\rVert$ equals $\left\lVert \mathord{\text{y.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, y, \\
\left\lVert \mathord{\text{localNorm}}\left(K, w, y\right).1 \right\rVert = \left\lVert \mathord{\text{y.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma norm_localNorm y : ‖(localNorm K w y).1‖ = ‖y.1‖
```

## `v_localNorm`

**Lemma**

For any parameter $f$, parameter $y$, assuming $\mathord{\text{w.below}}\left(K\right).q^{f}$ equals $\mathord{\text{w.q}}$ (denoted by $\mathord{\text{hf}}$), $v\left(\mathord{\text{localNorm}}\left(K, w, y\right).1\right)$ equals $v\left(\mathord{\text{y.1}}\right)^{f}$.

$$
\begin{gathered}
\forall\, f,\; \mathord{\text{hf}} : \mathord{\text{w.below}}\left(K\right).q^{f} = \mathord{\text{w.q}},\; y, \\
v\left(\mathord{\text{localNorm}}\left(K, w, y\right).1\right) = v\left(\mathord{\text{y.1}}\right)^{f}
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma v_localNorm {f} (hf : (w.below K).q ^ f = w.q) y : v (localNorm K w y).1 = v y.1 ^ f
```

## Lean context

```lean
open NumberField WithZeroMulInt FinitePlace Algebra Valued HeightOneSpectrum

variable {K L} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {w : FinPlace L}
```
