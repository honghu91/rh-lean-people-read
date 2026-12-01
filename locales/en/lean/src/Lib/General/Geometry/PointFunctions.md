# Mathematical notes on `PointFunctions.lean`

Source file `src/Lib/General/Geometry/PointFunctions.lean`

Declarations identified: 27.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Regular functions via functor of points: evaluation, gluing, fpqc descent of
> functions.

## `LandsIn.mono`

**Lemma**

For any parameter $t$, $V$, if $\mathord{@}\mathord{\text{LandsIn}}\left(X, Y, t, U\right)$ holds and $U$ is less than or equal to $V$, then $\mathord{\text{LandsIn}}\left(t, V\right)$ holds.

$$
\begin{gathered}
\forall\, t, V, \\
\mathord{@}\mathord{\text{LandsIn}}\left(X, Y, t, U\right)\;\Longrightarrow \\
U \le V\;\Longrightarrow \\
\mathord{\text{LandsIn}}\left(t, V\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma LandsIn.mono {t V} : @LandsIn X Y t U → U ≤ V → LandsIn t V
```

## `landsIn_iff_mem`

**Lemma**

$\mathord{\text{LandsIn}}\left(z, U\right)$ holds if and only if $z\left(\mathord{\text{closedPoint}}\left(B\right)\right)$ belongs to $U$.

$$
\mathord{\text{LandsIn}}\left(z, U\right) \iff z\left(\mathord{\text{closedPoint}}\left(B\right)\right) \in U
$$

**Lean declaration (line 17)**

```lean
lemma landsIn_iff_mem : LandsIn z U ↔ z (closedPoint B) ∈ U
```

## `LineBundle.exists_landsIn`

**Lemma**

For any parameter $t$, There exists parameter $i$ such that $\mathord{@}\mathord{\text{LandsIn}}\left(Y, \mathord{\text{Spec}}\left(B\right), t, \mathord{\text{M.opens}}\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, t, \\
\exists\, i,\quad \mathord{@}\mathord{\text{LandsIn}}\left(Y, \mathord{\text{Spec}}\left(B\right), t, \mathord{\text{M.opens}}\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma LineBundle.exists_landsIn t : ∃ i,
  @LandsIn Y (Spec B) t (M.opens i)
```

## `landsIn_fromSpec`

**Lemma**

For any parameter $t$, $\mathord{@}\mathord{\text{LandsIn}}\left(X, Y, t \gg \mathord{\text{hU.fromSpec}}, U\right)$ holds.

$$
\begin{gathered}
\forall\, t, \\
\mathord{@}\mathord{\text{LandsIn}}\left(X, Y, t \gg \mathord{\text{hU.fromSpec}}, U\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma landsIn_fromSpec t : @LandsIn X Y (t ≫ hU.fromSpec) U
```

## `landsIn_opensRange`

**Lemma**

For any parameter $R$, $c$, assuming an instance of $\mathord{@}\mathord{\text{IsOpenImmersion}}\left(\mathord{\text{Spec}}\left(R\right), X, c\right)$ is available, $\mathord{\text{LandsIn}}\left(t, \mathord{\text{c.opensRange}}\right)$ holds if and only if (There exists parameter $\varphi$ such that $\mathord{\text{map}}\left(\varphi\right) \gg c$ equals $t$).

$$
\begin{gathered}
\forall\, R, c,\; \left[\mathord{@}\mathord{\text{IsOpenImmersion}}\left(\mathord{\text{Spec}}\left(R\right), X, c\right)\right], \\
\mathord{\text{LandsIn}}\left(t, \mathord{\text{c.opensRange}}\right) \iff \left(\exists\, \varphi,\quad \mathord{\text{map}}\left(\varphi\right) \gg c = t\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma landsIn_opensRange {R c} [@IsOpenImmersion (Spec R) X c] : LandsIn t c.opensRange ↔ ∃ φ,
  map φ ≫ c = t
```

## `landsIn_comp_incl`

**Lemma**

For any parameter $t$, $\mathord{@}\mathord{\text{LandsIn}}\left(X, Y, t \gg \mathord{\text{U.ι}}, U\right)$ holds.

$$
\begin{gathered}
\forall\, t, \\
\mathord{@}\mathord{\text{LandsIn}}\left(X, Y, t \gg \mathord{\text{U.ι}}, U\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma landsIn_comp_incl {t} : @LandsIn X Y (t ≫ U.ι) U
```

## `landsIn_iInf`

**Lemma**

assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available, $\mathord{\text{LandsIn}}\left(p, \mathord{\text{iInf}}\left(V\right)\right)$ holds if and only if (For any parameter $a$, $\mathord{\text{LandsIn}}\left(p, V\left(a\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right], \\
\mathord{\text{LandsIn}}\left(p, \mathord{\text{iInf}}\left(V\right)\right) \iff \left(\forall\, a,\quad \mathord{\text{LandsIn}}\left(p, V\left(a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma landsIn_iInf [Finite κ] : LandsIn p (iInf V) ↔ ∀ a,
  LandsIn p (V a)
```

## `hom_ext_of_cover`

**Lemma**

For any parameter of type $Y \longrightarrow X$ $f$, $g$, assuming For any parameter $i$, $A$, $t$, if $\mathord{@}\mathord{\text{LandsIn}}\left(Y, \mathord{\text{Spec}}\left(A\right), t, \mathord{\text{M.opens}}\left(i\right)\right)$ holds, then $t \gg f$ equals $t \gg g$ (denoted by $h$), $f$ equals $g$.

$$
\begin{gathered}
\forall\, f, g : Y \longrightarrow X,\; h : \forall\, i, A, t,\quad \mathord{@}\mathord{\text{LandsIn}}\left(Y, \mathord{\text{Spec}}\left(A\right), t, \mathord{\text{M.opens}}\left(i\right)\right) \Longrightarrow t \gg f = t \gg g, \\
f = g
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma hom_ext_of_cover {f g : Y ⟶ X} (h : ∀ i A t, @LandsIn Y (Spec A) t (M.opens i) → t ≫ f =
  t ≫ g) : f = g
```

## `exists_hom_of_cover`

> Gluing: let U_i be the cover of a line bundle M on Y, and F_i(t): Spec A → X be given for
> each t: Spec A → Y landing in U_i, compatibly with ring maps and change of i. Then some f: Y
> → X has f∘t = F_i(t) always.

**Lemma**

For any parameter of type $\forall\, i, \mathord{\text{\_}}, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(i\right)\right) \Longrightarrow \left(\mathord{\text{\_}} \longrightarrow X\right)$ $F$, assuming For any parameter $i$, $j$, $A$, $B$, $\varphi$, $t$, $\mathord{\text{hi}}$, $\mathord{\text{hj}}$, $F\left(j, B, \mathord{@}\mathord{\text{map}}\left(A, B, \varphi\right) \gg t, \mathord{\text{hj}}\right)$ equals $\mathord{\text{map}}\left(\varphi\right) \gg F\left(i, A, t, \mathord{\text{hi}}\right)$ (denoted by $h$), There exists parameter $f$ such that For any parameter $i$, $A$, $t$, $\mathord{\text{hi}}$, $t \gg f$ equals $F\left(i, A, t, \mathord{\text{hi}}\right)$.

$$
\begin{gathered}
\forall\, F : \forall\, i, \mathord{\text{\_}}, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(i\right)\right) \Longrightarrow \left(\mathord{\text{\_}} \longrightarrow X\right),\; h : \forall\, i, j, A, B, \varphi, t, \mathord{\text{hi}}, \mathord{\text{hj}},\quad F\left(j, B, \mathord{@}\mathord{\text{map}}\left(A, B, \varphi\right) \gg t, \mathord{\text{hj}}\right) = \mathord{\text{map}}\left(\varphi\right) \gg F\left(i, A, t, \mathord{\text{hi}}\right), \\
\exists\, f,\quad \forall\, i, A, t, \mathord{\text{hi}},\quad t \gg f = F\left(i, A, t, \mathord{\text{hi}}\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma exists_hom_of_cover (F : ∀ i _ t, LandsIn t (M.opens i) → (_ ⟶ X)) (h : ∀ i j A B φ t hi hj,
  F j B (@map A B φ ≫ t) hj = map φ ≫ F i A t hi) : ∃ f, ∀ i A t hi, t ≫ f = F i A t hi
```

## `le_of_cover`

**Lemma**

For any parameter $U$, $W$, parameter of type $\forall\, i, A, t,\quad \mathord{@}\mathord{\text{LandsIn}}\left(Y, \mathord{\text{Spec}}\left(A\right), t, \mathord{\text{M.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, U\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, W\right)$ $h$, $U$ is less than or equal to $W$.

$$
\begin{gathered}
\forall\, U, W,\; h : \forall\, i, A, t,\quad \mathord{@}\mathord{\text{LandsIn}}\left(Y, \mathord{\text{Spec}}\left(A\right), t, \mathord{\text{M.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, U\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, W\right), \\
U \le W
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma le_of_cover {U W} (h : ∀ i A t, @LandsIn Y (Spec A) t (M.opens i) → LandsIn t U →
  LandsIn t W) : U ≤ W
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{EffectiveEpi}}\left(p\right)$ is available, an instance of $\mathord{\text{QuasiCompact}}\left(p\right)$ is available, provide an instance of $\mathord{\text{IsSchemeTheoreticallyDominant}}\left(p\right)$.

$$
\mathord{\text{IsSchemeTheoreticallyDominant}}\left(p\right)
$$

**Lean declaration (line 52)**

```lean
instance [EffectiveEpi p] [QuasiCompact p] : IsSchemeTheoreticallyDominant p
```

## `ofSection_eq`

**Lemma**

For any parameter $h$, $s$, $\mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t\right)$ equals $\mathord{\text{evalSection}}\left(t, h, s\right)$.

$$
\begin{gathered}
\forall\, h, s, \\
\mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t\right) = \mathord{\text{evalSection}}\left(t, h, s\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma ofSection_eq h s : @ofSection X U s A t = evalSection t h s
```

## `ofSection_appLE`

**Lemma**

For any parameter $W$, parameter $e$, $s$, parameter of type $\mathord{\text{LandsIn}}\left(x, W\right)$ $h$, $\mathord{\text{ofSection}}\left(\mathord{\text{p.appLE}}\left(U, W, e, s\right), A, x\right)$ equals $\mathord{\text{ofSection}}\left(s, A, x \gg p\right)$.

$$
\begin{gathered}
\forall\, W,\; e, s,\; h : \mathord{\text{LandsIn}}\left(x, W\right), \\
\mathord{\text{ofSection}}\left(\mathord{\text{p.appLE}}\left(U, W, e, s\right), A, x\right) = \mathord{\text{ofSection}}\left(s, A, x \gg p\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma ofSection_appLE {W} e s (h : LandsIn x W) : ofSection (p.appLE U W e s) A x = ofSection s A (x
  ≫ p)
```

## `isRegularOn_ofSection`

**Lemma**

$\mathord{\text{ofSection}}\left(s\right).\mathord{\text{IsRegularOn}}\left(U\right)$ holds.

$$
\mathord{\text{ofSection}}\left(s\right).\mathord{\text{IsRegularOn}}\left(U\right)
$$

**Lean declaration (line 62)**

```lean
lemma isRegularOn_ofSection : (ofSection s).IsRegularOn U
```

## `ofSection_map`

**Lemma**

For any parameter $V$, parameter $i$, if $\mathord{\text{LandsIn}}\left(t, V\right)$ holds, then $\mathord{@}\mathord{\text{ofSection}}\left(X, V, \mathord{\text{X.presheaf.map}}\left(i, s\right), A, t\right)$ equals $\mathord{\text{ofSection}}\left(s, A, t\right)$.

$$
\begin{gathered}
\forall\, V,\; i, \\
\mathord{\text{LandsIn}}\left(t, V\right)\;\Longrightarrow \\
\mathord{@}\mathord{\text{ofSection}}\left(X, V, \mathord{\text{X.presheaf.map}}\left(i, s\right), A, t\right) = \mathord{\text{ofSection}}\left(s, A, t\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma ofSection_map {V} i : LandsIn t V → @ofSection X V (X.presheaf.map i s) A t =
  ofSection s A t
```

## `landsIn_fromSpecStalk`

**Lemma**

if $x$ belongs to $U$, then $\mathord{\text{LandsIn}}\left(\mathord{\text{X.fromSpecStalk}}\left(x\right), U\right)$ holds.

$$
\begin{gathered}
x \in U\;\Longrightarrow \\
\mathord{\text{LandsIn}}\left(\mathord{\text{X.fromSpecStalk}}\left(x\right), U\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma landsIn_fromSpecStalk : x ∈ U → LandsIn (X.fromSpecStalk x) U
```

## `map_evalSection_fromSpec`

**Lemma**

For any parameter $h$, $\mathord{\text{map}}\left(\mathord{\text{evalSection}}\left(t, h\right)\right) \gg \mathord{\text{hU.fromSpec}}$ equals $t$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{map}}\left(\mathord{\text{evalSection}}\left(t, h\right)\right) \gg \mathord{\text{hU.fromSpec}} = t
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma map_evalSection_fromSpec h : map (evalSection t h) ≫ hU.fromSpec = t
```

## `ofSection_map_fromSpec`

**Lemma**

For any parameter $\varphi$, $\mathord{\text{ofSection}}\left(s, A, \mathord{\text{map}}\left(\varphi\right) \gg \mathord{\text{hU.fromSpec}}\right)$ equals $\varphi\left(s\right)$.

$$
\begin{gathered}
\forall\, \varphi, \\
\mathord{\text{ofSection}}\left(s, A, \mathord{\text{map}}\left(\varphi\right) \gg \mathord{\text{hU.fromSpec}}\right) = \varphi\left(s\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
@[simp] lemma ofSection_map_fromSpec φ : ofSection s A (map φ ≫ hU.fromSpec) = φ s
```

## `ofSection_fromSpecStalk`

**Lemma**

For any parameter $\mathord{\text{hx}}$, $s$, $\mathord{\text{ofSection}}\left(s, \mathord{\text{\_}}, \mathord{\text{X.fromSpecStalk}}\left(x\right)\right)$ equals $\mathord{\text{X.presheaf.germ}}\left(U, x, \mathord{\text{hx}}, s\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}}, s, \\
\mathord{\text{ofSection}}\left(s, \mathord{\text{\_}}, \mathord{\text{X.fromSpecStalk}}\left(x\right)\right) = \mathord{\text{X.presheaf.germ}}\left(U, x, \mathord{\text{hx}}, s\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma ofSection_fromSpecStalk hx s : ofSection s _ (X.fromSpecStalk x) =
  X.presheaf.germ U x hx s
```

## `landsIn_basicOpen`

**Lemma**

For any parameter of type $\mathord{\text{LandsIn}}\left(t, U\right)$ $h$, parameter $s$, $\mathord{\text{LandsIn}}\left(t, \mathord{\text{X.basicOpen}}\left(s\right)\right)$ holds if and only if $\mathord{\text{IsUnit}}\left(\mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{LandsIn}}\left(t, U\right),\; s, \\
\mathord{\text{LandsIn}}\left(t, \mathord{\text{X.basicOpen}}\left(s\right)\right) \iff \mathord{\text{IsUnit}}\left(\mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma landsIn_basicOpen (h : LandsIn t U) s : LandsIn t (X.basicOpen s) ↔
  IsUnit (@ofSection X U s A t)
```

## `ofSection_appTop`

**Lemma**

For any parameter $c$, $A$, $t$, $\mathord{\text{ofSection}}\left(\mathord{\text{p.appTop}}\left(c\right), A, t\right)$ equals $\mathord{\text{ofSection}}\left(c, A, t \gg p\right)$.

$$
\begin{gathered}
\forall\, c, A, t, \\
\mathord{\text{ofSection}}\left(\mathord{\text{p.appTop}}\left(c\right), A, t\right) = \mathord{\text{ofSection}}\left(c, A, t \gg p\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma ofSection_appTop c A t : ofSection (p.appTop c) A t = ofSection c A (t ≫ p)
```

## `exists_ofSection_glue`

> Descent of functions: for p: Y → X flat, surjective, quasi-compact and V_a the cover of M on
> Y, regular f_a on p⁻¹U ∩ V_a agreeing at points with the same image in X are pull-backs of
> one section over U.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $f$, parameter of type $\forall\, a,\quad \mathord{\text{IsRegularOn}}\left(f\left(a\right), p^{-1}\left(\mathord{\text{ᵁ}}, U\right) \sqcap \mathord{\text{M.opens}}\left(a\right)\right)$ $\mathord{\text{hf}}$, assuming an instance of $\mathord{\text{Flat}}\left(p\right)$ is available and an instance of $\mathord{\text{Surjective}}\left(p\right)$ is available and an instance of $\mathord{\text{QuasiCompact}}\left(p\right)$ is available and For any parameter $a$, $b$, $A$, $t$, $s$, if $t \gg p$ equals $s \gg p$ and $\mathord{\text{LandsIn}}\left(t \gg p, U\right)$ holds and $\mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right)$ holds and $\mathord{\text{LandsIn}}\left(s, \mathord{\text{M.opens}}\left(b\right)\right)$ holds, then $f\left(a, A, t\right)$ equals $f\left(b, A, s\right)$ (denoted by $h$), There exists parameter $s$ such that For any parameter $a$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t \gg p, U\right)$ holds and $\mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right)$ holds, then $\mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t \gg p\right)$ equals $f\left(a, A, t\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Flat}}\left(p\right)\right],\; \left[\mathord{\text{Surjective}}\left(p\right)\right],\; \left[\mathord{\text{QuasiCompact}}\left(p\right)\right],\; f : \mathord{\text{\_}} \to \mathord{\text{\_}},\; \mathord{\text{hf}} : \forall\, a,\quad \mathord{\text{IsRegularOn}}\left(f\left(a\right), p^{-1}\left(\mathord{\text{ᵁ}}, U\right) \sqcap \mathord{\text{M.opens}}\left(a\right)\right),\; h : \forall\, a, b, A, t, s,\quad t \gg p = s \gg p \Longrightarrow \mathord{\text{LandsIn}}\left(t \gg p, U\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(s, \mathord{\text{M.opens}}\left(b\right)\right) \Longrightarrow f\left(a, A, t\right) = f\left(b, A, s\right), \\
\exists\, s,\quad \forall\, a, A, t,\quad \mathord{\text{LandsIn}}\left(t \gg p, U\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right) \Longrightarrow \mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t \gg p\right) = f\left(a, A, t\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma exists_ofSection_glue [Flat p] [Surjective p] [QuasiCompact p] (f : _ → _) (hf : ∀ a,
  IsRegularOn (f a) (p ⁻¹ᵁ U ⊓ M.opens a)) (h : ∀ a b A t s, t ≫ p = s ≫ p → LandsIn (t ≫ p) U →
  LandsIn t (M.opens a) → LandsIn s (M.opens b) → f a A t = f b A s) : ∃ s, ∀ a A t, LandsIn (t ≫ p)
  U → LandsIn t (M.opens a) → @ofSection X U s A (t ≫ p) = f a A t
```

## `exists_ofSection`

**Lemma**

There exists parameter $s$ such that For any parameter $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, U\right)$ holds, then $\mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t\right)$ equals $f\left(A, t\right)$.

$$
\exists\, s,\quad \forall\, A, t,\quad \mathord{\text{LandsIn}}\left(t, U\right) \Longrightarrow \mathord{@}\mathord{\text{ofSection}}\left(X, U, s, A, t\right) = f\left(A, t\right)
$$

**Lean declaration (line 110)**

```lean
lemma exists_ofSection : ∃ s, ∀ A t, LandsIn t U → @ofSection X U s A t = f A t
```

## `pull`

**Lemma**

$\mathord{\text{f.pull}}\left(p\right).\mathord{\text{IsRegularOn}}\left(p^{-1}\left(\mathord{\text{ᵁ}}, U\right)\right)$ holds.

$$
\mathord{\text{f.pull}}\left(p\right).\mathord{\text{IsRegularOn}}\left(p^{-1}\left(\mathord{\text{ᵁ}}, U\right)\right)
$$

**Lean declaration (line 113)**

```lean
lemma pull : (f.pull p).IsRegularOn (p ⁻¹ᵁ U)
```

## `mono`

**Lemma**

For any parameter $V$, if $V$ is less than or equal to $U$, then $\mathord{\text{f.IsRegularOn}}\left(V\right)$ holds.

$$
\begin{gathered}
\forall\, V, \\
V \le U\;\Longrightarrow \\
\mathord{\text{f.IsRegularOn}}\left(V\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma mono {V} : V ≤ U → f.IsRegularOn V
```

## `mul`

**Lemma**

For any parameter $V$, if $\mathord{\text{g.IsRegularOn}}\left(V\right)$ holds, then $\left(f \cdot g\right).\mathord{\text{IsRegularOn}}\left(U \sqcap V\right)$ holds.

$$
\begin{gathered}
\forall\, V, \\
\mathord{\text{g.IsRegularOn}}\left(V\right)\;\Longrightarrow \\
\left(f \cdot g\right).\mathord{\text{IsRegularOn}}\left(U \sqcap V\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma mul {V} : g.IsRegularOn V → (f * g).IsRegularOn (U ⊓ V)
```

## `ext_of_dominant`

> Let p: Y → X be quasi-compact and scheme-theoretically dominant, V_a the cover of M on Y.
> Functions f, g regular on U agree on U if their pull-backs agree on each p⁻¹U ∩ V_a.

**Lemma**

For any parameter $A$, $t$, assuming an instance of $\mathord{\text{IsSchemeTheoreticallyDominant}}\left(p\right)$ is available and an instance of $\mathord{\text{QuasiCompact}}\left(p\right)$ is available and For any parameter $a$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t \gg p, U\right)$ holds and $\mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right)$ holds, then $f\left(A, t \gg p\right)$ equals $g\left(A, t \gg p\right)$ (denoted by $h$), if $\mathord{\text{LandsIn}}\left(t, U\right)$ holds, then $f\left(A, t\right)$ equals $g\left(A, t\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSchemeTheoreticallyDominant}}\left(p\right)\right],\; \left[\mathord{\text{QuasiCompact}}\left(p\right)\right],\; h : \forall\, a, A, t,\quad \mathord{\text{LandsIn}}\left(t \gg p, U\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right) \Longrightarrow f\left(A, t \gg p\right) = g\left(A, t \gg p\right),\; A, t, \\
\mathord{\text{LandsIn}}\left(t, U\right)\;\Longrightarrow \\
f\left(A, t\right) = g\left(A, t\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma ext_of_dominant [IsSchemeTheoreticallyDominant p] [QuasiCompact p] (h : ∀ a A t, LandsIn (t ≫
  p) U → LandsIn t (M.opens a) → f A (t ≫ p) = g A (t ≫ p)) A t : LandsIn t U → f A t = g A t
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry TopologicalSpace.Opens Scheme TopCat.Presheaf Hom Spec
  Limits.pullback EffectiveEpi Category IsLocalRing IsOpenImmersion

variable {X Y κ U A B x} {f g : PointFn X} {t : Spec A ⟶ X} {V : κ → X.Opens} (hU :
  IsAffineOpen U) (p : Y ⟶ X) (s : Γ(X, U)) (hf : f.IsRegularOn U) (hg : g.IsRegularOn U) (M :
  LineBundle Y κ) {z : Spec B ⟶ X} [IsLocalRing B]

namespace PointFn

include hU in lemma point_eq_of_ofSection_eq (h : LandsIn t U) (k : LandsIn x U) (e : ∀ s,
  @ofSection X U s A t = ofSection s A x) : t = x := map_evalSection_fromSpec hU h ▸
  map_evalSection_fromSpec hU k ▸ by congr 2 with; simp [← ofSection_eq, e]

include hf

namespace IsRegularOn

include hg
```
