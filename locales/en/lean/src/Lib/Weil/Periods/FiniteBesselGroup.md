# Mathematical notes on `FiniteBesselGroup.lean`

Source file `src/Lib/Weil/Periods/FiniteBesselGroup.lean`

Declarations identified: 30.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
> (known result; see Lib.Weil.Periods.UnfoldingStep).
> 
> This file: Base point of the surviving orbit, shift character, generic Bessel/Fourier-Jacobi
> functions. Graded hermitian matrices, adjoints; Bessel subgroup is unipotent radical times definite
> unitary group. Rational coordinates of finite adelic points; finite parts of the Bessel subgroup.

## `Grading.stringReversal`

> The involution of the basis indices of V that fixes the indices of X and exchanges the
> string vectors i and s − 1 − i.

**Definition**

Given parameter $i$, define $\mathord{\text{Grading.stringReversal}}\left(i\right)$ as $\mathord{\text{Y.indexEquiv}}\left(\mathord{\text{Y.indexEquiv.symm}}\left(i\right).\mathord{\text{map}}\left(\mathord{\text{id}}, \mathord{\text{.rev}}\right)\right)$.

$$
\mathord{\text{Grading.stringReversal}}\left(i\right) = \mathord{\text{Y.indexEquiv}}\left(\mathord{\text{Y.indexEquiv.symm}}\left(i\right).\mathord{\text{map}}\left(\mathord{\text{id}}, \mathord{\text{.rev}}\right)\right)
$$

**Lean declaration (line 19)**

```lean
def Grading.stringReversal i := Y.indexEquiv ((Y.indexEquiv.symm i).map id .rev)
```

## `Grading.stringMap`

> The rational matrix 𝖳: V → V' killing X, with e_a ↦ t_a e'_a on strings; for grade > 0, 0, <
> 0, t_a = 1, −Nc, c (s odd) or c, none, 1 (s even).

**Definition**

define $\mathord{\text{Grading.stringMap}}$ as $\mathord{\text{gradedBlocks}}\left(\mathord{\text{Y'.indexEquiv}}, \mathord{\text{Y.indexEquiv}}, 0, \mathord{\text{.of}}\left(b, a \mapsto \mathord{\text{ite}}\left(\mathord{\text{b.1}} = a, \mathord{\text{ite}}\left(\mathord{\text{Odd}}\left(s\right) \iff 2 \cdot a + 1 < s, 1, \uparrow \mathord{\text{Y.c}}\right) \cdot \mathord{\text{ite}}\left(2 \cdot a + 1 = s, -N, 1\right), 0\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\mathord{\text{Grading.stringMap}} = \mathord{\text{gradedBlocks}}\left(\mathord{\text{Y'.indexEquiv}}, \mathord{\text{Y.indexEquiv}}, 0, \mathord{\text{.of}}\left(b, a \mapsto \mathord{\text{ite}}\left(\mathord{\text{b.1}} = a, \mathord{\text{ite}}\left(\mathord{\text{Odd}}\left(s\right) \iff 2 \cdot a + 1 < s, 1, \uparrow \mathord{\text{Y.c}}\right) \cdot \mathord{\text{ite}}\left(2 \cdot a + 1 = s, -N, 1\right), 0\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)
$$

**Lean declaration (line 23)**

```lean
noncomputable def Grading.stringMap := (gradedBlocks Y'.indexEquiv Y.indexEquiv 0 (.of fun b a ↦
  ite (b.1 = a) (ite (Odd s ↔ 2 * a + 1 < s) 1 ↑Y.c * ite (2 * a + 1 = s) (-N) 1) 0)).map toAdele
```

## `Grading.AgreesWithT`

> The condition that the matrix w agrees with 𝖳 (`Grading.stringMap`) at all entries (b, a) where
> a has positive grade and b has grade below that of a.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Matrix}}\,\ldots$ $w$, For any parameter $b$, $a$, if $0$ is less than $\mathord{\text{Y.gradeOf}}\left(a\right)$ and $\mathord{\text{Y'.gradeOf}}\left(b\right)$ is less than $\mathord{\text{Y.gradeOf}}\left(a\right)$, then $w\left(b, a\right)$ equals $\mathord{\text{Y.stringMap}}\left(Y', b, a\right)$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{Matrix}}\,\ldots, \\
\forall\, b, a, \\
0 < \mathord{\text{Y.gradeOf}}\left(a\right)\;\Longrightarrow \\
\mathord{\text{Y'.gradeOf}}\left(b\right) < \mathord{\text{Y.gradeOf}}\left(a\right)\;\Longrightarrow \\
w\left(b, a\right) = \mathord{\text{Y.stringMap}}\left(Y', b, a\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
abbrev Grading.AgreesWithT (w : Matrix ..) := ∀ b a, 0 < Y.gradeOf a → Y'.gradeOf b < Y.gradeOf a →
  w b a = Y.stringMap Y' b a
```

## `Grading.mapDegree`

> For weights d on the target basis and an index pair (b,a), the integer d(b) minus the grade
> of a in Y.

**Abbreviation**

Given parameter of type $\mathord{\text{\_}} \times \mathord{\text{\_}}$ $r$, define $\mathord{\text{Grading.mapDegree}}\left(r\right)$ as $d\left(\mathord{\text{r.1}}\right) - \mathord{\text{Y.gradeOf}}\left(\mathord{\text{r.2}}\right)$.

$$
\mathord{\text{Grading.mapDegree}}\left(r\right) = d\left(\mathord{\text{r.1}}\right) - \mathord{\text{Y.gradeOf}}\left(\mathord{\text{r.2}}\right)
$$

**Lean declaration (line 33)**

```lean
abbrev Grading.mapDegree (r : _ × _) := d r.1 - Y.gradeOf r.2
```

## `Grading.nonnegMaps`

> For a grading d of the target indices, the additive group of rational matrices whose entry
> (b, a) vanishes whenever d(b) is less than the grade of a.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 37)**

```lean
def Grading.nonnegMaps : AddSubgroup
  (ratMatrices E ι' ι) := by use! {w | HasDegreeGe d Y.gradeOf 0 w.1} <;> simp_all [HasDegreeGe]
```

## `Grading.shift`

> The rational matrix killing X and sending string vector b to c times string vector b + 1,
> with a further factor −N at grade 0 and −Nc at grade 1.

**Definition**

define $\mathord{\text{Grading.shift}}$ as $\mathord{\text{gradedBlocks}}\left(\mathord{\text{Y.indexEquiv}}, \mathord{\text{Y.indexEquiv}}, 0, \mathord{\text{.of}}\left(a, b \mapsto \mathord{\text{ite}}\left(\mathord{\text{a.1}} = b + 1, \mathord{\text{Y.c}} \cdot \mathord{\text{ite}}\left(2 \cdot b + 1 = s, -N, \mathord{\text{ite}}\left(2 \cdot a = s, -N \cdot \mathord{\text{Y.c}}, 1\right)\right), 0\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\mathord{\text{Grading.shift}} = \mathord{\text{gradedBlocks}}\left(\mathord{\text{Y.indexEquiv}}, \mathord{\text{Y.indexEquiv}}, 0, \mathord{\text{.of}}\left(a, b \mapsto \mathord{\text{ite}}\left(\mathord{\text{a.1}} = b + 1, \mathord{\text{Y.c}} \cdot \mathord{\text{ite}}\left(2 \cdot b + 1 = s, -N, \mathord{\text{ite}}\left(2 \cdot a = s, -N \cdot \mathord{\text{Y.c}}, 1\right)\right), 0\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)
$$

**Lean declaration (line 42)**

```lean
noncomputable def Grading.shift := (gradedBlocks Y.indexEquiv Y.indexEquiv 0 (.of fun a b ↦
  ite (a.1 = b + 1) (Y.c * ite (2 * b + 1 = s) (-N) (ite (2 * a = s) (-N * Y.c) 1)) 0)).map toAdele
```

## `Grading.IsGeneric`

> The conditions on P : G → ℂ: continuous, left invariant under rational points of
> `Grading.besselGroup`, and P(ng) = χ(n)P(g) for unipotent n with n − 1 raising grades by at least
> 2.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 48)**

```lean
structure Grading.IsGeneric [WeilData E] (P : G E ε → ℂ) where
  continuous : Continuous P
  rat_mul : Y.ratBessel.FixesLeft P
  unipotent_mul g : ∀ n ∈ Y.unipotent, HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix n - 1) →
    P (n * g) = stdAddChar E ((WeilData.j / 2 : E) * (Y.shift * V.ratCoordMatrix n).trace) * P g
```

## `Space.formAdjoint`

> The adjoint J⁻¹ yᴴ J' of an adelic matrix y: V → V' in rational coordinates, J and J' the
> Gram matrices of V and V'.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{ι'}}, \iota, \mathord{\text{𝔸}}\left(E\right)\right)$ $y$, define $\mathord{\text{Space.formAdjoint}}\left(y\right)$ as $\mathord{\text{V₁.J}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{yᴴ}} \cdot \mathord{\text{V''.J.map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\mathord{\text{Space.formAdjoint}}\left(y\right) = \mathord{\text{V₁.J}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{yᴴ}} \cdot \mathord{\text{V''.J.map}}\left(\mathord{\text{toAdele}}\right)
$$

**Lean declaration (line 63)**

```lean
noncomputable def Space.formAdjoint (y : Matrix ι' ι (𝔸 E)) :=
  V₁.J⁻¹.map toAdele * yᴴ * V''.J.map toAdele
```

## `Space.formAdjoint_formAdjoint`

**Lemma**

For any parameter $x$, $\mathord{\text{V''.formAdjoint}}\left(\mathord{\text{V₁}}, \mathord{\text{V₁.formAdjoint}}\left(V'', x\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{V''.formAdjoint}}\left(\mathord{\text{V₁}}, \mathord{\text{V₁.formAdjoint}}\left(V'', x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma Space.formAdjoint_formAdjoint x : V''.formAdjoint V₁ (V₁.formAdjoint V'' x) =
  x
```

## `Space.formAdjoint_ratCoordMatrix_mul`

**Lemma**

For any parameter $g$, $y$, $\mathord{\text{V''.formAdjoint}}\left(\mathord{\text{V₁}}, \mathord{\text{V₁.ratCoordMatrix}}\left(g\right) \cdot y\right)$ equals $\mathord{\text{V''.formAdjoint}}\left(\mathord{\text{V₁}}, y\right) \cdot \mathord{\text{V₁.ratCoordMatrix}}\left(g^{-1}\right)$.

$$
\begin{gathered}
\forall\, g, y, \\
\mathord{\text{V''.formAdjoint}}\left(\mathord{\text{V₁}}, \mathord{\text{V₁.ratCoordMatrix}}\left(g\right) \cdot y\right) = \mathord{\text{V''.formAdjoint}}\left(\mathord{\text{V₁}}, y\right) \cdot \mathord{\text{V₁.ratCoordMatrix}}\left(g^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma Space.formAdjoint_ratCoordMatrix_mul g y : V''.formAdjoint V₁ (V₁.ratCoordMatrix g * y) =
  V''.formAdjoint V₁ y * V₁.ratCoordMatrix g⁻¹
```

## `Grading.gradeOf_stringReversal`

**Lemma**

For any parameter $i$, $\mathord{\text{Y₁.gradeOf}}\left(\mathord{\text{Y₁.stringReversal}}\left(i\right)\right)$ equals $-\mathord{\text{Y₁.gradeOf}}\left(i\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{Y₁.gradeOf}}\left(\mathord{\text{Y₁.stringReversal}}\left(i\right)\right) = -\mathord{\text{Y₁.gradeOf}}\left(i\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma Grading.gradeOf_stringReversal : ∀ i,
  Y₁.gradeOf (Y₁.stringReversal i) = -Y₁.gradeOf i
```

## `Grading.map_gradedGram_mul_apply`

**Lemma**

For any type $R$, $\kappa$, parameter $M$, parameter of type $E \mathbin{\text{→+*}} R$ $f$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{ι'}}, \kappa, R\right)$ $A$, assuming $R$ is a commutative ring, For any parameter $i$, $p$, $\left(\mathord{\text{gradedGram}}\left(\mathord{\text{Y'.indexEquiv}}, M\right).\mathord{\text{map}}\left(f\right) \cdot A\right)\left(i, p\right)$ equals $f\left(\mathord{\text{gradedGram}}\left(\mathord{\text{Y'.indexEquiv}}, M, i, \mathord{\text{Y'.stringReversal}}\left(i\right)\right)\right) \cdot A\left(\mathord{\text{Y'.stringReversal}}\left(i\right), p\right)$.

$$
\begin{gathered}
\forall\, R, \kappa : \mathord{\text{Type}},\; M,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; f : E \mathbin{\text{→+*}} R,\; A : \mathord{\text{Matrix}}\left(\mathord{\text{ι'}}, \kappa, R\right), \\
\forall\, i, p, \\
\left(\mathord{\text{gradedGram}}\left(\mathord{\text{Y'.indexEquiv}}, M\right).\mathord{\text{map}}\left(f\right) \cdot A\right)\left(i, p\right) = f\left(\mathord{\text{gradedGram}}\left(\mathord{\text{Y'.indexEquiv}}, M, i, \mathord{\text{Y'.stringReversal}}\left(i\right)\right)\right) \cdot A\left(\mathord{\text{Y'.stringReversal}}\left(i\right), p\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma Grading.map_gradedGram_mul_apply {R κ : Type} {M} [CommRing R] (f : E →+* R) (A :
  Matrix ι' κ R) : ∀ i p, ((gradedGram Y'.indexEquiv M).map f * A) i p =
  f (gradedGram Y'.indexEquiv M i (Y'.stringReversal i)) * A (Y'.stringReversal i) p
```

## `Grading.vecMul_J_apply`

**Lemma**

For any parameter $y$, For any parameter $a$, $\left(y\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{V.J.map}}\left(\mathord{\text{toAdele}}\right)\right)\left(a\right)$ equals $y\left(\mathord{\text{Y.stringReversal}}\left(a\right)\right) \cdot \mathord{\text{gradedGram}}\left(\mathord{\text{Y.indexEquiv}}, N, \mathord{\text{Y.stringReversal}}\left(a\right), a\right)$.

$$
\begin{gathered}
\forall\, y, \\
\forall\, a, \\
\left(y\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{V.J.map}}\left(\mathord{\text{toAdele}}\right)\right)\left(a\right) = y\left(\mathord{\text{Y.stringReversal}}\left(a\right)\right) \cdot \mathord{\text{gradedGram}}\left(\mathord{\text{Y.indexEquiv}}, N, \mathord{\text{Y.stringReversal}}\left(a\right), a\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma Grading.vecMul_J_apply y : ∀ a, (y ᵥ* V.J.map toAdele) a =
  y (Y.stringReversal a) * gradedGram Y.indexEquiv N (Y.stringReversal a) a
```

## `Grading.J_inv_eq_gradedGram`

**Lemma**

$\mathord{\text{V.J}}^{-1}$ equals $\mathord{\text{gradedGram}}\left(\mathord{\text{Y.indexEquiv}}, N^{-1}\right)$.

$$
\mathord{\text{V.J}}^{-1} = \mathord{\text{gradedGram}}\left(\mathord{\text{Y.indexEquiv}}, N^{-1}\right)
$$

**Lean declaration (line 88)**

```lean
@[simp] lemma Grading.J_inv_eq_gradedGram : V.J⁻¹ = gradedGram Y.indexEquiv N⁻¹
```

## `Grading.formAdjoint_apply`

**Lemma**

For any parameter $y$, $a$, $b$, $\mathord{\text{V.formAdjoint}}\left(V', y, a, b\right)$ equals $\mathord{\text{gradedGram}}\left(\mathord{\text{Y.indexEquiv}}, N^{-1}, a, \mathord{\text{Y.stringReversal}}\left(a\right)\right) \cdot \mathord{\text{star}}\left(y\left(\mathord{\text{Y'.stringReversal}}\left(b\right), \mathord{\text{Y.stringReversal}}\left(a\right)\right)\right) \cdot \mathord{\text{gradedGram}}\left(\mathord{\text{Y'.indexEquiv}}, N, \mathord{\text{Y'.stringReversal}}\left(b\right), b\right)$.

$$
\begin{gathered}
\forall\, y, a, b, \\
\mathord{\text{V.formAdjoint}}\left(V', y, a, b\right) = \mathord{\text{gradedGram}}\left(\mathord{\text{Y.indexEquiv}}, N^{-1}, a, \mathord{\text{Y.stringReversal}}\left(a\right)\right) \cdot \mathord{\text{star}}\left(y\left(\mathord{\text{Y'.stringReversal}}\left(b\right), \mathord{\text{Y.stringReversal}}\left(a\right)\right)\right) \cdot \mathord{\text{gradedGram}}\left(\mathord{\text{Y'.indexEquiv}}, N, \mathord{\text{Y'.stringReversal}}\left(b\right), b\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma Grading.formAdjoint_apply y a b : V.formAdjoint V' y a b = gradedGram Y.indexEquiv N⁻¹ a
  (Y.stringReversal a) * star (y (Y'.stringReversal b) (Y.stringReversal a))
  * gradedGram Y'.indexEquiv N (Y'.stringReversal b) b
```

## `Grading.mem_besselGroup_iff`

**Lemma**

$g$ belongs to $\mathord{\text{Y₁.besselGroup}}$ if and only if (For any parameter $i$, $k$, if $\mathord{\text{Y₁.gradeOf}}\left(i\right)$ is less than or equal to $\mathord{\text{Y₁.gradeOf}}\left(k\right)$ and ($\mathord{\text{Y₁.indexEquiv.symm}}\left(i\right).\mathord{\text{isRight}}$ holds or $\mathord{\text{Y₁.indexEquiv.symm}}\left(k\right).\mathord{\text{isRight}}$ holds), then $\mathord{\text{V.ratCoordMatrix}}\left(g, i, k\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, k\right)$).

$$
g \in \mathord{\text{Y₁.besselGroup}} \iff \left(\forall\, i, k,\quad \mathord{\text{Y₁.gradeOf}}\left(i\right) \le \mathord{\text{Y₁.gradeOf}}\left(k\right) \Longrightarrow \mathord{\text{Y₁.indexEquiv.symm}}\left(i\right).\mathord{\text{isRight}} \lor \mathord{\text{Y₁.indexEquiv.symm}}\left(k\right).\mathord{\text{isRight}} \Longrightarrow \mathord{\text{V.ratCoordMatrix}}\left(g, i, k\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, k\right)\right)
$$

**Lean declaration (line 96)**

```lean
lemma Grading.mem_besselGroup_iff : g ∈ Y₁.besselGroup ↔ ∀ i k, Y₁.gradeOf i ≤ Y₁.gradeOf k →
  (Y₁.indexEquiv.symm i).isRight ∨ (Y₁.indexEquiv.symm
  k).isRight → V.ratCoordMatrix g i k = (1 : Matrix ..) i k
```

## `Grading.hasDegreeGe_zero_of_mem_besselGroup`

**Lemma**

if $g$ belongs to $\mathord{\text{Y₁.besselGroup}}$, then $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y₁.gradeOf}}, \mathord{\text{Y₁.gradeOf}}, 0, \mathord{\text{V.ratCoordMatrix}}\left(g\right)\right)$ holds.

$$
\begin{gathered}
g \in \mathord{\text{Y₁.besselGroup}}\;\Longrightarrow \\
\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y₁.gradeOf}}, \mathord{\text{Y₁.gradeOf}}, 0, \mathord{\text{V.ratCoordMatrix}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma Grading.hasDegreeGe_zero_of_mem_besselGroup : g ∈ Y₁.besselGroup →
  HasDegreeGe Y₁.gradeOf Y₁.gradeOf 0
  (V.ratCoordMatrix g)
```

## `Grading.exists_besselGroup_proj`

**Lemma**

There exists parameter of type $\mathord{\text{Y.besselGroup}} \mathbin{\text{→*}} \mathord{\text{\_}}$ $p$ such that $\mathord{\text{Continuous}}\left(p\right)$ holds and ((For any parameter $r$, $r \cdot \mathord{\text{Y.inclX}}\left(p\left(r\right)\right)^{-1}$ belongs to $\mathord{\text{Y.unipotent}}$) and ((For any parameter $a$, $p\left(\left\langle \mathord{\text{\_}}, \mathord{\text{Y.inclX\_mem\_besselGroup}}\left(a\right) \right\rangle\right)$ equals $a$) and ((For any parameter $r$, $\uparrow r$ belongs to $\mathord{\text{Y.unipotent}}$ if and only if $p\left(r\right)$ equals $1$) and (For any parameter $r$, if $\mathord{\text{r.1}}$ belongs to $\mathord{\text{Y.ratBessel}}$, then $p\left(r\right)$ belongs to $\mathord{\text{stdSpace}}\,\ldots.\Gamma$)))).

$$
\exists\, p : \mathord{\text{Y.besselGroup}} \mathbin{\text{→*}} \mathord{\text{\_}},\quad \mathord{\text{Continuous}}\left(p\right) \land \left(\forall\, r,\quad r \cdot \mathord{\text{Y.inclX}}\left(p\left(r\right)\right)^{-1} \in \mathord{\text{Y.unipotent}}\right) \land \left(\forall\, a,\quad p\left(\left\langle \mathord{\text{\_}}, \mathord{\text{Y.inclX\_mem\_besselGroup}}\left(a\right) \right\rangle\right) = a\right) \land \left(\forall\, r,\quad \uparrow r \in \mathord{\text{Y.unipotent}} \iff p\left(r\right) = 1\right) \land \left(\forall\, r,\quad \mathord{\text{r.1}} \in \mathord{\text{Y.ratBessel}} \Longrightarrow p\left(r\right) \in \mathord{\text{stdSpace}}\,\ldots.\Gamma\right)
$$

**Lean declaration (line 108)**

```lean
lemma Grading.exists_besselGroup_proj : ∃ p : Y.besselGroup →* _, Continuous p ∧
  (∀ r, r * (Y.inclX (p r))⁻¹ ∈ Y.unipotent) ∧ (∀ a, p ⟨_, Y.inclX_mem_besselGroup a⟩ = a) ∧
  (∀ r, ↑r ∈ Y.unipotent ↔ p r = 1) ∧ ∀ r, r.1 ∈ Y.ratBessel → p r ∈ (stdSpace ..).Γ
```

## `Grading.exists_unipotent_mul_inclX`

> Every g in `Grading.besselGroup` is a product n·a with n in the grade-raising unipotent group
> `Grading.unipotent` and a in the image of the adelic group U(X).

**Lemma**

if $g$ belongs to $\mathord{\text{Y.besselGroup}}$, then There exists parameter $n$ such that $n$ belongs to $\mathord{\text{Y.unipotent}}$ and (There exists parameter $a$ such that $g$ equals $n \cdot \mathord{\text{Y.inclX}}\left(a\right)$).

$$
\begin{gathered}
g \in \mathord{\text{Y.besselGroup}}\;\Longrightarrow \\
\exists\, n,\quad n \in \mathord{\text{Y.unipotent}} \land \left(\exists\, a,\quad g = n \cdot \mathord{\text{Y.inclX}}\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma Grading.exists_unipotent_mul_inclX : g ∈ Y.besselGroup → ∃ n ∈ Y.unipotent, ∃ a, g =
  n * Y.inclX a
```

## `Space.ratCoordMatrixFin`

> For g in G_f, the matrix x_f g x_f⁻¹ of g in rational coordinates.

**Definition**

Given parameter of type $\mathord{\text{Gf}}\left(E, \iota\right)$ $g$, define $\mathord{\text{Space.ratCoordMatrixFin}}\left(g\right)$ as $\mathord{\text{V.xFin.1}} \cdot g \cdot \mathord{\text{V.xFin}}^{-1}$.

$$
\mathord{\text{Space.ratCoordMatrixFin}}\left(g\right) = \mathord{\text{V.xFin.1}} \cdot g \cdot \mathord{\text{V.xFin}}^{-1}
$$

**Lean declaration (line 128)**

```lean
noncomputable def Space.ratCoordMatrixFin (g : Gf E ι) := V.xFin.1 * g * V.xFin⁻¹
```

## `Space.ratCoordMatrix_eq`

**Lemma**

For any parameter $g$, $\mathord{\text{V.ratCoordMatrix}}\left(g\right)$ equals $\mathord{\text{V.x}} \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{V.x}}^{-1}$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{V.ratCoordMatrix}}\left(g\right) = \mathord{\text{V.x}} \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{V.x}}^{-1}
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma Space.ratCoordMatrix_eq g : V.ratCoordMatrix g = V.x * g.mat * V.x⁻¹
```

## `Space.ratCoordMatrixFin_snd`

**Lemma**

For any parameter $g$, $\mathord{\text{V.ratCoordMatrixFin}}\left(\mathord{\text{g.2}}\right)$ equals $\mathord{\text{V.ratCoordMatrix}}\left(g\right).\mathord{\text{map}}\left(\mathord{\text{RingHom.snd}}\,\ldots\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{V.ratCoordMatrixFin}}\left(\mathord{\text{g.2}}\right) = \mathord{\text{V.ratCoordMatrix}}\left(g\right).\mathord{\text{map}}\left(\mathord{\text{RingHom.snd}}\,\ldots\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma Space.ratCoordMatrixFin_snd g : V.ratCoordMatrixFin g.2 =
  (V.ratCoordMatrix g).map (RingHom.snd ..)
```

## `Space.ratCoordMatrix_inr`

**Lemma**

For any parameter $g$, $a$, $b$, $\mathord{\text{V.ratCoordMatrix}}\left(\left(1, g\right), a, b\right)$ equals $\left(\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right), \mathord{\text{V.ratCoordMatrixFin}}\left(g, a, b\right)\right)$.

$$
\begin{gathered}
\forall\, g, a, b, \\
\mathord{\text{V.ratCoordMatrix}}\left(\left(1, g\right), a, b\right) = \left(\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(a, b\right), \mathord{\text{V.ratCoordMatrixFin}}\left(g, a, b\right)\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma Space.ratCoordMatrix_inr g a b : V.ratCoordMatrix (1, g) a b = ((1 : Matrix ..) a b,
  V.ratCoordMatrixFin g a b)
```

## `Space.gram_xFin`

> For a hermitian space (J, x), the finite part x_f of x satisfies x_fᴴ J x_f = 1 over the
> finite adeles.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 141)**

```lean
lemma Space.gram_xFin : V.xFin.1ᴴ * V.J.map (↑) * V.xFin.1 = 1 := by
  simpa [stdForm, -RingHom.coe_snd] using! congr(map $V.gram_point (RingHom.snd ..))
```

## `besselFin`

> The subgroup of the g in G_f such that (1, g) lies in the group `Grading.besselGroup` generated
> by the unipotent group and U(X).

**Definition**

define $\mathord{\text{besselFin}}$ as $\mathord{\text{Y.besselGroup.comap}}\left(\mathord{\text{.inr}}\,\ldots\right)$.

$$
\mathord{\text{besselFin}} = \mathord{\text{Y.besselGroup.comap}}\left(\mathord{\text{.inr}}\,\ldots\right)
$$

**Lean declaration (line 151)**

```lean
noncomputable def besselFin := Y.besselGroup.comap (.inr ..)
```

## `inclXFin`

> The homomorphism from the finite adelic points of U(X) to those of U(V): embed (1,a) by
> U(X) → U(V) and take the finite component.

**Definition**

define $\mathord{\text{inclXFin}}$ as $\mathord{\text{MonoidHom.snd}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{Y.inclX.comp}}\left(\mathord{\text{.inr}}\,\ldots\right)\right)$.

$$
\mathord{\text{inclXFin}} = \mathord{\text{MonoidHom.snd}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{Y.inclX.comp}}\left(\mathord{\text{.inr}}\,\ldots\right)\right)
$$

**Lean declaration (line 156)**

```lean
noncomputable def inclXFin := (MonoidHom.snd ..).comp (Y.inclX.comp (.inr ..))
```

## `ratCoordMatrixFin_inclXFin`

**Lemma**

$\mathord{\text{V.ratCoordMatrixFin}}\left(\mathord{\text{Y₁.inclXFin}}\left(h\right)\right)$ equals $\mathord{\text{gradedBlocks}}\left(\mathord{\text{Y₁.indexEquiv}}, \mathord{\text{Y₁.indexEquiv}}, h, 1\right)$.

$$
\mathord{\text{V.ratCoordMatrixFin}}\left(\mathord{\text{Y₁.inclXFin}}\left(h\right)\right) = \mathord{\text{gradedBlocks}}\left(\mathord{\text{Y₁.indexEquiv}}, \mathord{\text{Y₁.indexEquiv}}, h, 1\right)
$$

**Lean declaration (line 161)**

```lean
lemma ratCoordMatrixFin_inclXFin : V.ratCoordMatrixFin (Y₁.inclXFin h) = gradedBlocks Y₁.indexEquiv
  Y₁.indexEquiv h 1
```

## `inclX_inr`

**Lemma**

$\mathord{\text{Y₁.inclX}}\left(\left(1, h\right)\right)$ equals $\left(1, \mathord{\text{Y₁.inclXFin}}\left(h\right)\right)$.

$$
\mathord{\text{Y₁.inclX}}\left(\left(1, h\right)\right) = \left(1, \mathord{\text{Y₁.inclXFin}}\left(h\right)\right)
$$

**Lean declaration (line 164)**

```lean
lemma inclX_inr : Y₁.inclX (1, h) = (1, Y₁.inclXFin h)
```

## `snd_mem_besselFin`

**Lemma**

For any parameter $g$, if $g$ belongs to $\mathord{\text{Y₁.besselGroup}}$, then $\mathord{\text{g.2}}$ belongs to $\mathord{\text{Y₁.besselFin}}$.

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{Y₁.besselGroup}}\;\Longrightarrow \\
\mathord{\text{g.2}} \in \mathord{\text{Y₁.besselFin}}
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma snd_mem_besselFin {g} : g ∈ Y₁.besselGroup → g.2 ∈ Y₁.besselFin
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Y.besselFin}}\right)\right)$.

$$
\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Y.besselFin}}\right)\right)
$$

**Lean declaration (line 171)**

```lean
instance : IsClosed (SetLike.coe Y.besselFin)
```

## Lean context

```lean
open Fintype Matrix

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {s s' ε ε' N} {V :
  Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) (Y' : Grading V' N X' s') (d : ι' → ℤ)

section

open MatMul

variable [Fintype X] [Fintype X'] (V₁ : Space E ι ε) (V'' : Space E ι' ε') (Y₁ :
  Grading V N X s) {g}

attribute [local simp] HasDegreeGe Grading.stringReversal Space.formAdjoint
  Space.map_J_inv_mul_map_J mul_sub sub_mul

omit [Fintype X] in

end

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] {ε : ι → ℤˣ} {s : ℕ} {N : E}
  {V : Space E ι ε} (Y : Grading V N X s) (Y₁ : Grading V N ι' s) (h)

namespace Grading

variable [Fintype X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s) in

attribute [local simp] besselFin inclXFin ratCoordMatrix_inclX mem_besselGroup_iff
  Space.ratCoordMatrix_inr Space.ratCoordMatrixFin_snd

open MatMul
```
