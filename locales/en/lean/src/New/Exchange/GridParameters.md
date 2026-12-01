# Mathematical notes on `GridParameters.lean`

Source file `src/New/Exchange/GridParameters.lean`

Declarations identified: 26.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Index sets, signs, parameters of grids and triangles; gaps, interlacing and
> matching.

## `GridIndex`

> The index set of the node (i, j): of V_{i,j}, rank r + (i+j)t, for z false; of Z_{j,i}, rank
> r + 1 + i(t+1) + j(t−1), for z true.

**Definition**

Given parameter $j$, define $\mathord{\text{GridIndex}}\left(j\right)$ as $\mathord{\text{BlockIndex}}\left(\mathord{\text{BlockIndex}}\left(\mathord{\text{BlockIndex}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{Unit}}, \mathord{\text{z.toNat}}\right), \mathord{\text{Fin}}\left(\mathord{\text{D.t}} + \mathord{\text{z.toNat}}\right), i\right), \mathord{\text{Fin}}\left(\mathord{\text{D.t}} - \mathord{\text{z.toNat}}\right), j, \mathord{\text{deriving}}, \mathord{\text{Fintype}}\right)$.

$$
\mathord{\text{GridIndex}}\left(j\right) = \mathord{\text{BlockIndex}}\left(\mathord{\text{BlockIndex}}\left(\mathord{\text{BlockIndex}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{Unit}}, \mathord{\text{z.toNat}}\right), \mathord{\text{Fin}}\left(\mathord{\text{D.t}} + \mathord{\text{z.toNat}}\right), i\right), \mathord{\text{Fin}}\left(\mathord{\text{D.t}} - \mathord{\text{z.toNat}}\right), j, \mathord{\text{deriving}}, \mathord{\text{Fintype}}\right)
$$

**Lean declaration (line 18)**

```lean
protected def GridIndex j := BlockIndex (BlockIndex (BlockIndex D.RowIndex Unit z.toNat)
  (Fin (D.t + z.toNat)) i) (Fin (D.t - z.toNat)) j deriving Fintype
```

## `gridNumber`

> The numbering of the base index set by natural numbers: the given numbering on R, and r for
> the extra point.

**Definition**

define $\mathord{\text{gridNumber}}$ as $\mathord{\text{z.rec}}\left(\mathord{\text{D.basisNumber}}, \mathord{\text{D.basisNumber.sumCongr}}\left(\mathord{\text{finOneEquiv.symm}}\right).\mathord{\text{trans}}\left(\mathord{\text{finSumFinEquiv}}\right)\right)$ with values of type $\mathord{\text{BlockIndex}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{Unit}}, \mathord{\text{z.toNat}}\right) \simeq \mathord{\text{Fin}}\left(\mathord{\text{D.r}} + \mathord{\text{z.toNat}}\right)$.

$$
\mathord{\text{gridNumber}} = \mathord{\text{z.rec}}\left(\mathord{\text{D.basisNumber}}, \mathord{\text{D.basisNumber.sumCongr}}\left(\mathord{\text{finOneEquiv.symm}}\right).\mathord{\text{trans}}\left(\mathord{\text{finSumFinEquiv}}\right)\right)
$$

**Lean declaration (line 23)**

```lean
def gridNumber : BlockIndex D.RowIndex Unit z.toNat ≃ Fin (D.r + z.toNat) :=
  z.rec D.basisNumber ((D.basisNumber.sumCongr finOneEquiv.symm).trans finSumFinEquiv)
```

## `gridBlockEquiv`

> A bijection listing the indices of node (i, j) of grid z: r + z base indices, i blocks of
> size t + z, j blocks of size t − z (z = 0 or 1).

This declaration is shown in the original Lean. Unsupported term show.

**Lean declaration (line 28)**

```lean
def gridBlockEquiv {z i} := show D.GridIndex z i j ≃ _ from equivSum (equivSum (D.gridNumber z) i) j
```

## `entrySign_eq`

> The sign `Data.entrySign` at (o, j, a) is −1 if o + a + min(a − o, j) is odd and 1 otherwise,
> with truncated subtraction of natural numbers.

**Lemma**

For any parameter $j$, $a$, $\mathord{\text{entrySign}}\left(o, j, a\right)$ equals $\mathord{\text{ite}}\left(\left(o + a + \mathord{\text{min}}\left(a - o, j\right)\right) \bmod 2 = 1, -1, 1\right)$.

$$
\begin{gathered}
\forall\, j, a, \\
\mathord{\text{entrySign}}\left(o, j, a\right) = \mathord{\text{ite}}\left(\left(o + a + \mathord{\text{min}}\left(a - o, j\right)\right) \bmod 2 = 1, -1, 1\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma entrySign_eq j a : entrySign o j a = ite ((o + a + min (a - o) j) % 2 = 1) (-1) 1
```

## `gridSigns`

> The signs at node (i, j) of grid z with offset o: `Data.entrySign` o j on the r (in Z, r+1)
> base indices, and +1 on all added blocks.

**Definition**

Given parameter $j$, parameter of type $\mathord{\text{D.GridIndex}}\left(z, i, j\right)$ $x$, define $\mathord{\text{gridSigns}}\left(j, x\right)$ as $\mathord{\text{D.gridBlockEquiv}}\left(x\right).\mathord{\text{elim}}\left(\left(\mathord{\text{Sum.elim}}\left(\left(\mathord{\text{entrySign}}\left(o, j\right) \mathbin{<\!|} \mathord{\cdot}.1 + 1 - \mathord{\text{D.k}}\right), 1\right)\right), 1\right)$.

$$
\mathord{\text{gridSigns}}\left(j, x\right) = \mathord{\text{D.gridBlockEquiv}}\left(x\right).\mathord{\text{elim}}\left(\left(\mathord{\text{Sum.elim}}\left(\left(\mathord{\text{entrySign}}\left(o, j\right) \mathbin{<\!|} \mathord{\cdot}.1 + 1 - \mathord{\text{D.k}}\right), 1\right)\right), 1\right)
$$

**Lean declaration (line 37)**

```lean
def gridSigns j (x : D.GridIndex z i j) :=
  (D.gridBlockEquiv x).elim (Sum.elim (entrySign o j <| ·.1 + 1 - D.k) 1) 1
```

## `gridParam`

> Doubled parameter at node (i, j), offset o. V: ς, blocks at w_l (l ≤ i), −w_{o+l} (l ≤ j),
> lowered by ½ if i+j is odd. Z: ς + ½, blocks at w_l, −w_{o+l}. Here ς = `Data.rowParameter`,
> w = `Data.w`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 43)**

```lean
def gridParam j (τ : D.Φ) : HCParam (D.gridSigns z o i j) := fun x ↦
  let y := (D.gridBlockEquiv x).elim (Sum.elim (2 * D.rowParameter τ ·.1) fun (l, b) ↦ 2 * D.w
    (l + 1) τ + D.t - 1 - 2 * b) fun (l, b) ↦ D.t - 1 - 2 * (D.w (l + 1 + o) τ + z.toNat) - 2 * b
  bif z then y + 1 else ite ((j + i) % 2 = 1) (y - 1) y
```

## `signsY`

> The signs on the basis indices of Y_j: −1 exactly at the i in block R with num(i) − k − j
> non-negative and even, +1 elsewhere.

**Definition**

Given parameter $j$, define $\mathord{\text{signsY}}\left(j\right)$ as $\mathord{\text{D.gridSigns}}\left(\mathord{\text{false}}, 0, 0, j\right)$ with values of type $\mathord{\text{D.Y}}\left(j\right) \to \mathord{\text{ℤˣ}}$.

$$
\mathord{\text{signsY}}\left(j\right) = \mathord{\text{D.gridSigns}}\left(\mathord{\text{false}}, 0, 0, j\right)
$$

**Lean declaration (line 50)**

```lean
def signsY j : D.Y j → ℤˣ := D.gridSigns false 0 0 j
```

## `paramY`

> Doubled parameter of Y_j at τ: 2ς on block R, t − 1 − 2w_l − 2b (0 ≤ b < t) on block l, all
> lowered by 1 when j is odd.

**Definition**

Given parameter $j$, define $\mathord{\text{paramY}}\left(j\right)$ as $\mathord{\text{D.gridParam}}\left(\mathord{\text{false}}, 0, 0, j\right)$ with values of type $\mathord{\text{D.Φ}} \to \mathord{\text{D.Y}}\left(j\right) \to \mathbb{Z}$.

$$
\mathord{\text{paramY}}\left(j\right) = \mathord{\text{D.gridParam}}\left(\mathord{\text{false}}, 0, 0, j\right)
$$

**Lean declaration (line 54)**

```lean
def paramY j : D.Φ → D.Y j → ℤ := D.gridParam false 0 0 j
```

## `gridWeight`

> The weight at τ of the character `Data.gridChar`: ⌊|n|/2⌋ − w_{l+1}(τ) if c is true, ⌈|n|/2⌉ −
> w_{l+1}(τ) if c is false.

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 60)**

```lean
def gridWeight c l (n : Type) [Fintype n] τ := (((card n + (!c).toNat) / 2 :) - D.w (l + 1) τ : ℤ)
```

## `gridHarmonic`

> The product over the infinite places of the chosen joint harmonics for the nodes (a, b), (i,
> j) of grid z, weights `Data.gridWeight`, parameters negated if d is true.

**Definition**

Given parameter $o$, $d$, $c$, $l$, $z$, $a$, $b$, $i$, $j$, define $\mathord{\text{gridHarmonic}}\left(o, d, c, l, z, a, b, i, j\right)$ as $\mathord{\text{jointHarmonic}}\left(\mathord{\text{D.gridWeight}}\left(c, l, \mathord{\text{D.GridIndex}}\left(z, a, b\right)\right), \mathord{\text{D.gridWeight}}\left(c, l, \mathord{\text{D.GridIndex}}\left(z, i, j\right)\right), \mathord{\text{negIf}}\left(d, \mathord{\text{D.gridParam}}\left(z, o, a, b\right)\right), \mathord{\text{negIf}}\left(d, \mathord{\text{D.gridParam}}\left(z, o, i, j\right)\right), \mathord{\text{D.gridSigns}}\left(z, o, a, b\right), \mathord{\text{D.gridSigns}}\left(z, o, i, j\right)\right)$.

$$
\mathord{\text{gridHarmonic}}\left(o, d, c, l, z, a, b, i, j\right) = \mathord{\text{jointHarmonic}}\left(\mathord{\text{D.gridWeight}}\left(c, l, \mathord{\text{D.GridIndex}}\left(z, a, b\right)\right), \mathord{\text{D.gridWeight}}\left(c, l, \mathord{\text{D.GridIndex}}\left(z, i, j\right)\right), \mathord{\text{negIf}}\left(d, \mathord{\text{D.gridParam}}\left(z, o, a, b\right)\right), \mathord{\text{negIf}}\left(d, \mathord{\text{D.gridParam}}\left(z, o, i, j\right)\right), \mathord{\text{D.gridSigns}}\left(z, o, a, b\right), \mathord{\text{D.gridSigns}}\left(z, o, i, j\right)\right)
$$

**Lean declaration (line 64)**

```lean
def gridHarmonic o d c l z a b i j := jointHarmonic (D.gridWeight c l (D.GridIndex z a b))
  (D.gridWeight c l (D.GridIndex z i j)) (negIf d (D.gridParam z o a b))
  (negIf d (D.gridParam z o i j)) (D.gridSigns z o a b) (D.gridSigns z o i j)
```

## `card_gridIndex`

> The index set of the node (i, j) has r + 1 + i(t+1) + j(t−1) elements in the grid Z (z true)
> and r + jt + it elements in the grid V (z false).

**Lemma**

$\mathord{\text{card}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right)$ equals $\mathord{\text{D.r}} + \mathord{\text{z.toNat}} + i \cdot \left(\mathord{\text{D.t}} + \mathord{\text{z.toNat}}\right) + j \cdot \left(\mathord{\text{D.t}} - \mathord{\text{z.toNat}}\right)$.

$$
\mathord{\text{card}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right) = \mathord{\text{D.r}} + \mathord{\text{z.toNat}} + i \cdot \left(\mathord{\text{D.t}} + \mathord{\text{z.toNat}}\right) + j \cdot \left(\mathord{\text{D.t}} - \mathord{\text{z.toNat}}\right)
$$

**Lean declaration (line 70)**

```lean
lemma card_gridIndex : card (D.GridIndex z i j) =
  D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat)
```

## `card_neg_gridSigns_eq_sum`

**Lemma**

$\mathord{\text{negCount}}\left(\mathord{\text{D.gridSigns}}\left(z, o, i, j\right)\right)$ equals $\sum_{n \in \mathord{\text{range}}\left(\mathord{\text{D.r}} + \mathord{\text{z.toNat}}\right)} \mathord{\text{ite}}\left(\mathord{\text{entrySign}}\left(o, j, n + 1 - \mathord{\text{D.k}}\right) = -1, 1, 0\right)$.

$$
\mathord{\text{negCount}}\left(\mathord{\text{D.gridSigns}}\left(z, o, i, j\right)\right) = \sum_{n \in \mathord{\text{range}}\left(\mathord{\text{D.r}} + \mathord{\text{z.toNat}}\right)} \mathord{\text{ite}}\left(\mathord{\text{entrySign}}\left(o, j, n + 1 - \mathord{\text{D.k}}\right) = -1, 1, 0\right)
$$

**Lean declaration (line 73)**

```lean
lemma card_neg_gridSigns_eq_sum : negCount (D.gridSigns z o i j) = ∑ n ∈ range (D.r + z.toNat), ite
  (entrySign o j (n + 1 - D.k) = -1) 1 0
```

## `card_neg_gridSigns`

> For offset 0, the number of signs −1 at the node (i, j) is ⌊(m − j + 1)/2⌋ in the grid Z and
> ⌊(m − j)/2⌋ in the grid V, with m − j truncated at 0.

**Lemma**

For any parameter $z$, $i$, $j$, $\mathord{\text{negCount}}\left(\mathord{\text{D.gridSigns}}\left(z, 0, i, j\right)\right)$ equals $\frac{\mathord{\text{D.m}} - j + \mathord{\text{z.toNat}}}{2}$.

$$
\begin{gathered}
\forall\, z, i, j, \\
\mathord{\text{negCount}}\left(\mathord{\text{D.gridSigns}}\left(z, 0, i, j\right)\right) = \frac{\mathord{\text{D.m}} - j + \mathord{\text{z.toNat}}}{2}
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma card_neg_gridSigns z i j : negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2
```

## `gridSigns_zero`

> For offset 0, the signs of Z_{0,0} are those of Y₀ followed by +1 on the extra index.

**Lemma**

$\mathord{\text{D.gridSigns}}\left(\mathord{\text{true}}, 0, 0, 0\right)$ equals $\mathord{\text{Sum.elim}}\left(\mathord{\text{D.signsY}}\left(0\right), 1\right)$.

$$
\mathord{\text{D.gridSigns}}\left(\mathord{\text{true}}, 0, 0, 0\right) = \mathord{\text{Sum.elim}}\left(\mathord{\text{D.signsY}}\left(0\right), 1\right)
$$

**Lean declaration (line 86)**

```lean
lemma gridSigns_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1
```

## `gridDiagEquiv`

> A bijection from the index set of V_{j,j} plus one point to that of Z_{j,j}: the identity
> for j = 0, otherwise chosen to keep signs, the point having sign (−1)^{min(j,m)}.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 91)**

```lean
def gridDiagEquiv : ∀ j, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j
  | 0 => .refl _ | j + 1 => (exists_equiv_of_card_neg (b := Sum.elim _ fun _ ↦ (-1) ^ min (j + 1)
    D.m) (by simp [card_gridIndex]; zify [D.t_odd.pos]; lia) (by
    rw [negCount_sumElim, card_neg_gridSigns, card_neg_gridSigns, negCount, neg_one_pow_eq_ite]
    split <;> simp <;> grind)).choose.symm
```

## `gridDiagEquiv_spec`

> For j ≤ m and offset 0, the signs of Z_{j,j} are, through the bijection `Data.gridDiagEquiv`,
> those of V_{j,j} together with the sign (−1)^j on the extra index.

**Lemma**

assuming $j$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $h$), $\mathord{\text{Sum.elim}}\left(\mathord{\text{D.gridSigns}}\left(\mathord{\text{false}}, 0, j, j\right), \mathord{\text{\_}} \mapsto \left(-1\right)^{j}\right) \circ \mathord{\text{D.gridDiagEquiv}}\left(j\right).\mathord{\text{symm}}$ equals $\mathord{\text{D.gridSigns}}\left(\mathord{\text{true}}, 0, j, j\right)$.

$$
\begin{gathered}
\forall\, h : j \le \mathord{\text{D.m}}, \\
\mathord{\text{Sum.elim}}\left(\mathord{\text{D.gridSigns}}\left(\mathord{\text{false}}, 0, j, j\right), \mathord{\text{\_}} \mapsto \left(-1\right)^{j}\right) \circ \mathord{\text{D.gridDiagEquiv}}\left(j\right).\mathord{\text{symm}} = \mathord{\text{D.gridSigns}}\left(\mathord{\text{true}}, 0, j, j\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma gridDiagEquiv_spec (h : j ≤ D.m) :
  Sum.elim (D.gridSigns false 0 j j) (fun _ ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
  D.gridSigns true 0 j j
```

## `card_gridIndex_mod_two`

**Lemma**

For any parameter $z$, $i$, $j$, $\mathord{\text{card}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right) \bmod 2$ equals $\mathord{\text{ite}}\left(z, 0, \left(i + j + 1\right) \bmod 2\right)$.

$$
\begin{gathered}
\forall\, z, i, j, \\
\mathord{\text{card}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right) \bmod 2 = \mathord{\text{ite}}\left(z, 0, \left(i + j + 1\right) \bmod 2\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma card_gridIndex_mod_two z i j : card (D.GridIndex z i j) % 2 = ite z 0 ((i + j + 1) % 2)
```

## `w_add_gap_le`

**Lemma**

For any parameter $a$, $b$, assuming $a$ is less than $b$ (denoted by $h$), $\mathord{\text{D.w}}\left(a, \tau\right) + \mathord{\text{ite}}\left(a + 1 < b, 2, 1\right) \cdot \mathord{\text{D.h}}$ is less than or equal to $\mathord{\text{D.w}}\left(b, \tau\right)$.

$$
\begin{gathered}
\forall\, a, b,\; h : a < b, \\
\mathord{\text{D.w}}\left(a, \tau\right) + \mathord{\text{ite}}\left(a + 1 < b, 2, 1\right) \cdot \mathord{\text{D.h}} \le \mathord{\text{D.w}}\left(b, \tau\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma w_add_gap_le a b (h : a < b) : D.w a τ + ite (a + 1 < b) 2 1 * D.h ≤ D.w b τ
```

## `gridSigns_eq_one`

**Lemma**

assuming $\mathord{\text{D.m}}$ is less than or equal to $j$ (denoted by $h$), $\mathord{\text{D.gridSigns}}\left(z, 0, i, j\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.m}} \le j, \\
\mathord{\text{D.gridSigns}}\left(z, 0, i, j\right) = 1
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma gridSigns_eq_one (h : D.m ≤ j) : D.gridSigns z 0 i j = 1
```

## `hasGap_gridParam`

> If o = 0 or i = 0, then at each infinite place τ the doubled parameter `Data.gridParam` at node
> (i, j) of grid z, offset o, is a Harish-Chandra parameter with gap h (`HCParam.HasGap`).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 121)**

```lean
lemma hasGap_gridParam z i j (o := 0) (H : o = 0 ∨ i = 0 := by simp) : (D.gridParam z o i j
  τ).HasGap D.h := by constructor <;> norm_cast <;> push_cast [typevec,
  le_abs, reindex_equiv D.gridBlockEquiv.symm, Sum.forall,
  Int.even_iff] <;> grind -ring (splits := 60) [D.card_gridIndex_mod_two z i j, D.w_add_gap_le τ 0]
```

## `gridParam_interlace`

> At the node (m, m) the negated parameter of one grid and the parameter of the other interlace:
> for each x the numbers of entries above x differ by 0 or 1.

**Lemma**

For any parameter $x$, $\left(\#\left\{ j \;\middle|\; x < -\mathord{\text{D.gridParam}}\left(\mathord{\text{true}}, 0, \mathord{\text{D.m}}, \mathord{\text{D.m}}, \tau, j\right) \right\} - \#\left\{ i \;\middle|\; x < \mathord{\text{D.gridParam}}\left(\mathord{\text{false}}, 0, \mathord{\text{D.m}}, \mathord{\text{D.m}}, \tau, i\right) \right\} : \mathbb{Z}\right)$ belongs to $\mathord{\text{Icc}}\left(0, 1\right)$.

$$
\begin{gathered}
\forall\, x, \\
\left(\#\left\{ j \;\middle|\; x < -\mathord{\text{D.gridParam}}\left(\mathord{\text{true}}, 0, \mathord{\text{D.m}}, \mathord{\text{D.m}}, \tau, j\right) \right\} - \#\left\{ i \;\middle|\; x < \mathord{\text{D.gridParam}}\left(\mathord{\text{false}}, 0, \mathord{\text{D.m}}, \mathord{\text{D.m}}, \tau, i\right) \right\} : \mathbb{Z}\right) \in \mathord{\text{Icc}}\left(0, 1\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma gridParam_interlace x : (#{j | x < -D.gridParam true 0 D.m D.m τ j} - #{i | x < D.gridParam
  false 0 D.m D.m τ i} : ℤ) ∈ Icc 0 1
```

## `abs_gridParam_le`

This declaration is shown in the original Lean. Unsupported term ⌈.

**Lean declaration (line 142)**

```lean
lemma abs_gridParam_le : i ≤ D.m → j ≤ D.m → ∀ x, |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  have : 10 * D.w (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by rify; grind [Nat.le_ceil, w_le_two_mul_b]
  simp [gridParam, reindex_equiv D.gridBlockEquiv.symm]; grind
```

## `card_gridIndex_le`

**Lemma**

assuming $i$ is less than or equal to $\mathord{\text{D.m}}$ and $j$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $h$), $\mathord{\text{card}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right)$ is less than or equal to $2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)$.

$$
\begin{gathered}
\forall\, h : i \le \mathord{\text{D.m}} \land j \le \mathord{\text{D.m}}, \\
\mathord{\text{card}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right) \le 2 \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma card_gridIndex_le (h : i ≤ D.m ∧ j ≤ D.m) : card (D.GridIndex z i j) ≤ 2 * D.n D.m
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Nonempty}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right)$.

$$
\mathord{\text{Nonempty}}\left(\mathord{\text{D.GridIndex}}\left(z, i, j\right)\right)
$$

**Lean declaration (line 149)**

```lean
instance : Nonempty (D.GridIndex z i j)
```

## `paramsCorrespond_grid`

> Every step of either grid is an edge (`ParamsCorrespond`): from (i,j) to (i+1,j) with both
> parameters negated, or to (i,j+1) with them unchanged, provided the target indices i', j'
> are at most m and o = 0 or i' = 0.

This declaration is shown in the original Lean. Unsupported symbol then.

**Lean declaration (line 154)**

```lean
lemma paramsCorrespond_grid d z o i j {c l i' j'} (e : (c, l, i', j') = bif d then (z, i, i + 1,
  j) else (!z, j + o, i, j + 1)) (hi : i' ≤ D.m := by lia) (hj : j' ≤ D.m := by lia) (H : o = 0 ∨
  i' = 0 := by lia) : ParamsCorrespond (D.gridWeight c l (D.GridIndex z i j))
  (D.gridWeight c l (D.GridIndex z i' j')) (negIf d (D.gridParam z o i j))
  (negIf d (D.gridParam z o i' j')) (D.gridSigns z o i j) (D.gridSigns z o i' j') := fun τ ↦ by
  refine ⟨?_, .neg ?_, ?_, ?_⟩
  iterate 2 exact .mono (d.rec id .neg (D.hasGap_gridParam τ _ _ _ _ (by lia))) (by
    grw [card_gridIndex_le, card_gridIndex_le] <;> first | lia | use D.le_of_hasLogBound)
  all_goals cases d <;> cases e <;> simp_rw [reindex_equiv D.gridBlockEquiv.symm] <;> use Sum.rec
              (Sum.rec (.inl ⟨.inl <| .inl ·, ?_⟩) fun (l, y) ↦ (em _).imp (⟨.inl <| .inr
    ⟨⟨l, ·⟩, y⟩, ?_⟩) ?_) (fun (l, y) ↦ (em _).imp (⟨.inr ⟨⟨l, ·⟩, y⟩, ?_⟩) ?_) <;> push_cast
    [typevec, apply_ite Units.val] <;> grind -linarith [D.card_gridIndex_mod_two z i j]
```

## `paramsCorrespond_first_arrow`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 167)**

```lean
lemma paramsCorrespond_first_arrow z (h : i + j < D.m) :
    let δ n τ := card (D.GridIndex z 0 n) - D.gridWeight (!z) (0 + i) (D.GridIndex z 0 n) τ
    let P o j o' j' := ParamsCorrespond (δ j) (δ j') (-D.gridParam z o 0 j) (-D.gridParam z o' 0 j')
      (D.gridSigns z o 0 j)
      (D.gridSigns z o' 0 j'); P (i + 1) j i (j + 1) ∧ P i (j + 1) (i + 1) j := by
  have g o := D.paramsCorrespond_grid false z o 0 j rfl
  use fun _ ↦ ⟨(g ..).1.neg, (g ..).2.neg, ?_, ?_⟩, fun _ ↦ ⟨(g ..).2, (g ..).1.neg.neg, ?_, ?_⟩
    <;> simp_rw [reindex_equiv D.gridBlockEquiv.symm] <;> use Sum.rec (Sum.rec (.inl ⟨.inl <|
    .inl ·, ?_⟩) nofun) (fun (l, y) ↦ (em _).imp (⟨.inr ⟨.rev ⟨l.rev, ·⟩, y⟩, ?_⟩) ?_) <;> push_cast
    [typevec, apply_ite Units.val] <;> grind -linarith [D.card_gridIndex_mod_two z 0 j]
```

## Lean context

```lean
noncomputable section

namespace Data

open Fintype Function Finset BlockIndex

variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ

attribute [local grind norm] ite_mul card_gridIndex

attribute [local typevec] gridParam gridSigns ite_odd_eq_sub_emod entrySign_eq pairSign
  Equiv.apply_symm_apply Sum.elim Pi.one_apply Injective ite_mul neg_mul one_mul Bool.cond_true
  Bool.cond_false IsMatchedPair FockDualPair.centredParam gridWeight Pi.neg_apply
```
