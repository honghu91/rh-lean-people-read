# Mathematical notes on `GradingsOfY.lean`

Source file `src/New/Seesaw/GradingsOfY.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Levels, finite data, Weil actions and tame characters of the row lifts. Defines the
> indefinite chain of theta lifts, its levels, character and equivariance law. Gradings of the spaces
> Y_k and evaluated finite data for each pair.

## `Data.inclY`

> The inclusion of the basis index set of Y_j in that of Y_{j+1} as the first summand.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 23)**

```lean
abbrev Data.inclY (j : ℕ) : D.Y j ↪ D.Y (j + 1) := .inl
```

## `Data.liftTamePart_eq_of_mem_Q`

**Lemma**

For any parameter of type $\mathord{\text{ϑ.Q}}$ $w$, $\mathord{\text{D.liftTamePart}}\left(\mathord{\text{ϑ}}, j, w\right)$ equals $\mathord{\text{ϑ.ψ}}\left(w\right)$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{ϑ.Q}}, \\
\mathord{\text{D.liftTamePart}}\left(\mathord{\text{ϑ}}, j, w\right) = \mathord{\text{ϑ.ψ}}\left(w\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma Data.liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w =
  ϑ.ψ w
```

## `Data.levelY`

> The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every chosen
> place, those over g and those of the twist ϑ.

**Abbreviation**

define $\mathord{\text{Data.levelY}}$ as $\mathord{\text{levelOf}}\left(\left(n := \mathord{\text{D.Y}}\left(j\right)\right), \mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, \bot\right)$.

$$
\mathord{\text{Data.levelY}} = \mathord{\text{levelOf}}\left(\left(n := \mathord{\text{D.Y}}\left(j\right)\right), \mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, \bot\right)
$$

**Lean declaration (line 30)**

```lean
abbrev Data.levelY := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥
```

## `Data.levelY_le_chosenLevel`

**Lemma**

$\mathord{\text{levelY}}\left(\mathord{\text{ϑ}}, j\right)$ is less than or equal to $\mathord{\text{chosenLevel}}$.

$$
\mathord{\text{levelY}}\left(\mathord{\text{ϑ}}, j\right) \le \mathord{\text{chosenLevel}}
$$

**Lean declaration (line 32)**

```lean
lemma Data.levelY_le_chosenLevel : levelY ϑ j ≤ chosenLevel
```

## `Data.upsilonY`

> The finite datum on Hom(Y_j, Y_{j+1}) named, on the vacuum, by the indicator of the block
> inclusion (1;0) modulo the product of the chosen places and those of Q.

**Definition**

define $\mathord{\text{Data.upsilonY}}$ as $\mathord{\text{delta}} \bmod \mathord{\text{vacuumDatum}}\left(\mathord{\text{D.spaceY}}\left(j\right), \mathord{\text{D.spaceY}}\left(\mathord{\text{\_}}\right), \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, 1\right), \mathord{\text{Pi.single}}\left(\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{D.inclY}}\left(j\right)\right), 1\right)\right)$.

$$
\mathord{\text{Data.upsilonY}} = \mathord{\text{delta}} \bmod \mathord{\text{vacuumDatum}}\left(\mathord{\text{D.spaceY}}\left(j\right), \mathord{\text{D.spaceY}}\left(\mathord{\text{\_}}\right), \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, 1\right), \mathord{\text{Pi.single}}\left(\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{D.inclY}}\left(j\right)\right), 1\right)\right)
$$

**Lean declaration (line 37)**

```lean
def Data.upsilonY := delta% vacuumDatum (D.spaceY j) (D.spaceY _) (D.𝔪 ϑ 1)
  (Pi.single (inclMatrix _ (D.inclY j)) 1)
```

## `Data.thetaKernelY`

> The theta kernel of the pair (Y_j, Y_{j+1}), with the characters νυ^⌊n/2⌋, νυ^⌊n'/2⌋ for the
> ranks n, n' of Y_j, Y_{j+1} and ν = μ⁰_{j+1}ϑ^{j+1}.

**Abbreviation**

define $\mathord{\text{Data.thetaKernelY}}$ as $\mathord{\text{pairThetaKer}}\left(\mathord{\text{D.spaceY}}\left(j\right), \mathord{\text{D.spaceY}}\left(j + 1\right), \mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, j + 1\right), \mathord{\text{D.Y}}\left(j\right)\right), \mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, j + 1\right), \mathord{\text{D.Y}}\left(j + 1\right)\right)\right)$.

$$
\mathord{\text{Data.thetaKernelY}} = \mathord{\text{pairThetaKer}}\left(\mathord{\text{D.spaceY}}\left(j\right), \mathord{\text{D.spaceY}}\left(j + 1\right), \mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, j + 1\right), \mathord{\text{D.Y}}\left(j\right)\right), \mathord{\text{rankTwist}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, j + 1\right), \mathord{\text{D.Y}}\left(j + 1\right)\right)\right)
$$

**Lean declaration (line 42)**

```lean
abbrev Data.thetaKernelY := pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
  (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))
```

## `Data.liftTame`

> The tame part of the character μ⁰_{j+1}ϑ^{j+1} of lift j + 1, a family of characters of the
> residue fields.

**Abbreviation**

define $\mathord{\text{Data.liftTame}}$ as $\mathord{\text{D.liftTamePart}}\left(\mathord{\text{.pow}}\left(\mathord{\text{ϑ}}, j + 1\right), j + 1\right)$.

$$
\mathord{\text{Data.liftTame}} = \mathord{\text{D.liftTamePart}}\left(\mathord{\text{.pow}}\left(\mathord{\text{ϑ}}, j + 1\right), j + 1\right)
$$

**Lean declaration (line 47)**

```lean
abbrev Data.liftTame := D.liftTamePart (.pow ϑ (j + 1)) (j + 1)
```

## `Data.thetaKernelY_omega_upsilonY`

> Let k, k' in K₀ for Y_j, Y_{j+1} have reductions g, g' with g'(1;0) = (1;0)g at all chosen
> places and places of Q. Then (k, k') multiplies `Data.upsilonY` by ∏ ψ(det g')/ψ(det g) over
> these places, ψ = `Data.liftTame`.

**Lemma**

For any parameter $k$, $k'$, $g$, $g'$, assuming $\mathord{\text{reduceFamily}}\left(\mathord{\text{\_}}, k\right)$ equals $g$ (denoted by $e$) and $\mathord{\text{reduceFamily}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, k'\right)$ equals $g'$ (denoted by $e'$) and For any parameter $x$, $g'\left(x\right).1.\mathord{\text{submatrix}}\left(\mathord{\text{id}}, \mathord{\text{D.inclY}}\left(j\right)\right)$ equals $\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{D.inclY}}\left(j\right)\right) \cdot g\left(x\right).1$ (denoted by $h$), $\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right).\omega\left(\left(\left(1, k\right), 1, k'\right), \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, j\right)\right)$ equals $\left(\prod_{x} \frac{\mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, g'\left(x\right).1.\mathord{\text{det}}\right)}{\mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, g\left(x\right).1.\mathord{\text{det}}\right)}\right) \cdot \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, j\right)$.

$$
\begin{gathered}
\forall\, k, k', g, g',\; e : \mathord{\text{reduceFamily}}\left(\mathord{\text{\_}}, k\right) = g,\; e' : \mathord{\text{reduceFamily}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, k'\right) = g',\; h : \forall\, x,\quad g'\left(x\right).1.\mathord{\text{submatrix}}\left(\mathord{\text{id}}, \mathord{\text{D.inclY}}\left(j\right)\right) = \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{D.inclY}}\left(j\right)\right) \cdot g\left(x\right).1, \\
\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right).\omega\left(\left(\left(1, k\right), 1, k'\right), \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, j\right)\right) = \left(\prod_{x} \frac{\mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, g'\left(x\right).1.\mathord{\text{det}}\right)}{\mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, g\left(x\right).1.\mathord{\text{det}}\right)}\right) \cdot \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, j\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma Data.thetaKernelY_omega_upsilonY {k k' g g'} (e : reduceFamily _ k = g) (e' :
  reduceFamily (D.levelPlaces ϑ).placeAt k' = g') (h : ∀ x, (g' x).1.submatrix id (D.inclY j) =
  inclMatrix _ (D.inclY j) * (g x).1) : (thetaKernelY ϑ j).ω ((1, k), 1, k') (upsilonY ϑ j) =
  (∏ x, liftTame ϑ j _ (g' x).1.det / liftTame ϑ j _ (g x).1.det) • upsilonY ϑ j
```

## `blockNumber`

> The number, from 0 to j, of the block containing an index: 0 on R and l on the l-th copy of
> T.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 66)**

```lean
def blockNumber {R T} : ∀ j, BlockIndex R T j →
  Fin (j + 1) | 0 => 0 | j + 1 => castSucc ∘ blockNumber j ⊕ᵥ fun _ ↦ last _
```

## `blockNumber_eq_zero`

**Lemma**

For any parameter $R$, $T$, parameter $j$, For any parameter $i$, $\mathord{@}\mathord{\text{blockNumber}}\left(R, T, j, i\right)$ equals $0$ if and only if $i$ belongs to $\mathord{\text{Set.range}}\left(\mathord{\text{BlockIndex.firstBlock}}\left(j\right)\right)$.

$$
\begin{gathered}
\forall\, R, T,\; j, \\
\forall\, i, \\
\mathord{@}\mathord{\text{blockNumber}}\left(R, T, j, i\right) = 0 \iff i \in \mathord{\text{Set.range}}\left(\mathord{\text{BlockIndex.firstBlock}}\left(j\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma blockNumber_eq_zero {R T} j : ∀ i, @blockNumber R T j i = 0 ↔ i ∈ Set.range
  (BlockIndex.firstBlock j)
```

## `Data.instNonemptyY`

**Typeclass instance**

provide an instance of $\mathord{\text{Nonempty}}\left(\mathord{\text{D.Y}}\left(j\right)\right)$.

$$
\mathord{\text{Nonempty}}\left(\mathord{\text{D.Y}}\left(j\right)\right)
$$

**Lean declaration (line 72)**

```lean
instance Data.instNonemptyY : Nonempty (D.Y j)
```

## `Data.FormY`

> The forms on U(Y_j) of the type given by the parameter `Data.paramY` and the signs of Y_j,
> with the Petersson product.

**Abbreviation**

define $\mathord{\text{Data.FormY}}$ as $\mathord{\text{D.spaceY}}\left(j\right).\mathord{\text{Form}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(j\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{Data.FormY}} = \mathord{\text{D.spaceY}}\left(j\right).\mathord{\text{Form}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(j\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 76)**

```lean
abbrev Data.FormY := (D.spaceY j).Form (typeKernel (D.paramY j) _)
```

## `Data.datumY`

> The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
> finite datum `Data.upsilonY`.

**Abbreviation**

define $\mathord{\text{Data.datumY}}$ as $\mathord{\text{D.spaceY}}\left(j\right).\mathord{\text{hom}}\left(\mathord{\text{D.spaceY}}\left(j + 1\right)\right).\mathord{\text{integrated}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridHarmonic}}\left(0, \mathord{\text{false}}, \mathord{\text{true}}, j, \mathord{\text{false}}, 0, j, 0, \mathord{\text{\_}}\right)\right), \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, j\right)\right)$.

$$
\mathord{\text{Data.datumY}} = \mathord{\text{D.spaceY}}\left(j\right).\mathord{\text{hom}}\left(\mathord{\text{D.spaceY}}\left(j + 1\right)\right).\mathord{\text{integrated}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridHarmonic}}\left(0, \mathord{\text{false}}, \mathord{\text{true}}, j, \mathord{\text{false}}, 0, j, 0, \mathord{\text{\_}}\right)\right), \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, j\right)\right)
$$

**Lean declaration (line 80)**

```lean
abbrev Data.datumY := ((D.spaceY j).hom (D.spaceY (j + 1))).integrated
  (polyVector _ (D.gridHarmonic 0 false true j false 0 j 0 _)) (upsilonY ϑ j)
```

## `Data.isArrow_datumY`

> For j < m the datum of lift j + 1 satisfies `IsArrow` both ways: the kernel has moderate
> growth, forms are rapid, the lift sends forms on Y_j to forms on Y_{j+1}, and the descent
> sends conjugate forms on Y_{j+1} to conjugate forms on Y_j.

**Lemma**

For any parameter $j$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{IsArrow}}\left(\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right), \mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(j\right), \mathord{\text{\_}}\right), \mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(\mathord{\text{\_}}\right), \mathord{\text{\_}}\right), \mathord{\text{datumY}}\left(\mathord{\text{ϑ}}, j\right)\right)$ holds and $\mathord{\text{IsArrow}}\left(\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{swap}}, \mathord{\text{star}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(\mathord{\text{\_}}\right), \mathord{\text{\_}}\right)\right), \mathord{\text{star}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(j\right), \mathord{\text{\_}}\right)\right), \mathord{\text{datumY}}\left(\mathord{\text{ϑ}}, j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, j,\; \mathord{\text{hj}} : j < \mathord{\text{D.m}}, \\
\mathord{\text{IsArrow}}\left(\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right), \mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(j\right), \mathord{\text{\_}}\right), \mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(\mathord{\text{\_}}\right), \mathord{\text{\_}}\right), \mathord{\text{datumY}}\left(\mathord{\text{ϑ}}, j\right)\right) \land \mathord{\text{IsArrow}}\left(\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{swap}}, \mathord{\text{star}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(\mathord{\text{\_}}\right), \mathord{\text{\_}}\right)\right), \mathord{\text{star}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramY}}\left(j\right), \mathord{\text{\_}}\right)\right), \mathord{\text{datumY}}\left(\mathord{\text{ϑ}}, j\right)\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma Data.isArrow_datumY {j} (hj : j < D.m) : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j)
  _) (typeKernel (D.paramY _) _) (datumY ϑ j) ∧ IsArrow (thetaKernelY ϑ j).swap
  (star (typeKernel (D.paramY _) _)) (star (typeKernel (D.paramY j) _)) (datumY ϑ j)
```

## `Data.liftY`

> Lift j + 1, from forms on Y_j to forms on Y_{j+1}: the theta lift with datum `Data.datumY`,
> multiplied by the index [K₀ : 𝒥_j], 𝒥_j = `Data.levelY`.

**Definition**

define $\mathord{\text{Data.liftY}}$ as $\left(\mathord{\text{stdLevelIndex}}\left(\mathord{\text{levelY}}\left(\mathord{\text{ϑ}}, j\right)\right) : \mathbb{C}\right) \cdot \mathord{\text{formLift}}\left(\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right), \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{datumY}}\left(\mathord{\text{ϑ}}, j\right)\right)$ with values of type $\mathord{\text{D.FormY}}\left(j\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.FormY}}\left(j + 1\right)$.

$$
\mathord{\text{Data.liftY}} = \left(\mathord{\text{stdLevelIndex}}\left(\mathord{\text{levelY}}\left(\mathord{\text{ϑ}}, j\right)\right) : \mathbb{C}\right) \cdot \mathord{\text{formLift}}\left(\mathord{\text{thetaKernelY}}\left(\mathord{\text{ϑ}}, j\right), \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{datumY}}\left(\mathord{\text{ϑ}}, j\right)\right)
$$

**Lean declaration (line 93)**

```lean
def Data.liftY : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  (stdLevelIndex (levelY ϑ j) : ℂ) • formLift (thetaKernelY ϑ j) _ _ (datumY ϑ j)
```

## `Data.lastResLevel`

> The subgroup of ∏ GL(Y_m mod w), over the chosen places, of elements that are 1 at the
> places above g and block upper triangular at Q.

This declaration is shown in the original Lean. Unsupported symbol then.

**Lean declaration (line 98)**

```lean
def Data.lastResLevel : Subgroup (∀ x, GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).placeAt x))) :=
  .pi .univ fun x ↦ parabolic (blockNumber _) ⊓ bif x.isLeft then ⊥ else ⊤
```

## `Data.liftChainY`

> The composite of the first j theta lifts along Y₀, …, Y_j for the twist ϑ, from forms of
> principal level g on Y₀ to forms on Y_j.

**Definition**

define $\mathord{\text{Data.liftChainY}}$ as $\mathord{\text{compUpTo}}\left(\mathord{\text{liftY}}\left(\mathord{\text{ϑ}}\right), j\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.principalForms}}\left(\mathord{\text{\_}}\right).\mathord{\text{subtype}}\right)$ with values of type $\mathord{\text{D.principalForms}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.FormY}}\left(j\right)$.

$$
\mathord{\text{Data.liftChainY}} = \mathord{\text{compUpTo}}\left(\mathord{\text{liftY}}\left(\mathord{\text{ϑ}}\right), j\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.principalForms}}\left(\mathord{\text{\_}}\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 103)**

```lean
def Data.liftChainY : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.principalForms _).subtype
```

## `Data.ι`

> The chain of lifts ι_μ, on all forms of principal level g on Y₀.

**Definition**

define $\mathord{\text{Data.ι}}$ as $\mathord{\text{Space.toAlgForm}}\left(\mathord{\text{\_}}, \mathord{\text{D.isHCParam\_Y}}\right).1 \circ \mathord{\text{ₗ}}\left(\mathord{\text{liftChainY}}, \mathord{\text{ϑ}}, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{Data.ι}} = \mathord{\text{Space.toAlgForm}}\left(\mathord{\text{\_}}, \mathord{\text{D.isHCParam\_Y}}\right).1 \circ \mathord{\text{ₗ}}\left(\mathord{\text{liftChainY}}, \mathord{\text{ϑ}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 107)**

```lean
def Data.ι := (Space.toAlgForm _ D.isHCParam_Y).1 ∘ₗ liftChainY ϑ _
```

## `Data.algFormRep_iota`

> If k ∈ K₀ on Y_m is block upper triangular at all chosen places, with block 0 equal to s ∈ 𝖦
> above g, then k·ι_μ y = ∏_w ∏_{l≥1} μ_{l,w}(det k_{ll}) · ι_μ(s·y).

**Lemma**

For any parameter $y$, $k$, $g$, parameter of type $\forall\, x,\quad g\left(x\right).1.\mathord{\text{BlockTriangular}}\left(\mathord{\text{blockNumber}}\left(\mathord{\text{\_}}\right)\right)$ $h$, assuming $\mathord{\text{reduceFamily}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, k\right)$ equals $g$ (denoted by $e$) and For any parameter $x$, $g\left(\mathord{\text{.inl}}\left(x\right)\right).1.\mathord{\text{submatrix}}\left(\mathord{\text{BlockIndex.firstBlock}}\left(\mathord{\text{\_}}\right), \mathord{\text{BlockIndex.firstBlock}}\left(\mathord{\text{\_}}\right)\right)$ equals $s\left(x\right).1$ (denoted by $h'$), $\mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{k.1}}, \iota\left(\mathord{\text{ϑ}}, y\right)\right)$ equals $\left(\prod_{x} \prod_{l : \mathord{\text{Fin}}\left(\mathord{\text{\_}}\right)} \mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, l, \mathord{\text{\_}}, g\left(x\right).1.\mathord{\text{toSquareBlock}}\left(\mathord{\text{blockNumber}}\left(\mathord{\text{\_}}\right), \mathord{\text{l.succ}}\right).\mathord{\text{det}}\right)\right) \cdot \iota\left(\mathord{\text{ϑ}}, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}, s, y\right)\right)$.

$$
\begin{gathered}
\forall\, y, k, g,\; e : \mathord{\text{reduceFamily}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, k\right) = g,\; h : \forall\, x,\quad g\left(x\right).1.\mathord{\text{BlockTriangular}}\left(\mathord{\text{blockNumber}}\left(\mathord{\text{\_}}\right)\right),\; h' : \forall\, x,\quad g\left(\mathord{\text{.inl}}\left(x\right)\right).1.\mathord{\text{submatrix}}\left(\mathord{\text{BlockIndex.firstBlock}}\left(\mathord{\text{\_}}\right), \mathord{\text{BlockIndex.firstBlock}}\left(\mathord{\text{\_}}\right)\right) = s\left(x\right).1, \\
\mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{k.1}}, \iota\left(\mathord{\text{ϑ}}, y\right)\right) = \left(\prod_{x} \prod_{l : \mathord{\text{Fin}}\left(\mathord{\text{\_}}\right)} \mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, l, \mathord{\text{\_}}, g\left(x\right).1.\mathord{\text{toSquareBlock}}\left(\mathord{\text{blockNumber}}\left(\mathord{\text{\_}}\right), \mathord{\text{l.succ}}\right).\mathord{\text{det}}\right)\right) \cdot \iota\left(\mathord{\text{ϑ}}, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}, s, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma Data.algFormRep_iota y k g (e : reduceFamily (D.levelPlaces ϑ).placeAt k = g) (h : ∀ x, (g
  x).1.BlockTriangular (blockNumber _)) (h' : ∀ x, (g (.inl x)).1.submatrix (BlockIndex.firstBlock
  _) (BlockIndex.firstBlock _) = (s x).1) : algFormRep _ _ k.1 (ι ϑ y) = (∏ x, ∏ l : Fin _, liftTame
  ϑ l _ ((g x).1.toSquareBlock (blockNumber _) l.succ).det) • ι ϑ (D.principalRep _ s y)
```

## `Data.lastLevelChar`

> The homomorphism `Data.lastResLevel` → ℂ sending κ to the product, over w chosen or in Q and
> blocks l ≥ 1, of μ_{l,w}(det κ_{ll}), μ_{l,w} the tame part of μ⁰_l ϑ^l.

**Definition**

define $\mathord{\text{Data.lastLevelChar}}$ as $\prod_{x} \prod_{l : \mathord{\text{Fin}}\left(\mathord{\text{\_}}\right)} \mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, l, \mathord{\text{\_}}\right).1.\mathord{\text{comp}}\left(\left(\mathord{\text{detMonoidHom.comp}}\left(\left(\mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{blockHom}}\left(\mathord{\text{\_}}, \mathord{\text{l.succ}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, x\right).\mathord{\text{restrict}}\left(\mathord{\text{\_}} \mapsto \left(\mathord{\cdot}\left(x, \left\langle  \right\rangle\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{lastResLevel}}\left(\mathord{\text{ϑ}}\right) \mathbin{\text{→*}} \mathbb{C}$.

$$
\mathord{\text{Data.lastLevelChar}} = \prod_{x} \prod_{l : \mathord{\text{Fin}}\left(\mathord{\text{\_}}\right)} \mathord{\text{liftTame}}\left(\mathord{\text{ϑ}}, l, \mathord{\text{\_}}\right).1.\mathord{\text{comp}}\left(\left(\mathord{\text{detMonoidHom.comp}}\left(\left(\mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{blockHom}}\left(\mathord{\text{\_}}, \mathord{\text{l.succ}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, x\right).\mathord{\text{restrict}}\left(\mathord{\text{\_}} \mapsto \left(\mathord{\cdot}\left(x, \left\langle  \right\rangle\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)
$$

**Lean declaration (line 135)**

```lean
def Data.lastLevelChar : lastResLevel ϑ →* ℂ := ∏ x, ∏ l : Fin _,
  (liftTame ϑ l _).1.comp (detMonoidHom.comp ((Units.coeHom
  _).comp ((blockHom _ l.succ).comp ((Pi.evalMonoidHom _ x).restrict fun _ ↦ (· x ⟨⟩ |>.1)))))
```

## `Data.iotaAtLevel`

> The map ι_μ with its target restricted to the space of algebraic forms on Y_m
> of level `Data.lastResLevel` and its character `Data.lastLevelChar`.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 141)**

```lean
def Data.iotaAtLevel : D.principalForms (D.spaceY 0) →ₗ[ℂ] LevelPlaces.LevelForm _ _ (lastLevelChar
  ϑ) D.columnsY (D.lastEntry D.m) :=
  (ι ϑ).codRestrict _ fun y ↦ mem_levelSpace.2 fun k ↦ have h := (mem_levelOf.1 k.2).2
  by simpa [lastLevelChar] using! algFormRep_iota ϑ 1 y _ _ rfl (h · ⟨⟩ |>.1) fun x ↦
    (h (.inl x) ⟨⟩).2 ▸ submatrix_one_embedding _
```

## `Data.groupLift`

> For s in 𝖦, a chosen element of K₀ on Y_m reducing to diag(s, 1) at the places above g and
> to 1 at Q.

**Definition**

define $\mathord{\text{Data.groupLift}}$ as $\mathord{\text{liftResidue}}\left(\mathord{\text{firstBlockHom}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right), \mathord{@}\mathord{\text{BlockIndex.firstBlock}}\left(\mathord{\text{\_}}, \mathord{\text{Fin}}\left(\mathord{\text{D.t}}\right), \mathord{\text{D.m}}\right), s\right)\right)$.

$$
\mathord{\text{Data.groupLift}} = \mathord{\text{liftResidue}}\left(\mathord{\text{firstBlockHom}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right), \mathord{@}\mathord{\text{BlockIndex.firstBlock}}\left(\mathord{\text{\_}}, \mathord{\text{Fin}}\left(\mathord{\text{D.t}}\right), \mathord{\text{D.m}}\right), s\right)\right)
$$

**Lean declaration (line 149)**

```lean
def Data.groupLift :=
  liftResidue (firstBlockHom (D.levelPlaces ϑ) (@BlockIndex.firstBlock _ (Fin D.t) D.m) s)
```

## `Data.iota_principalRep`

> The chain of lifts ι_μ commutes with the group 𝖦: ι_μ(s·y) is the right translate of ι_μ(y)
> by the finite element `Data.groupLift` attached to s.

**Lemma**

For any parameter $y$, $\iota\left(\mathord{\text{ϑ}}, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}, s, y\right)\right)$ equals $\mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{groupLift}}\left(\mathord{\text{ϑ}}, s\right), \iota\left(\mathord{\text{ϑ}}, y\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\iota\left(\mathord{\text{ϑ}}, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}, s, y\right)\right) = \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{groupLift}}\left(\mathord{\text{ϑ}}, s\right), \iota\left(\mathord{\text{ϑ}}, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma Data.iota_principalRep y : ι ϑ (D.principalRep _ s y) =
  algFormRep _ _ (groupLift ϑ s) (ι ϑ y)
```

## `card_parabolic_blockNumber`

**Lemma**

For any parameter $j$, There exists parameter $k$ such that For any parameter $R$, assuming $R$ is a commutative ring, $\mathord{\text{Nat.card}}\left(\mathord{\text{parabolic}}\left(\left(R := R\right), \mathord{@}\mathord{\text{blockNumber}}\left(N, T, j\right)\right)\right)$ equals $\mathord{\text{.card}}\left(\mathord{\text{GL}}\left(N, R\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{GL}}\left(T, R\right)\right)^{j} \cdot \mathord{\text{.card}}\left(R\right)^{k}$.

$$
\begin{gathered}
\forall\, j, \\
\exists\, k,\quad \forall\, R,\;\left[\mathord{\text{CommRing}}\left(R\right)\right],\quad \mathord{\text{Nat.card}}\left(\mathord{\text{parabolic}}\left(\left(R := R\right), \mathord{@}\mathord{\text{blockNumber}}\left(N, T, j\right)\right)\right) = \mathord{\text{.card}}\left(\mathord{\text{GL}}\left(N, R\right)\right) \cdot \mathord{\text{.card}}\left(\mathord{\text{GL}}\left(T, R\right)\right)^{j} \cdot \mathord{\text{.card}}\left(R\right)^{k}
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma card_parabolic_blockNumber j : ∃ k, ∀ R [CommRing R], Nat.card (parabolic (R :=
  R) (@blockNumber N T j)) = .card (GL N R) * .card (GL T R) ^ j * .card R ^ k
```

## `LevelPlaces.ker_reductionK₀_eq`

**Lemma**

For any type $N$, assuming $N$ is a finite type, $\mathord{\text{X.levelModulus}}\left(1\right).\mathord{\text{reductionK₀.ker}}$ equals $\mathord{\text{reduceFamily}}\left(\left(n := N\right), \mathord{\text{X.placeAt}}\right).\mathord{\text{ker}}$.

$$
\begin{gathered}
\forall\, N : \mathord{\text{Type}},\; \left[\mathord{\text{Fintype}}\left(N\right)\right], \\
\mathord{\text{X.levelModulus}}\left(1\right).\mathord{\text{reductionK₀.ker}} = \mathord{\text{reduceFamily}}\left(\left(n := N\right), \mathord{\text{X.placeAt}}\right).\mathord{\text{ker}}
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma LevelPlaces.ker_reductionK₀_eq {N : Type} [Fintype N] : (X.levelModulus 1).reductionK₀.ker =
  (reduceFamily (n := N) X.placeAt).ker
```

## `LevelPlaces.card_levelModulus_resRing`

**Lemma**

For any parameter $e$, $\mathord{\text{Fintype.card}}\left(\mathord{\text{X.levelModulus}}\left(e\right).\mathord{\text{ResRing}}\right)$ equals $\left(\prod_{i} \mathord{\text{X.chosenPlace}}\left(i\right).q\right)^{e} \cdot \left(\prod_{i} \mathord{\text{X.twistPlace}}\left(i\right).q\right)$.

$$
\begin{gathered}
\forall\, e, \\
\mathord{\text{Fintype.card}}\left(\mathord{\text{X.levelModulus}}\left(e\right).\mathord{\text{ResRing}}\right) = \left(\prod_{i} \mathord{\text{X.chosenPlace}}\left(i\right).q\right)^{e} \cdot \left(\prod_{i} \mathord{\text{X.twistPlace}}\left(i\right).q\right)
\end{gathered}
$$

**Lean declaration (line 179)**

```lean
lemma LevelPlaces.card_levelModulus_resRing e : Fintype.card (X.levelModulus e).ResRing =
  (∏ i, (X.chosenPlace i).q) ^ e * ∏ i, (X.twistPlace i).q
```

## `LevelPlaces.card_GL_levelModulus`

**Lemma**

$\mathord{\text{Fintype.card}}\left(\mathord{\text{GL}}\left(N, \mathord{\text{X.levelModulus}}\left(1\right).\mathord{\text{ResRing}}\right)\right)$ equals $\mathord{\text{stdLevelIndex}}\left(\mathord{\text{levelOf}}\left(\left(n := N\right), \mathord{\text{X.placeAt}}, \bot\right)\right)$.

$$
\mathord{\text{Fintype.card}}\left(\mathord{\text{GL}}\left(N, \mathord{\text{X.levelModulus}}\left(1\right).\mathord{\text{ResRing}}\right)\right) = \mathord{\text{stdLevelIndex}}\left(\mathord{\text{levelOf}}\left(\left(n := N\right), \mathord{\text{X.placeAt}}, \bot\right)\right)
$$

**Lean declaration (line 183)**

```lean
lemma LevelPlaces.card_GL_levelModulus : Fintype.card (GL N (X.levelModulus 1).ResRing) =
  stdLevelIndex (levelOf (n := N) X.placeAt ⊥)
```

## `Data.gradingY`

> For k < m, a chosen grading of Y_k as X_k plus a string of length m − 1 − k, with the
> indexing `Data.indexEquivY` and the constant c = −(ȷgϖ)⁻¹, ϖ a generator of the different.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 193)**

```lean
def Data.gradingY k (hk : k ≤ 2 * D.ϱ + 1 := by omega) := (⟨D.indexEquivY k (by grind), by grind
  [spaceY], by simp [ne], -(WeilData.j * (D.gProd * P.ϖ D.s) : D.E)⁻¹, by
    simp [ne, ne_zero_of_differentIdeal_eq_span P.different_eq_span_varpi,
      ← coe_star_ringOfIntegers, P.star_ϖ]⟩ : Grading (D.spaceY k) D.N _ _)
```

## `Data.lastGrading`

> For M = m, the presentation of Y_M as a space of rank n_M − 1 in grade 0 plus a string of
> length 0.

This declaration is shown in the original Lean. Unsupported symbol ▸.

**Lean declaration (line 200)**

```lean
def Data.lastGrading {M} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 := e ▸ by
  use .trans (.sumEmpty ..) D.lastIndexEquiv.symm,
    D.isStd_spaceY.std_induction (funext₂ ?_), ?_, 1 <;> simp [gradedGram, ne]
```

## `Data.pairEvalY`

> The finite evaluation `ArrowPair.finEval` of the pair of arrows Y_{2i} → Y_{2i+1} → Y_{2i+2}:
> for the middle pair if i < ϱ, the last pair if i = ϱ, and 0 beyond.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 206)**

```lean
def Data.pairEvalY i := by refine if _ : i < D.ϱ then (middlePair (D.gradingY (2 * i))
  (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2)) ?_ ?_ ?_).finEval else if _ : D.ϱ =
  i then (lastPair (D.gradingY _) (D.gradingY _) (D.lastGrading ?_) ?_ ?_
  congr($D.π_mul_star) ?_).finEval else 0 <;> (try simp [gradingY]) <;> grind
```

## `Data.cutBound`

> The natural number g^{f𝗇²}, with g = g₀g₁, f the number of infinite places, 𝗇 = `Data.n` m.

**Abbreviation**

define $\mathord{\text{Data.cutBound}}$ as $\mathord{\text{D.gProd}}^{\mathord{\text{D.f}} \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)^{2}}$.

$$
\mathord{\text{Data.cutBound}} = \mathord{\text{D.gProd}}^{\mathord{\text{D.f}} \cdot \mathord{\text{D.n}}\left(\mathord{\text{D.m}}\right)^{2}}
$$

**Lean declaration (line 212)**

```lean
abbrev Data.cutBound := D.gProd ^ (D.f * D.n D.m ^ 2)
```

## `Data.translatedUpsilon`

> For a tuple y of finite adelic group elements of the Y_k, the family of finite data Υ on
> Hom(Y_k, Y_{k+1}) moved by y under the twisted Weil action.

**Definition**

Given parameter $\mathord{\text{ϑ}}$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $y$, parameter $k$, define $\mathord{\text{Data.translatedUpsilon}}\left(\mathord{\text{ϑ}}, y, k\right)$ as $\mathord{\text{liftWeilFin}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, k + 1\right), \left(y\left(k\right), y\left(\mathord{\text{\_}}\right)\right), \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, k\right)\right)$.

$$
\mathord{\text{Data.translatedUpsilon}}\left(\mathord{\text{ϑ}}, y, k\right) = \mathord{\text{liftWeilFin}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, k + 1\right), \left(y\left(k\right), y\left(\mathord{\text{\_}}\right)\right), \mathord{\text{upsilonY}}\left(\mathord{\text{ϑ}}, k\right)\right)
$$

**Lean declaration (line 216)**

```lean
def Data.translatedUpsilon ϑ (y : ∀ _, _) k :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y _) (upsilonY ϑ k)
```

## `Data.evaluatedDatum`

> The finite evaluation `Data.pairEvalY` of pair i on the data of lifts 2i+1 and 2i+2, moved by
> (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `Data.translatedUpsilon`.

**Definition**

Given parameter $\mathord{\text{ϑ}}$, $y$, $i$, define $\mathord{\text{Data.evaluatedDatum}}\left(\mathord{\text{ϑ}}, y, i\right)$ as $\mathord{\text{D.pairEvalY}}\left(i, \mathord{\text{arrowProduct}}\left(\mathord{\text{translatedUpsilon}}\left(\mathord{\text{ϑ}}, y, \mathord{\text{\_}}\right).1, \mathord{\text{translatedUpsilon}}\left(\mathord{\text{ϑ}}, y, \mathord{\text{\_}}\right).1\right)\right)$.

$$
\mathord{\text{Data.evaluatedDatum}}\left(\mathord{\text{ϑ}}, y, i\right) = \mathord{\text{D.pairEvalY}}\left(i, \mathord{\text{arrowProduct}}\left(\mathord{\text{translatedUpsilon}}\left(\mathord{\text{ϑ}}, y, \mathord{\text{\_}}\right).1, \mathord{\text{translatedUpsilon}}\left(\mathord{\text{ϑ}}, y, \mathord{\text{\_}}\right).1\right)\right)
$$

**Lean declaration (line 221)**

```lean
def Data.evaluatedDatum ϑ y i :=
  D.pairEvalY i (arrowProduct (translatedUpsilon ϑ y _).1 (translatedUpsilon ϑ y _).1)
```

## Lean context

```lean
noncomputable section

open Fin Kf MatMul Matrix NeZero

section

variable {P} {D : Data P} (ϑ : D.TameChar) (j) (s : D.G) (N T : Type) [Fintype N] [Fintype T] {E}
  [Field E] [CMType E] (X : LevelPlaces E)

end

variable {P} {D : Data P}
```
