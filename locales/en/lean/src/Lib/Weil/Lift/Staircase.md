# Mathematical notes on `Staircase.lean`

Source file `src/Lib/Weil/Lift/Staircase.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. Only one
> direction is proved, namely that harmonic highest vectors, such as products of leading minors, have
> matrix coefficients that extend holomorphically with an explicit weight. No decomposition theorem is
> proved. Source: M. Kashiwara, M. Vergne, On the Segal–Shale–Weil representations and harmonic
> polynomials, Invent. Math. 44 (1978) 1–48, III 6.3, 7.2; Davidson 1987, Prop. 2.2, Thm 2.9.
> 
> Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
> Lib.Weil.Lift.Edge).
> 
> This file: Holomorphic Fock vectors and kernels; automorphic functions of a level, basic API.
> Dictionary between residue-matrix functions, moduli and named Weil data; finite Fourier expansion. A
> rapidly decreasing function of a level times a theta kernel keeps both properties. Products of
> minors are joint harmonic highest vectors for (U(p,q), U(n)), Kashiwara–Vergne.

## `traceChar`

> The additive character y ↦ ψ(tr(yu)) of matrices modulo 𝔪 attached to the matrix u, with ψ
> the chosen primitive additive character of O_E/𝔪.

**Definition**

Given an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{\_}}, \mathord{\text{𝔪.ResRing}}\right)$ $u$, parameter of type $\mathord{\text{Matrix}}\left(n', n, \mathord{\text{𝔪.ResRing}}\right)$ $y$, define $\mathord{\text{traceChar}}\left(\mathord{\text{𝔪}}, u, y\right)$ as $\mathord{\text{𝔪.primAddChar}}\left(\left(y \cdot u\right).\mathord{\text{trace}}\right)$.

$$
\mathord{\text{traceChar}}\left(\mathord{\text{𝔪}}, u, y\right) = \mathord{\text{𝔪.primAddChar}}\left(\left(y \cdot u\right).\mathord{\text{trace}}\right)
$$

**Lean declaration (line 28)**

```lean
noncomputable def traceChar [WeilData E] {𝔪 : Modulus E} (u : Matrix n _ 𝔪.ResRing) (y :
  Matrix n' n 𝔪.ResRing) := 𝔪.primAddChar (y * u).trace
```

## `holomorphicData`

> The subspace of Fock vectors v such that x ↦ ℓ(Ω(x,1)v)
> (Ω = `realPairWeil` γ e) is holomorphic of weight u for the
> order o, for every bounded linear functional ℓ.

**Definition**

define $\mathord{\text{holomorphicData}}$ as $\left\{ v \;\middle|\; \forall\, \mathord{\text{ℓ}} : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\quad \mathord{\text{IsHolOfWeight}}\left(s, o, u, \left(\mathord{\text{ℓ}} \mathbin{<\!|} \mathord{\text{realPairWeil}}\left(\gamma, e, \left\langle \mathord{\cdot}, 1 \right\rangle, v\right)\right)\right) \right\}$ with values of type $\mathord{\text{Set}}\left(\mathord{\text{PairFock}}\left(E, s, s'\right)\right)$.

$$
\mathord{\text{holomorphicData}} = \left\{ v \;\middle|\; \forall\, \mathord{\text{ℓ}} : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathbb{C},\quad \mathord{\text{IsHolOfWeight}}\left(s, o, u, \left(\mathord{\text{ℓ}} \mathbin{<\!|} \mathord{\text{realPairWeil}}\left(\gamma, e, \left\langle \mathord{\cdot}, 1 \right\rangle, v\right)\right)\right) \right\}
$$

**Lean declaration (line 42)**

```lean
def holomorphicData : Set (PairFock E s s') := {v | ∀ ℓ : _ →L[ℂ] ℂ,
  IsHolOfWeight s o u (ℓ <| realPairWeil γ e ⟨·, 1⟩ v)}
```

## `IsAdelicHol`

> For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group is holomorphic of
> weight u for the order o (`IsHolOfWeight`).

**Definition**

define $\mathord{\text{IsAdelicHol}}$ as $\forall\, g,\quad \mathord{\text{IsHolOfWeight}}\left(s, o', u', \left(F' \mathbin{<\!|} g \cdot \left\langle \mathord{\cdot}, 1 \right\rangle\right)\right)$.

$$
\mathord{\text{IsAdelicHol}} = \forall\, g,\quad \mathord{\text{IsHolOfWeight}}\left(s, o', u', \left(F' \mathbin{<\!|} g \cdot \left\langle \mathord{\cdot}, 1 \right\rangle\right)\right)
$$

**Lean declaration (line 47)**

```lean
def IsAdelicHol := ∀ g, IsHolOfWeight s o' u' (F' <| g * ⟨·, 1⟩)
```

## `rapidOfLevel`

> The space of automorphic functions of rapid decay for V that are right invariant under the
> principal level K(a).

**Definition**

define $\mathord{\text{rapidOfLevel}}$ as $\mathord{\text{V'.rapidFunctions.1}} \sqcap \mathord{\text{Representation.invariants}}\left(\mathord{\text{finRightRep}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{principalLevel}}\left(n, a'\right).\mathord{\text{subtype}}\right)\right)$.

$$
\mathord{\text{rapidOfLevel}} = \mathord{\text{V'.rapidFunctions.1}} \sqcap \mathord{\text{Representation.invariants}}\left(\mathord{\text{finRightRep}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{principalLevel}}\left(n, a'\right).\mathord{\text{subtype}}\right)\right)
$$

**Lean declaration (line 53)**

```lean
noncomputable def rapidOfLevel := V'.rapidFunctions.1 ⊓ Representation.invariants
  ((finRightRep ..).comp (principalLevel n a').subtype)
```

## `prod_mem_holomorphicData`

> Known result: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors.

**Lemma**

For any parameter of type $\mathord{\text{IsPosFirstOrder}}\left(s, o\right)$ $\mathord{\text{ho}}$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $P$, $l'$, $\nu$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{HCParam}}\left(s\right)$ $l$, parameter of type $\forall\, w,\quad \mathord{\text{std}}\left(\left(R := n'\right), 1, s, \gamma\left(w\right), -e\left(w\right)\right).\mathord{\text{IsJointHighest}}\left(l'\left(w\right), -l\left(w\right), P\left(w\right), \nu\left(w\right), u\left(w\right)\right)$ $h$, parameter $Q$, assuming For any parameter $w$, $a$, $b$, if $s\left(a\right)$ equals $s\left(b\right)$ and $o\left(a\right)$ is less than $o\left(b\right)$, then $l\left(w, a\right)$ is less than $l\left(w, b\right)$ (denoted by $\mathord{\text{hl}}$) and $Q$ equals $\prod_{w} P\left(w\right).\mathord{\text{rename}}\left(\left(w, \mathord{\cdot}\right)\right)$ (denoted by $q$), $Q$ does not equal $0$ and $\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right)$ belongs to $\mathord{\text{holomorphicData}}\left(s, 1, o, u, \gamma, e\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ho}} : \mathord{\text{IsPosFirstOrder}}\left(s, o\right),\; P, l', \nu : \mathord{\text{\_}} \to \mathord{\text{\_}},\; l : \mathord{\text{\_}} \to \mathord{\text{HCParam}}\left(s\right),\; \mathord{\text{hl}} : \forall\, w, a, b,\quad s\left(a\right) = s\left(b\right) \Longrightarrow o\left(a\right) < o\left(b\right) \Longrightarrow l\left(w, a\right) < l\left(w, b\right),\; h : \forall\, w,\quad \mathord{\text{std}}\left(\left(R := n'\right), 1, s, \gamma\left(w\right), -e\left(w\right)\right).\mathord{\text{IsJointHighest}}\left(l'\left(w\right), -l\left(w\right), P\left(w\right), \nu\left(w\right), u\left(w\right)\right),\; Q,\; q : Q = \prod_{w} P\left(w\right).\mathord{\text{rename}}\left(\left(w, \mathord{\cdot}\right)\right), \\
Q \ne 0 \land \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, Q\right) \in \mathord{\text{holomorphicData}}\left(s, 1, o, u, \gamma, e\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma prod_mem_holomorphicData (ho : IsPosFirstOrder s o) {P l' ν : _ → _} {l : _ → HCParam s} (hl :
  ∀ w a b, s a = s b → o a < o b → l w a < l w b) (h : ∀ w, (std (R := n') 1 s (γ w)
  (-e w)).IsJointHighest (l' w) (-l w) (P w) (ν w) (u w)) {Q} (q : Q = ∏ w, (P w).rename (w, ·)) :
  Q ≠ 0 ∧ polyVector _ Q ∈ holomorphicData s 1 o u γ e
```

## `mem_holomorphicData_of_highestVector`

> Let the linear map f to the Fock space intertwine the conjugate of the representation of
> weight (κ, e′) of the definite second group with its Weil action. If f of the highest vector
> is holomorphic of weight u, so is every f(ξ̄).

**Lemma**

For any parameter $\kappa$, $e'$, $l$, $\xi$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $f$, parameter of type $\forall\, w,\quad l\left(w\right).\mathord{\text{Injective}}$ $\mathord{\text{hl}}$, assuming For any parameter $y$, $\xi$, $\mathord{\text{realPairWeil}}\left(\gamma, e, \left(1, y\right), f\left(\mathord{\text{star}}\left(\xi\right)\right)\right)$ equals $f\left(\mathord{\text{star}}\left(\mathord{\text{conjWeylRep}}\left(\left(n := n'\right), \kappa, e', y, \xi\right)\right)\right)$ (denoted by $\mathord{\text{law}}$) and $f\left(\mathord{\text{highestVector}}\left(\kappa, l\right)\right)$ belongs to $\mathord{\text{holomorphicData}}\left(s, 1, o, u, \gamma, e\right)$ (denoted by $h$), $f\left(\xi\right)$ belongs to $\mathord{\text{holomorphicData}}\left(s, 1, o, u, \gamma, e\right)$.

$$
\begin{gathered}
\forall\, \kappa, e', l, \xi,\; f : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\; \mathord{\text{hl}} : \forall\, w,\quad l\left(w\right).\mathord{\text{Injective}},\; \mathord{\text{law}} : \forall\, y, \xi,\quad \mathord{\text{realPairWeil}}\left(\gamma, e, \left(1, y\right), f\left(\mathord{\text{star}}\left(\xi\right)\right)\right) = f\left(\mathord{\text{star}}\left(\mathord{\text{conjWeylRep}}\left(\left(n := n'\right), \kappa, e', y, \xi\right)\right)\right),\; h : f\left(\mathord{\text{highestVector}}\left(\kappa, l\right)\right) \in \mathord{\text{holomorphicData}}\left(s, 1, o, u, \gamma, e\right), \\
f\left(\xi\right) \in \mathord{\text{holomorphicData}}\left(s, 1, o, u, \gamma, e\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma mem_holomorphicData_of_highestVector {κ e' l ξ} (f : _ →ₗ[ℂ] _) (hl : ∀ w, (l w).Injective)
  (law : ∀ y ξ, realPairWeil γ e (1, y) (f (star ξ)) = f (star (conjWeylRep (n := n') κ e' y ξ)))
  (h : f (highestVector κ l) ∈ holomorphicData s 1 o u γ e) : f ξ ∈ holomorphicData s 1 o u γ e
```

## `isAdelicHol_pairTheta`

**Lemma**

For any parameter of type $n' \to \mathord{\text{\_}}$ $s'$, parameter $S$, $T$, $a$, $b$, $\varphi$, $\psi$, $v$, $f$, $k$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{AutChar.HasWeight}}\left(a, \gamma, \varphi\right)$ is available and $v$ belongs to $\mathord{\text{holomorphicData}}\left(s, s', o, u, \gamma, e\right)$ (denoted by $h$) and an instance of $\mathord{\text{AutChar.HasWeight}}\left(b, e, \psi\right)$ is available, $\mathord{\text{IsAdelicHol}}\left(o, u, \left(\mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right), \left\langle \mathord{\cdot}, k \right\rangle\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, s' : n' \to \mathord{\text{\_}},\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; S, T, a, b, \varphi, \psi, v, f, k,\; \left[\mathord{\text{AutChar.HasWeight}}\left(a, \gamma, \varphi\right)\right],\; h : v \in \mathord{\text{holomorphicData}}\left(s, s', o, u, \gamma, e\right),\; \left[\mathord{\text{AutChar.HasWeight}}\left(b, e, \psi\right)\right], \\
\mathord{\text{IsAdelicHol}}\left(o, u, \left(\mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right), \left\langle \mathord{\cdot}, k \right\rangle\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma isAdelicHol_pairTheta {s' : n' → _} [WeilData E] {S T a b φ ψ v f k} [AutChar.HasWeight a γ φ]
    (h : v ∈ holomorphicData s s' o u γ e) [AutChar.HasWeight b e ψ] :
  IsAdelicHol o u (pairTheta S T a b (integrated _ v f) ⟨·, k⟩)
```

## `maxOpNorm`

> For an element u of the archimedean group, the maximum over infinite places of the operator
> norm of the matrix of u at that place.

**Abbreviation**

Given type $E$, $n$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, $n$ is a finite type, parameter of type $n \to \mathord{\text{ℤˣ}}$ $s$, parameter of type $\mathord{\text{GInf}}\left(E, s\right)$ $u$, define $\mathord{\text{maxOpNorm}}\left(E, n, s, u\right)$ as $\left\lVert \left(u\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right) \right\rVert$.

$$
\mathord{\text{maxOpNorm}}\left(E, n, s, u\right) = \left\lVert \left(u\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right) \right\rVert
$$

**Lean declaration (line 89)**

```lean
noncomputable abbrev maxOpNorm {E n : Type} [Field E] [NumberField E] [Fintype n] {s : n → ℤˣ}
    (u : GInf E s) := ‖(u · |>.1.1)‖
```

## `star_mem_rapidOfLevel`

**Lemma**

assuming $F$ belongs to $\mathord{\text{rapidOfLevel}}\left(V, a\right)$ (denoted by $h$), $\mathord{\text{star}}\left(F\right)$ belongs to $\mathord{\text{rapidOfLevel}}\left(V, a\right)$.

$$
\begin{gathered}
\forall\, h : F \in \mathord{\text{rapidOfLevel}}\left(V, a\right), \\
\mathord{\text{star}}\left(F\right) \in \mathord{\text{rapidOfLevel}}\left(V, a\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma star_mem_rapidOfLevel (h : F ∈ rapidOfLevel V a) :
    star F ∈ rapidOfLevel V a
```

## `mul_sum_mem_rapidOfLevel`

**Lemma**

assuming For any parameter $i$, $F \cdot f\left(i\right)$ belongs to $\mathord{\text{rapidOfLevel}}\left(V, a\right)$ (denoted by $h$), $F \cdot \left(\sum_{i} c\left(i\right) \cdot f\left(i, \mathord{\cdot}\right)\right)$ belongs to $\mathord{\text{rapidOfLevel}}\left(V, a\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad F \cdot f\left(i\right) \in \mathord{\text{rapidOfLevel}}\left(V, a\right), \\
F \cdot \left(\sum_{i} c\left(i\right) \cdot f\left(i, \mathord{\cdot}\right)\right) \in \mathord{\text{rapidOfLevel}}\left(V, a\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma mul_sum_mem_rapidOfLevel (h : ∀ i, F * f i ∈ rapidOfLevel V a) :
  F * (∑ i, c i * f i ·) ∈ rapidOfLevel V a
```

## `integral_mul_sum_const_mul`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 99)**

```lean
lemma integral_mul_sum_const_mul (h : ∀ i, F * f i ∈ rapidOfLevel V a) : ∫ x, F x * ∑ i,
  c i * f i x ∂V.quotMeasure = ∑ i, c i * ∫ x, F x * f i x ∂V.quotMeasure := by
  simpa [mul_sum, mul_left_comm, ← integral_const_mul] using
              integral_finsetSum _ fun i _ ↦ ((h i).1.2.integrable (h i).1.1.1).const_mul _
```

## `residueDatum_congr`

> If the entries of y and x differ by elements of absolute value less than 1 at each place w
> i, then `residueDatum` w f takes the same value at y and at x.

**Lemma**

assuming For any parameter $i$, $p$, $\mathord{\text{Valued.v}}\left(\left(y - x\right)\left(p, w\left(i\right)\right)\right)$ is less than $1$ (denoted by $h$), $\mathord{\text{residueDatum}}\left(w, f, y\right)$ equals $\mathord{\text{residueDatum}}\left(w, f, x\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, i, p,\quad \mathord{\text{Valued.v}}\left(\left(y - x\right)\left(p, w\left(i\right)\right)\right) < 1, \\
\mathord{\text{residueDatum}}\left(w, f, y\right) = \mathord{\text{residueDatum}}\left(w, f, x\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma residueDatum_congr (h : ∀ i p, Valued.v ((y - x) p (w i)) < 1) : residueDatum w f y =
  residueDatum w f x
```

## `reductionK₀_map_modulusResidue`

**Lemma**

For any parameter $\mathord{\text{𝔪}}$, parameter $w$, parameter $h$, parameter of type $\mathord{\text{Kf}}\left(E, n\right)$ $k$, $\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔪}}, k\right).1.\mathord{\text{map}}\left(\mathord{\text{modulusResidue}}\left(\mathord{\text{\_}}, h\right)\right)$ equals $\mathord{\text{Kf.reduceAt}}\left(w, k\right).1$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔪}},\; w,\; h,\; k : \mathord{\text{Kf}}\left(E, n\right), \\
\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔪}}, k\right).1.\mathord{\text{map}}\left(\mathord{\text{modulusResidue}}\left(\mathord{\text{\_}}, h\right)\right) = \mathord{\text{Kf.reduceAt}}\left(w, k\right).1
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
@[simp] lemma reductionK₀_map_modulusResidue 𝔪 {w} h (k : Kf E n) : (reductionK₀ 𝔪 k).1.map
  (modulusResidue _ h) = (Kf.reduceAt w k).1
```

## `liftFn_eq_residueDatum`

**Lemma**

For any parameter $f$, assuming $\mathord{\text{places}}\left(\mathord{\text{𝔪}}\right)$ equals $\mathord{\text{Set.range}}\left(w\right)$ (denoted by $\mathord{\text{hS}}$), $\mathord{\text{𝔪.liftFn}}\left(\left(\left(f\left(i \mapsto \mathord{\text{.map}}\left(\mathord{\cdot}, \mathord{\text{modulusResidue}}\left(\mathord{\text{\_}}, \mathord{\text{hS.ge}}\left(\left\langle i, \mathord{\text{rfl}} \right\rangle\right)\right)\right)\right)\right) \circ \mathord{@}\mathord{\text{vecToMat}}\left(n, n', \mathord{\text{\_}}\right)\right)\right)$ equals $\mathord{\text{residueDatum}}\left(w, f\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{places}}\left(\mathord{\text{𝔪}}\right) = \mathord{\text{Set.range}}\left(w\right),\; f, \\
\mathord{\text{𝔪.liftFn}}\left(\left(\left(f\left(i \mapsto \mathord{\text{.map}}\left(\mathord{\cdot}, \mathord{\text{modulusResidue}}\left(\mathord{\text{\_}}, \mathord{\text{hS.ge}}\left(\left\langle i, \mathord{\text{rfl}} \right\rangle\right)\right)\right)\right)\right) \circ \mathord{@}\mathord{\text{vecToMat}}\left(n, n', \mathord{\text{\_}}\right)\right)\right) = \mathord{\text{residueDatum}}\left(w, f\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma liftFn_eq_residueDatum (hS : places 𝔪 = Set.range w) f :
  𝔪.liftFn ((f fun i ↦ .map · (modulusResidue _ (hS.ge ⟨i, rfl⟩))) ∘ @vecToMat n n' _) =
  residueDatum w f
```

## `exists_modulus_places_eq`

**Lemma**

assuming For any parameter $i$, $j$, $\mathord{\text{star}}\left(w\left(i\right)\right)$ does not equal $w\left(j\right)$ (denoted by $\mathord{\text{hw}}$), There exists parameter $\mathord{\text{𝔪}}$ such that $\mathord{\text{places}}\left(\mathord{\text{𝔪}}\right)$ equals $\mathord{\text{Set.range}}\left(w\right)$ and $\mathord{\text{univ.inf}}\left(\left(w\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)$ is less than or equal to $\mathord{\text{𝔪.ideal}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \forall\, i, j,\quad \mathord{\text{star}}\left(w\left(i\right)\right) \ne w\left(j\right), \\
\exists\, \mathord{\text{𝔪}},\quad \mathord{\text{places}}\left(\mathord{\text{𝔪}}\right) = \mathord{\text{Set.range}}\left(w\right) \land \mathord{\text{univ.inf}}\left(\left(w\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right) \le \mathord{\text{𝔪.ideal}}
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma exists_modulus_places_eq (hw : ∀ i j, star (w i) ≠ w j) : ∃ 𝔪, places 𝔪 = Set.range w ∧
  univ.inf (w · |>.1) ≤ 𝔪.ideal
```

## `isSchwartzBruhat_residueDatum`

**Lemma**

assuming For any parameter $i$, $j$, $\mathord{\text{star}}\left(w\left(i\right)\right)$ does not equal $w\left(j\right)$ (denoted by $\mathord{\text{hw}}$), $\mathord{\text{IsSchwartzBruhat}}\left(\mathord{\text{Set.range}}\left(w\right), \mathord{\text{residueDatum}}\left(w, f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \forall\, i, j,\quad \mathord{\text{star}}\left(w\left(i\right)\right) \ne w\left(j\right), \\
\mathord{\text{IsSchwartzBruhat}}\left(\mathord{\text{Set.range}}\left(w\right), \mathord{\text{residueDatum}}\left(w, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma isSchwartzBruhat_residueDatum (hw : ∀ i j, star (w i) ≠ w j) :
  IsSchwartzBruhat (Set.range w) (residueDatum w f)
```

## `modDatum_vacVector`

> With the Gaussian vacuum as real part, the datum `modDatum` of Ψ on Hom(V, V') is the name
> (`Space.name`), at the places dividing 𝔪, of the lift of Ψ from matrices modulo 𝔪,
> applied to the vacuum.

**Lemma**

For any parameter $\Psi$, $\mathord{\text{modDatum}}\left(V, V', \mathord{\text{𝔪}}, \Psi, \mathord{\text{vacVector}}\right)$ equals $\mathord{\text{name}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi \circ \mathord{\text{vecToMat}}\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\begin{gathered}
\forall\, \Psi, \\
\mathord{\text{modDatum}}\left(V, V', \mathord{\text{𝔪}}, \Psi, \mathord{\text{vacVector}}\right) = \mathord{\text{name}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi \circ \mathord{\text{vecToMat}}\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
@[simp↓] lemma modDatum_vacVector Ψ : modDatum V V' 𝔪 Ψ vacVector =
  name _ 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMat)) (vacElem _)
```

## `exists_heis_vacElem_eq_sum_modDatum`

> Let 𝔪 = (ḡ) and let x be a finite adelic vector of Hom(V,V') with gx integral. Then ϱ(αx) of
> the vacuum is ∑_y χ(z_y)·`modDatum` of the indicator of y, over matrices y modulo 𝔪, for
> some finite adeles z_y; χ = `stdLattice.psi₀`.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 153)**

```lean
lemma exists_heis_vacElem_eq_sum_modDatum {g} (h : ideal 𝔪 = span {star g}) (hx : ∀ i,
  algebraMap E _ g * x i ∈ Ô E) : ∃ z : _ → _, (V.hom V').ϱ (finVec x) (vacElem _) = ∑ y,
  stdLattice.psi₀ E (z y) • modDatum V _ 𝔪 (Pi.single y 1) vacVector := by
  have k q y : 𝔪.reduction y = 0 → y * star (x q) ∈ Ô _ := by
    simp +contextual [𝔪.reduction_eq_zero_iff, h, mem_span_singleton, dvd_iff_exists_eq_mul_left,
      mul_assoc, mul_mem, by simpa using star_mem_Ô (hx q)]
  erw [← finHeisOp_vacElem (star_mem_Ô <|
    k · _ ((RingHom.sub_mem_ker_iff _).2 (𝔪.reduction_idem_mul 1))), _root_.smul_apply, map_smul,
    rho_finVec, (_ : x + _ = _), ← projOn_vacElem, ← name_char_eq_translate_projOn _ _ (⟨_, k · ⟨_,
    𝔪.generator_spec.1⟩ (by simp [generator_spec])⟩),
    ← modDatum_vacVector _ _ (𝔪.primAddChar <| matToVec · ⬝ᵥ _), modDatum_eq_sum]
  simp +singlePass [← (𝔪.reduction_surjective _).choose_spec]
  simp [smul_sum, smul_smul, stdLattice.semichar, ← AddChar.map_add_eq_mul]; tauto
  ext; simp [sub_mul]
```

## `mul_modKernel_mem_rapidOfLevel`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 170)**

```lean
lemma mul_modKernel_mem_rapidOfLevel [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E]
  {s s'} {S : Space E n s} {T : Space E n' s'} {a b 𝔪 N F} (h𝔪 : 𝔪.ideal = .span {N}) {e ψ} [hb :
  AutChar.HasWeight b e ψ] (hF : F ∈ rapidOfLevel S N) Ψ Q h (hψ : ∀ w ∉ 𝔪.places,
  ψ w = 1 := by simp) : F * (modKernel S T a b 𝔪 Ψ Q · h) ∈ rapidOfLevel S N := by
  obtain ⟨⟨⟨⟩, q⟩, l⟩ := hF
  refine ⟨⟨⟨by fun_prop [modKernel], by grind [modKernel, pairTheta,
    (pairThetaKer ..).theta_rat_mul, Pi.mul_apply], ⟨_, isOpen_principalLevel (by simpa [*] using
    𝔪.2)⟩, (congrFun <| ?l ⟨·, ·⟩)⟩, mul_comm F _ ▸ q.mul ((pairThetaKer ..).isModerate ..)⟩, ?l⟩
  intro k; simp_all [funext_iff, modKernel_mul_Kf_left (k :=
    ⟨_, k.2.1⟩), ↓hb.apply_det_eq_charOfTamePart hψ, (𝔪.mem_principalLevel_iff h𝔪 _).1]
```

## `staircaseWeight`

> The integer γ + n·[s_c = −1] − s_c ∑_{o(c)<j<n} k(s_c, j): the weight at the basis vector c
> of a staircase with k(η, j) minors of size j and sign η.

**Definition**

Given parameter $n$, $n$ is a finite type, parameter $r$, parameter of type $r \to \mathord{\text{\_}}$ $s$, $o$, parameter of type $\mathord{\text{\_}} \to \mathbb{N} \to \mathbb{N}$ $k$, parameter $\gamma$, $c$, define $\mathord{\text{staircaseWeight}}\left(n, r, s, o, k, \gamma, c\right)$ as $\mathord{\text{std}}\left(\left(R := n\right), 1, s, 0, \gamma\right).\mathord{\text{swap.vacuumWeight}}\left(s\left(c\right)\right) - s\left(c\right) \cdot \left(\sum_{j \in \mathord{\text{Ioo}}\left(o\left(c\right), \mathord{\text{Fintype.card}}\left(n\right)\right)} k\left(s\left(c\right), j\right)\right)$.

$$
\mathord{\text{staircaseWeight}}\left(n, r, s, o, k, \gamma, c\right) = \mathord{\text{std}}\left(\left(R := n\right), 1, s, 0, \gamma\right).\mathord{\text{swap.vacuumWeight}}\left(s\left(c\right)\right) - s\left(c\right) \cdot \left(\sum_{j \in \mathord{\text{Ioo}}\left(o\left(c\right), \mathord{\text{Fintype.card}}\left(n\right)\right)} k\left(s\left(c\right), j\right)\right)
$$

**Lean declaration (line 183)**

```lean
def staircaseWeight n [Fintype n] {r} (s o : r → _) (k : _ → ℕ → ℕ) γ c :=
  (std (R := n) 1 s 0 γ).swap.vacuumWeight (s c) - s c * ∑ j ∈ Ioo (o c) (Fintype.card n), k (s c) j
```

## `staircase_harmonic_highest`

> Staircases: the product of k(η, p) copies of the p × p minor on the first p columns of sign
> η and the first (η = 1) or last p rows is, if the sizes fit, nonzero, harmonic and highest
> on both sides, of explicit weights.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 191)**

```lean
lemma staircase_harmonic_highest {r n} [Fintype r] [Fintype n] {s γ γ' ν l l'} (hl : @Injective r ℤ
  (-l)) (hl' : @Injective n ℤ l') {o} (ho : ∀ c, o c = #{d | s d = s c ∧ s c * l c < s c * l d})
  (k : ℤˣ → ℕ → ℕ) (hk : ∀ η i, Fintype.card {c // s c = η} < i → i < Fintype.card n → k η i = 0)
  (fit : ∀ i j, Fintype.card n < i + j → k 1 i = 0 ∨ k (-1) j = 0) (hw : ∀ a, ν a =
  (std (R := n) 1 s γ γ').vacuumWeight 1 + ∑ η, η.1 * ∑ j ∈ Ioo (decrPosition (η.1 • l') a)
  (Fintype.card n), k η j) : let P := ∏ η, ∏ p : Fin (Fintype.card n), (Matrix.of fun i j : Fin p ↦
    ∑ a, ∑ c, ite (decrPosition (η.1 • l') a = i ∧ s c = η ∧ o c = ↑j) (.X (a, c)) 0).det ^ k η p
  (std 1 s γ γ').IsJointHighest l' (-l) P ν (staircaseWeight n s o k γ') := by
  choose u hu q using fun η : ℤˣ ↦ exists_equiv_decrPosition (l := η.1 • l') (by simpa)
  simp_rw [← neg_smul, ← Units.val_neg] at q
  simp at hl
  choose f h _ using fun η ↦ @exists_equiv_decrPosition {c // s c = η} _ (η * l ·) (by simp; grind)
  have {η c} : f η c = o c := by rw [← h, ho]; apply card_nbij (↑) <;> simp_intro _ <;> grind
  choose ρ κ hρ hκ using fun (t : Σ η p, Fin (k η (@Fin.val (Fintype.card n) p))) (i : Fin t.2.1) ↦
    (⟨(u t.1).symm ⟨i, by lia⟩, (f t.1).symm ⟨i, by grind [t.2.2.2]⟩, by
    simp [Subtype.coe_eq_iff]; grind⟩ : ∃ a c, (∀ b, a = b ↔ decrPosition (t.1.1 • l') b = i) ∧
    ∀ d, c = d ↔ s d = t.1 ∧ o d = i)
  obtain ⟨h1, h2⟩ := (hρ · · _ |>.1 rfl), (hκ · · _ |>.1 rfl)
  refine (⟨?_, by rintro ⟨η, _, ⟨⟩⟩ ⟨μ, _, ⟨⟩⟩; fin_cases η, μ <;> grind, by
    introv; simp [*, decrPosition] at h1 ⊢; grw [card_le_card, h1 t i] <;> grind, ?_⟩ :
    IsLayering _ _ _ ρ κ).joint_highest_prod_det ⟨?_, ?_, by introv; simp [*]; grw [card_le_card,
    ← ho (κ t i)] <;> grind, ?_⟩ (by
    simp_rw [← Fin.prod_const, ← Fintype.prod_sigma', ← hρ, ← hκ]; simp) <;>
    simp [*, -ho, card_filter, ↓Fintype.sum_sigma, -UnitsInt.univ, mul_sum,
    staircaseWeight, @sum_fin_eq_sum_range ℕ, apply_dite, show ∀ m N, Ioo m N =
    Finset.map (@Fin.valEmbedding N) {j | m < j} by simp [Finset.ext_iff]] <;> grind [vacuumWeight]
```

## Lean context

```lean
open Ideal Int Finset Function MeasureTheory Modulus NumberField FockDualPair Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ}
  [Fintype n'] (s' : n' → _) {o : n → ℤ} {u : NumberField.InfinitePlace E → n → ℤ} {V : Space E n s}
  {γ e : InfinitePlace E → ℤ} {a : 𝓞 E} {F : G E s → ℂ} {ι : Type _} {_ : Fintype ι} {f c : ι → _}
  (o' : n → ℤ) (u' : NumberField.InfinitePlace E → n → ℤ) (F' : G E s → ℂ) (V' : Space E n s)
  (a' : 𝓞 E)

section

variable {E n n' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {s : n → ℤˣ}
  [Fintype n'] (s' : n' → _) {o : n → ℤ} {u : NumberField.InfinitePlace E → n → ℤ}
  {γ e : InfinitePlace E → ℤ} (o' : n → ℤ) (u' : NumberField.InfinitePlace E → n → ℤ)
  (F' : G E s → ℂ)

variable (s o u γ e) in

end

open Matrix.Norms.L2Operator in

section

variable {n n' E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  {w : ι → FinPlace E} (f : (∀ _, Matrix n' n _) → ℂ) [Fintype n] [Fintype n'] {x : n' × n → 𝔸f E}
  {y : n' × n → 𝔸f E} {𝔪 : Modulus E}

omit [IsCMField E] in

end

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : (∀ _, Matrix n' n _) → ℂ) [Fintype n] [Fintype n'] {x y : n' × n → 𝔸f E} {𝔪 : Modulus E}
      [WeilData E] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')

omit [WeilData E] in

variable {E n n' : Type}

attribute [local simp] Equiv.symm_apply_eq Fin.exists_iff sum_ite Injective ite_and pairSign
```
