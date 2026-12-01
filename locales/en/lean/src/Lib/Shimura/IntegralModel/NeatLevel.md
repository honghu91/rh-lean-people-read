# Mathematical notes on `NeatLevel.lean`

Source file `src/Lib/Shimura/IntegralModel/NeatLevel.lean`

Declarations identified: 41.
Declarations shown in the original Lean: 19.

See the Lean context at the end for file-level parameters and notation.

> Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
> (known result; see Lib.Shimura.IntegralModel.ModelExistence).
> 
> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
> result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Marked triples, orbital counts, local embeddings, Hecke operators at split places, local
> terms. Frames determine forms, automorphisms are similitudes, levels of large norm are neat.

## `IsSplitPrimeToDisc`

> The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its
> conjugate x̄.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 26)**

```lean
def IsSplitPrimeToDisc (u : FinPlace (QuadField d)) :=
  ∃ b : ℤ, let x := QuadField.c₀ d - b; x ∈ u.1 ∧ IsCoprime x (star x)
```

## `IsSplitPrimeToDisc.star_ne_and_prime_norm`

> Let the place w of K₀ = ℚ(√−d) satisfy `IsSplitPrimeToDisc` and lie above the prime l.
> Then the residue field of w has order l, and the places of K₀ above l are exactly w and w̄.

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(\mathord{\text{QuadField}}\left(d\right)\right)$ $w$, if $\mathord{\text{IsSplitPrimeToDisc}}\left(w\right)$ holds, then $\mathord{\text{w.IsSplit}}$ holds and ($\mathord{\text{w.q.Prime}}$ holds and (For any parameter $u$, ($u$ equals $w$ or $u$ equals $\mathord{\text{star}}\left(w\right)$) if and only if $\uparrow \mathord{\text{w.q}}$ belongs to $\mathord{\text{u.1}}$)).

$$
\begin{gathered}
\forall\, w : \mathord{\text{FinPlace}}\left(\mathord{\text{QuadField}}\left(d\right)\right), \\
\mathord{\text{IsSplitPrimeToDisc}}\left(w\right)\;\Longrightarrow \\
\mathord{\text{w.IsSplit}} \land \mathord{\text{w.q.Prime}} \land \left(\forall\, u,\quad u = w \lor u = \mathord{\text{star}}\left(w\right) \iff \uparrow \mathord{\text{w.q}} \in \mathord{\text{u.1}}\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma IsSplitPrimeToDisc.star_ne_and_prime_norm {w : FinPlace (QuadField d)} : IsSplitPrimeToDisc
  w → w.IsSplit ∧ w.q.Prime ∧ ∀ u, u = w ∨ u = star w ↔ ↑w.q ∈ u.1
```

## `HasQuadSubfield`

> The number d is 3 mod 4, and the field E is an algebra over the imaginary quadratic field
> ℚ(i√d).

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 38)**

```lean
class HasQuadSubfield (d : outParam ℕ) (E : semiOutParam Type) [semiOutParam (Field E)] extends
  Fact (d % 4 = 3), Algebra (QuadField d) E
```

## `SplitFinPlace`

> The finite places w of the CM field E that are split over the maximal real subfield, that
> is, differ from their complex conjugate.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 43)**

```lean
abbrev SplitFinPlace := {w : FinPlace E // w.IsSplit}
```

## `numberedRoots`

> A chosen injection from n to ℂ that lists the roots of t(P) if these are |n| distinct
> numbers, and is arbitrary otherwise.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 53)**

```lean
def numberedRoots : n ↪ ℂ := @epsilon _ (mk_le_aleph0.trans (aleph0_le_mk ℂ))
  fun r ↦ (P.map t).roots = Finset.univ.1.map r
```

## `eigenReflection`

> If ε holds, Q(Φ_{v₀}(y)) with Q interpolating 1 at the i-th listed root (`numberedRoots`) of the
> characteristic polynomial of y under Φ_{v₀} and −1 at the others; otherwise the identity matrix.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 58)**

```lean
def eigenReflection (i : n) := aeval (y.1.map (Φ v₀)) (ite ε
  (Lagrange.interpolate .univ (numberedRoots (Φ v₀) y.1.charpoly) (if · = i then 1 else -1)) 1)
```

## `MarkedTriple`

> Triples (xK, y, z) of a coset of K in GL_n of the finite adeles, an element y of GL_n(E) and
> an element z of a type Z, by default ℂ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 68)**

```lean
def MarkedTriple (Z := ℂ) := (_ ⧸ K) × GL n E × Z
```

## `Instance 1`

**Typeclass instance**

Given parameter $Z$, provide an instance of $\mathord{\text{MulAction}}\left(\mathord{\text{GL}}\left(n, E\right), \mathord{\text{MarkedTriple}}\left(K, Z\right)\right)$.

$$
\mathord{\text{MulAction}}\left(\mathord{\text{GL}}\left(n, E\right), \mathord{\text{MarkedTriple}}\left(K, Z\right)\right)
$$

**Lean declaration (line 70)**

```lean
instance {Z} : MulAction (GL n E) (MarkedTriple K Z)
```

## `γ`

> For y in GL_n(E) and x in GL_n of the finite adeles of E, the element x⁻¹y⁻¹x of that adelic
> group, with y embedded diagonally.

**Abbreviation**

Given parameter $x$, define $\gamma\left(x\right)$ as $x^{-1} \cdot \mathord{\text{toFinGL}}\left(y^{-1}\right) \cdot x$.

$$
\gamma\left(x\right) = x^{-1} \cdot \mathord{\text{toFinGL}}\left(y^{-1}\right) \cdot x
$$

**Lean declaration (line 75)**

```lean
abbrev γ x := x⁻¹ * toFinGL y⁻¹ * x
```

## `conjAtSplit`

> For a split place v, the homomorphism sending g in GL_n(E_v) to the adelic matrix that is
> g⁻ᵀ at v, the conjugate of g at v̄, and 1 elsewhere.

**Definition**

define $\mathord{\text{conjAtSplit}}$ as $\mathord{@}\mathord{\text{invTransposeGL}}\left(n, \mathord{\text{\_}}\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{.comp}}\left(\left(N := \mathord{\text{Gf}}\,\ldots\right), U\left(1\right).\mathord{\text{subtype}}, \mathord{\text{atSplit}}\left(\mathord{\text{v.2}}\right)\right)\right)$.

$$
\mathord{\text{conjAtSplit}} = \mathord{@}\mathord{\text{invTransposeGL}}\left(n, \mathord{\text{\_}}\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{.comp}}\left(\left(N := \mathord{\text{Gf}}\,\ldots\right), U\left(1\right).\mathord{\text{subtype}}, \mathord{\text{atSplit}}\left(\mathord{\text{v.2}}\right)\right)\right)
$$

**Lean declaration (line 79)**

```lean
def conjAtSplit :=
  (@invTransposeGL n _).toMonoidHom.comp (.comp (N := Gf ..) (U 1).subtype (atSplit v.2))
```

## `dualComponent`

> For a split place v, the homomorphism sending an adelic matrix to the inverse transpose of
> its component at v; a left inverse of `conjAtSplit` at v.

**Definition**

define $\mathord{\text{dualComponent}}$ as $\mathord{@}\mathord{\text{invTransposeGL}}\left(n, \mathord{\text{\_}}\right).\mathord{\text{symm.toMonoidHom.comp}}\left(\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{v.1}}\right)\right)\right)$.

$$
\mathord{\text{dualComponent}} = \mathord{@}\mathord{\text{invTransposeGL}}\left(n, \mathord{\text{\_}}\right).\mathord{\text{symm.toMonoidHom.comp}}\left(\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{v.1}}\right)\right)\right)
$$

**Lean declaration (line 84)**

```lean
def dualComponent := (@invTransposeGL n _).symm.toMonoidHom.comp (map (evalAt v.1))
```

## `IsCuspidalType`

> Cuspidality of χ: for every idempotent matrix ε ≠ 0, 1, χ is non-trivial on the elements of
> J lying in the unipotent group 1 + εM_n(1 − ε).

**Definition of the proposition**

For any parameter $F$, parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right)$ $J$, parameter of type $J \mathbin{\text{→*}} \mathbb{C}$ $\chi$, assuming $F$ is a field, For any parameter $\varepsilon$, if $\mathord{\text{IsIdempotentElem}}\left(\varepsilon\right)$ holds and $\varepsilon$ does not equal $0$ and $\varepsilon$ does not equal $1$, then There exists parameter $j$, $Y$ such that $1 + \varepsilon \cdot Y \cdot \left(1 - \varepsilon\right)$ equals $\mathord{\text{j.1.1}}$ and $\chi\left(j\right)$ does not equal $1$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; J : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right),\; \chi : J \mathbin{\text{→*}} \mathbb{C}, \\
\forall\, \varepsilon, \\
\mathord{\text{IsIdempotentElem}}\left(\varepsilon\right)\;\Longrightarrow \\
\varepsilon \ne 0\;\Longrightarrow \\
\varepsilon \ne 1\;\Longrightarrow \\
\exists\, j, Y,\quad 1 + \varepsilon \cdot Y \cdot \left(1 - \varepsilon\right) = \mathord{\text{j.1.1}} \land \chi\left(j\right) \ne 1
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
def IsCuspidalType {F} [Field F] (J : Subgroup (GL n F)) (χ : J →* ℂ) :=
  ∀ ε, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 → ∃ j Y, 1 + ε * Y * (1 - ε) = j.1.1 ∧ χ j ≠ 1
```

## `unifNorm`

> The norm from E to K₀ = ℚ(√−d₀) of the finite idele that is the chosen uniformiser at v and 1
> elsewhere.

**Abbreviation**

define $\mathord{\text{unifNorm}}$ as $\mathord{\text{locIdele}}\left(\mathord{\text{\_}}, \mathord{\text{uniformizer}}\left(v\right)\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right), E\right)\right)$.

$$
\mathord{\text{unifNorm}} = \mathord{\text{locIdele}}\left(\mathord{\text{\_}}, \mathord{\text{uniformizer}}\left(v\right)\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right), E\right)\right)
$$

**Lean declaration (line 100)**

```lean
abbrev unifNorm := (locIdele _ (uniformizer v)).map (adeleNorm (QuadField d₀) E)
```

## `centralScalar`

> The homomorphism sending a finite idele x of K₀ to the scalar matrix x̄·1 in GL_n of the
> finite adeles of E.

**Abbreviation**

define $\mathord{\text{centralScalar}}$ as $\mathord{\text{scalar}}\left(n\right).\mathord{\text{comp}}\left(\mathord{\text{Units.map}}\left(\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{finAdeleIncl}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right), E\right)\right).1\right)\right)$.

$$
\mathord{\text{centralScalar}} = \mathord{\text{scalar}}\left(n\right).\mathord{\text{comp}}\left(\mathord{\text{Units.map}}\left(\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{finAdeleIncl}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right), E\right)\right).1\right)\right)
$$

**Lean declaration (line 104)**

```lean
abbrev centralScalar :=
  (scalar n).comp (Units.map ((starRingEnd _).comp (finAdeleIncl (QuadField d₀) E)).1)
```

## `IsSafe`

> Safe places w of E: the place u of ℚ(√−d₀) below w satisfies `IsSplitPrimeToDisc`, and 𝔑 lies
> neither in w nor in any place above ū.

**Definition of the proposition**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, $\mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right)$ holds and ($\mathord{\text{𝔑}}$ does not belong to $\mathord{\text{w.1}}$ and (For any parameter $v$, if $\mathord{\text{.below}}\left(\mathord{\text{\_}}, v\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right)$, then $\mathord{\text{𝔑}}$ does not belong to $\mathord{\text{v.1}}$)).

$$
\begin{gathered}
\forall\, w : \mathord{\text{FinPlace}}\left(E\right), \\
\mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right) \land \mathord{\text{𝔑}} \notin \mathord{\text{w.1}} \land \left(\forall\, v,\quad \mathord{\text{.below}}\left(\mathord{\text{\_}}, v\right) = \mathord{\text{star}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right) \Longrightarrow \mathord{\text{𝔑}} \notin \mathord{\text{v.1}}\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
def IsSafe (w : FinPlace E) := IsSplitPrimeToDisc (w.below (QuadField d₀)) ∧ 𝔑 ∉ w.1 ∧
  ∀ v, .below _ v = star (w.below (QuadField d₀)) → 𝔑 ∉ v.1
```

## `SafePlace`

> The split places of E that are safe for K₀ and the level 𝔑, in the sense of
> `IsSafe`.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 121)**

```lean
abbrev SafePlace := {w : SplitFinPlace E // IsSafe 𝔑 w}
```

## `heckeIsogeny`

> For a subspace U of k_vⁿ of dimension r, the conjugate of the r-th power of `unifNorm`
> at v, inverted, times `conjAtSplit` of the transpose of `basicCosetRep` U.

**Definition**

Given parameter $U$, define $\mathord{\text{heckeIsogeny}}\left(U\right)$ as $\mathord{\text{centralScalar}}\left(\left(n := n\right), \left(\mathord{\text{unifNorm}}\left(v\right)^{\mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(\mathord{\text{v.1}}\right), \mathord{\text{SubmoduleElem}}\left(U\right)\right)}\right)^{-1}\right) \cdot \mathord{\text{conjAtSplit}}\left(v, \mathord{\text{transposeGL}}\left(\mathord{\text{basicCosetRep}}\left(U\right)\right)\right)$.

$$
\mathord{\text{heckeIsogeny}}\left(U\right) = \mathord{\text{centralScalar}}\left(\left(n := n\right), \left(\mathord{\text{unifNorm}}\left(v\right)^{\mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(\mathord{\text{v.1}}\right), \mathord{\text{SubmoduleElem}}\left(U\right)\right)}\right)^{-1}\right) \cdot \mathord{\text{conjAtSplit}}\left(v, \mathord{\text{transposeGL}}\left(\mathord{\text{basicCosetRep}}\left(U\right)\right)\right)
$$

**Lean declaration (line 125)**

```lean
def heckeIsogeny U := centralScalar (n := n) (unifNorm v ^ finrank (ResField v.1)
  (SubmoduleElem U))⁻¹ * conjAtSplit v (transposeGL (basicCosetRep U))
```

## `levelGU`

> The principal level K(𝔑): the similitudes in GL_n(Ô) that are congruent to 1 modulo 𝔑Ô.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 138)**

```lean
def levelGU := GU E n ⊓ congruenceGL (Ô E ∙ algebraMap _ _ 𝔑) id
```

## `heckeSum`

> The element τ_{v,j} of the group ring over k: the sum of the elements `heckeIsogeny` over
> all j-dimensional subspaces U of k_vⁿ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 142)**

```lean
def heckeSum j := ∑ U with finrank (ResField v.1) (SubmoduleElem U) = j,
  MonoidAlgebra.of k (GL n _) (heckeIsogeny v U)
```

## `heckeAlgebra`

> The Hecke algebra: the subalgebra of elements ∑ a_g [g] of k[G] supported on GUPlus E n whose
> function ∑ a_g 1_{gK} is left K-invariant.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 147)**

```lean
def heckeAlgebra := (spanOn k (GUPlus E n) ⊓ fixedToEigen (levelGU n 𝔑) (.id _)
  (levelGU n 𝔑)).toSubalgebra ⟨Submodule.subset_span ⟨1, by simp, rfl⟩, by simp [fixedToEigen]⟩
  (by simp_all [fixedToEigen, -mem_levelSpace, spanOn.mul _ _ fun _ h _ ↦ mul_mem h])
```

## `heckeCosetFn`

> For an element f = ∑ a_g [g] of the Hecke algebra of level 𝔑, the combination of cosets ∑
> a_g [gK], K = K(𝔑): the function ∑ a_g 1_{gK}.

**Abbreviation**

Given type $E$, an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, type $n$, an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)$ is available, parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $\mathord{\text{𝔑}}$, parameter of type $\mathord{\text{heckeAlgebra}}\left(n, \mathbb{C}, \mathord{\text{𝔑}}\right)$ $f$, define $\mathord{\text{heckeCosetFn}}\left(E, n, \mathord{\text{𝔑}}, f\right)$ as $\mathord{\text{cosetFn}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \mathord{\text{f.1}}\right)$.

$$
\mathord{\text{heckeCosetFn}}\left(E, n, \mathord{\text{𝔑}}, f\right) = \mathord{\text{cosetFn}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \mathord{\text{f.1}}\right)
$$

**Lean declaration (line 157)**

```lean
abbrev heckeCosetFn {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type}
    [Fintype.{0} n] {𝔑 : 𝓞 E} (f : heckeAlgebra n ℂ 𝔑) := cosetFn (levelGU n 𝔑) f.1
```

## `countTerm`

> On a GL_n(E)-orbit of triples, with chosen representative (xK, y, i): f(x⁻¹y⁻¹xK)·ω(P_y, i),
> P_y the characteristic polynomial, if x satisfies `IsSignedFrame` at v₀ for J =
> `eigenReflection` at Φ(v₀); else 0.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 163)**

```lean
def countTerm (c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)) := let (q, y, μ) :=
    c.out
  ite (IsSignedFrame q.out (eigenReflection ε y μ))
    (heckeCosetFn f (γ y q.out) * ω y.1.charpoly μ) 0
```

## `IsRegularHecke`

> Regularity of f: whenever f(x⁻¹y⁻¹x) ≠ 0 with y in GL_n(E) and x adelic, the characteristic
> polynomial of y is separable.

**Definition**

Given type $E$, an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, type $n$, an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)$ is available, parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $\mathord{\text{𝔑}}$, parameter of type $\mathord{\text{heckeAlgebra}}\left(n, \mathbb{C}, \mathord{\text{𝔑}}\right)$ $f$, define $\mathord{\text{IsRegularHecke}}\left(E, n, \mathord{\text{𝔑}}, f\right)$ as $\forall\, y : \mathord{\text{GL}}\left(n, E\right),\;x,\quad \mathord{\text{heckeCosetFn}}\left(f, \gamma\left(y, x\right)\right) \ne 0 \Longrightarrow \mathord{\text{y.1.charpoly.Separable}}$.

$$
\mathord{\text{IsRegularHecke}}\left(E, n, \mathord{\text{𝔑}}, f\right) = \forall\, y : \mathord{\text{GL}}\left(n, E\right),\;x,\quad \mathord{\text{heckeCosetFn}}\left(f, \gamma\left(y, x\right)\right) \ne 0 \Longrightarrow \mathord{\text{y.1.charpoly.Separable}}
$$

**Lean declaration (line 170)**

```lean
def IsRegularHecke {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type} [Fintype.{0} n]
    {𝔑 : 𝓞 E} (f : heckeAlgebra n ℂ 𝔑) :=
  ∀ ⦃y : GL n E⦄ ⦃x⦄, heckeCosetFn f (γ y x) ≠ 0 → y.1.charpoly.Separable
```

## `IsLieRoot`

> The root r at the embedding t belongs to the Lie algebra: r = μ at t = Φ_{v₀}, r ≠ μ̄ at its
> conjugate, and t = Φ_v above any other place v.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 176)**

```lean
def IsLieRoot (r : ℂ) := if .mk t = v₀ then if t = Φ v₀ then r = μ else r ≠ star μ else t =
  Φ (.mk t)
```

## `lieRoots`

> The roots r of σP, as rX or r: rX for r = μ if σ = Φ v₀, for r ≠ μ̄ if σ is its conjugate,
> for all r if σ = Φ v, v ≠ v₀.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 181)**

```lean
def lieRoots σ := (P.map σ).roots.map fun r ↦ (if IsLieRoot σ μ r then X else 1) * C r
```

## `localTerm`

> With μ the j-th listed root of Φ_{v₀}(P): ∏ (r − μX)/(r − μ) over the other listed roots r,
> times ∏ (1 − σ(α_i)η) over i, σ and η in `lieRoots` P μ σ.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 185)**

```lean
def localTerm (j : n) := let r := numberedRoots (Φ v₀) P; (Lagrange.basis .univ r j).comp
    (X * C (r j)) * ∏ i, ∏ σ, ((lieRoots P (r j) σ).map (1 - C (σ (α i)) * ·)).prod
```

## `Instance 2`

**Typeclass instance**

Given an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, provide an instance of $\mathord{\text{Nontrivial}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)$.

$$
\mathord{\text{Nontrivial}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)
$$

**Lean declaration (line 198)**

```lean
instance [h : StablyUnram E] : Nontrivial (InfinitePlace E)
```

## `mem_GU`

> If xᴴx = a·1 with a a finite idele of ℚ, then x is a unitary similitude, and x is a frame
> for the scalar form c·1 whenever the rational number c equals the module |a|.

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(\mathbb{Q}, \mathord{\text{ˣ}}\right)$ $a$, assuming $\mathord{\text{xᴴ}} \cdot \mathord{\text{x.1}}$ equals $\mathord{\text{finAdeleIncl}}\left(\mathbb{Q}, E, a\right) \cdot 1$ (denoted by $h$), $x$ belongs to $\mathord{\text{GU}}\left(E, n\right)$ and (For any rational number $c$, if $c$ equals $\mathord{\text{finIdeleAbs}}\left(a\right)$, then $\mathord{\text{IsScalarFrame}}\left(x, c\right)$ holds).

$$
\begin{gathered}
\forall\, a : \mathord{\text{𝔸f}}\left(\mathbb{Q}, \mathord{\text{ˣ}}\right),\; h : \mathord{\text{xᴴ}} \cdot \mathord{\text{x.1}} = \mathord{\text{finAdeleIncl}}\left(\mathbb{Q}, E, a\right) \cdot 1, \\
x \in \mathord{\text{GU}}\left(E, n\right) \land \left(\forall\, c\in \mathbb{Q},\quad c = \mathord{\text{finIdeleAbs}}\left(a\right) \Longrightarrow \mathord{\text{IsScalarFrame}}\left(x, c\right)\right)
\end{gathered}
$$

**Lean declaration (line 204)**

```lean
lemma mem_GU (a : (𝔸f ℚ)ˣ) (h : xᴴ * x.1 = finAdeleIncl ℚ E a • 1) :
    x ∈ GU E n ∧ ∀ c : ℚ, c = finIdeleAbs a → IsScalarFrame x c
```

## `mem_GUPlus_of_mem_levelGU`

**Lemma**

if $x$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$, then $x$ belongs to $\mathord{\text{GUPlus}}\left(E, n\right)$.

$$
\begin{gathered}
x \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)\;\Longrightarrow \\
x \in \mathord{\text{GUPlus}}\left(E, n\right)
\end{gathered}
$$

**Lean declaration (line 214)**

```lean
lemma mem_GUPlus_of_mem_levelGU : x ∈ levelGU n 𝔑 → x ∈ GUPlus E n
```

## `IsFrameFor.isHermitian_map`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 217)**

```lean
lemma IsFrameFor.isHermitian_map {f : E →+* ℂ} : IsFrameFor β x → (β.map f).IsHermitian
  | ⟨_, h⟩ => .map ((isHermitian_map_iff (star_algebraMap_finAdele · |>.symm) (RingHom.injective
    _)).1 (by simp [IsHermitian, ← gram_inv_of_gram_eq h, star_eq_adeleMap]; congr; aesop)) _
    (map_star_complex f)
```

## `isSignedFrameFor_one`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, $\mathord{\text{IsSignedFrameFor}}\left(\mathord{\text{g.1}}, 1, 1\right)$ holds.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gf}}\left(E, n\right), \\
\mathord{\text{IsSignedFrameFor}}\left(\mathord{\text{g.1}}, 1, 1\right)
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
lemma isSignedFrameFor_one (g : Gf E n) : IsSignedFrameFor g.1 1 1
```

## `IsFrameFor.exists_intCast_eq`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 232)**

```lean
lemma IsFrameFor.exists_intCast_eq (h : x ∈ GUPlus E n) : IsFrameFor ((c : E) • 1) x → ∃ z : ℤ, z =
  c | ⟨_, e⟩ => by simpa [isIntegral_ratCast_iff] using fun i ↦
    congr($(gram_inv_of_gram_eq e) i i ∈ Ô E).mp (sum_mem (by
  simp [mul_mem, h.2, -coe_units_inv, star_eq_adeleMap]))
```

## `IsScalarFrame.eq_one_of_mem_levelGU`

**Lemma**

For any parameter of type $\mathord{\text{IsScalarFrame}}\left(x^{-1}, c\right)$ $e$, assuming $x$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ (denoted by $h$), $c$ equals $1$.

$$
\begin{gathered}
\forall\, h : x \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right),\; e : \mathord{\text{IsScalarFrame}}\left(x^{-1}, c\right), \\
c = 1
\end{gathered}
$$

**Lean declaration (line 237)**

```lean
lemma IsScalarFrame.eq_one_of_mem_levelGU (h : x ∈ levelGU n 𝔑) (e : IsScalarFrame x⁻¹ c) :
  c = 1
```

## `levelGU.isScalarFrame_inv_one`

**Lemma**

assuming $x$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ (denoted by $h$), $\mathord{\text{IsScalarFrame}}\left(x^{-1}, 1\right)$ holds.

$$
\begin{gathered}
\forall\, h : x \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \\
\mathord{\text{IsScalarFrame}}\left(x^{-1}, 1\right)
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
lemma levelGU.isScalarFrame_inv_one (h : x ∈ levelGU n 𝔑) : IsScalarFrame x⁻¹ 1
```

## `IsFrameFor.unique`

> If x is a frame for both β and β', and both are positive definite at one complex embedding σ
> of E, then β' = β.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 249)**

```lean
lemma IsFrameFor.unique w : IsFrameFor β x → IsFrameFor β' x → (β.map (Φ w)).PosDef →
  (β'.map (Φ w)).PosDef → β' = β
  | ⟨ε, h⟩, ⟨δ, h'⟩, P, P' => by
    obtain ⟨⟨u, rfl⟩, b⟩ := mul_right_surjective ε δ, integralBasis E
    obtain ⟨⟨k, a⟩, e⟩ := by simpa [← map_trace, b.ext_elem_iff] using P.trace_pos.ne', by
      simpa [by simpa using gram_inv_of_gram_eq h] using gram_inv_of_gram_eq h'
    have ⟨s, q⟩ : ∃ s : ℚ, u.1.1 = s := ⟨_ * _, by
      simpa [← adeleCombination_repr b, adeleBasis, algebraMap_eq_smul_one, ← map_trace,
      ← smul_toAlgebra, ← eq_inv_smul_iff₀ a] using congr((adeleBasis b).repr (trace $e) k)⟩
    cases (Matrix.map_injective (RingHom.injective _) (.trans (by aesop) e) : (s : E) • β = β')
    simp [IsScalarFrame.eq_one_of_mem_levelGU (levelGU n (0 : 𝓞 E)).one_mem
      ⟨by simpa [← Complex.ofReal_ratCast, P.trace_pos] using P'.trace_pos, u, by aesop⟩]
```

## `IsSignedFrameFor.conj_eq_smul`

> Let E have at least two infinite places, `IsSignedFrameFor` hold for (x, ℓ, β) and (x', ℓ',
> β'), c > 0 be rational, y ∈ GL_n(E). If (x'⁻¹yx)⁻¹ is a frame for the scalar form c·1, then
> yᴴβ'y = cβ.

**Lemma**

For any parameter of type $\mathord{\text{IsSignedFrameFor}}\left(x, \mathord{\text{ℓ}}, \beta\right)$ $h$, parameter of type $\mathord{\text{IsSignedFrameFor}}\left(x', \mathord{\text{ℓ'}}, \mathord{\text{β'}}\right)$ $h'$, parameter of type $\mathord{\text{IsScalarFrame}}\left(\left(x'^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x\right)^{-1}, c\right)$ $H$, $\mathord{\text{yᴴ}} \cdot \mathord{\text{β'}} \cdot \mathord{\text{y.1}}$ equals $\left(c : E\right) \cdot \beta$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSignedFrameFor}}\left(x, \mathord{\text{ℓ}}, \beta\right),\; h' : \mathord{\text{IsSignedFrameFor}}\left(x', \mathord{\text{ℓ'}}, \mathord{\text{β'}}\right),\; H : \mathord{\text{IsScalarFrame}}\left(\left(x'^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x\right)^{-1}, c\right), \\
\mathord{\text{yᴴ}} \cdot \mathord{\text{β'}} \cdot \mathord{\text{y.1}} = \left(c : E\right) \cdot \beta
\end{gathered}
$$

**Lean declaration (line 265)**

```lean
lemma IsSignedFrameFor.conj_eq_smul (h : IsSignedFrameFor x ℓ β) (h' :
  IsSignedFrameFor x' ℓ' β') (H : IsScalarFrame (x'⁻¹ * toFinGL y * x)⁻¹ c) :
  yᴴ * β' * y.1 = (c : E) • β
```

## `IsSignedFrameFor.similitude_and_root_norm`

> Let E have at least two infinite places, `IsSignedFrameFor` hold for (x, ℓ, β), c > 0 be
> rational, y ∈ GL_n(E) fix ℓ, and (x⁻¹yx)⁻¹ be a frame for c·1. Then yᴴβy = cβ, and |r|² = c
> for all eigenvalues r of all σy.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 275)**

```lean
lemma IsSignedFrameFor.similitude_and_root_norm (h : IsSignedFrameFor x ℓ β) (H :
  IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ c) (l : ratConj y ℓ = ℓ) : yᴴ * β * y.1 = (c : E) • β ∧ ∀ᵉ
  (w) (r ∈ (y.1.charpoly.map (Φ w)).roots), r * star r = c := ⟨h.conj_eq_smul h H, fun w r q ↦ by
  have P := h.2 w; set J := ite (w = v₀) ..
  obtain ⟨l, -, u, a, hu⟩ := by simpa using
    (Units.mul_inv_eq_iff_eq_mul _).1 (by aesop : ConjAct.toConjAct (y.map (Φ w)) • J = J), by
    simpa [← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff] using q
  simpa [↓map_conjTranspose_mul_mul, ← vecMul_vecMul, ← star_mulVec, ← dotProduct_mulVec,
    ← J.mulVec_mulVec, ← hu, l, field, (P.dotProduct_mulVec_pos a).ne'] using
    congr(star u ᵥ* $(h.conj_eq_smul h H).map (Φ w) ⬝ᵥ J *ᵥ u)⟩
```

## `IsSignedFrameFor.eq_one_of_congr_large_norm`

> Neatness: let E⁺ ≠ ℚ, (x, ℓ) a frame, y ∈ GL_n(E) preserving ℓ, with x⁻¹yx an integral
> similitude of unit multiplier congruent to 1 modulo J ⊂ Ô. If J ∩ O_E lies in an ideal I of
> norm exceeding (2n)^{[E:ℚ]}, then y = 1.

**Lemma**

For any parameter of type $\mathord{\text{IsSignedFrameFor}}\left(x, \mathord{\text{ℓ}}, \beta\right)$ $h$, parameter $I$, parameter $J$, parameter of type $\mathord{\text{IsScalarFrame}}\left(\left(x^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x\right)^{-1}, 1\right)$ $f$, assuming $x^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x$ belongs to $\mathord{\text{congruenceGL}}\left(\mathord{\text{.map}}\left(\mathord{\text{Algebra.linearMap}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{\_}}\right), J\right), \mathord{\text{id}}\right)$ (denoted by $k$) and $\mathord{\text{ratConj}}\left(y, \mathord{\text{ℓ}}\right)$ equals $\mathord{\text{ℓ}}$ (denoted by $\mathord{\text{hℓ}}$) and $\left(2 \cdot \mathord{\text{card}}\left(n\right)\right)^{\mathord{\text{finrank}}\left(\mathbb{Q}, E\right)}$ is less than $\mathord{\text{absNorm}}\left(I\right)$ (denoted by $b$) and $\mathord{\text{under}}\left(\mathord{\text{𝓞}}\left(E\right), J\right)$ is less than or equal to $I$ (denoted by $c$), $y$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSignedFrameFor}}\left(x, \mathord{\text{ℓ}}, \beta\right),\; I,\; J,\; f : \mathord{\text{IsScalarFrame}}\left(\left(x^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x\right)^{-1}, 1\right),\; k : x^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x \in \mathord{\text{congruenceGL}}\left(\mathord{\text{.map}}\left(\mathord{\text{Algebra.linearMap}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{\_}}\right), J\right), \mathord{\text{id}}\right),\; \mathord{\text{hℓ}} : \mathord{\text{ratConj}}\left(y, \mathord{\text{ℓ}}\right) = \mathord{\text{ℓ}},\; b : \left(2 \cdot \mathord{\text{card}}\left(n\right)\right)^{\mathord{\text{finrank}}\left(\mathbb{Q}, E\right)} < \mathord{\text{absNorm}}\left(I\right),\; c : \mathord{\text{under}}\left(\mathord{\text{𝓞}}\left(E\right), J\right) \le I, \\
y = 1
\end{gathered}
$$

**Lean declaration (line 289)**

```lean
lemma IsSignedFrameFor.eq_one_of_congr_large_norm (h : IsSignedFrameFor x ℓ β) {I} J (f :
  IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ 1) (k : x⁻¹ * toFinGL y * x ∈
  congruenceGL (.map (Algebra.linearMap (Ô E) _) J) id) (hℓ : ratConj y ℓ = ℓ)
  (b : (2 * card n) ^ finrank ℚ E < absNorm I) (c : under (𝓞 E) J ≤ I) : y = 1
```

## `IsNeat`

> 𝔑 ≠ 0 and, whenever `IsSignedFrame x ℓ` holds, every y in GL_n(E) with x⁻¹yx in K(𝔑) and
> Φ_{v₀}(y) commuting with ℓ (`ratConj y ℓ = ℓ`) equals 1.

**Definition of the proposition**

$\mathord{\text{𝔑}}$ does not equal $0$ and (For any parameter $x$, $\mathord{\text{ℓ}}$, $y$, if $\mathord{\text{IsSignedFrame}}\left(x, \mathord{\text{ℓ}}\right)$ holds and $x^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ and $\mathord{\text{ratConj}}\left(y, \mathord{\text{ℓ}}\right)$ equals $\mathord{\text{ℓ}}$, then $y$ equals $1$).

$$
\mathord{\text{𝔑}} \ne 0 \land \left(\forall\, x, \mathord{\text{ℓ}}, y,\quad \mathord{\text{IsSignedFrame}}\left(x, \mathord{\text{ℓ}}\right) \Longrightarrow x^{-1} \cdot \mathord{\text{toFinGL}}\left(y\right) \cdot x \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right) \Longrightarrow \mathord{\text{ratConj}}\left(y, \mathord{\text{ℓ}}\right) = \mathord{\text{ℓ}} \Longrightarrow y = 1\right)
$$

**Lean declaration (line 311)**

```lean
def IsNeat := 𝔑 ≠ 0 ∧ ∀ {x ℓ y}, IsSignedFrame x ℓ → x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑 →
  ratConj y ℓ = ℓ → y = 1
```

## `eventually_isNeat`

> If E⁺ ≠ ℚ and n ≥ 1, then for all but finitely many finite places w of E, every non-zero
> integer 𝔑 in w is a neat level.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 316)**

```lean
lemma eventually_isNeat : ∀ᶠ w : FinPlace E in .cofinite, ∀ 𝔑 ≠ 0, 𝔑 ∈ w.1 → IsNeat n 𝔑 := .mono
  (Northcott.finite_le (h := FinPlace.q) _).compl_mem_cofinite fun w b _ h₀ a ↦
  ⟨h₀, fun ⟨_, h⟩ k l ↦ h.eq_one_of_congr_large_norm (span _) (levelGU.isScalarFrame_inv_one k)
  (by simpa [Submodule.map_span] using! k.2) l
  (by aesop) fun _ c ↦ mem_of_dvd _ ((dvd_iff_Ô h₀).1 (mem_span_singleton.1 c)) a⟩
```

## `classAut_eq_bot`

> Neatness, for E with at least two infinite places:
> let w_i be distinct finite places with (2n)^[E:ℚ] < ∏ q_{w_i}, and K ⊂ G_f ∩
> GL_n(Ô) a subgroup reducing to 1 modulo every w_i. Then Γ_f ∩ gKg⁻¹ is trivial for all g,
> Γ_f the rational unitary group of the definite space I_n.

**Lemma**

For any type $E$, parameter of type $\iota \to \mathord{\text{FinPlace}}\left(E\right)$ $w$, parameter of type $\mathord{\text{w.Injective}}$ $\mathord{\text{hw}}$, parameter $K$, parameter $g$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{Nontrivial}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)$ is available and $\left(2 \cdot \mathord{\text{card}}\left(n\right)\right)^{\mathord{\text{finrank}}\left(\mathbb{Q}, E\right)}$ is less than $\prod_{i} w\left(i\right).q$ (denoted by $b$) and $K$ is less than or equal to $\mathord{\text{levelOf}}\left(w, \bot\right)$ (denoted by $\mathord{\text{hK}}$), $\mathord{\text{classAut}}\left(\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{Γf}}, K, g\right)$ equals $\bot$.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}.\{\text{0}\}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; w : \iota \to \mathord{\text{FinPlace}}\left(E\right),\; \left[\mathord{\text{Nontrivial}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)\right],\; \mathord{\text{hw}} : \mathord{\text{w.Injective}},\; b : \left(2 \cdot \mathord{\text{card}}\left(n\right)\right)^{\mathord{\text{finrank}}\left(\mathbb{Q}, E\right)} < \prod_{i} w\left(i\right).q,\; K,\; \mathord{\text{hK}} : K \le \mathord{\text{levelOf}}\left(w, \bot\right),\; g, \\
\mathord{\text{classAut}}\left(\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{Γf}}, K, g\right) = \bot
\end{gathered}
$$

**Lean declaration (line 328)**

```lean
lemma classAut_eq_bot {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective) (b :
  (2 * card n) ^ finrank ℚ E < ∏ i, (w i).q) {K} (hK : K ≤ levelOf w ⊥) g :
  classAut (stdSpace E n).Γf K g = ⊥
```

## Lean context

```lean
noncomputable section

open NumberField Cardinal Polynomial Classical Module Matrix.GeneralLinearGroup Prod MulAction

section

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E] {n : Type} [Fintype.{0} n] {d : ℕ}
  {d₀ : ℕ} [Fact (d % 4 = 3)]

end

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] {d₀ : ℕ}
  [HasQuadSubfield d₀ E] (t : E →+* ℂ) (K : Subgroup (GL n (𝔸f E))) (ε : Prop) (y : GL n E) {ν : ℕ}
  (α : Fin ν → 𝓞 E) (P : E[X]) (μ : ℂ) (k : Type _) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type} [Fintype.{0} n]
  (K : Subgroup (GL n (𝔸f E))) (y : GL n E) (v : SplitFinPlace E)

end

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type} [Fintype.{0} n] {d₀ : ℕ}
  [HasQuadSubfield d₀ E] (v : SplitFinPlace E)

end

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type} [Fintype.{0} n] {d₀ : ℕ}
  [HasQuadSubfield d₀ E] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

end

variable (n)

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (n : Type) [Fintype.{0} n] {d₀ : ℕ}
  [HasQuadSubfield d₀ E] (k : Type _) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

end

variable {n 𝔑} (f : heckeAlgebra n ℂ 𝔑) (ω : _ → n → ℂ)

open Fintype Matrix Multiset Ideal ComplexOrder AddMonoidHom Rat RingHom Algebra

attribute [local simp] map_smul' IsIntegrallyClosed.isIntegral_iff mul_smul trace_mul_cycle

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type} [Fintype.{0} n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E}

end

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] {x : GL n (𝔸f E)}
  {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)} {ℓ' : Matrix n n ℂ}
  {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type _} [Fintype ι] {w : ι → FinPlace E}

omit [Nonempty n] in

variable (n 𝔑) in

omit [Nonempty n] Ψ
```
