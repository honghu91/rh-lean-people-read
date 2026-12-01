# Mathematical notes on `RationalPoints.lean`

Source file `src/Lib/Adelic/Adeles/RationalPoints.lean`

Declarations identified: 37.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Number field is a discrete cocompact lattice of covolume one in its adeles. Relative
> different and discriminant of CM fields with 5040th roots; trace, norm, real embedding. Rational
> points embed injectively and discretely in the adelic unitary group.

## `Φ_eq_or`

**Lemma**

For any parameter of type $E \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, $\Phi\left(\mathord{\text{.mk}}\left(\varphi\right)\right)$ equals $\varphi$ or $\mathord{\text{star}}\left(\Phi\left(\mathord{\text{.mk}}\left(\varphi\right)\right)\right)$ equals $\varphi$.

$$
\begin{gathered}
\forall\, \varphi : E \mathbin{\text{→+*}} \mathbb{C}, \\
\Phi\left(\mathord{\text{.mk}}\left(\varphi\right)\right) = \varphi \lor \mathord{\text{star}}\left(\Phi\left(\mathord{\text{.mk}}\left(\varphi\right)\right)\right) = \varphi
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma Φ_eq_or (φ : E →+* ℂ) : Φ (.mk φ) = φ ∨ star (Φ (.mk φ)) = φ
```

## `ratAdeles`

> The image of E in its adeles under the diagonal embedding, as an additive subgroup.

**Definition**

define $\mathord{\text{ratAdeles}}$ as $\mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.range}}\right)$.

$$
\mathord{\text{ratAdeles}} = \mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.range}}\right)
$$

**Lean declaration (line 22)**

```lean
noncomputable def ratAdeles := toAdele (E := E).toAddMonoidHom.range
```

## `ratVectors`

> The additive subgroup of adelic vectors indexed by n that is the image of E^n under the
> coordinatewise diagonal embedding.

**Definition**

Given type $n$, define $\mathord{\text{ratVectors}}\left(n\right)$ as $\mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.compLeft}}, n\right).\mathord{\text{range}}$.

$$
\mathord{\text{ratVectors}}\left(n\right) = \mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.compLeft}}, n\right).\mathord{\text{range}}
$$

**Lean declaration (line 26)**

```lean
noncomputable def ratVectors (n : Type*) := (toAdele (E := E).toAddMonoidHom.compLeft n).range
```

## `ratMatrices`

> The additive subgroup of m×n adelic matrices that is the image of the m×n matrices over E
> under the entrywise diagonal embedding.

**Definition**

define $\mathord{\text{ratMatrices}}$ as $\mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.mapMatrix}}, \left(m := m\right), \left(n := n\right).\mathord{\text{range}}\right)$.

$$
\mathord{\text{ratMatrices}} = \mathord{\text{toAdele}}\left(\left(E := E\right).\mathord{\text{toAddMonoidHom.mapMatrix}}, \left(m := m\right), \left(n := n\right).\mathord{\text{range}}\right)
$$

**Lean declaration (line 30)**

```lean
noncomputable def ratMatrices := toAdele (E := E).toAddMonoidHom.mapMatrix (m := m) (n := n).range
```

## `HasFundDomain`

> C is compact and contains a measurable set D of volume one such that every x in B has
> exactly one a in I with f(a) + x in D.

**Definition of the proposition**

$\mathord{\text{IsCompact}}\left(C\right)$ holds and (There exists parameter $D$ such that $D$ is contained in $C$ and ($\mathord{\text{MeasurableSet}}\left(D\right)$ holds and ($\mathord{\text{volume}}\left(D\right)$ equals $1$ and (For any parameter $x$, There is a unique parameter $a$ such that $f\left(a\right) + x$ belongs to $D$)))).

$$
\mathord{\text{IsCompact}}\left(C\right) \land \left(\exists\, D,\quad D \subseteq C \land \mathord{\text{MeasurableSet}}\left(D\right) \land \mathord{\text{volume}}\left(D\right) = 1 \land \left(\forall\, x,\quad \exists!\, a,\quad f\left(a\right) + x \in D\right)\right)
$$

**Lean declaration (line 34)**

```lean
def HasFundDomain := IsCompact C ∧ ∃ D ⊆ C, MeasurableSet D ∧ volume D = 1 ∧ ∀ x, ∃! a, f a + x ∈ D
```

## `IsCovolOneLattice`

> A lattice of covolume one: a discrete subgroup Λ of B whose translates of one compact set
> cover B, with B/Λ compact and of quotient measure one.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 38)**

```lean
class IsCovolOneLattice (Λ : AddSubgroup B) extends DiscreteTopology Λ, CompactSpace (B ⧸ Λ),
    IsProbabilityMeasure Λ.qms where exists_compact_cover (Λ) : Λ.Cocpt
```

## `mem_ratVectors`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{ratVectors}}\left(E, n\right)$ if and only if (For any parameter $i$, $x\left(i\right)$ belongs to $\mathord{\text{ratAdeles}}\left(E\right)$).

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{ratVectors}}\left(E, n\right) \iff \left(\forall\, i,\quad x\left(i\right) \in \mathord{\text{ratAdeles}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma mem_ratVectors {x} : x ∈ ratVectors E n ↔ ∀ i,
  x i ∈ ratAdeles E
```

## `mem_ratMatrices`

**Lemma**

For any type $m$, $n$, parameter $x$, $x$ belongs to $\mathord{\text{ratMatrices}}\left(E, m, n\right)$ if and only if (For any parameter $i$, $j$, $x\left(i, j\right)$ belongs to $\mathord{\text{ratAdeles}}\left(E\right)$).

$$
\begin{gathered}
\forall\, m, n : \mathord{\text{Type*}},\; x, \\
x \in \mathord{\text{ratMatrices}}\left(E, m, n\right) \iff \left(\forall\, i, j,\quad x\left(i, j\right) \in \mathord{\text{ratAdeles}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma mem_ratMatrices {m n : Type*} {x} : x ∈ ratMatrices E m n ↔ ∀ i j, x i j ∈ ratAdeles E
```

## `toAdele_half_add_half`

**Lemma**

$\mathord{\text{toAdele}}\left(\left(2^{-1} : E\right)\right) + \mathord{\text{toAdele}}\left(2^{-1}\right)$ equals $1$.

$$
\mathord{\text{toAdele}}\left(\left(2^{-1} : E\right)\right) + \mathord{\text{toAdele}}\left(2^{-1}\right) = 1
$$

**Lean declaration (line 49)**

```lean
@[simp, grind .] lemma toAdele_half_add_half : toAdele (2⁻¹ :
  E) + toAdele 2⁻¹ = 1
```

## `toAdele_inv_mul_cancel`

**Lemma**

For any parameter $x$, if $x$ does not equal $0$, then $x^{-1} \cdot \mathord{\text{toAdele}}\left(\left(x : E\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x, \\
x \ne 0\;\Longrightarrow \\
x^{-1} \cdot \mathord{\text{toAdele}}\left(\left(x : E\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
@[grind .] lemma toAdele_inv_mul_cancel {x} : x ≠ 0 → x⁻¹ * toAdele (x :
  E) = 1
```

## `HasFundDomain.pi`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 59)**

```lean
lemma HasFundDomain.pi : HasFundDomain f C → HasFundDomain (f.compLeft n) (.pi .univ fun _ ↦ C)
  | ⟨_, _, _, m, _, h⟩ => ⟨isCompact_univ_pi (by tauto), _, by gcongr, .univ_pi fun _ ↦ m,
    by simp_all [volume], (.imp (by simp; grind) <| skolem.1 <| h ∘' ·)⟩
```

## `HasFundDomain.isCovolOneLattice`

> Let f: I → B be additive, B a second countable locally compact abelian group with Haar
> measure. If a compact set contains a measurable D of volume one whose translates by the
> f(a), a in I, partition B, then f(I) is a lattice of covolume one.

**Lemma**

assuming an instance of $\mathord{\text{BorelSpace}}\left(B\right)$ is available, if $\mathord{\text{HasFundDomain}}\left(f, C\right)$ holds, then $\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{f.range}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{BorelSpace}}\left(B\right)\right], \\
\mathord{\text{HasFundDomain}}\left(f, C\right)\;\Longrightarrow \\
\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{f.range}}\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma HasFundDomain.isCovolOneLattice [BorelSpace B] :
    HasFundDomain f C → IsCovolOneLattice f.range
```

## `exists_mixedEquiv`

> For totally complex E with chosen embeddings Φ, some measure-preserving ℝ-linear isomorphism
> from Minkowski space to ℂ^{infinite places} sends the mixed embedding of each x in E to
> (Φ_w(x))_w.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}}$ $e$ such that $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds and (For any parameter $x$, $e\left(\mathord{\text{mixedEmbedding}}\left(E, x\right)\right)$ equals $\left(\Phi\left(\mathord{\cdot}, x\right)\right)$).

$$
\exists\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}},\quad \mathord{\text{MeasurePreserving}}\left(e\right) \land \left(\forall\, x,\quad e\left(\mathord{\text{mixedEmbedding}}\left(E, x\right)\right) = \left(\Phi\left(\mathord{\cdot}, x\right)\right)\right)
$$

**Lean declaration (line 82)**

```lean
lemma exists_mixedEquiv : ∃ e : _ ≃ₗ[ℝ] _, MeasurePreserving e ∧ ∀ x, e (mixedEmbedding E x) =
  (Φ · x)
```

## `exists_hasFundDomain`

> Let K be a number field, e a volume-preserving linear isomorphism from its Minkowski space
> to V, j the diagonal map K → V × 𝔸_f. For some R > 0, the closed R-ball times Ô is compact
> and contains a fundamental domain of volume one for j (`HasFundDomain`).

**Lemma**

For any parameter $K$, $V$, parameter of type $K \mathbin{\text{→+*}} V$ $\varphi$, assuming an instance of $\mathord{\text{NormedRing}}\left(V\right)$ is available and an instance of $\mathord{\text{NormedSpace}}\left(\mathbb{R}, V\right)$ is available and an instance of $\mathord{\text{ProperSpace}}\left(V\right)$ is available and an instance of $\mathord{\text{MeasureSpace}}\left(V\right)$ is available and an instance of $\mathord{\text{BorelSpace}}\left(V\right)$ is available and $K$ is a field and an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available and There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} V$ $e$ such that $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds and (For any parameter $a$, $e\left(\mathord{\text{mixedEmbedding}}\left(K, a\right)\right)$ equals $\varphi\left(a\right)$) (denoted by $h$), There exists parameter $R$ such that $R$ is greater than $0$ and $\mathord{\text{HasFundDomain}}\left(\mathord{\text{φ.prod}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right)\right).\mathord{\text{toAddMonoidHom}}, \mathord{\text{closedBall}}\left(0, R\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, K\right)\right)$ holds.

$$
\begin{gathered}
\forall\, K, V,\; \left[\mathord{\text{NormedRing}}\left(V\right)\right],\; \left[\mathord{\text{NormedSpace}}\left(\mathbb{R}, V\right)\right],\; \left[\mathord{\text{ProperSpace}}\left(V\right)\right],\; \left[\mathord{\text{MeasureSpace}}\left(V\right)\right],\; \left[\mathord{\text{BorelSpace}}\left(V\right)\right],\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{NumberField}}\left(K\right)\right],\; \varphi : K \mathbin{\text{→+*}} V,\; h : \exists\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} V,\quad \mathord{\text{MeasurePreserving}}\left(e\right) \land \left(\forall\, a,\quad e\left(\mathord{\text{mixedEmbedding}}\left(K, a\right)\right) = \varphi\left(a\right)\right), \\
\exists\, R,\quad R > 0 \land \mathord{\text{HasFundDomain}}\left(\mathord{\text{φ.prod}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}\right)\right).\mathord{\text{toAddMonoidHom}}, \mathord{\text{closedBall}}\left(0, R\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, K\right)\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma exists_hasFundDomain {K V} [NormedRing V] [NormedSpace ℝ V] [ProperSpace V] [MeasureSpace V]
    [BorelSpace V] [Field K] [NumberField K] (φ : K →+* V)
    (h : ∃ e : _ ≃ₗ[ℝ] V, MeasurePreserving e ∧ ∀ a, e (mixedEmbedding K a) = φ a) :
    ∃ R > 0, HasFundDomain (φ.prod (algebraMap K _)).toAddMonoidHom (closedBall 0 R ×ˢ Ô K)
```

## `exists_hasFundDomain_toAdele`

> For E totally complex there is R > 0 such that the compact set (closed ball of radius R in
> ℂ^f) × Ô contains a measurable fundamental domain of volume one for E acting on its adeles
> by translation.

**Lemma**

There exists parameter $R$ such that $R$ is greater than $0$ and $\mathord{\text{HasFundDomain}}\left(\mathord{\text{toAdele.toAddMonoidHom}}, \mathord{\text{closedBall}}\left(0, R\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right)\right)$ holds.

$$
\exists\, R,\quad R > 0 \land \mathord{\text{HasFundDomain}}\left(\mathord{\text{toAdele.toAddMonoidHom}}, \mathord{\text{closedBall}}\left(0, R\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right)\right)
$$

**Lean declaration (line 104)**

```lean
lemma exists_hasFundDomain_toAdele : ∃ R > 0, HasFundDomain toAdele.toAddMonoidHom
  (closedBall 0 R ×ˢ Ô E)
```

## `isCovolOneLattice_ratAdeles`

> The field E is a lattice of covolume one in its adeles.

**Typeclass instance**

provide an instance of $\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{ratAdeles}}\left(E\right)\right)$.

$$
\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{ratAdeles}}\left(E\right)\right)
$$

**Lean declaration (line 108)**

```lean
instance isCovolOneLattice_ratAdeles : IsCovolOneLattice (ratAdeles E)
```

## `isCovolOneLattice_ratVectors`

**Typeclass instance**

provide an instance of $\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{ratVectors}}\left(E, n\right)\right)$.

$$
\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{ratVectors}}\left(E, n\right)\right)
$$

**Lean declaration (line 111)**

```lean
instance isCovolOneLattice_ratVectors : IsCovolOneLattice (ratVectors E n)
```

## `instLatMatrix𝔸RatM`

**Typeclass instance**

provide an instance of $\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{ratMatrices}}\left(E, m, n\right)\right)$.

$$
\mathord{\text{IsCovolOneLattice}}\left(\mathord{\text{ratMatrices}}\left(E, m, n\right)\right)
$$

**Lean declaration (line 115)**

```lean
instance instLatMatrix𝔸RatM : IsCovolOneLattice (ratMatrices E m n)
```

## `IsCovolOneLattice.finite_preimage`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 119)**

```lean
lemma IsCovolOneLattice.finite_preimage (k : IsCompact C) (h : IsCovolOneLattice f.range) (i :
  (⇑f).Injective := by simp [injective_iff_map_eq_zero, funext_iff, ← Matrix.ext_iff]) : (f ⁻¹'
  C).Finite := by simpa using f.tendsto_coe_cofinite_of_isDiscrete i ⟨h.1⟩ k.compl_mem_cocompact
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsClosed}}\left(B, \mathord{\text{\_}}, \mathord{\text{selfAdjoint}}\left(B\right)\right)$.

$$
\mathord{@}\mathord{\text{IsClosed}}\left(B, \mathord{\text{\_}}, \mathord{\text{selfAdjoint}}\left(B\right)\right)
$$

**Lean declaration (line 127)**

```lean
instance : @IsClosed B _ (selfAdjoint B)
```

## `mem_maximalRealSubfield_iff_star_eq`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{maximalRealSubfield}}\left(E\right)$ if and only if $\mathord{\text{star}}\left(x\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{maximalRealSubfield}}\left(E\right) \iff \mathord{\text{star}}\left(x\right) = x
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma mem_maximalRealSubfield_iff_star_eq {x} : x ∈ maximalRealSubfield E ↔ star x = x
```

## `pair_complexConj_eq_univ`

**Lemma**

$\left\{ 1, \mathord{\text{complexConj}}\left(E\right) \right\}$ equals $\mathord{\text{univ}}$.

$$
\left\{ 1, \mathord{\text{complexConj}}\left(E\right) \right\} = \mathord{\text{univ}}
$$

**Lean declaration (line 132)**

```lean
lemma pair_complexConj_eq_univ : {1, complexConj E} = univ
```

## `trace_maximalReal_eq_add_star`

**Lemma**

For any parameter of type $E$ $x$, $\mathord{\text{trace}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right), E, x\right)$ equals $x + \mathord{\text{star}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x : E, \\
\mathord{\text{trace}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right), E, x\right) = x + \mathord{\text{star}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma trace_maximalReal_eq_add_star (x : E) : trace (maximalRealSubfield E) E x = x + star x
```

## `norm_maximalRealSubfield_eq_mul_star`

**Lemma**

For any parameter of type $E$ $x$, $\mathord{\text{norm}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right), x\right)$ equals $x \cdot \mathord{\text{star}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x : E, \\
\mathord{\text{norm}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right), x\right) = x \cdot \mathord{\text{star}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 139)**

```lean
lemma norm_maximalRealSubfield_eq_mul_star (x : E) : norm (maximalRealSubfield E) x = x * star x
```

## `differentIdeal_eq_top`

> If the CM field E satisfies `StablyUnram`, the relative different of E over its maximal real
> subfield E⁺ is the unit ideal.

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\mathord{\text{differentIdeal}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right)\right), \mathord{\text{𝓞}}\left(E\right)\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right], \\
\mathord{\text{differentIdeal}}\left(\mathord{\text{𝓞}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right)\right), \mathord{\text{𝓞}}\left(E\right)\right) = \top
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
@[simp] lemma differentIdeal_eq_top [StablyUnram E] : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞
  E) = ⊤
```

## `abs_discr_eq_discr_sq`

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\left\lvert \mathord{\text{discr}}\left(E\right) \right\rvert$ equals $\mathord{\text{discr}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right)\right)^{2}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right], \\
\left\lvert \mathord{\text{discr}}\left(E\right) \right\rvert = \mathord{\text{discr}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right)\right)^{2}
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma abs_discr_eq_discr_sq [StablyUnram E] : |discr E| = discr (maximalRealSubfield E) ^ 2
```

## `volÔ_eq`

**Lemma**

$\mathord{\text{volÔ}}\left(E\right)$ equals $\left(\frac{\mathord{\text{rootDiscr}}\left(E\right)}{2}^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{-1}$.

$$
\mathord{\text{volÔ}}\left(E\right) = \left(\frac{\mathord{\text{rootDiscr}}\left(E\right)}{2}^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{-1}
$$

**Lean declaration (line 156)**

```lean
lemma volÔ_eq : volÔ E = ((rootDiscr E / 2) ^ numInfPlaces E)⁻¹
```

## `exists_mixedEquiv_maximalReal`

> There is a measure-preserving real-linear isomorphism from the Minkowski space of E⁺ to real
> functions on the infinite places of E, sending the image of a in E⁺ to v ↦ Re Φ_v(a), Φ the
> CM type.

**Lemma**

For any type $E$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}}$ $e$ such that $\mathord{\text{MeasurePreserving}}\left(e\right)$ holds and (For any parameter $a$, $e\left(\mathord{\text{mixedEmbedding}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right), a\right)\right)$ equals $\left(\Phi\left(\mathord{\cdot}, \mathord{\text{a.1}}\right) \mathbin{|\!>} \mathord{\text{.re}}\right)$).

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type*}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right], \\
\exists\, e : \mathord{\text{\_}} \mathbin{\text{≃ₗ}_{\mathbb{R}}} \mathord{\text{\_}},\quad \mathord{\text{MeasurePreserving}}\left(e\right) \land \left(\forall\, a,\quad e\left(\mathord{\text{mixedEmbedding}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right), a\right)\right) = \left(\Phi\left(\mathord{\cdot}, \mathord{\text{a.1}}\right) \mathbin{|\!>} \mathord{\text{.re}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma exists_mixedEquiv_maximalReal {E : Type*} [Field E] [CMType E] :
    ∃ e : _ ≃ₗ[ℝ] _, MeasurePreserving e ∧ ∀ a, e
    (mixedEmbedding (maximalRealSubfield E) a) = (Φ · a.1 |>.re)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Nontrivial}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{Nontrivial}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 172)**

```lean
instance : Nontrivial (𝔸f E)
```

## `Space.mat_ratEmbed`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{V.ratEmbed}}\left(\gamma\right).\mathord{\text{mat}}$ equals $\mathord{\text{V.x}}^{-1} \cdot \mathord{\text{γ.1.1.map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{V.x}}$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{V.ratEmbed}}\left(\gamma\right).\mathord{\text{mat}} = \mathord{\text{V.x}}^{-1} \cdot \mathord{\text{γ.1.1.map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{V.x}}
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma Space.mat_ratEmbed γ : (V.ratEmbed γ).mat = V.x⁻¹ * γ.1.1.map toAdele * V.x
```

## `Space.xFin`

> For a space (J, x), the finite part x_f of x, in GL_n(𝔸_f).

**Definition**

define $\mathord{\text{Space.xFin}}$ as $\mathord{\text{V.x.map}}\left(\mathord{\text{.snd}}\,\ldots\right)$.

$$
\mathord{\text{Space.xFin}} = \mathord{\text{V.x.map}}\left(\mathord{\text{.snd}}\,\ldots\right)
$$

**Lean declaration (line 185)**

```lean
@[local simp] noncomputable def Space.xFin := V.x.map (.snd ..)
```

## `Space.coe_embFin`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{V.embFin}}\left(\gamma\right)$ equals $\mathord{\text{V.xFin}}^{-1} \cdot \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\,\ldots, \mathord{\text{γ.1}}\right) \cdot \mathord{\text{V.xFin}}$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{V.embFin}}\left(\gamma\right) = \mathord{\text{V.xFin}}^{-1} \cdot \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\,\ldots, \mathord{\text{γ.1}}\right) \cdot \mathord{\text{V.xFin}}
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma Space.coe_embFin γ :
    V.embFin γ = V.xFin⁻¹ * .map (algebraMap ..) γ.1 * V.xFin
```

## `stdSpace_embFin`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}\left(\gamma\right).1$ equals $\mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right), \gamma\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}\left(\gamma\right).1 = \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right), \gamma\right)
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
@[simp] lemma stdSpace_embFin γ : ((stdSpace E n).embFin γ).1 =
  .map (algebraMap E _) γ
```

## `fact_embFin_injective`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Function.Injective}}\left(\mathord{\text{V.embFin}}\right)\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{Function.Injective}}\left(\mathord{\text{V.embFin}}\right)\right)
$$

**Lean declaration (line 195)**

```lean
instance fact_embFin_injective : Fact (Function.Injective V.embFin)
```

## `ratEmbed_injective`

**Lemma**

$\mathord{\text{Function.Injective}}\left(\mathord{\text{V.ratEmbed}}\right)$ holds.

$$
\mathord{\text{Function.Injective}}\left(\mathord{\text{V.ratEmbed}}\right)
$$

**Lean declaration (line 198)**

```lean
lemma ratEmbed_injective : Function.Injective V.ratEmbed
```

## `discreteTopology_Gamma`

> The rational points Γ of the unitary group form a discrete subgroup.

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{V.Γ}}\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{V.Γ}}\right)
$$

**Lean declaration (line 202)**

```lean
instance discreteTopology_Gamma : DiscreteTopology V.Γ
```

## `Instance 3`

**Typeclass instance**

Given parameter $S$, provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{Subgroup.map}}\left(\mathord{\text{V.ratEmbed}}, S\right)\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{Subgroup.map}}\left(\mathord{\text{V.ratEmbed}}, S\right)\right)
$$

**Lean declaration (line 207)**

```lean
instance {S} : DiscreteTopology (Subgroup.map V.ratEmbed S)
```

## Lean context

```lean
open NumberField InfinitePlace Algebra Classical Finset MeasureTheory Metric IsCMField
  IsTotallyComplex IsTotallyReal

variable {E : Type*} [Field E] [PlaceEmbedding E]

variable (E) [NumberField E] (m n : Type*) {B I} [AddCommGroup B] [AddCommGroup I]
  [TopologicalSpace B] (f : I →+ B) (C : Set B) [MeasureSpace B]

variable {E n}

variable {f C} [Fintype n] [IsTopologicalAddGroup B] [SecondCountableTopology B]
  [T2Space B] [LocallyCompactSpace B] [(@volume B _).IsAddHaarMeasure] [IsTotallyComplex E]

omit [T2Space B] in

variable {m} [Fintype m] in

omit [SecondCountableTopology B] [LocallyCompactSpace B] [(@volume B _).IsAddHaarMeasure] in

section

variable [StarAddMonoid B] [ContinuousStar B] {E : Type*} [Field E] [NumberField E] [IsCMField E]

end

variable [BorelSpace B]

variable [StarAddMonoid B] [ContinuousStar B] {E : Type*} [Field E] [CMType E] {n : Type*}
  [Fintype n] {s} (V : Space E n s)

namespace Space
```
