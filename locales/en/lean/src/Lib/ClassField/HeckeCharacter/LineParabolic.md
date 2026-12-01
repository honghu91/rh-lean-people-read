# Mathematical notes on `LineParabolic.lean`

Source file `src/Lib/ClassField/HeckeCharacter/LineParabolic.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Tamely ramified characters, local components and residues; data and theta integrals
> named. Equivariant maps from local data to automorphic functions; real sign classes. Coordinates on
> radical and Levi factor of an isotropic line stabiliser.

## `SplitTameChar`

> A character ν of [U(1)] of positive weight e with tame part ψ non-trivial exactly on a
> non-empty finite set S of places disjoint from its conjugate.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 29)**

```lean
structure SplitTameChar e where
  (ν : AutChar E) (ψ) hasWeight : ν.HasWeight e ψ
  S : Finset (FinPlace E)
  nonempty : S.Nonempty
  star_notMem : ∀ w ∈ S, star w ∉ S
  ne_one_iff w : ψ w ≠ 1 ↔ w ∈ S
  weight_pos v : 0 < e v
```

## `ReadsAt`

> π reads the components at A: A is disjoint from its conjugate, π is continuous with a
> continuous additive section σ, σ(πx) being the A-part of x, and π(x) ∈ O iff x is integral
> at A.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 44)**

```lean
structure ReadsAt {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type} [SemilocalField F]
    (A : Set (FinPlace E)) (π : 𝔸f E →+* F) where
  disjoint_star : A.IsConjDisjoint
  mem_iff x : π x ∈ O ↔ idem A * x ∈ Ô E
  exists_section : Continuous π ∧ ∃ σ : _ →+ _, Continuous σ ∧ (∀ y, π (σ y) = y) ∧ ∀ x, σ (π x) =
    idem A * x
```

## `localChar`

> The multiplicative character of ∏_{w∈P} E_w that is t ↦ ξ(t)|t|^{k/2} on invertible
> elements, t read as an idele, and 0 on the others.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 53)**

```lean
def localChar (ξ : HeckeChar E) (k : ℤ) := ofUnitHom (∏ i : P, (ξ.finPart.comp (locIdele i) *
  .toHomUnits ⟨⟨(√‖·.1‖), by simp⟩, by simp⟩ ^ k).comp (Units.map (evalMonoidHom _ i)))
```

## `ReadsAt.star`

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 61)**

```lean
lemma ReadsAt.star : ReadsAt A π →
  ReadsAt (Star.star ⁻¹' A) (π.comp (starRingEnd _)) | ⟨d, m, c, σ, c', k⟩ => ⟨by
  grind, by grind [idem_mul_mem_Ô, v_star_apply, star_star, starRingEnd_apply, π.comp_apply], c.comp
  continuous_star, .comp (starRingEnd (𝔸f E)) σ, c'.star, by simp [k, star_idem, starRingEnd_apply]⟩
```

## `SplitTameChar.readsAt`

**Lemma**

$\mathord{\text{ReadsAt}}\left(\mathord{\text{𝔠.S}}, \mathord{\text{evalPlaces}}\left(\mathord{\text{𝔠.S}}\right)\right)$ holds.

$$
\mathord{\text{ReadsAt}}\left(\mathord{\text{𝔠.S}}, \mathord{\text{evalPlaces}}\left(\mathord{\text{𝔠.S}}\right)\right)
$$

**Lean declaration (line 67)**

```lean
lemma SplitTameChar.readsAt : ReadsAt 𝔠.S (evalPlaces 𝔠.S)
```

## `residueAt`

> The ring map from the integers of ∏_{w∈P} E_w to the residue field at the place i of P.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 75)**

```lean
def residueAt {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} (i : P) :
    O (F := LocProd P) →+* ResField i.1 :=
  (residue _).comp ((evalRingHom ..).restrict _ _ (by aesop))
```

## `namedVector`

> The vector of 𝒮(Hom(S,T)) named, in the model at the places A, by the function x ↦ Ψ(πx) of
> finite adelic matrices, applied to the vacuum.

**Abbreviation**

Given parameter of type $\mathord{\text{ReadsAt}}\left(A, \pi\right)$ $\mathord{\text{\_}}$, define $\mathord{\text{namedVector}}\left(\mathord{\text{\_}}\right)$ as $\mathord{\text{S.hom}}\left(T\right).\mathord{\text{name}}\left(A, \left(\Psi \mathbin{<\!|} \mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\pi\right)\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{namedVector}}\left(\mathord{\text{\_}}\right) = \mathord{\text{S.hom}}\left(T\right).\mathord{\text{name}}\left(A, \left(\Psi \mathbin{<\!|} \mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(\pi\right)\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 81)**

```lean
abbrev namedVector (_ : ReadsAt A π) := (S.hom T).name A (Ψ <| vecToMat · |>.map π) (vacElem _)
```

## `localDatum`

> The datum in 𝒮(Hom(S,T)) with real part v, the function Ψ of the components at A, read
> through π, and the vacuum at the other finite places.

**Abbreviation**

Given parameter of type $\mathord{\text{ReadsAt}}\left(A, \pi\right)$ $r$, define $\mathord{\text{localDatum}}\left(r\right)$ as $\mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{delta}} \bmod \mathord{\text{namedVector}}\left(S, T, \Psi, r\right)\right)$.

$$
\mathord{\text{localDatum}}\left(r\right) = \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{delta}} \bmod \mathord{\text{namedVector}}\left(S, T, \Psi, r\right)\right)
$$

**Lean declaration (line 85)**

```lean
abbrev localDatum (r : ReadsAt A π) := integrated _ v (delta% namedVector S T Ψ r)
```

## `thetaIntegral`

> The function g ↦ ∫ θ^{S,T}_{a,b}(f)(g,h) dh on U(S), the integral taken over [U(T)].

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 88)**

```lean
def thetaIntegral g := ∫ h, pairTheta S T a b f (g, h) ∂T.quotMeasure
```

## `evalPlaces_mem_O`

**Lemma**

For any parameter $x$, if $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\mathord{\text{evalPlaces}}\left(P, x\right)$ belongs to $O$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{Ô}}\left(E\right)\;\Longrightarrow \\
\mathord{\text{evalPlaces}}\left(P, x\right) \in O
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma evalPlaces_mem_O : ∀ x ∈ Ô E, evalPlaces P x ∈ O
```

## `isUnit_iff_residueAt_ne_zero`

**Lemma**

For any parameter $u$, $\mathord{\text{IsUnit}}\left(u\right)$ holds if and only if (For any parameter of type $P$ $i$, $\mathord{\text{residueAt}}\left(i, u\right)$ does not equal $0$).

$$
\begin{gathered}
\forall\, u, \\
\mathord{\text{IsUnit}}\left(u\right) \iff \left(\forall\, i : P,\quad \mathord{\text{residueAt}}\left(i, u\right) \ne 0\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
@[simp] lemma isUnit_iff_residueAt_ne_zero {u} : IsUnit u ↔ ∀ i : P, residueAt i u ≠ 0
```

## `residueAt_eq_zero`

**Lemma**

For any parameter $u$, $\mathord{\text{residueAt}}\left(i, u\right)$ equals $0$ if and only if $\mathord{\text{Valued.v}}\left(\mathord{\text{u.1}}\left(i\right)\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, u, \\
\mathord{\text{residueAt}}\left(i, u\right) = 0 \iff \mathord{\text{Valued.v}}\left(\mathord{\text{u.1}}\left(i\right)\right) < 1
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
@[local simp] lemma residueAt_eq_zero {u} : residueAt i u = 0 ↔ Valued.v (u.1 i) < 1
```

## `isIntegralUnit_iff_v_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{LocProd}}\left(P\right)$ $t$, $\mathord{\text{IsIntegralUnit}}\left(t\right)$ holds if and only if (For any parameter $i$, $\mathord{\text{Valued.v}}\left(t\left(i\right)\right)$ equals $1$).

$$
\begin{gathered}
\forall\, t : \mathord{\text{LocProd}}\left(P\right), \\
\mathord{\text{IsIntegralUnit}}\left(t\right) \iff \left(\forall\, i,\quad \mathord{\text{Valued.v}}\left(t\left(i\right)\right) = 1\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma isIntegralUnit_iff_v_eq_one {t : LocProd P} : IsIntegralUnit t ↔ ∀ i, Valued.v (t i) = 1
```

## `χ`

> The character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as an idele supported on S, extended by 0
> to non-invertible elements.

**Abbreviation**

define $\chi$ as $\mathord{\text{localChar}}\left(\mathord{\text{𝔠.S}}, \mathord{\text{𝔠.ν.baseChange}}, 0\right)$.

$$
\chi = \mathord{\text{localChar}}\left(\mathord{\text{𝔠.S}}, \mathord{\text{𝔠.ν.baseChange}}, 0\right)
$$

**Lean declaration (line 108)**

```lean
abbrev χ := localChar 𝔠.S 𝔠.ν.baseChange 0
```

## `localChar_apply_of_isUnit`

**Lemma**

For any parameter $k$, $u$, parameter of type $\mathord{\text{IsUnit}}\left(u\right)$ $\mathord{\text{hu}}$, $\mathord{\text{localChar}}\left(\mathord{\text{𝔠.S}}, \mathord{\text{𝔠.ν.baseChange}}, k, \mathord{\text{u.1}}\right)$ equals $\prod_{i} \mathord{\text{𝔠.ψ}}\left(\mathord{\text{\_}}, \mathord{\text{residueAt}}\left(i, u\right)\right)$.

$$
\begin{gathered}
\forall\, k, u,\; \mathord{\text{hu}} : \mathord{\text{IsUnit}}\left(u\right), \\
\mathord{\text{localChar}}\left(\mathord{\text{𝔠.S}}, \mathord{\text{𝔠.ν.baseChange}}, k, \mathord{\text{u.1}}\right) = \prod_{i} \mathord{\text{𝔠.ψ}}\left(\mathord{\text{\_}}, \mathord{\text{residueAt}}\left(i, u\right)\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma localChar_apply_of_isUnit k u (hu : IsUnit u) : localChar 𝔠.S 𝔠.ν.baseChange k u.1 = ∏ i,
  𝔠.ψ _ (residueAt i u)
```

## `nu_apply_of_integral`

**Lemma**

For any parameter $u$, assuming $\mathord{\text{u.1.2}}$ belongs to $\mathord{\text{Ô}}\left(E\right)$ (denoted by $\mathord{\text{hu}}$), $\mathord{\text{𝔠.ν.1}}\left(u\right)$ equals $\left(\prod_{v} \mathord{\text{u.1.1}}\left(v\right)^{\mu\left(v\right)}\right) \cdot \mathord{\text{𝔠.χ}}\left(\mathord{\text{evalPlaces}}\left(\mathord{\text{\_}}, \mathord{\text{u.1.2}}\right)\right)$.

$$
\begin{gathered}
\forall\, u,\; \mathord{\text{hu}} : \mathord{\text{u.1.2}} \in \mathord{\text{Ô}}\left(E\right), \\
\mathord{\text{𝔠.ν.1}}\left(u\right) = \left(\prod_{v} \mathord{\text{u.1.1}}\left(v\right)^{\mu\left(v\right)}\right) \cdot \mathord{\text{𝔠.χ}}\left(\mathord{\text{evalPlaces}}\left(\mathord{\text{\_}}, \mathord{\text{u.1.2}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma nu_apply_of_integral u (hu : u.1.2 ∈ Ô E) : 𝔠.ν.1 u = (∏ v, u.1.1 v ^ μ v) * 𝔠.χ (evalPlaces _
  u.1.2)
```

## `tameLocalChar`

> The residue rings at `S` and their characters.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 123)**

```lean
instance tameLocalChar (k := 0) : TameLocalChar (localChar 𝔠.S 𝔠.ν.baseChange k) :=
  ⟨_, .pi residueAt, ⟨∏ i, (𝔠.ψ _)⁻¹.comp
  (evalMonoidHom _ i), by simp [isUnit_iff]⟩, ⟨fun r ↦ by simpa [skolem] using! (residue_surjective
  <| r ·), by simp [ϖ, ← lt_mul_exp_iff_le]⟩, fun a h ↦ let ⟨i, _⟩ := Function.ne_iff.1 h
  (MulChar.ne_one_iff.1 ((𝔠.ne_one_iff i).2 i.2)).elim fun x _ ↦
    ⟨(mulSingle i x - 1) / a, by simp_all [Finset.prod_eq_single i]⟩, by simp_all
  [invOnUnits, ↓isIntegralUnit_iff_isUnit, localChar_apply_of_isUnit, @eq_comm ℂ 0]⟩
```

## `componentsAt`

> The ring map sending an adele to its components at the ramified places S of 𝔠.

**Definition**

define $\mathord{\text{componentsAt}}$ as $\mathord{\text{evalPlaces}}\left(\mathord{\text{𝔠.S}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{.snd}}\,\ldots : \mathord{\text{𝔸}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{componentsAt}} = \mathord{\text{evalPlaces}}\left(\mathord{\text{𝔠.S}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{.snd}}\,\ldots : \mathord{\text{𝔸}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 140)**

```lean
def componentsAt := (evalPlaces 𝔠.S).comp (.snd .. : 𝔸 E →+* _)
```

## `atPlaces`

> The homomorphism G_f → GL_n(∏_{w∈P} E_w) sending an element to its components at P.

**Definition**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, type $n$, $n$ is a finite type, parameter $P$, define $\mathord{\text{atPlaces}}\left(E, n, P\right)$ as $\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{evalPlaces}}\left(P\right)\right).\mathord{\text{comp}}\left(U\left(1\right).\mathord{\text{subtype}}\right)$ with values of type $\mathord{\text{Gf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{@}\mathord{\text{LocProd}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, P\right)\right)$.

$$
\mathord{\text{atPlaces}}\left(E, n, P\right) = \mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{evalPlaces}}\left(P\right)\right).\mathord{\text{comp}}\left(U\left(1\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 143)**

```lean
def atPlaces {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type} [Fintype n]
    P : Gf E n →* GL n (@LocProd E _ _ P) :=
  (GeneralLinearGroup.map (evalPlaces P)).comp (U 1).subtype
```

## `IsEquivariantLift`

> 𝒟 maps a GL_m-stable space M of Schwartz–Bruhat functions at S, supported on matrices with a
> left inverse, to automorphic functions on
> U(X), equivariantly at S up to ρ(det), with values fixed by K₀ away from S.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 150)**

```lean
structure IsEquivariantLift X (ρ : MulChar (LocProd 𝔠.S) ℂ) (M :
  Submodule ℂ (Matrix m b (LocProd 𝔠.S) → ℂ)) (𝒟 : (_ → ℂ) →ₗ[ℂ] G E r → ℂ) where
  le_schwartzBruhat : M ≤ schwartzBruhat HasLeftInv
  isAutFunction {Ψ} : Ψ ∈ M → _root_.IsAutFunction X (𝒟 Ψ)
  law_on {Ψ} : Ψ ∈ M → ∀ g ∈ Gf.supportedOn m 𝔠.S, let Φ := (Ψ <| (atPlaces 𝔠.S g).1 * ·); Φ ∈ M ∧
      ∀ x, 𝒟 Φ (x * g) = ρ (atPlaces _ g).1.det * 𝒟 Ψ x
  law_off : ∀ᵉ (Ψ ∈ M) (k ∈ Kf .. ⊓ Gf.trivialOn m 𝔠.S) (x), 𝒟 Ψ (x * (1, k)) = 𝒟 Ψ x
```

## `atRealPlace`

> The complex matrix of components of the adelic matrix x at the infinite place v.

**Abbreviation**

Given parameter $v$, define $\mathord{\text{atRealPlace}}\left(v\right)$ as $\mathord{\text{x.map}}\left(\left(\mathord{\cdot}.1\left(v\right)\right)\right)$.

$$
\mathord{\text{atRealPlace}}\left(v\right) = \mathord{\text{x.map}}\left(\left(\mathord{\cdot}.1\left(v\right)\right)\right)
$$

**Lean declaration (line 163)**

```lean
abbrev atRealPlace v := x.map (·.1 v)
```

## `RepresentedBy`

> At every infinite place, the component of T has the form c* diag(t) c for some complex
> square matrix c.

**Definition of the proposition**

For any parameter $t$, parameter of type $\mathord{\text{Matrix}}\left(b, b, \mathord{\text{𝔸}}\left(E\right)\right)$ $T$, For any parameter $v$, There exists parameter $c$ such that $\mathord{\text{cᴴ}} \cdot \mathord{\text{signMatrix}}\left(t\right) \cdot c$ equals $\mathord{\text{atRealPlace}}\left(T, v\right)$.

$$
\begin{gathered}
\forall\, t,\; T : \mathord{\text{Matrix}}\left(b, b, \mathord{\text{𝔸}}\left(E\right)\right), \\
\forall\, v, \\
\exists\, c,\quad \mathord{\text{cᴴ}} \cdot \mathord{\text{signMatrix}}\left(t\right) \cdot c = \mathord{\text{atRealPlace}}\left(T, v\right)
\end{gathered}
$$

**Lean declaration (line 167)**

```lean
def RepresentedBy t (T : Matrix b b (𝔸 E)) := ∀ v, ∃ c, cᴴ * signMatrix t * c = atRealPlace T v
```

## `gram_map_real`

**Lemma**

For any parameter $v$, $\mathord{\text{atRealPlace}}\left(x, v, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{signMatrix}}\left(s\right) \cdot \mathord{\text{atRealPlace}}\left(x, v\right)$ equals $\mathord{\text{atRealPlace}}\left(\mathord{\text{xᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot x, v\right)$.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{atRealPlace}}\left(x, v, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{signMatrix}}\left(s\right) \cdot \mathord{\text{atRealPlace}}\left(x, v\right) = \mathord{\text{atRealPlace}}\left(\mathord{\text{xᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot x, v\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma gram_map_real v : (atRealPlace x v)ᴴ * signMatrix s * atRealPlace x v = atRealPlace
  (xᴴ * stdForm E s * x) v
```

## `lineRadical`

> The element n(x⁻¹c, b + b*) of the radical of the stabiliser of the line, for q = (c,b) and
> x the adelic frame of V.

**Abbreviation**

Given parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{\_}}, \mathord{\text{𝔸}}\left(E\right)\right) \times \mathord{\text{\_}}$ $q$, define $\mathord{\text{lineRadical}}\left(q\right)$ as $\mathord{\text{D.radicalElt}}\left(\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{q.1}}, \mathord{\text{toAdele}}\left(\left(2 : E\right)\right) \cdot \mathord{\text{q.2}}\right)$.

$$
\mathord{\text{lineRadical}}\left(q\right) = \mathord{\text{D.radicalElt}}\left(\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{q.1}}, \mathord{\text{toAdele}}\left(\left(2 : E\right)\right) \cdot \mathord{\text{q.2}}\right)
$$

**Lean declaration (line 179)**

```lean
abbrev lineRadical (q : Matrix n _ (𝔸 E) × _) :=
  D.radicalElt (V.x⁻¹.1 * q.1) (toAdele (2 : E) • q.2)
```

## `lineLevi`

> The homomorphism from ideles × U(V)(𝔸) to the Levi subgroup sending (a,g) to the element
> acting by a⁻¹ on the line k and by g on V.

**Definition**

define $\mathord{\text{lineLevi}}$ as $\mathord{\text{D.levi.comp}}\left(\mathord{\text{Matrix.GeneralLinearGroup.scalar}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{invMonoidHom}}\right).\mathord{\text{prodMap}}\left(\mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)\right)$.

$$
\mathord{\text{lineLevi}} = \mathord{\text{D.levi.comp}}\left(\mathord{\text{Matrix.GeneralLinearGroup.scalar}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{invMonoidHom}}\right).\mathord{\text{prodMap}}\left(\mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 184)**

```lean
def lineLevi :=
  D.levi.comp (((Matrix.GeneralLinearGroup.scalar _).comp invMonoidHom).prodMap (.id _))
```

## Lean context

```lean
noncomputable section

open NumberField Pi Space SemilocalField IsLocalRing Classical WithZero MulChar Matrix

section

variable (E : Type) [Field E] [CMType E] [WeilData E] {F n n' : Type}
  [Fintype n] [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} [SemilocalField F] (A : Set (FinPlace E))
  (π : 𝔸f E →+* F) (S : Space E n s) (T : Space E n' s') (P : Finset (FinPlace E))

attribute [instance] SplitTameChar.hasWeight

variable {E}

variable {μ : NumberField.InfinitePlace E → ℤ} {P} {A} {π} (𝔠 : SplitTameChar E μ) (a : AutChar E)
  (b : AutChar E) (f : 𝒮 (S.hom T))
  (v : Heisenberg.IsVacuum.Model (realHeis (realSigns E (homSigns s s')))) (Ψ : _ → ℂ) (i : P)

omit [WeilData E] in

omit [WeilData E] in

attribute [local simp] forall_and inv_apply_eq_inv' apply_eq_zero_iff mem_Ô mem_O_locProd funext_iff
  Finset.prod_eq_zero_iff

omit [WeilData E]

namespace SplitTameChar

end SplitTameChar

end

variable {E : Type} [Field E] [CMType E] {n b m : Type}
  [Fintype n] [Fintype m] {s : n → ℤˣ} {r : m → _} {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ) (x : Matrix n b (𝔸 E))

section

variable {E : Type} [Field E] [NumberField E] {n b : Type} [Fintype b] (x : Matrix n b (𝔸 E))

end

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s : n → ℤˣ}
  {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V Unit)
```
