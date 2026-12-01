# Mathematical notes on `AmaxStructure.lean`

Source file `src/Lib/PadicHodge/PeriodRings/AmaxStructure.lean`

Declarations identified: 53.
Declarations shown in the original Lean: 18.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: Adic extension of linear maps; existence of (p,z)-adic topological bases with
> coordinates. Subgroup of multiples of n in an abelian group; link with adic filtration. Separated
> module of bounded rank with regular parameters over complete base is finite free. Coordinates of an
> adic topological basis: approximation, submodule membership, separation. Colmez's A_max, B_max^+,
> B_max with Frobenius, Galois action and θ. A_max modulo p is a polynomial ring; how A_inf lies in
> A_max.

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{IsPrecomplete}}\left(I, S\right)$ is available, an instance of $\mathord{\text{Module.Finite}}\left(S, M\right)$ is available, provide an instance of $\mathord{\text{IsPrecomplete}}\left(I, M\right)$.

$$
\mathord{\text{IsPrecomplete}}\left(I, M\right)
$$

**Lean declaration (line 25)**

```lean
instance [IsPrecomplete I S] [Module.Finite S M] : IsPrecomplete I M
```

## `isHausdorff_of_injective_pi`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 29)**

```lean
lemma isHausdorff_of_injective_pi [IsHausdorff I F] {ι} (f : M →ₗ[S] ι → F) (h :
  Injective f := by simp) : IsHausdorff
  I M := of_injective_iff.1 fun _ _ e ↦ h <| funext fun i ↦ of_inj.1 <|
  (map_of ..).symm.trans <| (congrArg (AdicCompletion.map I (.proj i ∘ₗ f)) e).trans (map_of ..)
```

## `isAdicComplete_of_free`

**Lemma**

assuming an instance of $\mathord{\text{IsAdicComplete}}\left(I, S\right)$ is available and an instance of $\mathord{\text{Free}}\left(S, M\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(S, M\right)$ is available, $\mathord{\text{IsAdicComplete}}\left(I, M\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAdicComplete}}\left(I, S\right)\right],\; \left[\mathord{\text{Free}}\left(S, M\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(S, M\right)\right], \\
\mathord{\text{IsAdicComplete}}\left(I, M\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma isAdicComplete_of_free [IsAdicComplete I S] [Free S M] [Module.Finite S M] : IsAdicComplete I
  M
```

## `exists_adic_extension`

> Let C be I-adically complete, β: F → M have I-adically dense image, and g: F → C satisfy
> g(f) ∈ I^n C whenever β(f) ∈ I^{2n} M. Then g = G ∘ β for some S-linear G: M → C.

**Lemma**

For any parameter of type $F \mathbin{\text{→ₗ}_{S}} C$ $g$, parameter of type $\mathord{\text{Surjective}}\left(\mathord{\text{mkQ}}\left(I \cdot \top\right) \circ \mathord{\text{ₗ}}\left(\beta\right)\right)$ $\mathord{\text{h₁}}$, assuming For any parameter $n$, $\mathord{\text{comap}}\left(\beta, I^{n + n} \cdot \top\right)$ is less than or equal to $\mathord{\text{comap}}\left(g, I^{n} \cdot \top\right)$ (denoted by $\mathord{\text{h₂}}$), There exists parameter of type $M \mathbin{\text{→ₗ}_{S}} C$ $G$ such that For any parameter $f$, $G\left(\beta\left(f\right)\right)$ equals $g\left(f\right)$.

$$
\begin{gathered}
\forall\, g : F \mathbin{\text{→ₗ}_{S}} C,\; \mathord{\text{h₁}} : \mathord{\text{Surjective}}\left(\mathord{\text{mkQ}}\left(I \cdot \top\right) \circ \mathord{\text{ₗ}}\left(\beta\right)\right),\; \mathord{\text{h₂}} : \forall\, n,\quad \mathord{\text{comap}}\left(\beta, I^{n + n} \cdot \top\right) \le \mathord{\text{comap}}\left(g, I^{n} \cdot \top\right), \\
\exists\, G : M \mathbin{\text{→ₗ}_{S}} C,\quad \forall\, f,\quad G\left(\beta\left(f\right)\right) = g\left(f\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma exists_adic_extension (g : F →ₗ[S] C) (h₁ : Surjective (mkQ (I • ⊤) ∘ₗ β)) (h₂ : ∀ n,
  comap β (I ^ (n + n) • ⊤) ≤ comap g (I ^ n • ⊤)) : ∃ G : M →ₗ[S] C, ∀ f, G (β f) = g f
```

## `comap_span_pow_smul_le`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 48)**

```lean
lemma comap_span_pow_smul_le {a} (t : S) (k : comap β (span {a, t} • ⊤) ≤ span {a, t} • ⊤) (h : ∀ y
  w : M, a • w = t • y → t = 0 ∨ ∃ c, a • c = y) n : comap β (span {t ^ n, a} • ⊤) ≤ span {t ^ n, a}
  • ⊤ := by induction' n with n i <;> simp_all [top_sup_eq, LE.le, mem_singleton_set_smul, add_comm]
            exact fun x v u e ↦ (k _ _ e).elim fun u' ⟨c, _⟩ ↦ (h (β c - t ^ n • v) (u - β u')
              (by grind [smul_sub, map_smul])).rec (by bound) fun ⟨w, _⟩ ↦ (@i c v w (by grind)).imp
              fun _ ↦ .imp' (u' + t • ·) (by grind [smul_add, smul_comm])
```

## `Lift.AdicBasis`

> a topological basis of `M` over `S` with its coordinates

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 56)**

```lean
structure Lift.AdicBasis.{u} (M : Type u) [AddCommGroup M] [Module S M] where
  (Index : Type u) (b : Index → M) (coord : Index → M →ₗ[S] S)
  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)
  dual i f : coord i (linearCombination S b f) = f i
```

## `Lift.exists_adicBasis`

> Let S be I-adically complete, I = (p, z) maximal, and M an S-module without p-torsion (or p
> = 0) in which za ∈ pM implies a ∈ pM. Vectors independent modulo IM belong to an I-adic
> topological basis of M with coordinates.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 64)**

```lean
lemma Lift.exists_adicBasis {I p z} (hI : I = span {p, z}) [I.IsMaximal] [IsAdicComplete I S] (hz :
    ∀ a b : M, z • a = p • b → ∃ c, a = p • c) (t : Set M := ∅) (ht : LinearIndepOn (S ⧸ I) (I • ⊤ :
    Submodule S M).mkQ t := by simp) (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0 := by aesop) :
    ∃ c : AdicBasis I M, t ⊆ .range c.b := let := Quotient.field I
  by choose s _ _ hs li using exists_linearIndepOn_extension ht le_top
     use ⟨s, (↑), _, ?a, fun i ↦ (exists_adic_extension I _ (lapply i) ?a fun n x h ↦
    smul_top_le_comap_smul_top _ _
       (smul_mono_left ?_ (comap_span_pow_smul_le _ p (comap_span_pow_smul_le _ z
    (hI ▸ fun x ↦ by simpa [← submodule_top, ← submodule_smul, Quotient.eq_zero_iff_mem] using!
       linearIndependent_iff''.1 li _ (x ·) (by aesop) ∘ (map_sum (mkQ _) ..).symm.trans ∘ zero.2)
    (by grind) n) (n.rec (by simp) (by simp_intro n i y w e; cases hz _ _ e; grind [hp (y - z •
       ‹M›), smul_sub, smul_comm])) n (smul_mono_left ?_ h)))).choose_spec⟩, by simpa
     exact ind (by simpa [mem_span_iff_linearCombination] using!
       (restrictScalars_span S _ mk_surjective _).le <| hs ⟨·, ⟨⟩, rfl⟩)
     all_goals simp [*, ← span_singleton_pow, pow_right_mono, sup_pow_add_le_pow_sup_pow]
```

## `nsmulRange`

> The subgroup nX of an abelian group X, for a natural number n.

**Abbreviation**

Given parameter $n$, $X$, an instance of $\mathord{\text{AddCommGroup}}\left(X\right)$ is available, define $\mathord{\text{nsmulRange}}\left(n, X\right)$ as $\mathord{@}\mathord{\text{nsmulAddMonoidHom}}\left(X, \mathord{\text{\_}}, n\right).\mathord{\text{range}}$.

$$
\mathord{\text{nsmulRange}}\left(n, X\right) = \mathord{@}\mathord{\text{nsmulAddMonoidHom}}\left(X, \mathord{\text{\_}}, n\right).\mathord{\text{range}}
$$

**Lean declaration (line 81)**

```lean
abbrev nsmulRange n X [AddCommGroup X] := (@nsmulAddMonoidHom X _ n).range
```

## `nsmulRange.map_mem`

**Lemma**

For any parameter of type $X \mathbin{\text{→ₗ}_{S}} Y$ $f$, parameter $n$, $x$, if $x$ belongs to $\mathord{\text{nsmulRange}}\left(n, X\right)$, then $f\left(x\right)$ belongs to $\mathord{\text{nsmulRange}}\left(n, Y\right)$.

$$
\begin{gathered}
\forall\, f : X \mathbin{\text{→ₗ}_{S}} Y,\; n, x, \\
x \in \mathord{\text{nsmulRange}}\left(n, X\right)\;\Longrightarrow \\
f\left(x\right) \in \mathord{\text{nsmulRange}}\left(n, Y\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma nsmulRange.map_mem (f : X →ₗ[S] Y) {n x} : x ∈ nsmulRange n X →
  f x ∈ nsmulRange n Y
```

## `nsmulRange.mem_span_pow_smul_top_iff`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 88)**

```lean
lemma nsmulRange.mem_span_pow_smul_top_iff {p : ℕ} {k x} : x ∈ Ideal.span {(p : S)} ^ k • (⊤ :
  Submodule S X) ↔ x ∈ nsmulRange (p ^ k) X := by simp [Ideal.span_singleton_pow,
  Submodule.span_smul_eq, Submodule.mem_singleton_set_smul, ← Nat.cast_smul_eq_nsmul S, eq_comm]
```

## `free_finite_of_rank_le`

> Let S be complete for a maximal ideal (p, z), and M a (p, z)-adically separated module with
> p zero or injective on M, z injective on M/pM, and linearly independent families of bounded
> size. Then M is free of finite rank.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 97)**

```lean
lemma free_finite_of_rank_le {S M : Type} [CommRing S] [Nontrivial S] [AddCommGroup M] [Module S M]
    {I : Ideal S} {p z} (hI : I = .span {p, z}) [I.IsMaximal] [IsAdicComplete I S] (H : IsHausdorff
    I M) (hz : ∀ x y : M, z • x = p • y → ∃ w, x = p • w) (d : ℕ) (hd : Module.rank S M ≤ d)
    (hp : ∀ x : M, p • x = 0 → p = 0 ∨ x = 0 := by simp) : Module.Free S M ∧ Module.Finite S M :=
  let ⟨c, _⟩ := Lift.exists_adicBasis hI hz
  have li := linearIndependent_iff.2 (by simp_all [Finsupp.ext_iff, ← c.5])
  have := Cardinal.mk_lt_aleph0_iff.1 (by grw [li.cardinal_le_rank, hd]; simp)
  (fun e ↦ ⟨.of_equiv e, .equiv e⟩) (.ofBijective _ ⟨li, surjective_of_mkQ_comp_surjective c.4⟩)
```

## `coord_sub_mem_pow`

> For coordinates c on the S-module A, with vectors b_j and coordinate maps λ_i: if y − ∑ f_j
> b_j lies in I^n A for a finitely supported family f, then λ_i(y) − f_i lies in I^n for every
> i.

**Lemma**

For any parameter $n$, $y$, $f$, parameter $i$, assuming $y - \mathord{\text{linearCombination}}\left(S, \mathord{\text{c.b}}, f\right)$ belongs to $I^{n} \cdot \left(\top : \mathord{\text{Submodule}}\left(S, A\right)\right)$ (denoted by $h$), $\mathord{\text{c.coord}}\left(i, y\right) - f\left(i\right)$ belongs to $I^{n}$.

$$
\begin{gathered}
\forall\, n, y, f,\; h : y - \mathord{\text{linearCombination}}\left(S, \mathord{\text{c.b}}, f\right) \in I^{n} \cdot \left(\top : \mathord{\text{Submodule}}\left(S, A\right)\right),\; i, \\
\mathord{\text{c.coord}}\left(i, y\right) - f\left(i\right) \in I^{n}
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma coord_sub_mem_pow {n y f} (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A))
  i : c.coord i y - f i ∈ I ^ n
```

## `eventually_sub_sum_mem`

> For a topological basis (b_i) of A over S with coordinates λ_i, every y in A and n ≥ 0: for
> all sufficiently large finite sets F of indices, y − Σ_{i∈F} λ_i(y) b_i lies in I^n A.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 119)**

```lean
lemma eventually_sub_sum_mem y n : ∀ᶠ F in .atTop, y - ∑ i ∈ F,
  c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) :=
  Filter.mem_atTop_sets.2 (((map_surjective_of_mkQ_comp_surjective c.dense).comp (mk_surjective I _)
  (of I A y)).imp' (· n |>.1) fun f e F hF ↦ have hf := SModEq.sub_mem.1 congr($e.1 n).symm
  (sub_mem_iff_right _ hf).1 (by simp [linearCombination_apply_of_mem_supported _ hF, sum_mem,
      ← F.sum_sub_distrib, ← sub_smul, smul_mem_smul, c.coord_sub_mem_pow hf]))
```

## `mem_of_coord`

> If an S-submodule P of A contains I^n A and all terms λ_i(y) b_i, then it contains y.

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(S, A\right)$ $P$, parameter $n$, $y$, assuming $I^{n} \cdot \top$ is less than or equal to $P$ (denoted by $\mathord{\text{hP}}$) and For any parameter $i$, $\mathord{\text{c.coord}}\left(i, y\right) \cdot \mathord{\text{c.b}}\left(i\right)$ belongs to $P$ (denoted by $h$), $y$ belongs to $P$.

$$
\begin{gathered}
\forall\, P : \mathord{\text{Submodule}}\left(S, A\right),\; n, y,\; \mathord{\text{hP}} : I^{n} \cdot \top \le P,\; h : \forall\, i,\quad \mathord{\text{c.coord}}\left(i, y\right) \cdot \mathord{\text{c.b}}\left(i\right) \in P, \\
y \in P
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma mem_of_coord {P : Submodule S A} {n y} (hP : I ^ n • ⊤ ≤ P) (h : ∀ i,
  c.coord i y • c.b i ∈ P) : y ∈ P
```

## `eq_zero_of_coord`

**Lemma**

For any parameter $y$, assuming an instance of $\mathord{\text{IsHausdorff}}\left(I, A\right)$ is available and For any parameter $i$, $\mathord{\text{c.coord}}\left(i, y\right)$ equals $0$ (denoted by $h$), $y$ equals $0$.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHausdorff}}\left(I, A\right)\right],\; y,\; h : \forall\, i,\quad \mathord{\text{c.coord}}\left(i, y\right) = 0, \\
y = 0
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma eq_zero_of_coord [H : IsHausdorff I A] {y} (h : ∀ i, c.coord i y = 0) :
    y = 0
```

## `Amax`

> The period ring A (Colmez's A_max): the p-adic completion of A_inf[X]/(pX − ξ).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 142)**

```lean
def Amax := let A := AdjoinRoot (C p.cast * X - C xi); AdicCompletion (span {(p : A)}) A
deriving CommRing, Algebra Ainf, Algebra ℤ_[p], IsScalarTower ℤ_[p] Ainf
```

## `BPlus`

> The period ring B^+ = A[1/p], where A is `Amax`.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 146)**

```lean
def BPlus := Away (p : Amax) deriving CommRing, Algebra Ainf, Algebra ℤ_[p], Algebra Amax,
  IsScalarTower ℤ_[p] Ainf, IsScalarTower Ainf Amax, IsScalarTower ℤ_[p] Amax
```

## `Bcris`

> The period ring B = B^+[1/μ] (Colmez's B_max), over which crystalline representations are
> defined.

**Definition**

define $\mathord{\text{Bcris}}$ as $\mathord{\text{Away}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{BPlus}}, \mathord{\text{mu}}\right)\right)$.

$$
\mathord{\text{Bcris}} = \mathord{\text{Away}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{BPlus}}, \mathord{\text{mu}}\right)\right)
$$

**Lean declaration (line 151)**

```lean
def Bcris := Away (algebraMap _ BPlus mu)
```

## `BdRPlus`

> The ring B_dR^+, defined as the completion of B^+ with respect to the ideal generated by the
> image of ξ.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 155)**

```lean
def BdRPlus := AdicCompletion (span {algebraMap _ BPlus xi}) BPlus
```

## `Instance 2`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 162)**

```lean
instance [Algebra R Amax] : IsAdicComplete (span {(p : R)}) Amax :=
  isAdicComplete_over_base isAdicComplete
```

## `amaxImage`

> The image of the period ring A in B^+ = A[1/p], as an A_inf-subalgebra.

**Definition**

define $\mathord{\text{amaxImage}}$ as $\mathord{\text{toAlgHom}}\left(\mathord{\text{Ainf}}, \mathord{\text{Amax}}, \mathord{\text{BPlus}}\right).\mathord{\text{range}}$.

$$
\mathord{\text{amaxImage}} = \mathord{\text{toAlgHom}}\left(\mathord{\text{Ainf}}, \mathord{\text{Amax}}, \mathord{\text{BPlus}}\right).\mathord{\text{range}}
$$

**Lean declaration (line 166)**

```lean
def amaxImage := (toAlgHom Ainf Amax BPlus).range
```

## `Amax.X`

> The element X = ξ/p of the period ring A: the image of the variable of A_inf[X]/(pX − ξ).

**Definition**

define $\mathord{\text{Amax.X}}$ as $\mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{root}}\left(\mathord{\text{\_}}\right)\right)$ with values of type $\mathord{\text{Amax}}$.

$$
\mathord{\text{Amax.X}} = \mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{root}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 169)**

```lean
def Amax.X : Amax := .of _ _ (root _)
```

## `isLocalizationAway_p_bPlus`

**Typeclass instance**

provide an instance of $\mathord{\text{Away}}\left(\left(p : \mathord{\text{Amax}}\right), \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{Away}}\left(\left(p : \mathord{\text{Amax}}\right), \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 173)**

```lean
instance isLocalizationAway_p_bPlus : Away (p : Amax) BPlus
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Away}}\left(\left(\mathord{\text{mu}} : \mathord{\text{BPlus}}\right), \mathord{\text{Bcris}}\right)$.

$$
\mathord{\text{Away}}\left(\left(\mathord{\text{mu}} : \mathord{\text{BPlus}}\right), \mathord{\text{Bcris}}\right)
$$

**Lean declaration (line 175)**

```lean
instance : Away (mu : BPlus) Bcris
```

## `BPlus.isUnit_p`

**Lemma**

$\mathord{\text{IsUnit}}\left(\left(p : \mathord{\text{BPlus}}\right)\right)$ holds.

$$
\mathord{\text{IsUnit}}\left(\left(p : \mathord{\text{BPlus}}\right)\right)
$$

**Lean declaration (line 177)**

```lean
@[simp] lemma BPlus.isUnit_p : IsUnit (p : BPlus)
```

## `OC.toPadicIntAlgHom`

> For a commutative Z_p-algebra R and a ring homomorphism f: R → O_C, the composite of f with
> the inclusion O_C ⊂ C_p, as a Z_p-algebra homomorphism R → C_p.

This declaration is shown in the original Lean. Unsupported term $.

**Lean declaration (line 181)**

```lean
abbrev OC.toPadicIntAlgHom [Algebra ℤ_[p] R] (f : R →+* OC) : R →ₐ[ℤ_[p]] ℂ_[p] :=
  ⟨𝓞_ℂ_[p].subtype.comp f,
  (congr($((ringHom_ext_of_approx (⟨_, by simp, mem_span_singleton.1 <| ·.appr_spec ·⟩) :
  f.comp _ = .codRestrict _ _ (by simpa using! (norm_algebraMap' ..).trans_le ·.2))) · |>.1))⟩
```

## `p_mul_X`

**Lemma**

$p \cdot X$ equals $\mathord{\text{xi}}$.

$$
p \cdot X = \mathord{\text{xi}}
$$

**Lean declaration (line 186)**

```lean
@[simp ←] lemma p_mul_X : p * X = xi
```

## `Amax.p_mem_nonZeroDivisors`

> The prime p is not a zero divisor in the period ring A, so A is p-torsion free.

**Lemma**

$\uparrow p$ belongs to $\mathord{\text{Amax⁰}}$.

$$
\uparrow p \in \mathord{\text{Amax⁰}}
$$

**Lean declaration (line 189)**

```lean
lemma Amax.p_mem_nonZeroDivisors : ↑p ∈ Amax⁰
```

## `Amax.exists_lift`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 195)**

```lean
lemma Amax.exists_lift [IsAdicComplete (span {(p : R)}) R] (f : _ →+* R) x (h : f xi = p * x)
    : ∃ F : _ →+* R, (∀ a, F ↑a = f a) ∧ F X = x := ⟨(AdicCompletion.ofAlgEquiv
  (span {↑p})).symm.toRingHom.comp (adicMap (AdjoinRoot.lift f x (by aesop)) (by simp)), by
  and_intros <;> intros <;> erw [RingHom.comp_apply, adicMap_algebraMap] <;> simp⟩
```

## `Amax.p_pow_dvd_of_mem_pow`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 200)**

```lean
lemma Amax.p_pow_dvd_of_mem_pow {n a} (h : a ∈ span {↑p, xi} ^ n) : (p : Amax) ^ n ∣ a
    := mem_span_singleton.1 ((span_singleton_pow ..).le (le_comap_pow _ _
  (pow_right_mono (by simp [span_insert, mul_mem_right]) n h)))
```

## `Amax.exists_p_pow_dvd_sub_aeval`

**Lemma**

For any parameter $a$, $n$, There exists parameter of type $\mathord{\text{Ainf}}\left[X\right]$ $P$ such that $\mathord{\text{p.cast}}^{n}$ divides $a - \mathord{\text{aeval}}\left(X, P\right)$.

$$
\begin{gathered}
\forall\, a, n, \\
\exists\, P : \mathord{\text{Ainf}}\left[X\right],\quad \mathord{\text{p.cast}}^{n} \mid a - \mathord{\text{aeval}}\left(X, P\right)
\end{gathered}
$$

**Lean declaration (line 204)**

```lean
lemma Amax.exists_p_pow_dvd_sub_aeval a n : ∃ P : Ainf[X],
  p.cast ^ n ∣ a - aeval X P
```

## `Amax.exists_algebraMap_eq_p_pow_mul_sub`

**Lemma**

For any parameter $y$, $n$, There exists parameter $d$, $a$, $w$ such that $\left(a : \mathord{\text{Ainf}}\right)$ equals $p^{d} \cdot \left(y - p^{n} \cdot w : \mathord{\text{Amax}}\right)$.

$$
\begin{gathered}
\forall\, y, n, \\
\exists\, d, a, w,\quad \left(a : \mathord{\text{Ainf}}\right) = p^{d} \cdot \left(y - p^{n} \cdot w : \mathord{\text{Amax}}\right)
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma Amax.exists_algebraMap_eq_p_pow_mul_sub y n : ∃ d a w, (a : Ainf) =
  p ^ d * (y - p ^ n * w : Amax)
```

## `actAmax`

> Frobenius and `G_p` act on `A`.

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Amax}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Amax}}\right)
$$

**Lean declaration (line 215)**

```lean
instance actAmax : MulSemiringAction FrobGal Amax
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Ainf}}, \mathord{\text{Amax}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Ainf}}, \mathord{\text{Amax}}\right)
$$

**Lean declaration (line 221)**

```lean
instance : SMulDistribClass FrobGal Ainf Amax
```

## `actBPlus`

> Frobenius and `G_p` act on `B⁺`.

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 225)**

```lean
instance actBPlus : MulSemiringAction FrobGal BPlus
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Amax}}, \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Amax}}, \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 227)**

```lean
instance : SMulDistribClass FrobGal Amax BPlus
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Ainf}}, \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Ainf}}, \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 229)**

```lean
instance : SMulDistribClass FrobGal Ainf BPlus
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 231)**

```lean
instance : Algebra ℚ_[p] BPlus
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 234)**

```lean
instance : IsScalarTower ℤ_[p] ℚ_[p] BPlus
```

## `associated_p_frobEnd_xi`

> The image of φ(ξ) in the period ring A equals p up to a unit of A.

**Lemma**

$\mathord{\text{Associated}}\left(\left(p : \mathord{\text{Amax}}\right), \uparrow \mathord{\text{frobEnd}}\left(\mathord{\text{xi}}\right)\right)$ holds.

$$
\mathord{\text{Associated}}\left(\left(p : \mathord{\text{Amax}}\right), \uparrow \mathord{\text{frobEnd}}\left(\mathord{\text{xi}}\right)\right)
$$

**Lean declaration (line 237)**

```lean
lemma associated_p_frobEnd_xi : Associated (p : Amax) ↑(frobEnd xi)
```

## `isUnit_smul_of_dvd_mu`

> If a in A_inf divides μ, then for every m = (n, g) in ℕ × G_p the image of φ^n g(a) in B =
> B^+[1/μ] is a unit.

**Lemma**

For any parameter $a$, assuming $a$ divides $\mathord{\text{mu}}$ (denoted by $h$), $\mathord{\text{IsUnit}}\left(\left(\uparrow \left(m \cdot a\right) : \mathord{\text{Bcris}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a,\; h : a \mid \mathord{\text{mu}}, \\
\mathord{\text{IsUnit}}\left(\left(\uparrow \left(m \cdot a\right) : \mathord{\text{Bcris}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 246)**

```lean
lemma isUnit_smul_of_dvd_mu {a} (h : a ∣ mu) : IsUnit (↑(m • a) : Bcris)
```

## `actBcris`

> Frobenius and `G_p` act on `B`.

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Bcris}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{Bcris}}\right)
$$

**Lean declaration (line 253)**

```lean
instance actBcris : MulSemiringAction FrobGal Bcris
```

## `Instance 9`

**Typeclass instance**

Given an instance of $\mathord{\text{SMul}}\left(\mathord{\text{FrobGal}}, R\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(R, \mathord{\text{BPlus}}\right)$ is available, an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, R, \mathord{\text{BPlus}}\right)$ is available, provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, R, \mathord{\text{Bcris}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, R, \mathord{\text{Bcris}}\right)
$$

**Lean declaration (line 256)**

```lean
instance [SMul FrobGal R] [Algebra R BPlus] [SMulDistribClass FrobGal R BPlus] :
    SMulDistribClass FrobGal R Bcris
```

## `thetaAmax`

> The ring homomorphism from the period ring A to the integers of C_p that extends Fontaine's
> θ on A_inf and sends X = ξ/p to 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 261)**

```lean
def thetaAmax := (exists_lift theta 0 (by simp)).choose
```

## `thetaBPlus`

> The ring homomorphism θ: B^+ = A[1/p] → C_p extending `thetaAmax`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 264)**

```lean
def thetaBPlus : BPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  (liftAlgHom ↑p (f := OC.toPadicIntAlgHom thetaAmax) (by simp)).extendScalarsOfIsLocalization _ _⁰
```

## `thetaAmax_algebraMap`

> The map θ on the period ring A extends Fontaine's map: for a in A_inf, θ of the image of a
> in A equals θ(a) in the ring of integers of C_p.

**Lemma**

$\mathord{\text{thetaAmax}}\left(a\right)$ equals $\mathord{\text{theta}}\left(a\right)$.

$$
\mathord{\text{thetaAmax}}\left(a\right) = \mathord{\text{theta}}\left(a\right)
$$

**Lean declaration (line 269)**

```lean
@[simp] lemma thetaAmax_algebraMap : thetaAmax a = theta a
```

## `thetaBPlus_algebraMap_Amax`

> The map θ: B^+ → C_p extends θ on A: for a in the period ring A, θ of the image of a in B^+
> equals θ(a), viewed in C_p.

**Lemma**

For any parameter of type $\mathord{\text{Amax}}$ $a$, $\mathord{\text{thetaBPlus}}\left(a\right)$ equals $\mathord{\text{thetaAmax}}\left(a\right).1$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{Amax}}, \\
\mathord{\text{thetaBPlus}}\left(a\right) = \mathord{\text{thetaAmax}}\left(a\right).1
\end{gathered}
$$

**Lean declaration (line 273)**

```lean
@[simp] lemma thetaBPlus_algebraMap_Amax (a : Amax) : thetaBPlus a = (thetaAmax a).1
```

## `thetaBPlus_ainf`

**Lemma**

$\mathord{\text{thetaBPlus}}\left(a\right)$ equals $\mathord{\text{theta}}\left(a\right).1$.

$$
\mathord{\text{thetaBPlus}}\left(a\right) = \mathord{\text{theta}}\left(a\right).1
$$

**Lean declaration (line 275)**

```lean
@[simp] lemma thetaBPlus_ainf : thetaBPlus a = (theta a).1
```

## `thetaBPlus_surjective`

> The ring homomorphism θ: B^+ → C_p is surjective.

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{thetaBPlus}}\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{thetaBPlus}}\right)
$$

**Lean declaration (line 279)**

```lean
lemma thetaBPlus_surjective : Surjective thetaBPlus
```

## `exists_reduction_mod_p`

> There is a ring homomorphism from A to (A_inf/(p, ξ))[X] with kernel pA that sends P(ξ/p) to
> the reduction of P for every polynomial P over A_inf; so A/p = (A_inf/(p, ξ))[X].

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 289)**

```lean
lemma exists_reduction_mod_p : ∃ F : _ →+* _,
  (∀ P, F (aeval X P) = P.map (Ideal.Quotient.mk (span {↑p, xi}))) ∧ ∀ y, ↑p ∣ y ↔
  F y = 0 := have := by simpa [image_pair] using congr($(map_quotient_self (span {↑p, xi})).map C)
  (@exists_lift _ _ _ _ (by simpa [*] using {}) (algebraMap ..) .X (by aesop)).imp fun F H ↦
    (⟨·, (exists_p_pow_dvd_sub_aeval · 1 |>.rec fun P hP ↦ ⟨by simp_all [dvd_def], fun _ ↦ by
    obtain ⟨a, b, rfl⟩ := mem_span_pair.1 (by simpa [*, ext_iff, eq_zero_iff_mem,
      ← mem_map_C_iff, image_pair] using map_dvd F hP)
    simp_all [mul_left_comm, dvd_sub_left, dvd_add]⟩)⟩)
    (by simp [*, aeval_def, eval₂, sum, Polynomial.map])
```

## `p_pow_dvd_of_monic_mul`

**Lemma**

For any parameter of type $\mathord{\text{f.Monic}}$ $h$, parameter $y$, $m$, if $\mathord{\text{p.cast}}^{m}$ divides $\mathord{\text{aeval}}\left(X, f\right) \cdot y$, then $\mathord{\text{p.cast}}^{m}$ divides $y$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{f.Monic}},\; y, m, \\
\mathord{\text{p.cast}}^{m} \mid \mathord{\text{aeval}}\left(X, f\right) \cdot y\;\Longrightarrow \\
\mathord{\text{p.cast}}^{m} \mid y
\end{gathered}
$$

**Lean declaration (line 299)**

```lean
lemma p_pow_dvd_of_monic_mul (h : f.Monic) y m : p.cast ^ m ∣ aeval X f * y → p.cast ^ m ∣ y
```

## `exists_p_pow_mul_eq_add`

> Let ν in A_inf with ξ in the ideal (p, ν). For every n and every y in A there are a in A_inf
> and z in A with p^n y = a + ν^n z.

**Lemma**

For any parameter $\nu$, parameter $n$, parameter of type $\mathord{\text{Amax}}$ $y$, assuming There exists parameter $b$ such that $\nu$ divides $\mathord{\text{xi}} - p \cdot b$ (denoted by $h$), There exists parameter $a$, $z$ such that $p^{n} \cdot y$ equals $\left(a : \mathord{\text{Ainf}}\right) + \nu^{n} \cdot z$.

$$
\begin{gathered}
\forall\, \nu,\; h : \exists\, b,\quad \nu \mid \mathord{\text{xi}} - p \cdot b,\; n,\; y : \mathord{\text{Amax}}, \\
\exists\, a, z,\quad p^{n} \cdot y = \left(a : \mathord{\text{Ainf}}\right) + \nu^{n} \cdot z
\end{gathered}
$$

**Lean declaration (line 305)**

```lean
lemma exists_p_pow_mul_eq_add {ν} (h : ∃ b, ν ∣ xi - p * b) n (y : Amax) : ∃ a z, p ^ n * y =
  (a : Ainf) + ν ^ n * z
```

## `mem_span_pow_of_p_pow_dvd`

> If the image in A of an element a of A_inf is divisible by p^m, then a lies in the ideal (p,
> ξ)^m of A_inf.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 316)**

```lean
lemma mem_span_pow_of_p_pow_dvd {a : Ainf} {m} (h : (p : Amax) ^ m ∣ a) :
  a ∈ span {↑p, xi} ^ m := by
  induction m generalizing a; simp
  choose c k using theta_surjective.exists.1 (map_dvd thetaAmax h)
  cases (@theta_eq_zero_iff_xi_dvd p _ (a - p ^ ‹ℕ›.succ * c)).1 (by aesop)
  simp_all [pow_succ', mul_assoc, dvd_add_left, sub_eq_iff_eq_add,
    dvd_cancel_left_mem_nonZeroDivisors p_mem_nonZeroDivisors]
  aesop (add 1% Ideal.mul_mem_mul, simp (p_pow_dvd_of_monic_mul monic_X))
```

## Lean context

```lean
noncomputable section

section

attribute [-simp] sup_of_le_right sup_of_le_left

open Quot Ideal Submodule Finsupp AdicCompletion SModEq Function Module

variable {S F M} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M] {C}
  [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)

attribute [local simp] Ideal.span_insert pow_succ' mul_smul sup_smul mem_sup span_smul_eq

variable {X Y} {S : _} [AddCommGroup X] [AddCommGroup Y] [CommRing S] [Module S X] [Module S Y]

end

namespace Lift.AdicBasis

open Finsupp Submodule AdicCompletion

variable {S A} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S} (c : AdicBasis I A)

end Lift.AdicBasis

attribute [-simp] map_smul isUnit_map_iff map_eq_zero Nat.cast_eq_zero IsUnit.dvd mul_eq_zero

open Ideal Polynomial AdjoinRoot nonZeroDivisors Localization IsScalarTower algebraMap

variable {p} [ThePrime p] (m : FrobGal) (a : Ainf) {R S} [CommRing R] [CommRing S] [Algebra R S]

variable [Algebra R BPlus] [Algebra S BPlus] [IsScalarTower R S BPlus] in
deriving instance CommRing, Algebra R, IsScalarTower R S for @Bcris p _, @BdRPlus p _

attribute [instance 50] instAlgebraBcrisOfBPlus instAlgebraBdRPlusOfBPlus

open Amax IsLocalization Away Function MulSemiringAction Quotient Set

attribute [local simp] IsUnit.pow smul_xi_mem_span NeZero.ne IsUnit.map

namespace Amax

variable {p : _} [ThePrime p] {f : Ainf[X]}
```
