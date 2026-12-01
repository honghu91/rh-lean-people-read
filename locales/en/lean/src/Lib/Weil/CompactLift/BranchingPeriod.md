# Mathematical notes on `BranchingPeriod.lean`

Source file `src/Lib/Weil/CompactLift/BranchingPeriod.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta lift for a definite unitary pair as a class sum on algebraic modular forms (known
> result; see Lib.Weil.CompactLift.RallisFormula).
> 
> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
> result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Matrix of jets is an equivariant kernel for definite unitary theta lifts. Restriction
> period of algebraic forms as class sum through the unique branching map.

## `IsLiftWeight`

> The ranks satisfy |n| < |n′|, κ has no column of height strictly between them, and e_τ =
> eb_τ + κ_τ(|n|), with κ_τ(h) the number of columns of height h at τ.

**Definition of the proposition**

For any parameter $\Phi$, parameter $n$, $n'$, parameter $\kappa$, parameter of type $\Phi \to \mathbb{Z}$ $\mathord{\text{eb}}$, $e$, assuming $n$ is a finite type and $n'$ is a finite type, $\mathord{\text{FitsRanks}}\left(n, n', \kappa\right)$ holds and ($\mathord{\text{card}}\left(n\right)$ is less than $\mathord{\text{card}}\left(n'\right)$ and $e$ equals $\tau \mapsto \mathord{\text{eb}}\left(\tau\right) + \kappa\left(\tau, \mathord{\text{card}}\left(n\right)\right)$).

$$
\begin{gathered}
\forall\, \Phi,\; n, n',\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(n'\right)\right],\; \kappa,\; \mathord{\text{eb}}, e : \Phi \to \mathbb{Z}, \\
\mathord{\text{FitsRanks}}\left(n, n', \kappa\right) \land \mathord{\text{card}}\left(n\right) < \mathord{\text{card}}\left(n'\right) \land e = \left(\tau \mapsto \mathord{\text{eb}}\left(\tau\right) + \kappa\left(\tau, \mathord{\text{card}}\left(n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
def IsLiftWeight {Φ} n n' [Fintype n] [Fintype n'] κ (eb e : Φ → ℤ) :=
  FitsRanks n n' κ ∧ card n < card n' ∧ e = fun τ ↦ eb τ + κ τ (card n)
```

## `schurCoeffPoly`

> The bilinear map (A, ξ) ↦ Aᵀ S_κ(z) ξ, with values polynomials in the entries of the n′ × n
> matrices z_τ.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 30)**

```lean
def schurCoeffPoly := C ∘ A ⬝ᵥ schur κ (fun τ ↦ of fun b c ↦ X (τ, b, c)) *ᵥ C ∘ ξ
```

## `Space.heisFinPart`

> The finite Heisenberg operator `Space.finHeisOp` of x, restricted to the finite part 𝒲_f of
> 𝒮(V).

**Definition**

define $\mathord{\text{Space.heisFinPart}}$ as $\mathord{\text{.restrict}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{finHeisOp\_mem\_finitePart}}\left(x\right)\right)$ with values of type $\mathord{\text{Module.End}}\left(\mathbb{C}, \mathord{\text{V.finitePart}}\right)$.

$$
\mathord{\text{Space.heisFinPart}} = \mathord{\text{.restrict}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{finHeisOp\_mem\_finitePart}}\left(x\right)\right)
$$

**Lean declaration (line 34)**

```lean
@[simps! apply_coe] def Space.heisFinPart : Module.End ℂ V.finitePart := .restrict _ fun _ ↦
  finHeisOp_mem_finitePart x
```

## `pairWeilFinite`

> The representation of pairs (g, h) of finite adelic unitary elements on the finite part 𝒲_f
> of Hom(V,T), by restriction of `pairWeil` with characters a, b.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 39)**

```lean
@[simps! apply_apply_coe] def pairWeilFinite := MonoidHom.mk (N :=
  Module.End ℂ (V.hom T).finitePart) ⟨fun p ↦
  .restrict (pairWeil V T a b ((1, Prod.fst p), 1, p.2)) fun _ ↦ (finitePart _).smul_mem _ ∘ by
  rw [onHom_fin]; apply omega_mem_finitePart, by ext; simp⟩ (by intros; ext; simp [rep_apply_apply])
```

## `Kernel`

> An abstract theta kernel: a smooth representation ω of G × G' on data S and a linear map
> from S to Hom(V, V') equivariant for the rational points Γ × Γ'.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 47)**

```lean
structure Kernel (K : Subgroup (Gf E n)) S [AddCommGroup S] [Module ℂ S] where
  ω : Representation ℂ (Gf E n × Gf E n') S
  jetMatrix : S →ₗ[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] WeylIndex n' κ → ℂ
  equivariant γ δ Φ v : jetMatrix (ω (stdEmbFin γ, stdEmbFin δ) Φ) ((stdSpace ..).weightRep κ e γ
    v) = (stdSpace ..).weightRep κ ea δ (jetMatrix Φ v)
  isOpen_stab Φ : (rightStab (ω · Φ)).IsOpen
```

## `Kernel.ω_ω`

**Lemma**

For any parameter $p$, $q$, $\Phi$, $\mathord{\text{k.ω}}\left(p, \mathord{\text{k.ω}}\left(q, \Phi\right)\right)$ equals $\mathord{\text{k.ω}}\left(p \cdot q, \Phi\right)$.

$$
\begin{gathered}
\forall\, p, q, \Phi, \\
\mathord{\text{k.ω}}\left(p, \mathord{\text{k.ω}}\left(q, \Phi\right)\right) = \mathord{\text{k.ω}}\left(p \cdot q, \Phi\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
@[local simp] lemma Kernel.ω_ω p q Φ : k.ω p (k.ω q Φ) = k.ω (p * q) Φ
```

## `Kernel.integrand_mem_smoothInvariants`

> For a datum Φ, a smooth form φ and h in G', the integrand g ↦ jetMatrix(ω(g,h)Φ)(φ(g)) of the
> theta lift is left invariant under the rational points and has open stabiliser
> under right translation.

**Lemma**

For any parameter $\Phi$, parameter of type $\mathord{\text{AlgForm}}\left(n, \kappa, e\right)$ $\varphi$, parameter $h$, $g \mapsto \mathord{\text{k.jetMatrix}}\left(\mathord{\text{k.ω}}\left(\left(g, h\right), \Phi\right), \mathord{\text{φ.1}}\left(g\right)\right)$ belongs to $\mathord{\text{smoothInvariants}}\left(\mathord{\text{stdRatPoints}}\right)$.

$$
\begin{gathered}
\forall\, \Phi,\; \varphi : \mathord{\text{AlgForm}}\left(n, \kappa, e\right),\; h, \\
\left(g \mapsto \mathord{\text{k.jetMatrix}}\left(\mathord{\text{k.ω}}\left(\left(g, h\right), \Phi\right), \mathord{\text{φ.1}}\left(g\right)\right)\right) \in \mathord{\text{smoothInvariants}}\left(\mathord{\text{stdRatPoints}}\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
@[simp] lemma Kernel.integrand_mem_smoothInvariants Φ (φ : AlgForm n κ e) h : (fun g ↦
  k.jetMatrix (k.ω (g, h) Φ) (φ.1 g)) ∈ smoothInvariants stdRatPoints
```

## `Kernel.lift`

> The theta lift with datum Φ: φ goes to the smooth form h ↦ ∫ jetMatrix(ω(g,h)Φ)(φ(g)) dg over
> Γ\G, Γ the rational points, with vol K = 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 73)**

```lean
def Kernel.lift : S →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ ea := by
  apply LinearMap.mk₂ ℂ fun Φ φ ↦ ⟨fun h ↦ classIntegral stdRatPoints K fun g ↦
    k.jetMatrix (k.ω (g, h) Φ) (φ.1 g), (comap (.inr ..) (rightStab (k.ω · Φ))).isOpen_mono (fun _ ↦
    (by simp [← · ⟨_, ·⟩])) ((k.4 Φ).preimage (.prodMk_right 1)), fun γ h ↦ map_classIntegral
    (weightRep _ _ _ γ).toAddMonoidHom 1 (o := by simp [← k.3 1])⟩ <;> intros <;> ext :
    2 <;> simp [classIntegral_add, ← Pi.add_def] <;>
    exact map_classIntegral (DistribSMul.toAddMonoidHom _ _) 1
```

## `Kernel.lift_equivariant`

> Equivariance of the theta lift: the lift with datum ω(a,b)Φ of the right translate of φ by a
> is the right translate by b of the lift of φ with datum Φ.

**Lemma**

For any parameter $a$, $b$, $\Phi$, $\varphi$, $\mathord{\text{k.lift}}\left(\mathord{\text{k.ω}}\left(\left(a, b\right), \Phi\right), \mathord{\text{algFormRep}}\left(\kappa, e, a, \varphi\right)\right)$ equals $\mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, b, \mathord{\text{k.lift}}\left(\Phi, \varphi\right)\right)$.

$$
\begin{gathered}
\forall\, a, b, \Phi, \varphi, \\
\mathord{\text{k.lift}}\left(\mathord{\text{k.ω}}\left(\left(a, b\right), \Phi\right), \mathord{\text{algFormRep}}\left(\kappa, e, a, \varphi\right)\right) = \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, b, \mathord{\text{k.lift}}\left(\Phi, \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma Kernel.lift_equivariant a b Φ φ : k.lift (k.ω (a, b) Φ) (algFormRep κ e a φ) =
    algFormRep _ _ b (k.lift Φ φ)
```

## `coe_map_conj_inv_eq_transpose`

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{USign}}\left(n, \mathord{\text{\_}}, 1\right)$ $u$, $\mathord{\text{u.1}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{starRingEnd}}\left(\mathbb{C}\right)\right).1$ equals $\mathord{\text{uᵀ}}$.

$$
\begin{gathered}
\forall\, u : \mathord{@}\mathord{\text{USign}}\left(n, \mathord{\text{\_}}, 1\right), \\
\mathord{\text{u.1}}^{-1}.\mathord{\text{map}}\left(\mathord{\text{starRingEnd}}\left(\mathbb{C}\right)\right).1 = \mathord{\text{uᵀ}}
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma coe_map_conj_inv_eq_transpose (u : @USign n _ 1) : (u.1⁻¹.map (starRingEnd ℂ)).1 = uᵀ
```

## `dotProduct_schurJet_mulVec`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 91)**

```lean
lemma dotProduct_schurJet_mulVec F : A ⬝ᵥ schurJet κ F *ᵥ ξ = jet ℂ (schurCoeffPoly A ξ) F := by
  simp [schurCoeffPoly, schurJet, entrywise, C_mul', mul_comm]
```

## `map_schurJet`

**Lemma**

For any parameter $R$, $S$, parameter of type $\mathord{\text{WeylIndex}}\left(n', \kappa\right)$ $i'$, parameter of type $\mathord{\text{WeylIndex}}\left(n, \kappa\right)$ $i$, parameter of type $R \mathbin{\text{→+*}} S$ $\varphi$, parameter $F$, assuming $R$ is a commutative ring and $S$ is a commutative ring, $\varphi\left(\mathord{\text{schurJet}}\left(\kappa, F, i', i\right)\right)$ equals $\mathord{\text{schurJet}}\left(\kappa, \mathord{\text{F.map}}\left(\varphi\right), i', i\right)$.

$$
\begin{gathered}
\forall\, R, S,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; i' : \mathord{\text{WeylIndex}}\left(n', \kappa\right),\; i : \mathord{\text{WeylIndex}}\left(n, \kappa\right),\; \varphi : R \mathbin{\text{→+*}} S,\; F, \\
\varphi\left(\mathord{\text{schurJet}}\left(\kappa, F, i', i\right)\right) = \mathord{\text{schurJet}}\left(\kappa, \mathord{\text{F.map}}\left(\varphi\right), i', i\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma map_schurJet {R S} [CommRing R] [CommRing S] (i' : WeylIndex n' κ) (i : WeylIndex n κ) (φ :
  R →+* S) F :
  φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i
```

## `eval_schurCoeffPoly`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 102)**

```lean
lemma eval_schurCoeffPoly z (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
  eval z (schurCoeffPoly A ξ) = A ⬝ᵥ schur κ (fun τ ↦
  of (z ⟨τ, ·, ·⟩)) *ᵥ ξ := by simp [schurCoeffPoly, entrywise, map_schur hκ.1]
```

## `realPairWeil_schurCoeffPoly`

> For definite signs and κ satisfying `IsLiftWeight`, the real Weil representation of weights ea,
> eb at (x,y) sends the Fock vector of Aᵀ S_κ(z) ξ to that with A·conjWeylMatrix(y⁻¹) (twist ea) and
> conjWeylRep(x)ξ (twist eb + `schurDetExp`) in place of A, ξ.

**Lemma**

For any parameter $\mathord{\text{ea}}$, parameter $x$, $y$, parameter of type $\mathord{\text{WeylIndex}}\left(n', \kappa\right) \to \mathbb{C}$ $A$, parameter of type $\mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}$ $\xi$, $\mathord{\text{realPairWeil}}\left(\left(s := 1\right), \left(s' := 1\right), \mathord{\text{ea}}, \mathord{\text{eb}}, \left(x, y\right), \mathord{\text{schurCoeffPoly}}\left(A, \xi\right)\right)$ equals $\mathord{\text{schurCoeffPoly}}\left(A\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{conjWeylMatrix}}\left(\kappa, \mathord{\text{ea}}, y^{-1}\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \xi\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ea}},\; x, y,\; A : \mathord{\text{WeylIndex}}\left(n', \kappa\right) \to \mathbb{C},\; \xi : \mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}, \\
\mathord{\text{realPairWeil}}\left(\left(s := 1\right), \left(s' := 1\right), \mathord{\text{ea}}, \mathord{\text{eb}}, \left(x, y\right), \mathord{\text{schurCoeffPoly}}\left(A, \xi\right)\right) = \mathord{\text{schurCoeffPoly}}\left(A\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{conjWeylMatrix}}\left(\kappa, \mathord{\text{ea}}, y^{-1}\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \xi\right)\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma realPairWeil_schurCoeffPoly {ea} x y (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
  realPairWeil (s := 1) (s' := 1) ea eb (x, y)
  (schurCoeffPoly A ξ) = schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ e x ξ)
```

## `schurJet_jetSeries_eq_smul`

> Let κ satisfy `IsLiftWeight`. For f in 𝒮(Hom(I_n, I_n′)), the matrix of jets of the scaled
> Taylor series T_c f along the Schur matrix S_κ(z) is c^L times that of T_1 f, L the number of boxes
> of κ in columns of height below |n′|.

**Lemma**

$\mathord{\text{schurJet}}\left(\kappa, \mathord{\text{jetSeries}}\left(\mathord{\text{\_}}, c, f\right)\right)$ equals $c^{\mathord{\text{boxes}}\left(\kappa, \mathord{\text{card}}\left(n'\right)\right)} \cdot \mathord{\text{schurJet}}\left(\kappa, \mathord{\text{jetSeries}}\left(\mathord{\text{\_}}, 1, f\right)\right)$.

$$
\mathord{\text{schurJet}}\left(\kappa, \mathord{\text{jetSeries}}\left(\mathord{\text{\_}}, c, f\right)\right) = c^{\mathord{\text{boxes}}\left(\kappa, \mathord{\text{card}}\left(n'\right)\right)} \cdot \mathord{\text{schurJet}}\left(\kappa, \mathord{\text{jetSeries}}\left(\mathord{\text{\_}}, 1, f\right)\right)
$$

**Lean declaration (line 124)**

```lean
lemma schurJet_jetSeries_eq_smul : schurJet κ (jetSeries _ c f) =
  c ^ boxes κ (card n') • schurJet κ (jetSeries _ 1 f)
```

## `thetaKernel`

> The theta kernel of the definite pair I_n, I_{n′}: finite data 𝒲_f with action `pairWeilFinite`,
> each f giving the matrix of jets of T_c f along S_κ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 133)**

```lean
def thetaKernel {ψ ψ'} (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') K :=
  (⟨pairWeilFinite (stdSpace ..) (stdSpace ..) a b,
  toLin'.1 ∘ₗ schurJet κ ∘ₗ jetSeries _ c ∘ₗ (finitePart _).subtype, fun γ γ' f ↦ by simp [
  weightRep, conjWeylRep, ← dotProduct_eq_iff, @pairWeil_integrated_all E, embFin,
  schurJet_jetSeries_eq_smul hκ c, dotProduct_comm, dotProduct_mulVec, ↓dotProduct_schurJet_mulVec,
  realPairWeil_schurCoeffPoly hκ, -mulVec_mulVec, ← map_mul,
  ← by simpa using fun w ↦ pairWeil_of_mem_Gamma _ _ a b ⟨γ, rfl⟩ ⟨γ', rfl⟩ (integrated _ w f) 0],
  (exists_level_pairWeil a b ·.2 |>.elim fun K ⟨K', _⟩ ↦ isOpen_mono (by simp_all [LE.le, mem_prod,
  Subtype.ext_iff]) (K.prod K').2)⟩ : Kernel n n' κ e ea K _)
```

## `integral_algFormCoeff_blockEmb`

> Let V be standard and A satisfy `SpansBranchingMaps`. For t, c there is C such that, for smooth
> ψ, automorphic Φ(x,g) = L_g(x·c) and open K ≤ K₀, ∫ Φ(h) ψ_t(diag(h,u)) dh is C/[K₀:K] times
> the integral, for vol K = 1, of L_h(Aψ(diag(h,u))).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 151)**

```lean
lemma integral_algFormCoeff_blockEmb {κ e κ₀ e₀ s} (V : Space E ι'' s) [i : V.IsStd] {σ} hσ {A}
  (hA : SpansBranchingMaps (fun _ ↦ σ) e₀ e A) t c : let j := G.blockEmb (s₂ := 1) (e := σ) hσ; ∃ C,
    ∀ (ψ : AlgForm X κ e) Φ u (L : _ → _ →ₗ[ℂ] ℂ) K [IsLevel K], V.IsAutomorphic Φ → (∀ x g, Φ (x,
    g) = L g (conjWeylRep κ₀ e₀ x c)) → ∫ h, Φ h * algFormCoeff 1 t ψ (j (h, 1, u)) ∂V.quotMeasure =
    C / K.relIndex (Kf ..) * classIntegral (stdSpace ..).embFin.range K fun h ↦
    L h (A *ᵥ ψ.1 (j ((1, h), 1, u)).2) := by
  induction i; intro j
  have ⟨B, hB, hI⟩ := exists_intertwining_mean volume (conjWeylMatrix κ₀ e₀)
    ((conjWeylMatrix κ e).comp (.comp (.fst ..)
    (j.comp (.prod (.inl ..) 1)))) (t.smulRight c).toMatrix' (by simp [weylRep]; fun_prop)
  peel hA B fun g hg ↦ ⟨_, by simp [← Matrix.ext_iff, ← G.mat_fst, j, G.blockEmb,
    PolyRep.blockScalar, reindex_equiv σ]; simp, (hB fun w ↦ ⟨(g
    w).map (starRingEnd _), by simpa [U] using! congr($(hg w)ᵀᴴ)⟩).trans (by simp; congr; bound)⟩
  introv h0 hΦ H
  rw [integral_eq_classIntegral_of_isLevel
    (hΦ.map₂ (have ⟨a, r, K', l⟩ := (stdSpace ..).isAutomorphic_algFormCoeff ψ
    ⟨by fun_prop, fun γ h g ↦ .trans (by simp [← map_mul]) (r (j (γ, 1)) (by simpa [j])
      _), K'.comap ((U.block σ).comp (.inl ..)) (by fun_prop : Continuous (j ⟨⟨1, ·⟩, 1⟩ |>.2)),
      fun k hk g ↦ .trans (by erw [← (Prod.mk.inj j.map_one).1, ← j.map_mul _ (k, 1)]; simp)
      (l _ hk _)⟩) (· * ·)) h0, eq_comm, div_eq_inv_mul, mul_assoc, ← classIntegral_const_mul]
  congr!
  simpa [*, mul_comm] using! (hI (L _ ∘ₗ Matrix.toLin'.1.flip _)).symm
```

## Lean context

```lean
noncomputable section

open NumberField Matrix MvPolynomial Space Finset GeneralLinearGroup G Fintype Subgroup

variable {E n n'} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype n'] {s s'} {κ : InfinitePlace E → _} {eb e} (hκ : IsLiftWeight n n' κ eb e) (c)
  (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) (V : Space E n s) (T : Space E n' s') (a b :
  AutChar E) (z ea x y) (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

variable (n n' κ e) in

variable {a b ea K S} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S)

omit [WeilData E] in

omit [WeilData E] in

variable [IsLevel K]

omit [WeilData E] in

omit [WeilData E] in

include hκ

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

omit hκ

open MeasureTheory

variable {E ι'' X : Type} [Field E] [CMType E] [Fintype ι''] [Fintype X]
```
