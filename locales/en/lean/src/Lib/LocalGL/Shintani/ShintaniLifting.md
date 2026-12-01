# Mathematical notes on `ShintaniLifting.lean`

Source file `src/Lib/LocalGL/Shintani/ShintaniLifting.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Known result: Shintani descent for GL_n(F_q), with the lift named. This file treats only prime
> degree, Green's characters with squarefree labels and characters of the determinant, and it gives no
> bijection. One character of the semidirect product with the Galois group restricts to the lift and
> is the character at the norm off it. Source: T. Shintani, J. Math. Soc. Japan 28 (1976) 396-414; A.
> Silberger and E.-W. Zink, J. Algebra 319 (2008) 4147-4176, Thm 5.1; for tensor induction,
> Gluck-Isaacs, Illinois J. Math. 27 (1983).
> 
> This file: Occurrence of a parabolically induced character detected on the parabolic (Frobenius
> reciprocity). Lifted Green character times Steinberg is induced from the base-changed torus.
> Shintani lifting in prime degree of Green's characters with squarefree labels.

## `sum_evalGL_prod_eq_zero_iff`

> Let F_a be characters concentrated in the size of block a, and A_gA_x v = A_{gx}v. Then Σ_g
> conj((∏F_a)(g))A_g v = 0 on GL_n(k) iff Σ_p conj(∏F_a(p_a))A_{py}v = 0 for all y, p running
> over the parabolic subgroup with diagonal blocks p_a.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 23)**

```lean
lemma sum_evalGL_prod_eq_zero_iff [LinearOrder ι] (b : n → ι) [Fintype ι] {F : ι → _} (hF : ∀ a,
  Lift ℕ (F a) (F a)) (A : GL n k → End ℂ V) {v} (h : ∀ g x, A g (A x v) = A (g * x) v) : ∑ᶠ g,
  star ((∏ a, (F a).rankPart (Fintype.card {i // b i = a})).evalGL g) • A g v = 0 ↔ ∀ y, ∑ᶠ p, star
  (∏ a, (F a).evalGL (blockHom b a p)) • A (p * y) v = 0 := by
  let L := Finsupp.lift _ ℂ _ (A · v) ∘ₗ (MonoidAlgebra.coeffLinearEquiv _).1
  let ρ := (Representation.leftRegular ..).quotient L.ker
    (A · |> L.ker_le_ker_comp |>.trans_eq (congrArg _ (by aesop) : _ = (L ∘ₗ _).ker))
  have := (isChar_of_mem_virtualChars (prod_mem fun a _ ↦ comp_mem_virtualChars (hF
    a).evalGL_mem_virtualChars (blockHom ..))).groupAlgElem_eq_zero_iff (ρ := ρ.domRestrict _).trans
    (classInner_evalGL_prod b F (mem_univ <| b ·) _ ρ.char_conj ▸ (isChar_of_mem_virtualChars
    (Lift.evalGL_mem_virtualChars (prod_hom_rel .one fun _ _ _ ↦
    .mul (.rankPart_of_descendsTo (hF ..))))).groupAlgElem_eq_zero_iff.symm)
  simp_all +zetaDelta [Submodule.linearMap_qext_iff, MonoidAlgebra.lhom_ext'_iff, Subtype.ext_iff,
    LinearMap.ext_ring_iff, ← L.quotKerEquivRange.map_eq_zero_iff, asAlgebraHom_eq_sum]
  use fun e y ↦ ((MulAut.conj y).sum_comp _).rec (by simpa [h, evalGL_conj] using congr(A y $e)),
    (by simpa using · 1)
```

## `evalGL_detChar`

**Lemma**

For any parameter $\chi$, parameter of type $\mathord{\text{GL}}\left(n, k\right)$ $g$, $\mathord{\text{detChar}}\left(\chi\right).\mathord{\text{evalGL}}\left(g\right)$ equals $\chi\left(\mathord{\text{g.1.det}}\right)$.

$$
\begin{gathered}
\forall\, \chi,\; g : \mathord{\text{GL}}\left(n, k\right), \\
\mathord{\text{detChar}}\left(\chi\right).\mathord{\text{evalGL}}\left(g\right) = \chi\left(\mathord{\text{g.1.det}}\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
@[simp] lemma evalGL_detChar χ (g : GL n k) : (detChar χ).evalGL g = χ g.1.det
```

## `exists_isChar_descendsTo_labelChar`

> Let P over k be an irreducible label of degree r = [L:k] with root x in K. Some character of
> GL_r(k') ⋊ Gal(k'/k) descends (`DescendsTo`) over k to C_θ·μ, θ = θ_x taken for |k|^r, and over
> k' to (−1)^r Ξ_P·μ; here μ is the inverse of 𝟙, products pointwise.

**Lemma**

For any parameter of type $\mathord{\text{Irreducible}}\left(P\right)$ $\mathord{\text{hP}}$, parameter of type $\mathord{\text{IsLabel}}\left(r, P\right)$ $\mathord{\text{hL}}$, assuming an instance of $\mathord{\text{Finite}}\left(L\right)$ is available and $\mathord{\text{aeval}}\left(x, P\right)$ equals $0$ (denoted by $\mathord{\text{hx}}$) and $\mathord{\text{finrank}}\left(k, L\right)$ equals $r$ (denoted by $\mathord{\text{hn}}$), There exists parameter of type $\mathord{\text{GalSemidirect}}\left(k, k', \mathord{\text{Fin}}\left(r\right)\right) \to \mathbb{C}$ $\Phi$ such that $\mathord{\text{IsChar}}\left(\Phi\right)$ holds and ($\mathord{\text{DescendsTo}}\left(\Phi, \mathord{\text{greenCuspidal}}\left(k, \mathord{\text{thetaChar}}\left(T, \mathord{\text{.card}}\left(k\right)^{r}, x\right)\right).\mathord{\text{mulMu}}\right)$ holds and $\mathord{\text{DescendsTo}}\left(\Phi, \left(-1 : \mathbb{C}\right)^{r} \cdot \mathord{\text{labelChar}}\left(T, \mathord{\text{P.map}}\left(\mathord{\text{algebraMap}}\left(k, k'\right)\right)\right).\mathord{\text{mulMu}}\right)$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(L\right)\right],\; \mathord{\text{hP}} : \mathord{\text{Irreducible}}\left(P\right),\; \mathord{\text{hL}} : \mathord{\text{IsLabel}}\left(r, P\right),\; \mathord{\text{hx}} : \mathord{\text{aeval}}\left(x, P\right) = 0,\; \mathord{\text{hn}} : \mathord{\text{finrank}}\left(k, L\right) = r, \\
\exists\, \Phi : \mathord{\text{GalSemidirect}}\left(k, k', \mathord{\text{Fin}}\left(r\right)\right) \to \mathbb{C},\quad \mathord{\text{IsChar}}\left(\Phi\right) \land \mathord{\text{DescendsTo}}\left(\Phi, \mathord{\text{greenCuspidal}}\left(k, \mathord{\text{thetaChar}}\left(T, \mathord{\text{.card}}\left(k\right)^{r}, x\right)\right).\mathord{\text{mulMu}}\right) \land \mathord{\text{DescendsTo}}\left(\Phi, \left(-1 : \mathbb{C}\right)^{r} \cdot \mathord{\text{labelChar}}\left(T, \mathord{\text{P.map}}\left(\mathord{\text{algebraMap}}\left(k, k'\right)\right)\right).\mathord{\text{mulMu}}\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma exists_isChar_descendsTo_labelChar [Finite L] (hP : Irreducible P) (hL : IsLabel r P) (hx :
  aeval x P = 0) (hn : finrank k L = r) : ∃ Φ : GalSemidirect k k' (Fin r) → ℂ, IsChar Φ ∧
  DescendsTo Φ (greenCuspidal k (thetaChar T (.card k ^ r) x)).mulMu ∧ DescendsTo
  Φ ((-1 : ℂ) ^ r • (labelChar T (P.map (algebraMap k k'))).mulMu)
```

## `labelChar_gal_map`

> Galois equivariance of Green's characters: for σ in Gal(k'/k), a label c over k' and g in
> GL_n(k'), Ξ_c(σ(g)) = Ξ_{σ(c)}(g).

**Lemma**

For any parameter of type $k'\left[X\right]$ $c$, parameter of type $\mathord{\text{IsLabel}}\left(r, c\right)$ $\mathord{\text{hc}}$, parameter of type $\mathord{\text{GL}}\left(n, k'\right)$ $g$, $\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{evalGL}}\left(\mathord{\text{g.map}}\left(\sigma\right)\right)$ equals $\mathord{\text{labelChar}}\left(T, \mathord{\text{c.map}}\left(\sigma\right)\right).\mathord{\text{evalGL}}\left(g\right)$.

$$
\begin{gathered}
\forall\, c : k'\left[X\right],\; \mathord{\text{hc}} : \mathord{\text{IsLabel}}\left(r, c\right),\; g : \mathord{\text{GL}}\left(n, k'\right), \\
\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{evalGL}}\left(\mathord{\text{g.map}}\left(\sigma\right)\right) = \mathord{\text{labelChar}}\left(T, \mathord{\text{c.map}}\left(\sigma\right)\right).\mathord{\text{evalGL}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma labelChar_gal_map {c : k'[X]} (hc : IsLabel r c) (g : GL n k') : (labelChar T c).evalGL (g.map
  σ) = (labelChar T (c.map σ)).evalGL g
```

## `lift_detChar`

> Let T be injective and χ, χ' multiplicative characters of k, k' with x_{χ'} = x_χ
> (`charName`). Then χ∘det and χ'∘det form a lift by true characters, in every rank.
> 
> Known result: Shintani descent for GL_n(F_q), with the lift named.

**Lemma**

For any parameter $\chi$, $\mathord{\text{χ'}}$, assuming $\mathord{\text{charName}}\left(T, \mathord{\text{χ'}}\right).1$ equals $\mathord{\text{algebraMap}}\left(k, k', \mathord{\text{charName}}\left(T, \chi\right).1\right)$ (denoted by $h$), $\mathord{\text{Lift}}\left(\mathbb{N}, \mathord{\text{detChar}}\left(\chi\right), \mathord{\text{detChar}}\left(\mathord{\text{χ'}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \chi, \mathord{\text{χ'}},\; h : \mathord{\text{charName}}\left(T, \mathord{\text{χ'}}\right).1 = \mathord{\text{algebraMap}}\left(k, k', \mathord{\text{charName}}\left(T, \chi\right).1\right), \\
\mathord{\text{Lift}}\left(\mathbb{N}, \mathord{\text{detChar}}\left(\chi\right), \mathord{\text{detChar}}\left(\mathord{\text{χ'}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma lift_detChar {χ χ'} (h : (charName T χ').1 = algebraMap k k' (charName T χ).1) : Lift ℕ
  (detChar χ) (detChar χ')
```

## `fixed_eq_range_iff_ne_one`

> For an extension L/k of fields of prime degree, the elements of L fixed by σ ∈ Gal(L/k) are
> exactly those of k if and only if σ ≠ 1.

**Lemma**

For any parameter of type $\mathord{\text{finrank}}\left(k, L\right).\mathord{\text{Prime}}$ $\mathord{\text{hp}}$, parameter of type $\mathord{\text{Gal}}\left(\frac{L}{k}\right)$ $\sigma$, $\mathord{\text{HasFixedField}}\left(k, \sigma\right)$ holds if and only if $\sigma$ does not equal $1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \mathord{\text{finrank}}\left(k, L\right).\mathord{\text{Prime}},\; \sigma : \mathord{\text{Gal}}\left(\frac{L}{k}\right), \\
\mathord{\text{HasFixedField}}\left(k, \sigma\right) \iff \sigma \ne 1
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma fixed_eq_range_iff_ne_one (hp : (finrank k L).Prime) {σ : Gal(L/k)} : HasFixedField k σ ↔ σ ≠
  1
```

## `DescendsTo.card_mul_classInner`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 159)**

```lean
lemma DescendsTo.card_mul_classInner (hp : (finrank k k').Prime) {F G : Hall k} {Φ Ψ : GalSemidirect
  k k' n → ℂ} (v : IsClassFunction Φ) (w : IsClassFunction Ψ) (l : DescendsTo Φ F) (m :
  DescendsTo Ψ G) : let N : ℂ := Nat.card Gal(k'/k); N * _root_.classInner Φ Ψ = _root_.classInner
    (Φ ∘ SemidirectProduct.inl) (Ψ ∘ SemidirectProduct.inl) + (N - 1) * rankInner (.card n)
    F G := have := (univ.erase 1).sum_congr rfl fun σ e ↦
    (fun s ↦ (exists_isRootChoice_GL s).choose_spec.1.classInner_eq_fibre_mean.2 (l _ s) (m σ s)
    (by tauto)) (by grind [fixed_eq_range_iff_ne_one])
  by simp_all [↓classInner_evalGL, _root_.classInner,
    Subgroup.index_ker, ↓SemidirectProduct.rightHom_surjective, Fintype.card_pos, ← mul_sum,
    ← finMean_sum, sub_eq_iff_eq_add', SemidirectProduct.rightHom_eq_right.trans rfl, field]
```

## `shintani_lift_labelChar`

> Shintani lifting: let k'/k be an extension of finite fields of prime degree, T injective and
> c a label over k. Then Ξ_c lifts by characters (`Lift` ℕ) to Ξ_c formed over k'.
> 
> Known result: Shintani descent for GL_n(F_q), with the lift named.

**Lemma**

For any parameter of type $\mathord{\text{finrank}}\left(k, k'\right).\mathord{\text{Prime}}$ $\mathord{\text{hp}}$, parameter $T$, parameter $c$, parameter of type $\mathord{\text{IsLabel}}\left(r, c\right)$ $\mathord{\text{hc}}$, assuming an instance of $\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)$ is available, $\mathord{\text{Lift}}\left(\mathbb{N}, \mathord{\text{labelChar}}\left(T, c\right), \mathord{\text{labelChar}}\left(T, \mathord{\text{c.map}}\left(\mathord{\text{algebraMap}}\left(k, k'\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \mathord{\text{finrank}}\left(k, k'\right).\mathord{\text{Prime}},\; T,\; \left[\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)\right],\; c,\; \mathord{\text{hc}} : \mathord{\text{IsLabel}}\left(r, c\right), \\
\mathord{\text{Lift}}\left(\mathbb{N}, \mathord{\text{labelChar}}\left(T, c\right), \mathord{\text{labelChar}}\left(T, \mathord{\text{c.map}}\left(\mathord{\text{algebraMap}}\left(k, k'\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
lemma shintani_lift_labelChar (hp : (finrank k k').Prime) T [IsFaithfulMulChar K T] {c} (hc :
  IsLabel r c) : Lift ℕ (labelChar T c) (labelChar T (c.map (algebraMap k k')))
```

## Lean context

```lean
open Algebra Algebra.TensorProduct IntermediateField _root_.Subalgebra _root_.TensorProduct
  ComplexConjugate Fin FiniteField Finset Fint Function Hall IsGalois Module Polynomial Units
  minpoly

variable {k n V ι} [Field k] [Finite k] [Fintype n] [AddCommGroup V] [Module ℂ V]

variable {k : Type*} {k'} {n : Type*} {K r} [Field k] [Field k'] [Algebra k k'] [Finite k]
  [Finite k'] [Fintype n] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] (T)
  [IsFaithfulMulChar K T] (σ : Gal(k'/k)) {L} [Field L] [Algebra k L] {P : k[X]} {x : K}

omit [Finite k] in

attribute [local simp ←] prod_pow_eq_pow_sum card_eq_pow_finrank finMean_const_mul
  trace_eq_sum_automorphisms in

attribute [local simp] AlgEquiv.eq_symm_apply exists_fin_succ forall_fin_succ
  coe_frobeniusAlgEquivOfAlgebraic coe_frobeniusAlgHom pow_card_pow rankInner mulMu skew funext_iff
  pow_add pow_mul in

variable (k') in

omit [IsScalarTower k k' K] in

omit [Finite k] in
```
