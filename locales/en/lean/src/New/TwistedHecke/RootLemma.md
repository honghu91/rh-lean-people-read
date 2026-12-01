# Mathematical notes on `RootLemma.lean`

Source file `src/New/TwistedHecke/RootLemma.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> A term least in all frames obeys Frobenius inequalities. When a Levi group acts on polynomials
> in a circle of variable sets by Frobenius twists and inverse transposes in turn, a term least for
> valuation plus a suitable weight among all translates has exponents obeying linear inequalities
> (Stepanov's count of zeros against degree), which are used to bound the Hecke operator's divisors.
> Twisted Dickson forms on Frobenius twists of symmetric powers, weight inequalities via the Lang map
> and counts of zeros against degree are known. Related work: Ghate–Jana, Modular representations of
> GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips,
> 2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.
> 
> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss
> filtrations.

## `stepanov_count`

> Stepanov's count. Let W be local with q residue classes and ι: W → R a ring map. If a
> non-zero polynomial Φ over R is divisible by (X − ι(x))^E for every x in W, then Eq ≤ deg Φ.

**Lemma**

For any parameter of type $W \mathbin{\text{→+*}} R$ $\iota$, parameter $\Phi$, parameter $E$, assuming $\Phi$ does not equal $0$ (denoted by $\mathord{\text{h0}}$) and For any parameter $x$, $X^{E}$ divides $\mathord{\text{taylor}}\left(\iota\left(x\right), \Phi\right)$ (denoted by $h$), $E \cdot \mathord{\text{.card}}\left(\mathord{\text{ResidueField}}\left(W\right)\right)$ is less than or equal to $\mathord{\text{Φ.natDegree}}$.

$$
\begin{gathered}
\forall\, \iota : W \mathbin{\text{→+*}} R,\; \Phi,\; E,\; \mathord{\text{h0}} : \Phi \ne 0,\; h : \forall\, x,\quad X^{E} \mid \mathord{\text{taylor}}\left(\iota\left(x\right), \Phi\right), \\
E \cdot \mathord{\text{.card}}\left(\mathord{\text{ResidueField}}\left(W\right)\right) \le \mathord{\text{Φ.natDegree}}
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma stepanov_count (ι : W →+* R) {Φ} E (h0 : Φ ≠ 0) (h : ∀ x, X ^ E ∣ taylor (ι x) Φ) :
    E * .card (ResidueField W) ≤ Φ.natDegree
```

## `IsRealFiltration`

> A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
> real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 38)**

```lean
class IsRealFiltration extends SetLike.GradedMonoid F where antitone : Antitone F
```

## `adicFiltration`

> For a ring element w and real t, the additive subgroup of elements divisible by w to the
> power max(⌈t⌉,0).

This declaration is shown in the original Lean. Unsupported term ⌈.

**Lean declaration (line 44)**

```lean
@[simp] def adicFiltration := mk ⟨⟨{x | w ^ ⌈t⌉₊ ∣ x}, .add⟩, by simp⟩ .neg_right
```

## `Instance 1`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 46)**

```lean
instance : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem _ _ _ _ a b := by simp_all; grw [ceil_add_le, pow_add, a, b]
  antitone _ _ _ _ := .trans (by gcongr)
```

## `gaussFiltration`

> The Gauss filtration: for subgroups F_t of R and variable weights c, the additive group of
> polynomials whose coefficient at each x^α lies in F_{t − c·α}.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 53)**

```lean
def gaussFiltration := mk ⟨⟨{f : MvPolynomial σ R | ∀ α, f.coeff α ∈ F (t - weight c α)},
  by aesop⟩, by simp⟩ (by simp)
```

## `mem_adicFiltration_of_nonpos`

**Lemma**

For any parameter $x$, assuming if $x$ does not equal $0$, then $t$ is less than or equal to $0$ (denoted by $h$), $x$ belongs to $\mathord{\text{adicFiltration}}\left(w, t\right)$.

$$
\begin{gathered}
\forall\, x,\; h : x \ne 0 \to t \le 0, \\
x \in \mathord{\text{adicFiltration}}\left(w, t\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma mem_adicFiltration_of_nonpos {x} (h : x ≠ 0 → t ≤ 0) : x ∈ adicFiltration w t
```

## `monomial_mem_gaussFiltration`

**Lemma**

For any parameter $\alpha$, $x$, if $x$ belongs to $F\left(t - \mathord{\text{weight}}\left(c, \alpha\right)\right)$, then $\mathord{\text{monomial}}\left(\alpha, x\right)$ belongs to $\mathord{\text{gaussFiltration}}\left(F, c, t\right)$.

$$
\begin{gathered}
\forall\, \alpha, x, \\
x \in F\left(t - \mathord{\text{weight}}\left(c, \alpha\right)\right)\;\Longrightarrow \\
\mathord{\text{monomial}}\left(\alpha, x\right) \in \mathord{\text{gaussFiltration}}\left(F, c, t\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma monomial_mem_gaussFiltration {α x} : x ∈ F (t - weight c α) →
  monomial α x ∈ gaussFiltration F c t
```

## `Instance 2`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 64)**

```lean
instance [IsRealFiltration F] : IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [one_mem_graded])
  mul_mem _ _ f _ h h' _ := f.coeff_mul .. ▸ sum_mem fun (a, b) ↦ by
    simp; grind [mul_mem_graded (h a) (h' b)]
  antitone _ _ _ _ := (antitone (by grind) <| · ·)
```

## `aeval_sub_mem_of_gaussFiltration`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 70)**

```lean
lemma aeval_sub_mem_of_gaussFiltration G [IsRealFiltration G] {f} (h :
  f ∈ gaussFiltration F c t) (u : ∀ i, χ (X i) ∈ G (c i)) (ψ := χ) (v :
  ∀ i, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹) := by simp) (y : ∀ {t x}, x ∈ F t → algebraMap R A x ∈ G
  t := by intros; (repeat apply monomial_mem_gaussFiltration); simpa) : ψ f ∈ G t ∧
  ψ f - χ f ∈ G (t + 20⁻¹) := by
  induction' f using induction_on'' with _ α x f e _ _ _ p i I generalizing t
  simpa using y (h 0)
  simp_all [add_sub_add_comm, add_mem_cancel_left,
    monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 e] using h α)]
  have ⟨a, b⟩ := @I (t - c i) (by grind [weight_single, coeff_mul_X, h <| · + single i 1])
  grind [mul_mem_graded a (add_mem (u i) (antitone (by simp) (v i))),
    add_mem (mul_mem_graded b (u i)) (antitone (by grind) (mul_mem_graded a (v i)))]
```

## `TwistingData.root_lemma`

> Root lemma. Let a ≠ a', τ(a) = τ(a'), and c(u_s) − c(ū_s) ∈ [2/5, 8/5] for all s, with u_s, ū_s
> as in `TwistingData.excessWeight`. If all terms of all τ-Levi translates of f have w-order plus
> c-weight ≥ l + c·α and w^{l+1} ∤ f_α, then α has excess ≤ 0 at letter i.
> 
> A term least in all frames obeys Frobenius inequalities.

**Lemma**

For any parameter $i$, parameter $\tau$, $c$, parameter $f$, $\alpha$, natural number $l$, assuming $a$ does not equal $a'$ (denoted by $\mathord{\text{ha}}$) and For any parameter $g$, if $g$ belongs to $\mathord{\text{levi}}\left(W, \tau\right)$, then $\mathord{\text{T.polyAction}}\left(g^{-1}, f\right)$ belongs to $\mathord{\text{gaussFiltration}}\left(\mathord{\text{adicFiltration}}\left(\mathord{\text{T.w}}\right), c, l + \mathord{\text{weight}}\left(c, \alpha\right)\right)$ (denoted by $h$) and it is not the case that $\mathord{\text{T.w}}^{l + 1}$ divides $\mathord{\text{f.coeff}}\left(\alpha\right)$ (denoted by $\mathord{\text{h0}}$) and $\tau\left(a\right)$ equals $\tau\left(a'\right)$ (denoted by $\mathord{\text{hτ}}$) and For any parameter $s$, $c\left(\mathord{\text{T.rootVar}}\left(a, a', s\right)\right) - c\left(\mathord{\text{T.rootVar}}\left(a', a, s\right)\right)$ belongs to $\mathord{\text{Set.Icc}}\left(0.4, 1.6\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{weight}}\left(\mathord{\text{T.excessWeight}}\left(i, a, a'\right), \alpha\right)$ is less than or equal to $0$.

$$
\begin{gathered}
\forall\, i,\; \mathord{\text{ha}} : a \ne a',\; \tau, c,\; f, \alpha,\; l\in \mathbb{N},\; h : \forall\, g,\quad g \in \mathord{\text{levi}}\left(W, \tau\right) \Longrightarrow \mathord{\text{T.polyAction}}\left(g^{-1}, f\right) \in \mathord{\text{gaussFiltration}}\left(\mathord{\text{adicFiltration}}\left(\mathord{\text{T.w}}\right), c, l + \mathord{\text{weight}}\left(c, \alpha\right)\right),\; \mathord{\text{h0}} : \neg \mathord{\text{T.w}}^{l + 1} \mid \mathord{\text{f.coeff}}\left(\alpha\right),\; \mathord{\text{hτ}} : \tau\left(a\right) = \tau\left(a'\right),\; \mathord{\text{hc}} : \forall\, s,\quad c\left(\mathord{\text{T.rootVar}}\left(a, a', s\right)\right) - c\left(\mathord{\text{T.rootVar}}\left(a', a, s\right)\right) \in \mathord{\text{Set.Icc}}\left(0.4, 1.6\right), \\
\mathord{\text{weight}}\left(\mathord{\text{T.excessWeight}}\left(i, a, a'\right), \alpha\right) \le 0
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma TwistingData.root_lemma i (ha : a ≠ a') τ c {f α} (l : ℕ) (h : ∀ g ∈ levi W τ,
  T.polyAction g⁻¹ f ∈ gaussFiltration (adicFiltration T.w)
  c (l + weight c α)) (h0 : ¬T.w ^ (l + 1) ∣ f.coeff α) (hτ : τ a = τ a') (hc : ∀ s, c (T.rootVar a
  a' s) - c (T.rootVar a' a s) ∈ Set.Icc 0.4 1.6) : weight (T.excessWeight i a a') α ≤ 0
```

## Lean context

```lean
attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

variable {σ R A N k W} [CommRing R] [CommRing A] [Algebra R A] (F : ℝ → AddSubgroup R) (c : σ → ℝ)
  (w : R) (t : ℝ) (χ : MvPolynomial σ R →ₐ[R] A) [NeZero N] [CommRing W] [IsLocalRing W]
  (T : TwistingData N W R)

open Polynomial IsLocalRing Function in

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

variable {c t F w} {a a' : Fin k}
```
