# Mathematical notes on `RibetFirstOrder.lean`

Source file `src/New/Selmer/RibetFirstOrder.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
> New.Selmer.RibetElement).
> 
> This file: Fitting ideal of one character contains ∏X_j times a polynomial with bounded
> constant term. Abstract first-order Ribet lemma with congruent blocks, ties and Fitting ideal
> bound.

## `HasTriangleCost`

> For some L ⊆ G: members of Z zero on L have C·c(τ_j) = C·c(τ'_j), j ∈ I, once earlier
> τ-pairs, and earlier φ-pairs in I, agree; and the length of Z restricted to L plus that of S
> modulo C-torsion is ≤ b, for S ⊆ Z zero on L and all τ, with equal φ-pairs on I.

**Definition of the proposition**

For any parameter $B$, parameter of type $\mathord{\text{Submodule}}\left(O, G \to B\right)$ $Z$, parameter of type $\mathord{\text{\_}} \to G$ $\tau$, $\varphi$, parameter of type $\mathord{\text{Finset}}\left(J\right)$ $I$, parameter $C$, $b$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(B\right)$ is available and an instance of $\mathord{\text{Module}}\left(O, B\right)$ is available, There exists parameter $L$ such that (For any parameter $j$, if $j$ belongs to $I$, then For any parameter $c$, if $c$ belongs to $Z \sqcap \mathord{\text{.pi}}\left(L, \bot\right)$ and (For any parameter $i$, if $i$ is less than $j$, then $c\left(\tau\left(\left(i, \mathord{\text{true}}\right)\right)\right)$ equals $c\left(\tau\left(\left(i, \mathord{\text{false}}\right)\right)\right)$ and (if $i$ belongs to $I$, then $c\left(\varphi\left(\left(i, \mathord{\text{true}}\right)\right)\right)$ equals $c\left(\varphi\left(\left(i, \mathord{\text{false}}\right)\right)\right)$)), then $C \cdot c\left(\tau\left(\left(j, \mathord{\text{true}}\right)\right)\right)$ equals $C \cdot c\left(\tau\left(\left(j, \mathord{\text{false}}\right)\right)\right)$) and (For any parameter $S$, if $S$ is less than or equal to $Z \sqcap \mathord{\text{.pi}}\left(L, \bot\right)$ and (For any parameter $c$, if $c$ belongs to $S$, then (For any parameter $k$, $c\left(\tau\left(k\right)\right)$ equals $0$) and (For any parameter $j$, if $j$ belongs to $I$, then $c\left(\varphi\left(\left(j, \mathord{\text{true}}\right)\right)\right)$ equals $c\left(\varphi\left(\left(j, \mathord{\text{false}}\right)\right)\right)$)), then $\mathord{\text{relLength}}\left(Z, \mathord{\text{.pi}}\left(L, \bot\right)\right) + \mathord{\text{relLength}}\left(S, \mathord{\text{torsionBy}}\left(O, \mathord{\text{\_}}, C\right)\right)$ is less than or equal to $b$).

$$
\begin{gathered}
\forall\, B,\; \left[\mathord{\text{AddCommGroup}}\left(B\right)\right],\; \left[\mathord{\text{Module}}\left(O, B\right)\right],\; Z : \mathord{\text{Submodule}}\left(O, G \to B\right),\; \tau, \varphi : \mathord{\text{\_}} \to G,\; I : \mathord{\text{Finset}}\left(J\right),\; C, b, \\
\exists\, L,\quad \left(\forall\, j,\quad j \in I \Longrightarrow \left(\forall\, c,\quad c \in Z \sqcap \mathord{\text{.pi}}\left(L, \bot\right) \Longrightarrow \left(\forall\, i,\quad i < j \Longrightarrow c\left(\tau\left(\left(i, \mathord{\text{true}}\right)\right)\right) = c\left(\tau\left(\left(i, \mathord{\text{false}}\right)\right)\right) \land \left(i \in I \Longrightarrow c\left(\varphi\left(\left(i, \mathord{\text{true}}\right)\right)\right) = c\left(\varphi\left(\left(i, \mathord{\text{false}}\right)\right)\right)\right)\right) \Longrightarrow C \cdot c\left(\tau\left(\left(j, \mathord{\text{true}}\right)\right)\right) = C \cdot c\left(\tau\left(\left(j, \mathord{\text{false}}\right)\right)\right)\right)\right) \land \left(\forall\, S,\quad S \le Z \sqcap \mathord{\text{.pi}}\left(L, \bot\right) \Longrightarrow \left(\forall\, c,\quad c \in S \Longrightarrow \left(\forall\, k,\quad c\left(\tau\left(k\right)\right) = 0\right) \land \left(\forall\, j,\quad j \in I \Longrightarrow c\left(\varphi\left(\left(j, \mathord{\text{true}}\right)\right)\right) = c\left(\varphi\left(\left(j, \mathord{\text{false}}\right)\right)\right)\right)\right) \Longrightarrow \mathord{\text{relLength}}\left(Z, \mathord{\text{.pi}}\left(L, \bot\right)\right) + \mathord{\text{relLength}}\left(S, \mathord{\text{torsionBy}}\left(O, \mathord{\text{\_}}, C\right)\right) \le b\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
def HasTriangleCost {B} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B)) (τ φ : _ → G)
    (I : Finset J) C b := ∃ L, (∀ j ∈ I, ∀ c ∈ Z ⊓ .pi L ⊥, (∀ i < j, c (τ (i, true)) =
    c (τ (i, false)) ∧ (i ∈ I → c (φ (i, true)) = c (φ (i, false)))) → C • c (τ (j, true)) =
    C • c (τ (j, false))) ∧ ∀ S ≤ Z ⊓ .pi L ⊥, (∀ c ∈ S, (∀ k, c (τ k) = 0) ∧ ∀ j ∈ I,
    c (φ (j, true)) = c (φ (j, false))) → relLength Z (.pi L ⊥) + relLength S (torsionBy O _ C) ≤ b
```

## `exists_mem_fittingIdeal_block`

> Let N ⊆ O[X_J]^s contain pΦ(O^n), p ≠ 0, all Φ(z g) − e_g, all Φ(z τ_k) − X_jΦ(z φ_k) (k a
> copy of j), and X_iO[X_J]^s for i ∉ I below a member of I. Under `HasTriangleCost` for
> `formsMod`, some G∏_{j∈I}X_j lies in `fittingIdeal` N with v(G(0)) ≤ b + (|I| +
> |s|)v(C).

**Lemma**

For any parameter of type $G \to \mathord{\text{\_}}$ $z$, parameter $N$, $p$, $\tau$, $\varphi$, $C$, $I$, $b$, parameter of type $\mathord{\text{HasTriangleCost}}\left(\mathord{\text{formsMod}}\left(\Phi, z, N, p\right), \tau, \varphi, I, C, b\right)$ $h$, assuming an instance of $\mathord{\text{Finite}}\left(J\right)$ is available and $p$ does not equal $0$ (denoted by $\mathord{\text{hp}}$) and For any parameter $v$, $\Phi\left(p \cdot v\right)$ belongs to $N$ (denoted by $\mathord{\text{hN}}$) and For any parameter of type $s$ $g$, $\Phi\left(z\left(g\right)\right) - \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(g\right)$ belongs to $N$ (denoted by $\mathord{\text{hs}}$) and For any parameter $k$, $\Phi\left(z\left(\tau\left(k\right)\right)\right) - X\left(\left(R := O\right), \mathord{\text{k.1}}\right) \cdot \Phi\left(z\left(\varphi\left(k\right)\right)\right)$ belongs to $N$ (denoted by $\mathord{\text{hτ}}$) and For any parameter $j$, if $j$ belongs to $I$, then For any parameter $i$, if $i$ is less than $j$, then $i$ belongs to $I$ or (For any parameter $v$, $X\left(\left(R := O\right), i\right) \cdot v$ belongs to $N$) (denoted by $\mathord{\text{hI}}$), There exists parameter $G$ such that $\mathord{\text{addVal}}\left(O, \mathord{\text{constantCoeff}}\left(G\right)\right)$ is less than or equal to $b + \left(\#I + \#s\right) \cdot \mathord{\text{addVal}}\left(O, C\right)$ and $G \cdot \left(\prod_{j \in I} X\left(j\right)\right)$ belongs to $\mathord{\text{fittingIdeal}}\left(N\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(J\right)\right],\; z : G \to \mathord{\text{\_}},\; N, p, \tau, \varphi, C, I, b,\; \mathord{\text{hp}} : p \ne 0,\; h : \mathord{\text{HasTriangleCost}}\left(\mathord{\text{formsMod}}\left(\Phi, z, N, p\right), \tau, \varphi, I, C, b\right),\; \mathord{\text{hN}} : \forall\, v,\quad \Phi\left(p \cdot v\right) \in N,\; \mathord{\text{hs}} : \forall\, g : s,\quad \Phi\left(z\left(g\right)\right) - \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(g\right) \in N,\; \mathord{\text{hτ}} : \forall\, k,\quad \Phi\left(z\left(\tau\left(k\right)\right)\right) - X\left(\left(R := O\right), \mathord{\text{k.1}}\right) \cdot \Phi\left(z\left(\varphi\left(k\right)\right)\right) \in N,\; \mathord{\text{hI}} : \forall\, j,\quad j \in I \Longrightarrow \left(\forall\, i,\quad i < j \Longrightarrow i \in I \lor \left(\forall\, v,\quad X\left(\left(R := O\right), i\right) \cdot v \in N\right)\right), \\
\exists\, G,\quad \mathord{\text{addVal}}\left(O, \mathord{\text{constantCoeff}}\left(G\right)\right) \le b + \left(\#I + \#s\right) \cdot \mathord{\text{addVal}}\left(O, C\right) \land G \cdot \left(\prod_{j \in I} X\left(j\right)\right) \in \mathord{\text{fittingIdeal}}\left(N\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma exists_mem_fittingIdeal_block [Finite J] {z : G → _} {N p τ φ C I b} (hp : p ≠ 0) (h :
  HasTriangleCost (formsMod Φ z N p) τ φ I C b) (hN : ∀ v, Φ (p • v) ∈ N) (hs : ∀ g : s,
  Φ (z g) - (1 : Matrix ..) g ∈ N) (hτ : ∀ k, Φ (z (τ k)) - X (R := O) k.1 • Φ (z (φ k)) ∈ N) (hI :
  ∀ j ∈ I, ∀ i < j, i ∈ I ∨ ∀ v, X (R := O) i • v ∈ N) : ∃ G, addVal O (constantCoeff G) ≤
  b + (#I + #s) * addVal O C ∧ G * ∏ j ∈ I, X j ∈ fittingIdeal N
```

## `IsTraceIdeal`

> S contains the variables X_j and characteristic polynomial coefficients of u; 𝒥 contains the
> families p·tr u(g) and tr((u(τ_k) − 1)u(g)) − X_k·tr(((X − 1)ε_k)(u(φ_k))u(g)).

**Definition of the proposition**

For any parameter $A$, $K$, parameter of type $Y \to G \to \mathord{\text{Matrix}}\left(\sigma, \sigma, A\right)$ $u$, parameter of type $O$ $p$, parameter of type $K \to G$ $\tau$, $\varphi$, parameter of type $K \to J$ $k$, parameter of type $J \to O\left[X\right]$ $\varepsilon$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(O, A\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(A, L\right)$ is available, (For any parameter $j$, $\mathord{\text{\_}} \mapsto \mathord{\text{.X}}\left(j\right)$ belongs to $S$) and ((For any parameter $g$, $k$, $x \mapsto \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, u\left(x, g\right).\mathord{\text{charpoly.coeff}}\left(k\right)\right)\right)$ belongs to $S$) and (For any parameter $g$, $x \mapsto \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, p \cdot u\left(x, g\right).\mathord{\text{trace}}\right)\right)$ belongs to $\mathord{\text{𝒥}}$ and (For any parameter $i$, $x \mapsto \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, \left(\left(u\left(x, \tau\left(i\right)\right) - 1\right) \cdot u\left(x, g\right)\right).\mathord{\text{trace}}\right)\right) - \mathord{\text{.X}}\left(k\left(i\right)\right) \cdot \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, \left(\left(\left(\mathord{\text{.X}} - 1\right) \cdot \varepsilon\left(k\left(i\right)\right)\right).\mathord{\text{aeval}}\left(u\left(x, \varphi\left(i\right)\right)\right) \cdot u\left(x, g\right)\right).\mathord{\text{trace}}\right)\right)$ belongs to $\mathord{\text{𝒥}}$))).

$$
\begin{gathered}
\forall\, A, K,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{Algebra}}\left(O, A\right)\right],\; \left[\mathord{\text{Algebra}}\left(A, L\right)\right],\; u : Y \to G \to \mathord{\text{Matrix}}\left(\sigma, \sigma, A\right),\; p : O,\; \tau, \varphi : K \to G,\; k : K \to J,\; \varepsilon : J \to O\left[X\right], \\
\left(\forall\, j,\quad \left(\mathord{\text{\_}} \mapsto \mathord{\text{.X}}\left(j\right)\right) \in S\right) \land \left(\forall\, g, k,\quad \left(x \mapsto \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, u\left(x, g\right).\mathord{\text{charpoly.coeff}}\left(k\right)\right)\right)\right) \in S\right) \land \left(\forall\, g,\quad \left(x \mapsto \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, p \cdot u\left(x, g\right).\mathord{\text{trace}}\right)\right)\right) \in \mathord{\text{𝒥}} \land \left(\forall\, i,\quad \left(x \mapsto \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, \left(\left(u\left(x, \tau\left(i\right)\right) - 1\right) \cdot u\left(x, g\right)\right).\mathord{\text{trace}}\right)\right) - \mathord{\text{.X}}\left(k\left(i\right)\right) \cdot \mathord{\text{.C}}\left(\mathord{\text{algebraMap}}\left(A, L, \left(\left(\left(\mathord{\text{.X}} - 1\right) \cdot \varepsilon\left(k\left(i\right)\right)\right).\mathord{\text{aeval}}\left(u\left(x, \varphi\left(i\right)\right)\right) \cdot u\left(x, g\right)\right).\mathord{\text{trace}}\right)\right)\right) \in \mathord{\text{𝒥}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
def IsTraceIdeal {A K} [CommRing A] [Algebra O A] [Algebra A L] (u : Y → G → Matrix σ σ A) (p :
  O) (τ φ : K → G) (k : K → J) (ε : J → O[X]) := (∀ j, (fun _ ↦ .X j) ∈ S) ∧ (∀ g k,
  (fun x ↦ .C (algebraMap A L ((u x g).charpoly.coeff k))) ∈ S) ∧ ∀ g, (fun x ↦ .C (algebraMap A L
  (p • (u x g).trace))) ∈ 𝒥 ∧ ∀ i, (fun x ↦ .C (algebraMap A L ((u x (τ i) - 1) * u x g).trace) - .X
  (k i) * .C (algebraMap A L (((.X - 1) * ε (k i)).aeval (u x (φ i)) * u x g).trace)) ∈ 𝒥
```

## `IsRibetElement`

> Ribet's element: β lies in S and some f ∈ S has fβ ∈ 𝒥; on 𝓧, β vanishes and f has no
> monomial properly dividing ∏X_j, whose coefficient at π is c.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 75)**

```lean
def IsRibetElement [Fintype J] (β : Y → L) {𝓧 : Set Y} (π : 𝓧) c := (.C <| β ·) ∈ S ∧ ∃ f :
    S, f.1 * (.C <| β ·) ∈ 𝒥 ∧ (∀ x : 𝓧, β x = 0 ∧ ∀ d < ∑ j, .single j 1, (f.1 x).coeff d = 0) ∧
    (f.1 π).coeff (∑ j, .single j 1) = c
```

## `ribet_first_order`

> Ribet's lemma to first order: on 𝓧, u_x is a block plus characters ξ_e, ξ_0 = 1; β_x is the
> determinant of the combination `ribetNormaliser` of the u_x(g) − 1. Some f in S has fβ ∈ 𝒥; on 𝓧,
> β = 0 and f has no term properly dividing ∏X_j; that coefficient at π has valuation ≤ b₀ + Σ
> b_e + explicit losses.
> 
> Ribet's method with congruent blocks and tied auxiliary primes.

This declaration is shown in the original Lean. Unsupported symbol ↥.

**Lean declaration (line 91)**

```lean
lemma ribet_first_order [DVR O] [Fintype Y] [Fintype J] [LinearOrder J] {r : Type} [Fintype r] {t}
  [NeZero t] ϵ {𝓧 : Set Y} π (ρ : 𝓧 → G →* Matrix r r O) {ξ : Fin t → G →* O} (ξ₀ : ξ 0 = 1)
  (hu : ∀ (x : 𝓧) g, u x g = reindex ϵ ϵ (fromBlocks (ρ x g) 0 0 (diagonal (ξ · g)))) (hρ : span O
  (.range (ρ π)) = ⊤) {γ : 𝓧 → G} {y : 𝓧 → O} (h₀ : ∀ x, ρ x (γ x) = y x • 1) (hy : ∀ x, IsUnit
  (y x - 1)) (hγ : ∀ x e, ξ e (γ x) = 1) {p τ φ ε C p₀ n b₀} (hp : p ≠ 0) (h𝒥 : IsTraceIdeal 𝒥 (u ·)
  p τ φ Prod.fst ε) (hε : ∀ e k, p ∣ (ε k.1).eval (ξ e (φ k)) - 1) a (hC : ∀ e, ∏ k ∈ {e}ᶜ, (ξ e a -
  ξ k a) ∣ C) (ty : J →o _) (hp₀ : p₀ ≠ 0) {β : _ → _} (hβ : ∀ x, β x = algebraMap O L
  (Finsupp.linearCombination O (u x · - 1) (ribetNormaliser (γ π) a (y π) (p₀ * C) n)).det) (hlt :
  b₀ < addVal O p₀) (hb₀ : length O ↥(obeyingCocycles u (ρ π) p₀ ⊓ .pi (.range τ) ⊥ ⊓
  (LinearMap.proj (γ π)).ker) ≤ b₀) [Fintype W] {δ : W → G} {o : W → _} (hδ : ∀ v e,
  ξ e (δ v) = 1) (hH : ∀ v x, Polynomial.aeval (u x (δ v)) (o v * (.X - 1)) = 0) {s} {b : _ →
  _} (hb : ∀ e Z, (∀ c ∈ Z, c ∈ obeyingCocycles u ((scalar Unit).1.comp (ξ e)) p ∧
  (∀ v, c (δ v) = 0) ∧ ∀ m, (∀ g, c g = (ξ e g - 1) • m) → ∀ g, (ξ e a - 1) • c g = 0) →
  HasTriangleCost Z τ φ {j | ty j = e} C (b e) ∧ ∀ c ∈ Z, (∀ g ∈ s, c g = 0) → c = 0) : ∃ c,
  IsRibetElement 𝒥 β π (algebraMap O L c) ∧ addVal O c ≤ b₀ + (∑ e, b e + t * (∑ v, addVal O
  (Polynomial.eval 1 (o v)) + 2 * #s * addVal O C) + (Fintype.card J + 1) * addVal O C) := by
  let Λ := MvPolynomial J O
  let U := of Λ G
  let κ := Algebra.ofId O Λ
  let μ := κ.mapMatrix (m := σ)
  let χ x := (lift Λ ..) (μ.1.1.comp (u x))
  let ψ x := (lift Λ ..) (κ.mapMatrix.1.1.comp (ρ x))
  let η e := (lift Λ ..) (κ.1.1.comp (ξ e))
  have hη e g : η e (U g) = .C _ := lift_of ..
  obtain ⟨k, hk', hk⟩ := univ.induction_on (motive := (∃ k, (∀ e, η e k = 1) ∧ ∀ x ∈ ·, ψ x k = 0))
    ⟨1, by simp⟩ fun x _ _ ⟨k, h', h⟩ ↦ (hy x).exists_left_inv.elim fun z e ↦ ⟨k * z • (κ (y x)
    • 1 - U (γ x)), by simpa [h', hη, hγ, κ, Λ] using congr(κ $e), by
    simp +contextual [h]; simp +zetaDelta [h₀, smul_one_eq_diagonal]⟩
  choose q hq using fun e ↦ show ∃ q, ∀ k, η k q = ite (k = e) (.C C) 0 from (hC e).elim fun w h ↦
    ⟨w • Polynomial.aeval (U a) (Lagrange.nodal {e}ᶜ (κ <| ξ · a)), fun k ↦ by split <;> simp [κ, Λ,
    mul_comm, Lagrange.nodal, -aeval_eq_sum_range, ← aeval_algHom_apply, prod_eq_zero (i := k), *]⟩
  obtain ⟨⟨s₀, h₁⟩, _⟩ := ((fg_iff_compact _).1 .of_finite).exists_finset_of_le_iSup
    (fun g ↦ O ∙ (u · g - 1)) le_rfl, ϵ.symm.nonempty
  let x : W ⊕ s₀ ⊕ s → G := δ ⊕ᵥ ((↑) ⊕ᵥ (↑))
  let T := Fintype.linearCombination O fun i ↦ (u · (x i) - 1)
  choose z hz using by simpa using h₁.trans (c := T.range) (by
    simp [T]; exact (subset_span ⟨inr <| inl ⟨·, ·⟩, rfl⟩))
  let V := Fintype.linearCombination Λ[G] (U ∘ x - 1)
  let v {ι} := (LinearMap.toSpanSingleton O _ (U 1)).compLeft ι
  have hU y g : χ y (U g) = _ := lift_of ..
  have hv y m : χ y (V (v m)) = μ (T m y) := by simp [V, v, T, hU, Fintype.linearCombination]
  let ω := Finsupp.linearCombination O z (ribetNormaliser (γ π) a (y π) (p₀ * C) n)
  let N := Submodule.comap V (span _ {r | ∀ g, (fun x ↦ algebraMap _ _ (χ x r * χ x (U g)).trace) ∈
    𝒥} ⊔ .map (.mulRight _ (V (v ω))) (RingHom.ker (η 0)))
  have le r (h : ∀ x, χ x (V r) = 0) : r ∈ N := mem_sup_left (subset_span (by
    simp [h, ← Pi.zero_def]))
  have hg g h := le (v (z (g * h) - z g) - U g • v (z h)) (by simp [*, mul_sub])
  have hx i := le (v (z (x i)) - Pi.single i 1) (by simp [V, *])
  have hK θ (h : Finsupp.linearCombination O (fun g ↦ (u · g - 1)) θ = 0) :=
    le (v (Finsupp.linearCombination O z θ)) (by simp [↓hv, Function.comp_def, *])
  have tr A : .C (algebraMap O L A.trace) = algebraMap _ (MvPolynomial J L) (μ A).trace := by
    simp +zetaDelta [trace]
  have hτ k : v (z (τ k)) - (.X k.1 : Λ) • Polynomial.aeval (U (φ k)) (ε k.1) • v (z (φ k)) ∈ N :=
    mem_sup_left
    (subset_span fun g ↦ by simpa [*, Λ, mul_comm (Polynomial.X - _), sub_mul] using (h𝒥.2.2 g).2 k)
  have hω g : (U g - 1) • v ω ∈ N := mem_sup_right ⟨U g - 1, by simp [*]⟩
  have hW w : p • w ∈ N := mem_sup_left ((by simp : V w • p • U 1 = V (p • w)) ▸ smul_mem _ _
    (subset_span fun g ↦ by simpa [*, Λ] using (h𝒥.2.2 g).1))
  let ψ₀ := (MvPolynomial.aeval (S₁ := O) 0).mapMatrix.comp ((ψ π).restrictScalars O)
  have ψU g : ψ₀ (U g) = ρ π g := Matrix.ext (by simp +zetaDelta)
  obtain ⟨B₀, hB₀, e₀⟩ := exists_rows_addVal_det_le ψ₀ (ψ₀.toLinearMap.range_eq_top.1
    (eq_top_mono (by simp [span_le, ← ψU]) hρ)) N hp₀ hlt ((length_le_of_le_map
    (.funLeft _ _ x) _ le_rfl).trans hb₀) fun w H ↦ let l := Fintype.linearCombination O w
    ⟨l ∘ z, .imp (.imp_right (hy π).smul_eq_zero.1) _root_.funext (by
    simpa [show ∀ m, ∑ j, ψ₀ (v m j) • w j = l m by simp [v, l, Fintype.linearCombination],
      mul_smul, ← smul_sum, sub_smul, ψU, ω, ribetNormaliser, smul_sub, h₀,
      add_smul, ↓Set.forall_mem_range, show ∀ j a, ψ₀ ((.X j : Λ) • a) = 0 by simp [ψ₀,
      Matrix.map_smul'], show ∀ b : r → QuotSpan p₀, p₀ • b = 0 by simp [↓funext_iff,
      smul_quot_eq_zero_of_dvd], ← Finsupp.apply_linearCombination] using
      (⟨⟨⟨⟨(H _ <| hg · ·), (H _ <| hK · ·)⟩, (H _ <| hτ ·)⟩, H _ (sub_mem (hω (γ π)) (N.smul_mem
      (U (γ π) - 1) (hg (γ π) a)))⟩, (H _ <| hx ·)⟩ : (((_ ∧ _) ∧ _) ∧ _) ∧ _))⟩
  have R x a : χ x.1 a = reindex ϵ ϵ (fromBlocks (ψ x a) 0 0 (diagonal (η · a))) :=
    (Equiv.symm_apply_eq _).1 (by ext1 ⟨⟩ ⟨⟩ <;> simp +zetaDelta [hu, lift_apply,
    diagonal, apply_ite κ])
  have D (x : 𝓧) (M : type_of% B₀) :=
    (((Matrix.comp ..) (M.map (χ x))).det_submatrix_equiv_self
    (.trans (.symm (.prodSumDistrib ..)) (.prodCongr 1 ϵ))).symm.trans (by
    convert ((Matrix.comp ..) (M.map (ψ x))).det_fromBlocks_zero₂₁ 0 (blockDiagonal (M.map <| η ·))
    ext1 ⟨⟩ ⟨⟩ <;> simp [R, blockDiagonal, diagonal])
  let E e := .funLeft _ _ inr ∘ₗ (η e).toLinearMap.compLeft (W ⊕ s₀ ⊕ s)
  have B {e r} {A : _ →ₗ[_] r → _} {K} (l : (N.restrictScalars _).map (A ∘ₗ E e) ≤ K) :=
    hb e (formsMod ((A ∘ₗ E e).restrictScalars O ∘ₗ v) z K p) (fun _ ⟨Ψ, H, Q⟩ ↦ Q ▸
    have h m {w} k (q : ∀ x, η e _ = η e _) := @H m (l ⟨w, k, congr(A $(_root_.funext q))⟩)
    ⟨by simpa using! And.intro (fun g g' ↦ h (z (g * g') - z g - ξ e g • z g') (hg g g') (by
      simp [hη, Λ])) (H <| l ⟨_, hK · ·, rfl⟩), fun v ↦ h _ (hx (inl v)) (by simp [x]),
      fun m L g ↦ L g ▸ by_contra fun b ↦ by
    obtain ⟨w, W⟩ := (dvd_prod_of_mem (a := 0) _ (by simp; rintro rfl; simp [ξ₀] at b)).trans (hC e)
    have K : Ψ ω = _ := congr($(show Ψ ∘ₗ Finsupp.linearCombination O z =
      (Finsupp.linearCombination O (ξ e · - 1)).smulRight m by ext : 2; simpa using L _) _)
    simp [ribetNormaliser, *] at K; set r := Finsupp.linearCombination O (M := O) _ _
    refine IsLocalRing.nonunits_add (b <| ·.smul_eq_zero.1 ?_) (by
      simp [← addVal_eq_zero_iff, hlt.ne_zero]) ((sub_add_cancel _ (p₀ * (w * r))).substr (hy π))
    linear_combination (norm := module) (ξ e g - 1) • K - (Ψ.map_smul ..).symm.trans (h ((ξ e g - 1)
      • ω) (hω g) (by simp [hη, Λ]))⟩)
  choose m hm k₁ using fun e i ↦ (((N.restrictScalars _).map (.funLeft _ _ inl ∘ₗ E
    e)).sub_mem_iff_right (mem_of_forall_form_eq_zero hp (by exact ⟨_, hW <|
    v ·, by simp⟩) fun Ψ h ↦ congr($((B le_rfl).2 _ ⟨Ψ, h, rfl⟩ (h ⟨_, hx <| inr <|
    inr ⟨·, ·⟩, by ext; simp [E, x]⟩)) _))).1 ⟨_, hx (inr (inl i)), map_sub ..⟩
  simp [E, funext_iff] at k₁
  choose ν hn hn' using fun i ↦ univ.induction_on (motive := (∃ w ∈ N, ∀ e ∈ ·, ∀ j, η e (w (inr
    (inl j))) = ite (j = i) 1 0)) ⟨0, by simp⟩ fun e _ _ ⟨w, h, H⟩ ↦ ⟨_, add_mem h (N.sum_smul_mem
    (t := univ) (Pi.single i 1 - w ∘ inr ∘ inl) fun j _ ↦ hm e j), by simp +contextual [H, k₁]⟩
  let A e := vecMulLinear (fromRows (m₂ := s) (-(of (E e <| ν ·)).toCols₂) 1)
  let 𝔮 := restrictSupportIdeal O _ (isLowerSet_Iic (∑ j : J, .single j 1)).compl
  choose Γ hl hΓ using fun e ↦ exists_mem_fittingIdeal_block hp (@B e _ (A e)
    (_ ⊔ 𝔮.colon {∏ j with ty j < e, .X j} • ⊤) le_sup_left).1
    (mem_sup_left ⟨_, hW <| v ·, by simp⟩) (mem_sup_left ⟨_,
    hx <| inr <| inr ·, by ext1; simp [E, A, x, vecMul_eq_sum]⟩) (fun k ↦ (hε e k).elim fun d h ↦
    mem_sup_left ⟨_, add_mem (hτ k) (hW ((.X _ : Λ) • v (d • z (φ k)))), by
    erw [← (A e).map_smul, ← (A e).map_sub]; congrm A e fun _ ↦ ?_
    simp [E, hη, Λ, by simpa [κ, Λ] using congr(κ $h)]; ring⟩) fun j h i hi ↦
    ((mem_filter.1 h).2 ▸ ty.mono hi.le).eq_or_lt.imp (by simp) fun k _ ↦ mem_sup_right
    (smul_mem_smul (by simpa [MvPolynomial.X, ← monomial_sum_one, 𝔮, Finsupp.le_def,
      ← 𝔮.restrictScalars_mem O] using ⟨i, by simp [k, Finsupp.single_apply]⟩) trivial)
  choose d hd ζ hI h₃ using (mem_sup.1 <| fittingIdeal.sup_smul_top_le <| hΓ ·)
  let a := (∏ v, (o v).eval 1) * C ^ #s
  choose _ w z hw using (mem_span_set'.1 <| hd ·)
  choose B h e' using (z · · |>.2)
  choose w' h k' using h
  let M (i : ∀ _, _) := of ((fun v ↦
    Pi.single (inl v) (Polynomial.aeval (U (δ v)) (o v))) ⊕ᵥ (ν ⊕ᵥ (∑ e, q e • w' e (i e) ·)))
  have e j i : (of (η i <| M j · ·)).det = .C a * (B i (j i)).det := by
    rw [← fromBlocks_toBlocks (of _), (_ : toBlocks₁₂ _ = 0), det_fromBlocks_zero₁₂',
      ← IsDiag.diagonal_diag (A := toBlocks₁₁ _), ← fromBlocks_toBlocks (toBlocks₂₂ _), (_ :
      (toBlocks₂₂ _).toBlocks₁₁ = 1), det_fromBlocks_one₁₁', (_ : _ - _ = κ C • B i (j i))] <;> simp
      +contextual [IsDiag, Pairwise, a, κ, Λ, M, ← ext_iff, toBlocks₁₁, toBlocks₁₂,
      toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, hn', hη, hδ, hq, ← k', A, E, vecMul_eq_sum, eq_comm,
      mul_assoc, mul_add, sub_eq_neg_add]
  have hd' D := by simpa [𝔮, ← 𝔮.restrictScalars_mem O, mem_restrictSupport_iff, not_imp_not,
    mul_sub, h₃, sum_fiberwise, MvPolynomial.X, ← mul_assoc, ← monomial_sum_one,
    coeff_mul_monomial'] using 𝔮.mul_mem_left D ((sub_eq_of_eq_add' (prod_add_ordered univ d
    ζ)).symm.subst (sum_mem fun e _ ↦ 𝔮.mem_of_dvd (by simp [h₃, mul_dvd_mul_left,
    prod_fiberwise_eq_prod_filter, Dvd.dvd.mul_right]) (hI e ⟨_, rfl, rfl⟩)))
  have ⟨hS, P⟩ := exists_ribet_element_cramer χ (MvPolynomial.aeval (⟨_, h𝒥.1 ·⟩)).1 (by ext <;>
    simp [Λ]) (by simp +zetaDelta [Algebra.ofId, ↓charpoly_map, h𝒥.2.1]) 𝒥 (v ω) V (.C <| β ·)
    (by simp [hβ, hv, ω, μ, hz, Finsupp.linearCombination, det_apply', κ, Λ])
  choose f hf hf' using fun i ↦ P (k * (∏ e, w e (i e)) • q 0) (B₀ + k • (M i - B₀)) fun j ↦
    add_mem (hB₀ j) (N.smul_mem _ (sub_mem (j.rec (fun v ↦ le (Pi.single _ _) fun y ↦ by
    simpa [V, x, hU] using congr(μ $(hH v y))) (Sum.rec hn
      (N.sum_smul_mem _ fun e _ ↦ h e _ ·))) (hB₀ j)))
  have H (y : 𝓧) n hn : ((∑ i, f i).1 y).coeff n = _ := .trans (by
    simp [(hf · y fun m (k : _ = _) ↦ by simp +contextual [*]), ↓D, (det_classical _).symm.trans
      (det_blockDiagonal _), R, trace, e, ← hw, ← e', hq, Fintype.prod_sum, hk, hk', ← ϵ.sum_comp,
      Matrix.map, κ, Λ, ← MvPolynomial.coeff_map]
    ac_rfl) (congrArg (algebraMap O L) (hd' (((Matrix.comp ..)
    (B₀.map (ψ y))).det * κ (C * a ^ t)) n
      hn).symm)
  exact ⟨_, ⟨hS, _, by simp [sum_mul, sum_mem, hf'], fun y ↦ ⟨by simp +contextual [*,
    det_eq_zero_of_column_eq_zero (ϵ (inr 0)), ϵ.surjective.forall, Finsupp.linearCombination,
    diagonal], fun d h ↦ by simp [↓H y d h.le, h.not_ge]⟩, H π _ le_rfl⟩, by
    simp [← constantCoeff_eq]
    grw [addVal_prod, hl, ← e₀]
    simp +zetaDelta [det_apply', addVal_prod, ← sum_mul, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise]
    ring_nf; rfl⟩
```

## Lean context

```lean
open Submodule Finset IsDiscreteValuationRing fittingIdeal MvPolynomial

variable {O G J n : Type} [CommRing O] [DVR O] [LinearOrder J] [Fintype n] {s :
  Finset G} {Φ : (n → O) →ₗ[O] s → MvPolynomial J O}

open Module CompleteLattice Matrix MonoidAlgebra Polynomial Sum Matrix.Module

attribute [-simp] Subtype.forall map_eq_zero map_smul

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [Group G]
  (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

attribute [local instance] algebraMvPolynomial

attribute [local simp low] obeyingCocycles AlgHom.map_smul_of_tower mul_sum
  Finsupp.apply_linearCombination Finsupp.sum Matrix.sum_apply MvPolynomial.smul_eq_C_mul
  aeval_eq_sum_range eval_eq_sum_range Set.subset_def mem_obeying_cocycleRels sub_eq_iff_eq_add'
```
