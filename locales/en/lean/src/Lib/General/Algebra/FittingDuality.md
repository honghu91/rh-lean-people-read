# Mathematical notes on `FittingDuality.lean`

Source file `src/Lib/General/Algebra/FittingDuality.lean`

Declarations identified: 42.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Relative lengths, kernels and determinants over a DVR; functions cut by matrix relations.
> Elementary bounds for relative lengths of Z_p-submodules: additivity, torsion layers, generators.
> Fitting ideals: base change, one more relation, iterated along a triangular family. Duality over
> O/p; dividing by a finite-length submodule costs its length in Fitting ideals.

## `DVR`

> O is a discrete valuation ring (in particular a domain).

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 25)**

```lean
class DVR O [CommRing O] extends IsDomain O, IsDiscreteValuationRing O
```

## `QuotSpan`

> The quotient ring O/aO.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 28)**

```lean
abbrev QuotSpan (a : O) := O ⧸ span {a}
```

## `PadicIntegerRing`

> O is a discrete valuation ring of characteristic 0, finite and free over ℤ_ℓ, with finite
> quotients by nonzero ideals: the integer ring of a finite extension of ℚ_ℓ.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 32)**

```lean
class PadicIntegerRing O (ℓ : outParam ℕ) [Fact ℓ.Prime] [CommRing O] extends Algebra ℤ_[ℓ] O,
  DVR O, CharZero O, Free ℤ_[ℓ] O, Module.Finite ℤ_[ℓ] O, Ring.HasFiniteQuotients O
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{Ring.HasFiniteQuotients}}\left(O\right)$ is available, $a$ is nonzero, provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{QuotSpan}}\left(a\right)\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{QuotSpan}}\left(a\right)\right)
$$

**Lean declaration (line 35)**

```lean
instance [h : Ring.HasFiniteQuotients O] [NeZero a] : Finite (QuotSpan a)
```

## `relEval`

> For a finitely supported f from Γ to n × n matrices over O, the O-linear map c ↦ Σ_γ
> f(γ)c(γ) from functions Γ → B^n to B^n.

**Definition**

define $\mathord{\text{relEval}}$ as $\mathord{\text{bilinearCombination}}\left(\mathord{\text{Matrix}}\left(n, n, O\right), O, \left(\alpha := \Gamma\right), \left(M := n \to B\right).\mathord{\text{flip}}\right)$.

$$
\mathord{\text{relEval}} = \mathord{\text{bilinearCombination}}\left(\mathord{\text{Matrix}}\left(n, n, O\right), O, \left(\alpha := \Gamma\right), \left(M := n \to B\right).\mathord{\text{flip}}\right)
$$

**Lean declaration (line 39)**

```lean
@[simp] def relEval := bilinearCombination (Matrix n n O) O (α := Γ) (M := n → B).flip
```

## `obeying`

> The submodule of functions c: Γ → B^n obeying every relation f in R, that is Σ_γ f(γ)c(γ) = 0 in
> B^n.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 43)**

```lean
def obeying := ⨅ f ∈ R, (relEval B f).ker
```

## `mapRel`

> The matrix-valued finitely supported function obtained from f by applying the ring
> homomorphism e: O → O' to every matrix entry.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 47)**

```lean
def mapRel (f : Γ →₀ Matrix n n O) := f.mapRange e.mapMatrix (by simp)
```

## `relationsOn`

> The linear relations of Z: the finitely supported matrix-valued f on Γ with Σ_γ f(γ)z(γ) = 0
> in O^n for all z in Z.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 51)**

```lean
def relationsOn := {f : _ →₀ Matrix n n O | ∀ z ∈ Z, relEval O f z = 0}
```

## `relLength`

> The length of S/(S ∩ T) as an A-module, for submodules S, T of M.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 54)**

```lean
def relLength := length A (S ⧸ T.submoduleOf S)
```

## `relLength_ker`

**Lemma**

$\mathord{\text{relLength}}\left(S, \mathord{\text{f.ker}}\right)$ equals $\mathord{\text{length}}\left(A, \mathord{\text{S.map}}\left(f\right)\right)$.

$$
\mathord{\text{relLength}}\left(S, \mathord{\text{f.ker}}\right) = \mathord{\text{length}}\left(A, \mathord{\text{S.map}}\left(f\right)\right)
$$

**Lean declaration (line 56)**

```lean
lemma relLength_ker : relLength S f.ker = length A (S.map f)
```

## `relLength_eq_length_map_mkQ`

**Lemma**

$\mathord{\text{relLength}}\left(S, T\right)$ equals $\mathord{\text{length}}\left(A, \mathord{\text{S.map}}\left(\mathord{\text{T.mkQ}}\right)\right)$.

$$
\mathord{\text{relLength}}\left(S, T\right) = \mathord{\text{length}}\left(A, \mathord{\text{S.map}}\left(\mathord{\text{T.mkQ}}\right)\right)
$$

**Lean declaration (line 59)**

```lean
lemma relLength_eq_length_map_mkQ : relLength S T =
  length A (S.map T.mkQ)
```

## `relLength_comap`

**Lemma**

$\mathord{\text{relLength}}\left(S, \mathord{\text{comap}}\left(f, T'\right)\right)$ equals $\mathord{\text{relLength}}\left(\mathord{\text{S.map}}\left(f\right), T'\right)$.

$$
\mathord{\text{relLength}}\left(S, \mathord{\text{comap}}\left(f, T'\right)\right) = \mathord{\text{relLength}}\left(\mathord{\text{S.map}}\left(f\right), T'\right)
$$

**Lean declaration (line 62)**

```lean
lemma relLength_comap : relLength S (comap f T') = relLength (S.map f) T'
```

## `relLength_iInf_le`

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 65)**

```lean
lemma relLength_iInf_le (T : m → _) : relLength S (⨅ i, T i) ≤ ∑ i, relLength S (T i) :=
  (length_le_of_injective _ (ker_eq_bot.1 (ker_liftQ_eq_bot' _ (pi fun _ ↦ mkQ _) (by
    simp! [ker_pi, submoduleOf])))).trans_eq (length_pi_of_fintype ..)
```

## `relLength_add_length_inf`

This declaration is shown in the original Lean. Unsupported symbol ↥.

**Lean declaration (line 69)**

```lean
lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  erw [add_comm, ← length_eq_add_of_exact _ _ (inclusion_injective inf_le_left) (mkQ_surjective _)]
  simp! [exact_iff, range_inclusion, submoduleOf]
```

## `relLength_bot`

**Lemma**

$\mathord{\text{relLength}}\left(S, \bot\right)$ equals $\mathord{\text{length}}\left(A, S\right)$.

$$
\mathord{\text{relLength}}\left(S, \bot\right) = \mathord{\text{length}}\left(A, S\right)
$$

**Lean declaration (line 73)**

```lean
@[simp] lemma relLength_bot : relLength S ⊥ = length A S
```

## `smul_quot_eq_zero_of_dvd`

**Lemma**

if $a$ divides $p$, then For any parameter of type $\mathord{\text{QuotSpan}}\left(a\right)$ $b$, $p \cdot b$ equals $0$.

$$
\begin{gathered}
a \mid p\;\Longrightarrow \\
\forall\, b : \mathord{\text{QuotSpan}}\left(a\right), \\
p \cdot b = 0
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma smul_quot_eq_zero_of_dvd : a ∣ p → ∀ b : QuotSpan a,
  p • b = 0
```

## `nsmul_quot_eq_zero`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 81)**

```lean
lemma nsmul_quot_eq_zero {ℓ M : ℕ} (h : a ∣ ℓ ^ M := by rfl) : ∀ x : QuotSpan a, ℓ ^ M • x = 0 :=
  mod_cast smul_quot_eq_zero_of_dvd h
```

## `mem_obeying`

**Lemma**

$c$ belongs to $\mathord{\text{obeying}}\left(R, B\right)$ if and only if (For any parameter $f$, if $f$ belongs to $R$, then $\mathord{\text{relEval}}\left(B, f, c\right)$ equals $0$).

$$
c \in \mathord{\text{obeying}}\left(R, B\right) \iff \left(\forall\, f,\quad f \in R \Longrightarrow \mathord{\text{relEval}}\left(B, f, c\right) = 0\right)
$$

**Lean declaration (line 84)**

```lean
lemma mem_obeying : c ∈ obeying R B ↔ ∀ f ∈ R, relEval B f c = 0
```

## `comp_mem_obeying_iff`

**Lemma**

$\left(\varphi \mathbin{<\!|} c\left(\mathord{\cdot}, \mathord{\cdot}\right)\right)$ belongs to $\mathord{\text{obeying}}\left(R, B'\right)$ if and only if (For any parameter $f$, if $f$ belongs to $R$, then For any parameter $i$, $\varphi\left(\mathord{\text{relEval}}\left(B, f, c, i\right)\right)$ equals $0$).

$$
\left(\varphi \mathbin{<\!|} c\left(\mathord{\cdot}, \mathord{\cdot}\right)\right) \in \mathord{\text{obeying}}\left(R, B'\right) \iff \left(\forall\, f,\quad f \in R \Longrightarrow \left(\forall\, i,\quad \varphi\left(\mathord{\text{relEval}}\left(B, f, c, i\right)\right) = 0\right)\right)
$$

**Lean declaration (line 86)**

```lean
lemma comp_mem_obeying_iff : (φ <| c · ·) ∈ obeying R B' ↔ ∀ f ∈ R, ∀ i,
  φ (relEval B f c i) = 0
```

## `comp_mem_obeying`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 89)**

```lean
lemma comp_mem_obeying z : z ∈ Z → ((span {a}).mkQ <| z · ·) ∈ obeying (relationsOn Z) _ := by
  simp_all [relationsOn, ↓comp_mem_obeying_iff]
```

## `cocycleRels`

> The set of matrix-valued relations, one for each pair (g, h), expressing the cocycle
> identity c(gh) = c(g) + ρ(g)c(h).

**Definition**

Given an instance of $\mathord{\text{Mul}}\left(\Gamma\right)$ is available, parameter of type $\Gamma \to \mathord{\text{Matrix}}\left(n, n, O\right)$ $\rho$, define $\mathord{\text{cocycleRels}}\left(\rho\right)$ as $\left\{ f \;\middle|\; \exists\, g, h,\quad f = \mathord{\text{.single}}\left(g \cdot h, 1\right) - \mathord{\text{.single}}\left(g, 1\right) - \mathord{\text{Finsupp.single}}\left(h, \rho\left(g\right)\right) \right\}$.

$$
\mathord{\text{cocycleRels}}\left(\rho\right) = \left\{ f \;\middle|\; \exists\, g, h,\quad f = \mathord{\text{.single}}\left(g \cdot h, 1\right) - \mathord{\text{.single}}\left(g, 1\right) - \mathord{\text{Finsupp.single}}\left(h, \rho\left(g\right)\right) \right\}
$$

**Lean declaration (line 94)**

```lean
def cocycleRels [Mul Γ] (ρ : Γ → Matrix n n O) :=
  {f | ∃ g h, f = .single (g * h) 1 - .single g 1 - Finsupp.single h (ρ g)}
```

## `mem_obeying_cocycleRels`

**Lemma**

For any parameter of type $\Gamma \to \mathord{\text{Matrix}}\left(n, n, O\right)$ $\rho$, assuming an instance of $\mathord{\text{Mul}}\left(\Gamma\right)$ is available, $c$ belongs to $\mathord{\text{obeying}}\left(\mathord{\text{cocycleRels}}\left(\rho\right), B\right)$ if and only if (For any parameter $g$, $h$, $c\left(g \cdot h\right)$ equals $c\left(g\right) + \rho\left(g\right) \cdot c\left(h\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Mul}}\left(\Gamma\right)\right],\; \rho : \Gamma \to \mathord{\text{Matrix}}\left(n, n, O\right), \\
c \in \mathord{\text{obeying}}\left(\mathord{\text{cocycleRels}}\left(\rho\right), B\right) \iff \left(\forall\, g, h,\quad c\left(g \cdot h\right) = c\left(g\right) + \rho\left(g\right) \cdot c\left(h\right)\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma mem_obeying_cocycleRels [Mul Γ] {ρ : Γ → Matrix n n O} : c ∈ obeying (cocycleRels ρ) B ↔ ∀ g
  h, c (g * h) = c g + ρ g • c h
```

## `relLength_le_of_inj`

**Lemma**

assuming For any parameter $x$, if $x$ belongs to $S$, then $f\left(x\right)$ belongs to $S'$ (denoted by $h$) and For any parameter $x$, if $x$ belongs to $S$ and $f\left(x\right)$ belongs to $T'$, then $x$ belongs to $T$ (denoted by $h'$), $\mathord{\text{relLength}}\left(S, T\right)$ is less than or equal to $\mathord{\text{relLength}}\left(S', T'\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, x,\quad x \in S \Longrightarrow f\left(x\right) \in S',\; h' : \forall\, x,\quad x \in S \Longrightarrow f\left(x\right) \in T' \Longrightarrow x \in T, \\
\mathord{\text{relLength}}\left(S, T\right) \le \mathord{\text{relLength}}\left(S', T'\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma relLength_le_of_inj (h : ∀ x ∈ S, f x ∈ S') (h' : ∀ x ∈ S, f x ∈ T' → x ∈ T) : relLength S T ≤
    relLength S' T'
```

## `relLength_mono`

**Lemma**

For any parameter $S'$, $T'$, if $S$ is less than or equal to $S'$ and $T'$ is less than or equal to $T$, then $\mathord{\text{relLength}}\left(S, T\right)$ is less than or equal to $\mathord{\text{relLength}}\left(S', T'\right)$.

$$
\begin{gathered}
\forall\, S', T', \\
S \le S'\;\Longrightarrow \\
T' \le T\;\Longrightarrow \\
\mathord{\text{relLength}}\left(S, T\right) \le \mathord{\text{relLength}}\left(S', T'\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma relLength_mono {S' T'} : S ≤ S' → T' ≤ T → relLength S T ≤ relLength S' T'
```

## `relLength_eq_zero`

**Lemma**

$\mathord{\text{relLength}}\left(S, T\right)$ equals $0$ if and only if $S$ is less than or equal to $T$.

$$
\mathord{\text{relLength}}\left(S, T\right) = 0 \iff S \le T
$$

**Lean declaration (line 107)**

```lean
@[simp] lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T
```

## `length_mono`

**Lemma**

if $S$ is less than or equal to $T$, then $\mathord{\text{length}}\left(A, S\right)$ is less than or equal to $\mathord{\text{length}}\left(A, T\right)$.

$$
\begin{gathered}
S \le T\;\Longrightarrow \\
\mathord{\text{length}}\left(A, S\right) \le \mathord{\text{length}}\left(A, T\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma length_mono : S ≤ T → length A S ≤ length A T
```

## `length_le_of_le_map`

**Lemma**

For any parameter $S$, assuming $T'$ is less than or equal to $\mathord{\text{.map}}\left(f, S\right)$ (denoted by $h$), $\mathord{\text{length}}\left(A, T'\right)$ is less than or equal to $\mathord{\text{length}}\left(A, S\right)$.

$$
\begin{gathered}
\forall\, S,\; h : T' \le \mathord{\text{.map}}\left(f, S\right), \\
\mathord{\text{length}}\left(A, T'\right) \le \mathord{\text{length}}\left(A, S\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma length_le_of_le_map S (h : T' ≤ .map f S) : length A T' ≤ length A S
```

## `length_obeying_relationsOn_le`

> For a discrete valuation ring O and a finitely generated module Z of functions Γ → O^n, n ≥
> 1, the functions Γ → B^n obeying all relations of Z have length at most rank Z · length B.

**Lemma**

For any parameter of type $\mathord{\text{Module.Finite}}\left(O, Z\right)$ $h$, parameter of type $n$ $i$, $\mathord{\text{length}}\left(O, \mathord{\text{obeying}}\left(\mathord{\text{relationsOn}}\left(Z\right), B\right)\right)$ is less than or equal to $\mathord{\text{finrank}}\left(O, Z\right) \cdot \mathord{\text{length}}\left(O, B\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Module.Finite}}\left(O, Z\right),\; i : n, \\
\mathord{\text{length}}\left(O, \mathord{\text{obeying}}\left(\mathord{\text{relationsOn}}\left(Z\right), B\right)\right) \le \mathord{\text{finrank}}\left(O, Z\right) \cdot \mathord{\text{length}}\left(O, B\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma length_obeying_relationsOn_le (h : Module.Finite O Z) (i : n) :
    length O (obeying (relationsOn Z) B) ≤ finrank O Z * length O B
```

## `length_quot_span_eq_addVal`

**Lemma**

$\mathord{\text{length}}\left(O, \mathord{\text{QuotSpan}}\left(a\right)\right)$ equals $\mathord{\text{addVal}}\left(O, a\right)$.

$$
\mathord{\text{length}}\left(O, \mathord{\text{QuotSpan}}\left(a\right)\right) = \mathord{\text{addVal}}\left(O, a\right)
$$

**Lean declaration (line 127)**

```lean
@[simp] lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a
```

## `addVal_prod`

**Lemma**

For any parameter of type $m \to O$ $f$, $\mathord{\text{addVal}}\left(O, \prod_{i} f\left(i\right)\right)$ equals $\sum_{i} \mathord{\text{addVal}}\left(O, f\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, f : m \to O, \\
\mathord{\text{addVal}}\left(O, \prod_{i} f\left(i\right)\right) = \sum_{i} \mathord{\text{addVal}}\left(O, f\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma addVal_prod (f : m → O) : addVal O (∏ i, f i) = ∑ i, addVal O (f i)
```

## `length_ker_le_addVal_det`

> For a square matrix M over a discrete valuation ring O and p in O, the kernel of M acting on
> (O/p)^n has O-length at most the valuation of det M, normalised so that a uniformiser has
> valuation 1.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, O\right)$ $M$, parameter of type $O$ $p$, $\mathord{\text{length}}\left(O, \mathord{\text{ker}}\left(\left(M \cdot 1 : \mathord{\text{End}}\left(O, n \to \mathord{\text{QuotSpan}}\left(p\right)\right)\right)\right)\right)$ is less than or equal to $\mathord{\text{addVal}}\left(O, \mathord{\text{M.det}}\right)$.

$$
\begin{gathered}
\forall\, M : \mathord{\text{Matrix}}\left(n, n, O\right),\; p : O, \\
\mathord{\text{length}}\left(O, \mathord{\text{ker}}\left(\left(M \cdot 1 : \mathord{\text{End}}\left(O, n \to \mathord{\text{QuotSpan}}\left(p\right)\right)\right)\right)\right) \le \mathord{\text{addVal}}\left(O, \mathord{\text{M.det}}\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma length_ker_le_addVal_det (M : Matrix n n O) (p : O) :
  length O (ker (M • 1 : End O (n → QuotSpan p))) ≤ addVal O M.det
```

## `length_le_of_detecting_points`

> Let O be a discrete valuation ring and Z an O-module of functions Γ → O/p. If n_i·z(q_i) = 0
> for all z in Z, and only z = 0 vanishes at all the finitely many points q_i, then length Z ≤
> v(∏ n_i).

**Lemma**

For any parameter of type $m \to \mathord{\text{\_}}$ $n$, $q$, parameter of type $\mathord{\text{Submodule}}\left(O, \Gamma \to B\right)$ $Z$, parameter of type $B \mathbin{\text{≃ₗ}_{O}} \mathord{\text{QuotSpan}}\left(p\right)$ $e$, assuming For any parameter $z$, if $z$ belongs to $Z$, then For any parameter $i$, $n\left(i\right) \cdot z\left(q\left(i\right)\right)$ equals $0$ (denoted by $h$) and For any parameter $z$, if $z$ belongs to $Z$ and (For any parameter $i$, $z\left(q\left(i\right)\right)$ equals $0$), then $z$ equals $0$ (denoted by $h'$), $\mathord{\text{length}}\left(O, Z\right)$ is less than or equal to $\mathord{\text{addVal}}\left(O, \left(\prod_{i} n\left(i\right) : \mathbb{N}\right)\right)$.

$$
\begin{gathered}
\forall\, n, q : m \to \mathord{\text{\_}},\; Z : \mathord{\text{Submodule}}\left(O, \Gamma \to B\right),\; e : B \mathbin{\text{≃ₗ}_{O}} \mathord{\text{QuotSpan}}\left(p\right),\; h : \forall\, z,\quad z \in Z \Longrightarrow \left(\forall\, i,\quad n\left(i\right) \cdot z\left(q\left(i\right)\right) = 0\right),\; h' : \forall\, z,\quad z \in Z \Longrightarrow \left(\forall\, i,\quad z\left(q\left(i\right)\right) = 0\right) \Longrightarrow z = 0, \\
\mathord{\text{length}}\left(O, Z\right) \le \mathord{\text{addVal}}\left(O, \left(\prod_{i} n\left(i\right) : \mathbb{N}\right)\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma length_le_of_detecting_points {n q : m → _} {Z : Submodule O (Γ → B)} (e : B ≃ₗ[O] QuotSpan p)
    (h : ∀ z ∈ Z, ∀ i, n i • z (q i) = 0) (h' : ∀ z ∈ Z, (∀ i, z (q i) = 0) → z = 0) :
    length O Z ≤ addVal O (∏ i, n i : ℕ)
```

## `exists_matrix_addVal_det_le_length`

> Let O be a discrete valuation ring and aO^n ⊆ L ⊆ O^n, a ≠ 0. There are a square matrix M
> with rows in L and a submodule S of (O/a)^n whose annihilator in O^n is exactly L, with
> v(det M) ≤ length S.

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(O, \mathord{\text{\_}}\right)$ $L$, assuming $a$ does not equal $0$ (denoted by $\mathord{\text{ha}}$) and For any parameter $v$, $a \cdot v$ belongs to $L$ (denoted by $h$), There exists parameter $M$ such that There exists parameter of type $\mathord{\text{Submodule}}\left(O, n \to \mathord{\text{QuotSpan}}\left(a\right)\right)$ $S$ such that (For any parameter $i$, $M\left(i\right)$ belongs to $L$) and ((For any parameter $v$, $v$ belongs to $L$ if and only if (For any parameter $w$, if $w$ belongs to $S$, then $\sum_{j} v\left(j\right) \cdot w\left(j\right)$ equals $0$)) and $\mathord{\text{addVal}}\left(O, \mathord{\text{det}}\left(M\right)\right)$ is less than or equal to $\mathord{\text{length}}\left(O, S\right)$).

$$
\begin{gathered}
\forall\, L : \mathord{\text{Submodule}}\left(O, \mathord{\text{\_}}\right),\; \mathord{\text{ha}} : a \ne 0,\; h : \forall\, v,\quad a \cdot v \in L, \\
\exists\, M,\quad \exists\, S : \mathord{\text{Submodule}}\left(O, n \to \mathord{\text{QuotSpan}}\left(a\right)\right),\quad \left(\forall\, i,\quad M\left(i\right) \in L\right) \land \left(\forall\, v,\quad v \in L \iff \left(\forall\, w,\quad w \in S \Longrightarrow \sum_{j} v\left(j\right) \cdot w\left(j\right) = 0\right)\right) \land \mathord{\text{addVal}}\left(O, \mathord{\text{det}}\left(M\right)\right) \le \mathord{\text{length}}\left(O, S\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma exists_matrix_addVal_det_le_length (L : Submodule O _) (ha : a ≠ 0) (h : ∀ v, a • v ∈ L) :
  ∃ M, ∃ S : Submodule O (n → QuotSpan a), (∀ i, M i ∈ L) ∧ (∀ v, v ∈ L ↔ ∀ w ∈ S, ∑ j, v j • w j =
  0) ∧ addVal O (det M) ≤ length O S
```

## `relLength_trans`

**Lemma**

assuming $\mathord{\text{relLength}}\left(L, L'\right)$ is less than or equal to $m$ (denoted by $h$) and $\mathord{\text{relLength}}\left(L', L''\right)$ is less than or equal to $n$ (denoted by $g$), $\mathord{\text{relLength}}\left(L, L''\right)$ is less than or equal to $\uparrow \left(m + n\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{relLength}}\left(L, L'\right) \le m,\; g : \mathord{\text{relLength}}\left(L', L''\right) \le n, \\
\mathord{\text{relLength}}\left(L, L''\right) \le \uparrow \left(m + n\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma relLength_trans (h : relLength L L' ≤ m) (g : relLength L' L'' ≤ n) : relLength L L'' ≤
  ↑(m + n)
```

## `relLength_le_of_relations`

> Let L, L' be Z_p-submodules of V with p^t L ⊆ L'. Suppose any m + 1 elements x_j of L with
> px_j in L' have a combination ∑ a_j x_j in L' with some a_j = 1. Then L/(L ∩ L') has length
> ≤ tm.

**Lemma**

For any parameter $t$, assuming For any parameter $x$, if $x$ belongs to $L$, then $p^{t} \cdot x$ belongs to $L'$ (denoted by $e$) and For any parameter of type $\mathord{\text{Fin}}\left(m + 1\right) \to V$ $x$, if (For any parameter $j$, $x\left(j\right)$ belongs to $L$ and $\left(p : \mathord{\text{ℤ\_}}\left[p\right]\right) \cdot x\left(j\right)$ belongs to $L'$), then There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{ℤ\_}}\left[p\right]$ $a$, parameter $j$ such that $a\left(j\right)$ equals $1$ and $\sum_{j} a\left(j\right) \cdot x\left(j\right)$ belongs to $L'$ (denoted by $h$), $\mathord{\text{relLength}}\left(L, L'\right)$ is less than or equal to $\uparrow \left(t \cdot m\right)$.

$$
\begin{gathered}
\forall\, t,\; e : \forall\, x,\quad x \in L \Longrightarrow p^{t} \cdot x \in L',\; h : \forall\, x : \mathord{\text{Fin}}\left(m + 1\right) \to V,\quad \left(\forall\, j,\quad x\left(j\right) \in L \land \left(p : \mathord{\text{ℤ\_}}\left[p\right]\right) \cdot x\left(j\right) \in L'\right) \Longrightarrow \left(\exists\, \mathord{\text{ᵉ}},\;a : \mathord{\text{\_}} \to \mathord{\text{ℤ\_}}\left[p\right],\;j,\quad a\left(j\right) = 1 \land \sum_{j} a\left(j\right) \cdot x\left(j\right) \in L'\right), \\
\mathord{\text{relLength}}\left(L, L'\right) \le \uparrow \left(t \cdot m\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma relLength_le_of_relations t (e : ∀ x ∈ L, p ^ t • x ∈ L') (h : ∀ x : Fin (m + 1) → V,
  (∀ j, x j ∈ L ∧ (p : ℤ_[p]) • x j ∈ L') → ∃ᵉ (a : _ → ℤ_[p]) (j), a j = 1 ∧ ∑ j, a j • x j ∈ L') :
  relLength L L' ≤ ↑(t * m)
```

## `fittingIdeal`

> The ideal of R generated by the determinants of square matrices with all rows in N ⊆ R^ι:
> the zeroth Fitting ideal of R^ι modulo N.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 215)**

```lean
def fittingIdeal (N : Submodule R (ι → R)) := Ideal.span (det '' {B | ∀ i, B i ∈ N})
```

## `fittingIdeal.sup_smul_top_le`

> For an ideal I, the Fitting ideal of N + I·R^ι is contained in the Fitting ideal of N plus
> I.

**Lemma**

For any parameter $I$, $\mathord{\text{fittingIdeal}}\left(N \sqcup I \cdot \top\right)$ is less than or equal to $\mathord{\text{fittingIdeal}}\left(N\right) \sqcup I$.

$$
\begin{gathered}
\forall\, I, \\
\mathord{\text{fittingIdeal}}\left(N \sqcup I \cdot \top\right) \le \mathord{\text{fittingIdeal}}\left(N\right) \sqcup I
\end{gathered}
$$

**Lean declaration (line 219)**

```lean
lemma fittingIdeal.sup_smul_top_le {I} : fittingIdeal (N ⊔ I • ⊤) ≤ fittingIdeal N ⊔ I
```

## `fittingIdeal.mul_mem_of_smul_mem`

> If rv ∈ N, then r multiplies the Fitting ideal of N + Rv into that of N.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 226)**

```lean
lemma fittingIdeal.mul_mem_of_smul_mem {r v} (h : r • v ∈ N) : ∀ d ∈ fittingIdeal (N ⊔ R ∙ v), r *
  d ∈ fittingIdeal N := span_le (p := comap (.mulLeft R r) (fittingIdeal N)).2 fun _ ⟨B, hB, e⟩ ↦ by
  choose c k H using mem_span_set.1 ∘' (N.sup_span ▸ hB)
  erw [← e, ← funext H, det, MultilinearMap.map_sum_finset]
  exact sum_mem fun s m ↦ (det_mul_column ..).symm.subst (smul_mem _ _ (by_contra fun u ↦
    u ((fittingIdeal N).smul_mem r (subset_span ⟨s, fun i ↦ by_contra fun k ↦
    u (subset_span ⟨update s i (r • s i), by simp_all [Set.subset_def, det]; grind [zero_mem,
    detRowAlternating.map_eq_zero_of_eq s]⟩), rfl⟩))))
```

## `fittingIdeal.triangle`

> If, for each j in I, r_j v_j lies in N plus the span of the v_i with i ∈ I, i < j, then
> ∏_{j∈I} r_j multiplies the Fitting ideal of N + Σ_{j∈I} Rv_j into that of N.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 237)**

```lean
lemma fittingIdeal.triangle {J} [LinearOrder J] {I : Finset J} {v} r :
  (∀ j ∈ I, ∀ K ≥ N, ↑I ∩ .Iio j ⊆ v ⁻¹' K
  → r j • v j ∈ K) → ∃ K ≥ N, ↑I ⊆ v ⁻¹' K ∧ ∀ d ∈ fittingIdeal K, d * I.prod r ∈ fittingIdeal N :=
  I.induction_on_max (by aesop) fun e s _ ih h ↦ (ih (by grind)).imp' (· ⊔ R ∙ v e) (by
    simp_all [Set.subset_def, mem_sup_right]
    grind [IsConcreteLE.le_iff, → mul_mem_of_smul_mem, le_sup_left])
```

## `formsMod`

> The module of functions g ↦ Ψ(z_g), for O-linear maps Ψ: O^n → O/p that vanish on Φ⁻¹(N).

**Definition**

define $\mathord{\text{formsMod}}$ as $\mathord{\text{N.restrictScalars}}\left(O\right).\mathord{\text{comap}}\left(\Phi\right).\mathord{\text{compatibleMaps}}\left(\bot\right).\mathord{\text{map}}\left(\left(\mathord{\text{.pi}}\left(\left(\mathord{\text{.applyₗ}} \mathbin{<\!|} z\left(\mathord{\cdot}\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{Submodule}}\left(O, G \to \mathord{\text{Unit}} \to \mathord{\text{QuotSpan}}\left(p\right)\right)$.

$$
\mathord{\text{formsMod}} = \mathord{\text{N.restrictScalars}}\left(O\right).\mathord{\text{comap}}\left(\Phi\right).\mathord{\text{compatibleMaps}}\left(\bot\right).\mathord{\text{map}}\left(\left(\mathord{\text{.pi}}\left(\left(\mathord{\text{.applyₗ}} \mathbin{<\!|} z\left(\mathord{\cdot}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 248)**

```lean
def formsMod : Submodule O (G → Unit → QuotSpan p) :=
  (((N.restrictScalars O).comap Φ).compatibleMaps ⊥).map (.pi (.applyₗ <| z ·))
```

## `mem_of_forall_form_eq_zero`

> Let p ≠ 0 with pΦ(O^n) ⊆ N. If every O-linear map O^n → O/p vanishing on Φ⁻¹(N) vanishes at
> v, then Φ(v) ∈ N.

**Lemma**

For any parameter $v$, assuming For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{Unit}} \to \mathord{\text{QuotSpan}}\left(p\right)$ $\Psi$, if (For any parameter $v$, if $\Phi\left(v\right)$ belongs to $N$, then $\Psi\left(v\right)$ equals $0$), then $\Psi\left(v\right)$ equals $0$ (denoted by $H$), $\Phi\left(v\right)$ belongs to $N$.

$$
\begin{gathered}
\forall\, v,\; H : \forall\, \Psi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{Unit}} \to \mathord{\text{QuotSpan}}\left(p\right),\quad \left(\forall\, v,\quad \Phi\left(v\right) \in N \Longrightarrow \Psi\left(v\right) = 0\right) \Longrightarrow \Psi\left(v\right) = 0, \\
\Phi\left(v\right) \in N
\end{gathered}
$$

**Lean declaration (line 256)**

```lean
lemma mem_of_forall_form_eq_zero {v} (H : ∀ Ψ : _ →ₗ[O] Unit → QuotSpan p, (∀ ⦃v⦄, Φ v ∈ N →
  Ψ v = 0) → Ψ v = 0) : Φ v ∈ N
```

## `fittingIdeal.exists_cost_le_relLength`

> Let p ≠ 0, pΦ(O^n) ⊆ N, V a module of functions G → O/p. Some K ⊇ N contains Φ(v) whenever
> all linear Ψ with Ψ∘z ∈ V kill v, and some c ∈ O multiplies Fitt K into Fitt N, v(c) ≤
> length of `formsMod` modulo V.

**Lemma**

For any parameter $V$, assuming an instance of $\mathord{\text{IsNoetherianRing}}\left(R\right)$ is available and $\iota$ is a finite type, There exists parameter $c$ such that There exists parameter $K$ such that $K$ is greater than or equal to $N$ and ($\mathord{\text{addVal}}\left(O, c\right)$ is less than or equal to $\mathord{\text{relLength}}\left(\mathord{\text{formsMod}}\left(\Phi, z, N, p\right), V\right)$ and ((For any parameter $v$, if (For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{\_}}$ $\Psi$, if $\Psi \circ z$ belongs to $V$, then $\Psi\left(v\right)$ equals $0$), then $\Phi\left(v\right)$ belongs to $K$) and (For any parameter $d$, if $d$ belongs to $\mathord{\text{fittingIdeal}}\left(K\right)$, then $c \cdot d$ belongs to $\mathord{\text{fittingIdeal}}\left(N\right)$))).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsNoetherianRing}}\left(R\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; V, \\
\exists\, c,\quad \exists\, K,\quad K \ge N \land \mathord{\text{addVal}}\left(O, c\right) \le \mathord{\text{relLength}}\left(\mathord{\text{formsMod}}\left(\Phi, z, N, p\right), V\right) \land \left(\forall\, v,\quad \left(\forall\, \Psi : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{\_}},\quad \Psi \circ z \in V \Longrightarrow \Psi\left(v\right) = 0\right) \Longrightarrow \Phi\left(v\right) \in K\right) \land \left(\forall\, d,\quad d \in \mathord{\text{fittingIdeal}}\left(K\right) \Longrightarrow c \cdot d \in \mathord{\text{fittingIdeal}}\left(N\right)\right)
\end{gathered}
$$

**Lean declaration (line 265)**

```lean
lemma fittingIdeal.exists_cost_le_relLength [IsNoetherianRing R] [Fintype ι] V : ∃ c, ∃ K ≥ N,
  addVal O c ≤ relLength (formsMod Φ z N p) V ∧ (∀ ⦃v⦄, (∀ Ψ : _ →ₗ[O] _, Ψ ∘ z ∈ V → Ψ v = 0) →
  Φ v ∈ K) ∧ ∀ d ∈ fittingIdeal K, c • d ∈ fittingIdeal N
```

## Lean context

```lean
noncomputable section

section

attribute [-simp] map_eq_zero

open Matrix Module Submodule LinearMap Classical Finsupp LinearEquiv IsDiscreteValuationRing Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [Ring A] {m M M' : Type*}
  [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] (S T : Submodule A M)
  (R : Set (Γ →₀ Matrix n n O)) (B : Type*) [AddCommGroup B] [Module O B] {B' : Type*}
  [AddCommGroup B'] [Module O B'] {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O')
  (Z : Submodule O (Γ → n → O)) {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

variable {R B S T Z}

variable [DVR O]

end

open Module Submodule Cardinal Function Matrix IsDiscreteValuationRing

namespace Lift

variable {p V} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V] {L L' L'' : Submodule ℤ_[p] V}
  {m n : ℕ}

end Lift

variable {R ι : Type} [CommRing R] [Fintype ι] {N : Submodule R (ι → R)}

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → _) (N : Submodule R (ι → R)) (p : O)

variable {Φ N p} [Fintype n] (hp : p ≠ 0) (hN : ∀ v, Φ (p • v) ∈ N)

include hp hN
```
