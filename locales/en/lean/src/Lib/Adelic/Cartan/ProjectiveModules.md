# Mathematical notes on `ProjectiveModules.lean`

Source file `src/Lib/Adelic/Cartan/ProjectiveModules.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Finiteness of the cokernel of the Cartan map, and Higman's criterion. It is stated
> here for rational multiplicative functions on finite modules killed by a prime on which one element,
> central modulo the level, fixes no nonzero vector, and projective is read as Higman's property. The
> proof uses functions on two parallel affine hyperplanes, with no Brauer characters or Artin
> induction. Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the
> route by induction from cyclic subgroups in the local Euler characteristic formula, Milne,
> Arithmetic Duality Theorems, I 2.10-2.12.
> 
> This file: Multiplicative function trivial on projective modules is trivial; Higman criterion,
> dévissage.

## `IsHigmanProjective`

> Higman's criterion relative to Q of finite index: some additive τ : A → A has ∑ gτg⁻¹ = 1,
> summed over chosen representatives g of G/Q.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 24)**

```lean
def IsHigmanProjective := ∃ τ : A →+ A, ∀ a, ∑ g : G ⧸ Q, A.ρ g.out (τ (A.ρ g.out⁻¹ a)) = a
```

## `TrivialOn`

> The condition that the subgroup Q of G acts trivially on A.

**Definition of the proposition**

For any parameter $g$, if $g$ belongs to $Q$, then For any parameter $m$, $\mathord{\text{A.ρ}}\left(g, m\right)$ equals $m$.

$$
\begin{gathered}
\forall\, g, \\
g \in Q\;\Longrightarrow \\
\forall\, m, \\
\mathord{\text{A.ρ}}\left(g, m\right) = m
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
abbrev TrivialOn := ∀ g ∈ Q, ∀ m, A.ρ g m = m
```

## `FiniteKilledFixedInj`

> The G-module A is finite, killed by n, fixed by the subgroup Q, and the endomorphism z − m
> of A (z in G, m a natural number) is injective.

**Definition of the proposition**

$\mathord{\text{Finite}}\left(A\right)$ holds and ((For any parameter of type $A$ $a$, $n \cdot a$ equals $0$) and ($\mathord{\text{A.TrivialOn}}\left(Q\right)$ holds and $\mathord{\text{Injective}}\left(\Uparrow \left(\mathord{\text{A.ρ}}\left(z\right) - m\right)\right)$ holds)).

$$
\mathord{\text{Finite}}\left(A\right) \land \left(\forall\, a : A,\quad n \cdot a = 0\right) \land \mathord{\text{A.TrivialOn}}\left(Q\right) \land \mathord{\text{Injective}}\left(\Uparrow \left(\mathord{\text{A.ρ}}\left(z\right) - m\right)\right)
$$

**Lean declaration (line 31)**

```lean
def FiniteKilledFixedInj := Finite A ∧ (∀ a : A, n • a = 0) ∧ A.TrivialOn Q ∧ Injective ⇑(A.ρ z - m)
```

## `permModule`

> For a finite set Y with an action of a discrete group Δ, the (G × Δ)-module of functions f :
> Y → A, with ((g, δ)f)(x) = g f(δ⁻¹x).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 37)**

```lean
abbrev permModule {Δ} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] Y [Finite Y] [MulAction Δ
  Y] := of ⟨⟨fun g : G × Δ ↦ .pi fun x : Y ↦ A.ρ g.1 ∘ₗ .proj (g.2⁻¹ • x), by aesop⟩, by aesop⟩
```

## `FiniteKilledFixedInj.of_isShortExact`

**Lemma**

For any parameter $B$, $M$, $\iota$, $\pi$, parameter of type $\mathord{\text{A.IsShortExact}}\left(\iota, \left(\pi : \mathord{\text{Hom}}\left(B, M\right)\right)\right)$ $s$, if $\mathord{\text{B.FiniteKilledFixedInj}}\left(n, Q, z, m\right)$ holds, then $\mathord{\text{A.FiniteKilledFixedInj}}\left(n, Q, z, m\right)$ holds and $\mathord{\text{M.FiniteKilledFixedInj}}\left(n, Q, z, m\right)$ holds.

$$
\begin{gathered}
\forall\, B, M, \iota, \pi,\; s : \mathord{\text{A.IsShortExact}}\left(\iota, \left(\pi : \mathord{\text{Hom}}\left(B, M\right)\right)\right), \\
\mathord{\text{B.FiniteKilledFixedInj}}\left(n, Q, z, m\right)\;\Longrightarrow \\
\mathord{\text{A.FiniteKilledFixedInj}}\left(n, Q, z, m\right) \land \mathord{\text{M.FiniteKilledFixedInj}}\left(n, Q, z, m\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma FiniteKilledFixedInj.of_isShortExact {B M ι π} (s : A.IsShortExact ι (π : Hom B M)) :
  B.FiniteKilledFixedInj n Q z m → A.FiniteKilledFixedInj n Q z m ∧ M.FiniteKilledFixedInj n Q z
  m
```

## `FiniteKilledFixedInj.isHigmanProjective_of_coprime`

> If A is finite, killed by n and fixed by Q, and the index of Q is prime to n, then A has
> Higman's property `DiscreteModule.IsHigmanProjective` for Q.

**Lemma**

For any parameter of type $\mathord{\text{A.FiniteKilledFixedInj}}\left(n, Q, z, m\right)$ $c$, parameter of type $\mathord{\text{n.Coprime}}\left(\mathord{\text{Q.index}}\right)$ $h$, $\mathord{\text{A.IsHigmanProjective}}\left(Q\right)$ holds.

$$
\begin{gathered}
\forall\, c : \mathord{\text{A.FiniteKilledFixedInj}}\left(n, Q, z, m\right),\; h : \mathord{\text{n.Coprime}}\left(\mathord{\text{Q.index}}\right), \\
\mathord{\text{A.IsHigmanProjective}}\left(Q\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma FiniteKilledFixedInj.isHigmanProjective_of_coprime (c : A.FiniteKilledFixedInj n Q z m) (h :
  n.Coprime Q.index) : A.IsHigmanProjective Q
```

## `devissage_induction`

> Dévissage: for P normal, a property that holds for modules fixed by P and killed by l and is
> stable under extensions holds for every finite l^j-torsion module on which each g in P has
> some g^(l^i) acting trivially.

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(G\right)$ $P$, $Q$, parameter of type $\forall\, A : \mathord{\text{DiscreteModule}}\left(R, G\right),\quad \mathord{\text{FiniteKilledFixedInj}}\left(n, Q, z, m, A\right) \Longrightarrow \mathord{\text{Prop}}$ $p$, parameter of type $\forall\, A, c,\quad \mathord{\text{FiniteKilledFixedInj}}\left(l, P, z, m, A\right) \Longrightarrow p\left(A, c\right)$ $h$, parameter of type $\forall\, A, B, C, \iota, \pi,\;s : \mathord{\text{IsShortExact}}\left(\iota, \pi\right),\;c,\quad p\left(A, \mathord{\text{c.of\_isShortExact}}\left(s\right).1\right) \Longrightarrow p\left(C, \mathord{\text{c.of\_isShortExact}}\left(s\right).2\right) \Longrightarrow p\left(B, c\right)$ $k$, assuming $l^{j}$ equals $n$ (denoted by $e$) and an instance of $\mathord{\text{P.Normal}}$ is available and For any parameter $g$, if $g$ belongs to $P$, then There exists parameter $i$ such that $g^{l^{i}}$ belongs to $Q$ (denoted by $H$), For any parameter $B$, $c$, $p\left(B, c\right)$ holds.

$$
\begin{gathered}
\forall\, e : l^{j} = n,\; P, Q : \mathord{\text{Subgroup}}\left(G\right),\; \left[\mathord{\text{P.Normal}}\right],\; p : \forall\, A : \mathord{\text{DiscreteModule}}\left(R, G\right),\quad \mathord{\text{FiniteKilledFixedInj}}\left(n, Q, z, m, A\right) \Longrightarrow \mathord{\text{Prop}},\; H : \forall\, g,\quad g \in P \Longrightarrow \left(\exists\, i,\quad g^{l^{i}} \in Q\right),\; h : \forall\, A, c,\quad \mathord{\text{FiniteKilledFixedInj}}\left(l, P, z, m, A\right) \Longrightarrow p\left(A, c\right),\; k : \forall\, A, B, C, \iota, \pi,\;s : \mathord{\text{IsShortExact}}\left(\iota, \pi\right),\;c,\quad p\left(A, \mathord{\text{c.of\_isShortExact}}\left(s\right).1\right) \Longrightarrow p\left(C, \mathord{\text{c.of\_isShortExact}}\left(s\right).2\right) \Longrightarrow p\left(B, c\right), \\
\forall\, B, c, \\
p\left(B, c\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
@[elab_as_elim] lemma devissage_induction (e : l ^ j = n) (P Q : Subgroup G) [P.Normal] {p : ∀ A :
  DiscreteModule R G, FiniteKilledFixedInj n Q z m A → Prop} (H : ∀ g ∈ P, ∃ i, g ^ l ^ i ∈ Q) (h :
  ∀ A c, FiniteKilledFixedInj l P z m A → p A c) (k : ∀ {A B C ι π} (s : IsShortExact ι π) c,
  p A (c.of_isShortExact s).1 → p C (c.of_isShortExact s).2 → p B c) : ∀ B c, p B c
```

## `exists_open_sylow`

> Sylow's theorem for G/U: for a compact group G, an open normal subgroup U and a prime l,
> some open subgroup P ⊇ U has index prime to l, and each g in P has g^(l^k) ∈ U for some k.

**Lemma**

There exists parameter of type $\mathord{\text{OpenSubgroup}}\left(G\right)$ $P$ such that $\mathord{\text{U.1.1}}$ is less than or equal to $P$ and ($\mathord{\text{l.Coprime}}\left(\mathord{\text{P.1.index}}\right)$ holds and (For any parameter $g$, if $g$ belongs to $P$, then There exists parameter $k$ such that $g^{l^{k}}$ belongs to $U$)).

$$
\exists\, P : \mathord{\text{OpenSubgroup}}\left(G\right),\quad \mathord{\text{U.1.1}} \le P \land \mathord{\text{l.Coprime}}\left(\mathord{\text{P.1.index}}\right) \land \left(\forall\, g,\quad g \in P \Longrightarrow \left(\exists\, k,\quad g^{l^{k}} \in U\right)\right)
$$

**Lean declaration (line 79)**

```lean
lemma exists_open_sylow : ∃ P : OpenSubgroup G, U.1.1 ≤ P ∧ l.Coprime P.1.index ∧
  ∀ g ∈ P, ∃ k, g ^ l ^ k ∈ U
```

## `exists_permModule_isHigmanProjective`

> Let z be central modulo U. Some normal S in Δ = G/U satisfies: for finite A killed by l,
> fixed by U, with z − 1 injective, and finite Δ/S-sets Y, Fun(Y, A) keeps these properties,
> and meets Higman's criterion for U if some Y → ℤ/l has trace 1 over Δ/S.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 88)**

```lean
lemma exists_permModule_isHigmanProjective : ∃ S : Subgroup (G ⧸ U.1.1), ∃ _ : S.Normal,
  ∀ {A : DiscreteModule R G}, A.FiniteKilledFixedInj l U z 1 →
  ∀ Y [Finite Y] [MulAction (_ ⧸ S) Y], let := compHom Y (mk' S)
  let B :=
    (A.permModule Y).restrictAlong ⟨.prod (.id G) (mk' U.1), .prodMk continuous_id continuous_mk⟩
  B.FiniteKilledFixedInj l U z 1 ∧ ∀ a : Y → ZMod l, (∀ y, ∑ g : _ ⧸ S, a (g⁻¹ • y) = 1) →
    B.IsHigmanProjective U :=
  have ⟨j, n, _⟩ := WfDvdMonoid.max_power_factor (orderOf_pos (@mk _ _ U z)).ne' F.1
  let S := zpowers (↑z ^ l ^ j)
  have : S.Normal := ⟨by
    rintro _ ⟨i, rfl⟩ ⟨g⟩; use i, eq_mul_inv_of_mul_eq (((commutatorElement_eq_one_iff_commute.1
    ((eq_one_iff _).2 (w g))).pow_left _).zpow_left i)⟩; ⟨S, this, by
  intro A ⟨_, c, t, i⟩ Y _ _ _ B
  obtain ⟨⟩ := AddCommGroup.zmodModule c, (Commute.one_right (A.ρ z - 1)).add_pow_prime_pow_eq F.1 j
  refine ⟨⟨Pi.finite, ?_, ?_, .of_ker _ fun a e ↦ (fun _ ↦ funext fun y ↦ iterate_injective i
    (l ^ j) (a₂ := 0) ?_) (((stabilizerSubmonoid _ a).comap B.ρ).pow_mem (x := z) (by simp_all) (l
    ^ j))⟩, fun a e ↦ ⟨.pi ((a · / n) • Pi.evalAddMonoidHom _), fun _ ↦ funext fun y ↦ ?_⟩⟩
  iterate 3 simp_all [B, funext_iff, (eq_one_iff _).2, S] <;> tauto
  simp [B, ZMod.map_smul, ← sum_smul, ← sum_div]
  erw [S.groupEquivQuotientProdSubgroup.sum_comp (a <| ·.1⁻¹ • y)]
  simp [S, sum_prod_type_right, card_zpowers, orderOf_pow, ZMod.natCast_eq_zero_iff, F.1.pos, *]⟩
```

## `eq_one_of_prod_quotient`

> Let f, from finite Δ-sets (Δ finite) to ℚ≥0, be 1 on empty sets, with f(Y) = f(Y − Δy)
> f(Δ/Stab y). If X has a fixed point and f(X × Δ/K) = 1 for all subgroups K, then f(Δ/K) = 1
> for all K.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 113)**

```lean
lemma eq_one_of_prod_quotient.{u, v} (Δ : Type (max u v)) {X : Type v} [Group Δ] [Finite Δ]
  [Finite X] [MulAction Δ X] (f : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], ℚ≥0)
  (x : fixedPoints Δ X) (h : ∀ Y
  [Finite Y] [MulAction Δ Y], (IsEmpty Y → f Y = 1) ∧ ∀ y : Y, f Y = f ↥(SubMulAction.mk (orbit Δ y)
  (mem_orbit_of_mem_orbit ·))ᶜ * f (Δ ⧸ stabilizer Δ y)) (H : ∀ K : Subgroup Δ, f (X × Δ ⧸ K) = 1) :
  ∀ K : Subgroup Δ, f (Δ ⧸ K) = 1 := WellFoundedLT.fix fun K ih ↦ by
  rw [← pow_eq_one_iff_left, ← H, (h (X × Δ ⧸ K)).2 (x, ⟦1⟧), pow_succ, (by aesop :
  stabilizer Δ _ = K), ← (((measure _).2.fix fun Y r _ _ p ↦ (isEmpty_or_nonempty Y).elim
  (fun _ ↦ by simp [h]) fun ⟨y⟩ ↦ (p
  y).exists_rep.rec fun g e ↦ (h _).2 (g⁻¹ • y) ▸ mul_mem (r _ (card_subtype_lt (by tauto)) ⟨(p ·),
  by simp⟩) ((eq_or_lt_of_le (b := K) fun _ a ↦ by simpa [← e] using congr(p $a)).elim (· ▸
  mem_powers _) (by simp [ih, ·])) : ∀ Y [Finite Y] [MulAction Δ Y], (Y →[Δ] Δ ⧸ K) → f Y ∈ powers
  (f (Δ ⧸ K))) (Subtype _) ⟨(·.1.2), by simp⟩).choose_spec]; simp
```

## `IsMultiplicative.eq_one_of_isHigmanProjective`

> Let l be prime, U open normal in the compact group G, z central modulo U, and φ, with values in
> ℚ≥0, multiplicative in short exact sequences of finite l-torsion modules fixed by U on which z − 1
> is injective. If φ = 1 on those with Higman's property, then φ = 1 on all.
> 
> Known result: The Cartan map has finite cokernel; Higman's criterion.

**Lemma**

$\varphi\left(A, c\right)$ equals $1$.

$$
\varphi\left(A, c\right) = 1
$$

**Lean declaration (line 134)**

```lean
lemma IsMultiplicative.eq_one_of_isHigmanProjective :
  φ A c = 1
```

## Lean context

```lean
namespace DiscreteModule

open MulAction Equiv QuotientGroup Finset Finite Submonoid Function commutatorElement Subgroup
  Module.End Fintype Fint

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (l n : ℕ) [F : Fact l.Prime]
  (U : OpenNormalSubgroup G) (Q : Subgroup G) [i : Finite (G ⧸ Q)] (z : G) (m j : ℕ) (A :
  DiscreteModule R G)

attribute [local simp] mul_smul QuotientGroup.eq compHom_smul_def TrivialOn

variable {l n U Q i z m j A} (φ : ∀ A : DiscreteModule R G,
  FiniteKilledFixedInj l U.1.1 z 1 A → ℚ≥0)

variable (R l U) [IsTopologicalGroup G] [CompactSpace G] (w : ∀ g, ⁅z, g⁆ ∈ U) (h : ∀ {A B D ι π}
  (s : IsShortExact ι π) c, φ B c = φ A (c.of_isShortExact s).1 * φ D (c.of_isShortExact s).2) (c :
  A.FiniteKilledFixedInj l U z 1) (k : ∀ {B} c, B.IsHigmanProjective U → φ B c = 1)

include w in

include h k w
```
