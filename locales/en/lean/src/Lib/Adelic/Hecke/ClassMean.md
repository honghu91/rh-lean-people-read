# Mathematical notes on `ClassMean.lean`

Source file `src/Lib/Adelic/Hecke/ClassMean.lean`

Declarations identified: 24.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Known result: Abstract Hecke operators of a pair (G,K), level eigenspaces and weighted class
> sums. Here the operator of any function on finitely many cosets gK acts on any representation over
> any commutative semiring, with no Hecke ring and no Haar measure. The same sums can therefore be
> read in rings of integers and under field automorphisms. Source: G. Shimura, Introduction to the
> Arithmetic Theory of Automorphic Functions (1971), ch. 3; B. Gross, Algebraic modular forms, Israel
> J. Math. 113 (1999) 61-93; M. Greenberg and J. Voight, Lattice methods for algebraic modular forms
> on classical groups, arXiv 1209.2460.
> 
> This file: Integral over double cosets as automorphism-weighted class sum; level change; smooth
> vectors.

## `rightStab`

> The subgroup of k in G with f(gk) = f(g) for all g.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 22)**

```lean
def rightStab (f : G → W) : Subgroup G := ⟨⟨⟨{k | ∀ g, f (g * k) = f g}, by grind⟩, by simp⟩,
  by grind [inv_mul_cancel_right]⟩
```

## `mem_rightStab`

**Lemma**

For any parameter of type $G \to W$ $f$, parameter $k$, $k$ belongs to $\mathord{\text{rightStab}}\left(f\right)$ if and only if (For any parameter $g$, $f\left(g \cdot k\right)$ equals $f\left(g\right)$).

$$
\begin{gathered}
\forall\, f : G \to W,\; k, \\
k \in \mathord{\text{rightStab}}\left(f\right) \iff \left(\forall\, g,\quad f\left(g \cdot k\right) = f\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma mem_rightStab {f : G → W} {k} : k ∈ rightStab f ↔ ∀ g, f (g * k) = f g
```

## `classIntegral`

> The integral of f over Γ\G with vol K = 1: the class sum at the level K' of elements of K
> fixing f, divided by [K : K'].

**Definition**

define $\mathord{\text{classIntegral}}$ as $\left(\mathord{\text{rightStab}}\left(f\right).\mathord{\text{relIndex}}\left(K\right) : \mathbb{Q}\right)^{-1} \cdot \mathord{\text{classSum}}\left(\Gamma, \mathord{\text{rightStab}}\left(f\right) \sqcap K, f\right)$.

$$
\mathord{\text{classIntegral}} = \left(\mathord{\text{rightStab}}\left(f\right).\mathord{\text{relIndex}}\left(K\right) : \mathbb{Q}\right)^{-1} \cdot \mathord{\text{classSum}}\left(\Gamma, \mathord{\text{rightStab}}\left(f\right) \sqcap K, f\right)
$$

**Lean declaration (line 32)**

```lean
def classIntegral := ((rightStab f).relIndex K : ℚ)⁻¹ • classSum Γ (rightStab f ⊓ K) f
```

## `HasFiniteType`

> Finiteness for Γ and K in G: K is open and compact, Γ\G/K is finite, and every stabiliser Γ
> ∩ gKg⁻¹ is finite.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 36)**

```lean
class HasFiniteType where
  finite_classes : Finite (@Quotient G _ Γ K)
  finite_aut g : Finite (classAut Γ K g)
  isOpen : @IsOpen G _ K
  isCompact : @IsCompact G _ K

scoped[HasFiniteType] attribute [instance] HasFiniteType.finite_classes HasFiniteType.finite_aut
  Fintype.ofFinite

scoped[decompGroup] attribute [instance] propDecidable
```

## `surjective_doubleCoset_mk_mul`

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 52)**

```lean
lemma surjective_doubleCoset_mk_mul : Surjective fun x : DoubleCosets Γ K × _ ⧸ K'.subgroupOf K ↦
  mk Γ K' (x.1.out *
  x.2.out) := Quot.ind fun g ↦ (mk_out_eq_mul Γ K g).elim fun _ ⟨a, _, b, _⟩ ↦ ⟨(⟦g⟧, _), .symm
  ((eq ..).2 ⟨_, a, _, mem_subgroupOf.1 (QuotientGroup.eq.1 ⟦⟨_, b⟩⁻¹⟧.out_eq.symm), by aesop⟩)⟩
```

## `smoothInvariants`

> The set of left Γ-invariant functions G → W whose stabiliser under right translation is open
> in G.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 59)**

```lean
def smoothInvariants := {f : G → W | Γ.FixesLeft f ∧ @IsOpen G _ (rightStab f)}
```

## `exists_transporter`

> Let u : Δ → G be injective with image containing Γ. The γ with u(γ) ∈ Γ and g⁻¹u(γ)h ∈ K
> form a finite set, of cardinality #Aut(gK) if ΓgK = ΓhK and 0 otherwise (assuming
> `HasFiniteType` Γ K).

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 64)**

```lean
lemma exists_transporter {Δ} {u : Δ → G} (i : Injective u := by exact injective_id) (E : ↑Γ ⊆
    Set.range u := by simp) K [HasFiniteType Γ K] g h : ∃ s, (∀ γ, γ ∈ s ↔ u γ ∈ Γ ∧
  g⁻¹ * u γ * h ∈ K) ∧ #s = if mk Γ K g = mk Γ K h then .card (classAut Γ K g) else 0 := by
  simp_rw [eq, card_eq_fintype_card]; split; choose a _ _ _ using ‹_›
  use ((univ.map ⟨_, (classAut Γ K g).subtype_injective⟩).map (Equiv.divRight a)).preimage u i.injOn
  simp_all [card_preimage, filter_eq_self.2, ← mul_assoc, Set.subset_def]
  aesop (add simp inv_mul_eq_iff_eq_mul.symm)
```

## `card_classAut_out`

**Lemma**

For any parameter $g$, $\mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, g\right)\right)$ equals $\mathord{\text{.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, \mathord{\text{mk}}\left(\Gamma, K, g\right).\mathord{\text{out}}\right)\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, g\right)\right) = \mathord{\text{.card}}\left(\mathord{\text{classAut}}\left(\Gamma, K, \mathord{\text{mk}}\left(\Gamma, K, g\right).\mathord{\text{out}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma card_classAut_out g : Nat.card (classAut Γ K g) = .card (classAut Γ K (mk Γ K g).out)
```

## `classIntegral_const_mul`

**Lemma**

For any complex number $\beta$, parameter $f$, $\mathord{\text{classIntegral}}\left(\Gamma, K, \left(\beta \cdot f\left(\mathord{\cdot}\right)\right)\right)$ equals $\beta \cdot \mathord{\text{classIntegral}}\left(\Gamma, K, f\right)$.

$$
\begin{gathered}
\forall\, \beta\in \mathbb{C},\; f, \\
\mathord{\text{classIntegral}}\left(\Gamma, K, \left(\beta \cdot f\left(\mathord{\cdot}\right)\right)\right) = \beta \cdot \mathord{\text{classIntegral}}\left(\Gamma, K, f\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
@[simp] lemma classIntegral_const_mul (β : ℂ) f : classIntegral Γ K (β * f ·) =
  β * classIntegral Γ K f
```

## `classIntegral_eq_classSum`

**Lemma**

$\mathord{\text{classIntegral}}\left(\Gamma, K, f\right)$ equals $\mathord{\text{classSum}}\left(\Gamma, K, f\right)$.

$$
\mathord{\text{classIntegral}}\left(\Gamma, K, f\right) = \mathord{\text{classSum}}\left(\Gamma, K, f\right)
$$

**Lean declaration (line 86)**

```lean
lemma classIntegral_eq_classSum : classIntegral Γ K f =
  classSum Γ K f
```

## `apply_doubleCoset_out`

**Lemma**

For any parameter $g$, $f\left(\mathord{\text{mk}}\left(\Gamma, K, g\right).\mathord{\text{out}}\right)$ equals $f\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
f\left(\mathord{\text{mk}}\left(\Gamma, K, g\right).\mathord{\text{out}}\right) = f\left(g\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma apply_doubleCoset_out g : f (mk Γ K g).out = f g
```

## `HasFiniteType.of_le`

> The finiteness condition `HasFiniteType` for Γ and K (K open and compact, finitely many
> double cosets, finite stabilisers) passes to every subgroup K' of K that is open in G.

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, K'\right)$ $o$, assuming $K'$ is less than or equal to $K$ (denoted by $h$), $\mathord{\text{HasFiniteType}}\left(\Gamma, K'\right)$ holds.

$$
\begin{gathered}
\forall\, h : K' \le K,\; o : \mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, K'\right), \\
\mathord{\text{HasFiniteType}}\left(\Gamma, K'\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma HasFiniteType.of_le (h : K' ≤ K) (o : @IsOpen G _ K') : HasFiniteType Γ K'
```

## `card_classes_eq_classSum`

**Lemma**

$\left(\mathord{\text{Nat.card}}\left(\mathord{\text{DoubleCosets}}\left(\Gamma, K\right)\right) : \mathbb{R}\right)$ equals $\mathord{\text{classSum}}\left(\Gamma, K, 1\right)$.

$$
\left(\mathord{\text{Nat.card}}\left(\mathord{\text{DoubleCosets}}\left(\Gamma, K\right)\right) : \mathbb{R}\right) = \mathord{\text{classSum}}\left(\Gamma, K, 1\right)
$$

**Lean declaration (line 108)**

```lean
lemma card_classes_eq_classSum : (Nat.card (DoubleCosets Γ K) : ℝ) = classSum Γ K 1
```

## `classIntegral_mem_nsmul`

> If all stabilisers of points gK in Γ are trivial and f is right K-invariant with values in A,
> the integral of f over Γ\G is a sum of elements of A, one for each double coset in Γ\G/K.

**Lemma**

For any parameter of type $\mathord{\text{Set}}\left(W\right)$ $A$, assuming For any parameter $g$, $f\left(g\right)$ belongs to $A$ (denoted by $h$), $\mathord{\text{classIntegral}}\left(\Gamma, K, f\right)$ belongs to $\mathord{\text{Nat.card}}\left(\mathord{\text{DoubleCosets}}\left(\Gamma, K\right)\right) \cdot A$.

$$
\begin{gathered}
\forall\, A : \mathord{\text{Set}}\left(W\right),\; h : \forall\, g,\quad f\left(g\right) \in A, \\
\mathord{\text{classIntegral}}\left(\Gamma, K, f\right) \in \mathord{\text{Nat.card}}\left(\mathord{\text{DoubleCosets}}\left(\Gamma, K\right)\right) \cdot A
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma classIntegral_mem_nsmul {A : Set W} (h : ∀ g, f g ∈ A) :
  classIntegral Γ K f ∈ Nat.card (DoubleCosets Γ K) • A
```

## `classSum_eq_relIndex_smul`

> Assume `HasFiniteType` for K and K', and let L = a⁻¹K'a have finite index in K. If F(g) is
> the value of f at the chosen representative of Γ(ga)K for all g, the class sum of F at K' is
> [K : L] times that of f at K.

**Lemma**

For any parameter $L$, $F$, parameter $a$, assuming $L$ is less than or equal to $K$ (denoted by $h$) and $\mathord{\text{K'.comap}}\left(\mathord{\text{conj}}\left(a\right)\right)$ equals $L$ (denoted by $e$) and For any parameter $g$, $f\left(\mathord{\text{mk}}\left(\Gamma, K, g \cdot a\right).\mathord{\text{out}}\right)$ equals $F\left(g\right)$ (denoted by $o$), $\mathord{\text{classSum}}\left(\Gamma, K', F\right)$ equals $\left(\mathord{\text{L.relIndex}}\left(K\right) : \mathbb{Q}\right) \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right)$.

$$
\begin{gathered}
\forall\, L, F,\; h : L \le K,\; a,\; e : \mathord{\text{K'.comap}}\left(\mathord{\text{conj}}\left(a\right)\right) = L,\; o : \forall\, g,\quad f\left(\mathord{\text{mk}}\left(\Gamma, K, g \cdot a\right).\mathord{\text{out}}\right) = F\left(g\right), \\
\mathord{\text{classSum}}\left(\Gamma, K', F\right) = \left(\mathord{\text{L.relIndex}}\left(K\right) : \mathbb{Q}\right) \cdot \mathord{\text{classSum}}\left(\Gamma, K, f\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma classSum_eq_relIndex_smul {L F} (h : L ≤ K) a (e : K'.comap (conj a) = L) (o : ∀ g,
  f (mk Γ K (g * a)).out = F g) : classSum Γ K' F = (L.relIndex K : ℚ) • classSum Γ K f
```

## `classSum_pos`

**Lemma**

For any parameter of type $\mathord{\text{DoubleCosets}}\left(\Gamma, K\right)$ $c$, assuming an instance of $\mathord{\text{PartialOrder}}\left(W\right)$ is available and an instance of $\mathord{\text{IsOrderedAddMonoid}}\left(W\right)$ is available and an instance of $\mathord{\text{PosSMulStrictMono}}\left(\mathbb{Q}, W\right)$ is available and For any parameter $g$, $0$ is less than or equal to $f\left(g\right)$ (denoted by $h$) and $0$ is less than $f\left(\mathord{\text{c.out}}\right)$ (denoted by $\mathord{\text{hc}}$), $0$ is less than $\mathord{\text{classSum}}\left(\Gamma, K, f\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PartialOrder}}\left(W\right)\right],\; \left[\mathord{\text{IsOrderedAddMonoid}}\left(W\right)\right],\; \left[\mathord{\text{PosSMulStrictMono}}\left(\mathbb{Q}, W\right)\right],\; h : \forall\, g,\quad 0 \le f\left(g\right),\; c : \mathord{\text{DoubleCosets}}\left(\Gamma, K\right),\; \mathord{\text{hc}} : 0 < f\left(\mathord{\text{c.out}}\right), \\
0 < \mathord{\text{classSum}}\left(\Gamma, K, f\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma classSum_pos [PartialOrder W] [IsOrderedAddMonoid W] [PosSMulStrictMono ℚ W] (h : ∀ g, 0 ≤ f
  g) {c : DoubleCosets Γ K} (hc : 0 < f c.out) : 0 < classSum Γ K f
```

## `classSum_one_of_le`

**Lemma**

if $K'$ is less than or equal to $K$, then $\mathord{\text{classSum}}\left(\Gamma, K', 1\right)$ equals $\left(\mathord{\text{K'.relIndex}}\left(K\right) : \mathbb{R}\right) \cdot \mathord{\text{classSum}}\left(\Gamma, K, 1\right)$.

$$
\begin{gathered}
K' \le K\;\Longrightarrow \\
\mathord{\text{classSum}}\left(\Gamma, K', 1\right) = \left(\mathord{\text{K'.relIndex}}\left(K\right) : \mathbb{R}\right) \cdot \mathord{\text{classSum}}\left(\Gamma, K, 1\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma classSum_one_of_le : K' ≤ K → classSum Γ K' 1 = (K'.relIndex K : ℝ) * classSum Γ K 1
```

## `classSum_one_pos`

**Lemma**

$\left(0 : \mathbb{R}\right)$ is less than $\mathord{\text{classSum}}\left(\Gamma, K, 1\right)$.

$$
\left(0 : \mathbb{R}\right) < \mathord{\text{classSum}}\left(\Gamma, K, 1\right)
$$

**Lean declaration (line 146)**

```lean
lemma classSum_one_pos : (0 : ℝ) < classSum Γ K 1
```

## `classIntegral_eq_classSum_mul`

**Lemma**

For any parameter $a$, assuming $\mathord{\text{K'.comap}}\left(\mathord{\text{conj}}\left(a\right)\right)$ is less than or equal to $\mathord{\text{rightStab}}\left(f\right) \sqcap K$ (denoted by $h$) and $K'$ is less than or equal to $K$ (denoted by $h'$), $\mathord{\text{classIntegral}}\left(\Gamma, K, f\right)$ equals $\left(\mathord{\text{K'.relIndex}}\left(K\right) : \mathbb{Q}\right)^{-1} \cdot \mathord{\text{classSum}}\left(\Gamma, K', \left(f \mathbin{<\!|} \mathord{\cdot} \cdot a\right)\right)$.

$$
\begin{gathered}
\forall\, a,\; h : \mathord{\text{K'.comap}}\left(\mathord{\text{conj}}\left(a\right)\right) \le \mathord{\text{rightStab}}\left(f\right) \sqcap K,\; h' : K' \le K, \\
\mathord{\text{classIntegral}}\left(\Gamma, K, f\right) = \left(\mathord{\text{K'.relIndex}}\left(K\right) : \mathbb{Q}\right)^{-1} \cdot \mathord{\text{classSum}}\left(\Gamma, K', \left(f \mathbin{<\!|} \mathord{\cdot} \cdot a\right)\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma classIntegral_eq_classSum_mul a (h : K'.comap (conj a) ≤ rightStab f ⊓ K) (h' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' (f <| · * a)
```

## `classIntegral_eq_of_le`

**Lemma**

assuming For any parameter $\gamma$, if $\gamma$ belongs to $\Gamma$, then For any parameter $g$, $f\left(\gamma \cdot g\right)$ equals $f\left(g\right)$ (denoted by $\mathord{\text{hl}}$) and $K'$ is less than or equal to $\mathord{\text{rightStab}}\left(f\right)$ (denoted by $h$) and $K'$ is less than or equal to $K$ (denoted by $h'$), $\mathord{\text{classIntegral}}\left(\Gamma, K, f\right)$ equals $\left(\mathord{\text{K'.relIndex}}\left(K\right) : \mathbb{Q}\right)^{-1} \cdot \mathord{\text{classSum}}\left(\Gamma, K', f\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : \forall\, \gamma,\quad \gamma \in \Gamma \Longrightarrow \left(\forall\, g,\quad f\left(\gamma \cdot g\right) = f\left(g\right)\right),\; h : K' \le \mathord{\text{rightStab}}\left(f\right),\; h' : K' \le K, \\
\mathord{\text{classIntegral}}\left(\Gamma, K, f\right) = \left(\mathord{\text{K'.relIndex}}\left(K\right) : \mathbb{Q}\right)^{-1} \cdot \mathord{\text{classSum}}\left(\Gamma, K', f\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma classIntegral_eq_of_le (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h : K' ≤ rightStab f) (h' : K' ≤
  K) : classIntegral Γ K f =
  (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' f
```

## `classIntegral_sum`

> Assume `HasFiniteType` for Γ and K. If F(g) = ∑_{i∈s} L_i(f_i(g a_i)) for all g, with L_i
> additive, a_i ∈ G and f_i smooth and left Γ-invariant, then the integral of F over Γ\G is ∑_{i∈s}
> L_i(integral of f_i).

**Lemma**

For any parameter $\iota$, $F$, parameter $s$, parameter of type $\iota \to W \mathbin{\text{→+}} W'$ $L$, parameter of type $\iota \to G$ $a$, parameter of type $\iota \to \mathord{\text{\_}}$ $f$, assuming For any parameter $i$, $f\left(i\right)$ belongs to $\mathord{\text{smoothInvariants}}\left(\Gamma\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $g$, $F\left(g\right)$ equals $\sum_{i \in s} L\left(i, f\left(i, g \cdot a\left(i\right)\right)\right)$ (denoted by $o$), $\mathord{\text{classIntegral}}\left(\Gamma, K, F\right)$ equals $\sum_{i \in s} L\left(i, \mathord{\text{classIntegral}}\left(\Gamma, K, f\left(i\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \iota, F,\; s,\; L : \iota \to W \mathbin{\text{→+}} W',\; a : \iota \to G,\; f : \iota \to \mathord{\text{\_}},\; \mathord{\text{hf}} : \forall\, i,\quad f\left(i\right) \in \mathord{\text{smoothInvariants}}\left(\Gamma\right),\; o : \forall\, g,\quad F\left(g\right) = \sum_{i \in s} L\left(i, f\left(i, g \cdot a\left(i\right)\right)\right), \\
\mathord{\text{classIntegral}}\left(\Gamma, K, F\right) = \sum_{i \in s} L\left(i, \mathord{\text{classIntegral}}\left(\Gamma, K, f\left(i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 165)**

```lean
lemma classIntegral_sum {ι F} s (L : ι → W →+ W') (a : ι → G) {f : ι → _} (hf : ∀ i,
  f i ∈ smoothInvariants Γ) (o : ∀ g, F g = ∑ i ∈ s, L i (f i (g * a i))) : classIntegral Γ K F =
  ∑ i ∈ s, L i (classIntegral Γ K (f i))
```

## `classIntegral_add`

**Lemma**

For any parameter $g$, assuming $f$ belongs to $\mathord{\text{smoothInvariants}}\left(\Gamma\right)$ (denoted by $h$) and $g$ belongs to $\mathord{\text{smoothInvariants}}\left(\Gamma\right)$ (denoted by $h'$), $\mathord{\text{classIntegral}}\left(\Gamma, K, f + g\right)$ equals $\mathord{\text{classIntegral}}\left(\Gamma, K, f\right) + \mathord{\text{classIntegral}}\left(\Gamma, K, g\right)$.

$$
\begin{gathered}
\forall\, g,\; h : f \in \mathord{\text{smoothInvariants}}\left(\Gamma\right),\; h' : g \in \mathord{\text{smoothInvariants}}\left(\Gamma\right), \\
\mathord{\text{classIntegral}}\left(\Gamma, K, f + g\right) = \mathord{\text{classIntegral}}\left(\Gamma, K, f\right) + \mathord{\text{classIntegral}}\left(\Gamma, K, g\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma classIntegral_add {g} (h : f ∈ smoothInvariants Γ) (h' : g ∈ smoothInvariants Γ) :
  classIntegral Γ K (f + g) = classIntegral Γ K f +
  classIntegral Γ K g
```

## `map_classIntegral`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 180)**

```lean
lemma map_classIntegral {F} a (h : f ∈ smoothInvariants Γ := by simp [*]) (o : ∀ g, F g =
  L (f (g * a)) := by simp) : classIntegral Γ K F =
  L (classIntegral Γ K f) := by simp [↓classIntegral_sum {a} (fun _ ↦ L) id fun _ ↦ h, o]
```

## `smoothFunctions`

> The smooth functions G → W, those fixed under right translation by an open subgroup, as a
> subrepresentation of the right regular representation.

This declaration is shown in the original Lean. Expected ,, found {.

**Lean declaration (line 188)**

```lean
def smoothFunctions : Subrepresentation (rightRegular R G W) := ⟨.ofLinearComb {f | @IsOpen G _
  (rightStab f)} ⟨0, by simp [rightStab]⟩ fun _ a _ b _ _ ↦ (rightStab _ ⊓ _).isOpen_mono (by aesop)
  (a.inter b), fun a _ h ↦ isOpen_of_one_mem_interior _ ⟨_, ⟨h.preimage (continuous_conj a⁻¹),
  fun _ ↦ (by simpa using · <| · * a)⟩, by simp⟩⟩
```

## Lean context

```lean
noncomputable section

open Pointwise Nat DoubleCoset Finset SetLike Function Classical MulAut Subgroup IsTopologicalGroup

variable {G W W' : Type*} [Group G]

variable (Γ K K' : Subgroup G) [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']
  (f : G → W) [TopologicalSpace G]

open HasFiniteType

attribute [local simp] map_rat_smul classSum.eq_1 le_def out_eq' mul_assoc mul_mem_cancel_right
  mul_mem_cancel_left classIntegral smul_smul smul_sum inf_relIndex_right

omit [TopologicalSpace G] in

variable {Γ K K' f} (hl : Γ.FixesLeft f) (free : ∀ g, classAut Γ K g = ⊥) (hK : K ≤ rightStab f)

section

omit [TopologicalSpace G]

include hK in

include hl hK in

omit [AddCommGroup W] [Module ℚ W] in

end

variable [IsTopologicalGroup G] [H : HasFiniteType Γ K]

variable [J : HasFiniteType Γ K'] (L : W →+ W')

include free in

omit [IsTopologicalGroup G] in

include hK free in

omit [IsTopologicalGroup G] in

attribute [-simp] mem_classAut

omit [IsTopologicalGroup G] in

omit [IsTopologicalGroup G] in

include hl in

variable (R) [CommSemiring R] [Module R W]
```
