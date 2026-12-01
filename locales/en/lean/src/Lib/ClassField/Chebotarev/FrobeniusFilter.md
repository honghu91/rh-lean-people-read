# Mathematical notes on `FrobeniusFilter.lean`

Source file `src/Lib/ClassField/Chebotarev/FrobeniusFilter.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Chebotarev's density theorem, existence form. Only existence is proved, namely
> that Frobenius elements at primes of degree one outside a finite set are dense in the absolute
> Galois group. No density value is given. Source: J. S. Milne, Class Field Theory, VIII 7.4
> (Deuring's reduction); Stevenhagen–Lenstra, Chebotarëv and his density theorem, Math. Intelligencer
> 18 (1996).
> 
> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Chebotarev, existence form: Frobenius elements at degree-one primes are dense. Filter of
> most degree-one Frobenius elements; density and properness from Chebotarev.

## `chebotarev`

> Chebotarev: for a non-empty open W ⊂ Γ = Gal(K̄/K) and a finite set S of primes, there is v
> ∉ S of prime norm with a place above it all of whose arithmetic Frobenius elements lie in W.
> 
> Known result: Chebotarev's density theorem, existence form.

**Lemma**

For any type $K$, parameter of type $\mathord{\text{Set}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}\right)$ $W$, parameter of type $\mathord{\text{IsOpen}}\left(W\right)$ $\mathord{\text{hW}}$, parameter of type $\mathord{\text{W.Nonempty}}$ $h$, parameter $S$, parameter of type $\mathord{@}\mathord{\text{Set.Finite}}\left(\mathord{\text{FinPlace}}\left(K\right), S\right)$ $\mathord{\text{hS}}$, assuming $K$ is a field and an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available, There exists parameter $v$ such that $v$ does not belong to $S$ and ($\mathord{\text{v.q.Prime}}$ holds and (There exists parameter of type $\mathord{\text{ClosurePlace}}$ $A$ such that $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ holds and (There exists parameter $\sigma$ such that $\sigma$ belongs to $W$ and ($\mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \sigma\right)$ holds and (For any parameter $\tau$, if $\mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \tau\right)$ holds, then $\tau$ belongs to $W$))))).

$$
\begin{gathered}
\forall\, K : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{NumberField}}\left(K\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, \Omega\right)\right],\; W : \mathord{\text{Set}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}\right),\; \mathord{\text{hW}} : \mathord{\text{IsOpen}}\left(W\right),\; h : \mathord{\text{W.Nonempty}},\; S,\; \mathord{\text{hS}} : \mathord{@}\mathord{\text{Set.Finite}}\left(\mathord{\text{FinPlace}}\left(K\right), S\right), \\
\exists\, v,\quad v \notin S \land \mathord{\text{v.q.Prime}} \land \left(\exists\, A : \mathord{\text{ClosurePlace}},\quad \mathord{\text{IsPlaceOver}}\left(A, v\right) \land \left(\exists\, \sigma,\quad \sigma \in W \land \mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \sigma\right) \land \left(\forall\, \tau,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \tau\right) \Longrightarrow \tau \in W\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma chebotarev {K : Type} [Field K] [NumberField K] [Algebra K Ω] {W : Set Gal(Ω/K)}
    (hW : IsOpen W) (h : W.Nonempty) {S} (hS : @Set.Finite (FinPlace K) S) : ∃ v ∉ S, v.q.Prime ∧
  ∃ A : ClosurePlace, IsPlaceOver A v ∧ ∃ σ ∈ W, IsFrob A v.q σ ∧ ∀ τ, IsFrob A v.q τ → τ ∈ W
```

## `FrobeniusDatum`

> A finite place w of E of prime norm, a valuation subring A of Ω above w, and a geometric
> Frobenius s in Gal(Ω/E) at A.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 45)**

```lean
structure FrobeniusDatum (E : Type) [Field E] [EmbeddedNumberField E] where
  (w : FinPlace E) (valRing : ClosurePlace) (frob : Gal(Ω/E)) (prime_q : w.q.Prime) (isPlaceOver :
    IsPlaceOver valRing w) isFrob : IsFrob valRing w.q frob⁻¹
```

## `mostFrobenii`

> The filter 'most Frobenii': each nonempty open set has a nonempty open part all of whose
> geometric Frobenii (w, A, s), at almost all w of prime norm, lie in X.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 51)**

```lean
def mostFrobenii (E : Type) [Field E] [EmbeddedNumberField E] : Filter (FrobeniusDatum E) :=
    ⟨{X | ∀ V, IsOpen V → V.Nonempty → ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧ ∀ᶠ w in cofinite, ∀ A s p o
    f, s ∈ O → ⟨w, A, s, p, o, f⟩ ∈ X}, by aesop, fun _ _ _ ↦ by grind [Eventually.mono], fun h k ↦
    (by choose O _ b c d using h · · ·; peel k O b c; grind [this.2.2.2.mp, d.mono])⟩
```

## `mostFrobeniiAt`

> The filter of most Frobenii tending to g: `mostFrobenii` on triples (w, A, s), refined by the
> condition that s lies near g.

**Abbreviation**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available, parameter $g$, define $\mathord{\text{mostFrobeniiAt}}\left(E, g\right)$ as $\mathord{\text{mostFrobenii}}\left(E\right) \sqcap \mathord{\text{𝓝}}\left(g\right).\mathord{\text{comap}}\left(\left(\mathord{\cdot}.\mathord{\text{frob}}\right)\right)$.

$$
\mathord{\text{mostFrobeniiAt}}\left(E, g\right) = \mathord{\text{mostFrobenii}}\left(E\right) \sqcap \mathord{\text{𝓝}}\left(g\right).\mathord{\text{comap}}\left(\left(\mathord{\cdot}.\mathord{\text{frob}}\right)\right)
$$

**Lean declaration (line 58)**

```lean
noncomputable abbrev mostFrobeniiAt (E : Type) [Field E] [EmbeddedNumberField E] g :=
  mostFrobenii E ⊓ (𝓝 g).comap (·.frob)
```

## `tendsto_mostFrobeniiAt`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 63)**

```lean
lemma tendsto_mostFrobeniiAt {X g} [TopologicalSpace X] (f : _ → X) (h :
  Continuous f := by fun_prop) : Tendsto (f ·.frob) (mostFrobeniiAt E g) (𝓝 (f g)) :=
  (h.tendsto g).comp (by simp [tendsto_iff_comap])
```

## `eventually_mostFrobenii`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 67)**

```lean
lemma eventually_mostFrobenii {p q : _ → _} (h : cofinite.Eventually p) (H : ∀ x : FrobeniusDatum E,
  p x.w → q x := by exact fun _ ↦ id) : ∀ᶠ x in mostFrobenii E, q x := fun _ ↦ by grind [h.mono]
```

## `mostFrobenii_push`

**Lemma**

For any parameter $F$, parameter $\varphi$, parameter of type $\mathord{\text{IsOpenEmbedding}}\left(\varphi\right)$ $\mathord{\text{hφ}}$, parameter of type $\mathord{\text{FinPlace}}\left(E\right) \to \mathord{\text{\_}}$ $\pi$, parameter $X$, assuming $F$ is a field and an instance of $\mathord{\text{EmbeddedNumberField}}\left(F\right)$ is available and $X$ belongs to $\mathord{\text{mostFrobenii}}\left(E\right)$ (denoted by $h$), For any parameter $\mathord{\text{ᶠ}}$, $y$, $\mathord{\text{in}}$, $\mathord{\text{mostFrobenii}}$, $F$, For any parameter $x$, if $\pi\left(\mathord{\text{x.w}}\right)$ equals $\mathord{\text{y.w}}$ and $\varphi\left(\mathord{\text{x.frob}}\right)$ equals $\mathord{\text{y.frob}}$, then $x$ belongs to $X$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(F\right)\right],\; \varphi,\; \mathord{\text{hφ}} : \mathord{\text{IsOpenEmbedding}}\left(\varphi\right),\; \pi : \mathord{\text{FinPlace}}\left(E\right) \to \mathord{\text{\_}},\; X,\; h : X \in \mathord{\text{mostFrobenii}}\left(E\right), \\
\forall\, \mathord{\text{ᶠ}}, y, \mathord{\text{in}}, \mathord{\text{mostFrobenii}}, F, \\
\forall\, x, \\
\pi\left(\mathord{\text{x.w}}\right) = \mathord{\text{y.w}}\;\Longrightarrow \\
\varphi\left(\mathord{\text{x.frob}}\right) = \mathord{\text{y.frob}}\;\Longrightarrow \\
x \in X
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma mostFrobenii_push {F} [Field F] [EmbeddedNumberField F] {φ} (hφ : IsOpenEmbedding φ) (π :
  FinPlace E → _) {X} (h : X ∈ mostFrobenii E) : ∀ᶠ y in mostFrobenii F, ∀ x, π x.w = y.w →
  φ x.frob = y.frob → x ∈ X
```

## `dense_of_mostFrobenii`

**Lemma**

For any parameter $p$, parameter of type $\forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{mostFrobenii}}, E,\quad p\left(\mathord{\text{x.frob}}\right)$ $h$, $\mathord{\text{Dense}}\left(\mathord{\text{Set.ofPred}}\left(p\right)\right)$ holds.

$$
\begin{gathered}
\forall\, p,\; h : \forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{mostFrobenii}}, E,\quad p\left(\mathord{\text{x.frob}}\right), \\
\mathord{\text{Dense}}\left(\mathord{\text{Set.ofPred}}\left(p\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma dense_of_mostFrobenii {p} (h : ∀ᶠ x in mostFrobenii E, p x.frob) : Dense (Set.ofPred p)
```

## `Instance 1`

**Typeclass instance**

Given parameter $g$, provide an instance of $\mathord{\text{NeBot}}\left(\mathord{\text{mostFrobeniiAt}}\left(E, g\right)\right)$.

$$
\mathord{\text{NeBot}}\left(\mathord{\text{mostFrobeniiAt}}\left(E, g\right)\right)
$$

**Lean declaration (line 82)**

```lean
instance {g} : NeBot (mostFrobeniiAt E g)
```

## Lean context

```lean
open QZChar Filter QuotientGroup Subgroup Topology

variable {E : Type} [Field E] [EmbeddedNumberField E]

attribute [local simp] Set.Nonempty
```
