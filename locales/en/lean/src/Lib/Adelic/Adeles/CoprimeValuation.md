# Mathematical notes on `CoprimeValuation.lean`

Source file `src/Lib/Adelic/Adeles/CoprimeValuation.lean`

Declarations identified: 69.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Places, completions, adeles, integral adeles, maps under field embeddings, CM
> conjugation.

## `PlaceEmbedding`

> A choice, for each infinite place w of E, of a complex embedding Φ w of E that induces w.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 16)**

```lean
class PlaceEmbedding (E : Type*) [Field E] where
  Φ : _ → E →+* ℂ
  mk_Φ w : InfinitePlace.mk (Φ w) = w
```

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 24)**

```lean
instance (priority := low) (E : Type*) [Field E] : PlaceEmbedding E :=
  ⟨_, InfinitePlace.mk_embedding⟩
```

## `CMType`

> E is a CM number field equipped with a CM type: for each infinite place w of E, a chosen
> complex embedding of E that induces w.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 29)**

```lean
class CMType (E : Type*) [Field E] extends NumberField E, IsCMField E, PlaceEmbedding E
```

## `FinPlace`

> The set of finite places of E, that is, nonzero prime ideals of its ring of integers.

**Abbreviation**

Given type $E$, $E$ is a field, define $\mathord{\text{FinPlace}}\left(E\right)$ as $\mathord{\text{HeightOneSpectrum}}\left(\mathord{\text{𝓞}}\left(E\right)\right)$.

$$
\mathord{\text{FinPlace}}\left(E\right) = \mathord{\text{HeightOneSpectrum}}\left(\mathord{\text{𝓞}}\left(E\right)\right)
$$

**Lean declaration (line 32)**

```lean
abbrev FinPlace (E : Type*) [Field E] := HeightOneSpectrum (𝓞 E)
```

## `𝔸f`

> The ring of finite adeles of the number field E.

**Abbreviation**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, define $\mathord{\text{𝔸f}}\left(E\right)$ as $\mathord{\text{FiniteAdeleRing}}\left(\mathord{\text{𝓞}}\left(E\right), E\right)$.

$$
\mathord{\text{𝔸f}}\left(E\right) = \mathord{\text{FiniteAdeleRing}}\left(\mathord{\text{𝓞}}\left(E\right), E\right)
$$

**Lean declaration (line 35)**

```lean
abbrev 𝔸f (E : Type*) [Field E] [NumberField E] := FiniteAdeleRing (𝓞 E) E
```

## `𝔸`

> The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the finite adeles: the
> adele ring of E when E is totally complex.

**Abbreviation**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, define $\mathord{\text{𝔸}}\left(E\right)$ as $\left(\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{C}\right) \times \mathord{\text{𝔸f}}\left(E\right)$.

$$
\mathord{\text{𝔸}}\left(E\right) = \left(\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{C}\right) \times \mathord{\text{𝔸f}}\left(E\right)
$$

**Lean declaration (line 39)**

```lean
abbrev 𝔸 (E : Type*) [Field E] [NumberField E] := (InfinitePlace E → ℂ) × 𝔸f E
```

## `toAdele`

> The diagonal embedding of E in its adeles, given at the infinite places by the chosen embeddings
> Φ w.

**Definition**

Given an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available, define $\mathord{\text{toAdele}}$ as $\mathord{\text{.prod}}\left(\mathord{\text{.pi}}\left(\Phi\right), \mathord{\text{algebraMap}}\,\ldots\right)$ with values of type $E \mathbin{\text{→+*}} \mathord{\text{𝔸}}\left(E\right)$.

$$
\mathord{\text{toAdele}} = \mathord{\text{.prod}}\left(\mathord{\text{.pi}}\left(\Phi\right), \mathord{\text{algebraMap}}\,\ldots\right)
$$

**Lean declaration (line 46)**

```lean
@[simps! apply_fst apply_snd] def toAdele [PlaceEmbedding E] : E →+* 𝔸 E :=
  .prod (.pi Φ) (algebraMap ..)
```

## `Instance 2`

**Typeclass instance**

Given an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available, provide an instance of $\mathord{\text{Coe}}\left(E, \mathord{\text{𝔸}}\left(E\right)\right)$.

$$
\mathord{\text{Coe}}\left(E, \mathord{\text{𝔸}}\left(E\right)\right)
$$

**Lean declaration (line 49)**

```lean
instance [PlaceEmbedding E] : Coe E (𝔸 E)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Coe}}\left(E, \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{Coe}}\left(E, \mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 51)**

```lean
instance : Coe E (𝔸f E)
```

## `LocField`

> The completion E_w of E at the finite place w.

**Abbreviation**

define $\mathord{\text{LocField}}$ as $\mathord{\text{w.adicCompletion}}\left(E\right)$.

$$
\mathord{\text{LocField}} = \mathord{\text{w.adicCompletion}}\left(E\right)
$$

**Lean declaration (line 54)**

```lean
abbrev LocField := w.adicCompletion E
```

## `LocInt`

> The ring of integers of the completion E_w of E at the finite place w.

**Abbreviation**

define $\mathord{\text{LocInt}}$ as $\mathord{\text{w.adicCompletionIntegers}}\left(E\right)$.

$$
\mathord{\text{LocInt}} = \mathord{\text{w.adicCompletionIntegers}}\left(E\right)
$$

**Lean declaration (line 57)**

```lean
abbrev LocInt := w.adicCompletionIntegers E
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{CommSemiring}}\left(\mathord{\text{LocInt}}\left(w\right)\right)$.

$$
\mathord{\text{CommSemiring}}\left(\mathord{\text{LocInt}}\left(w\right)\right)
$$

**Lean declaration (line 59)**

```lean
instance : CommSemiring (LocInt w)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{IsLocalRing}}\left(\mathord{\text{LocInt}}\left(w\right), \mathord{\text{CommRing.toCommSemiring.toSemiring}}\right)$.

$$
\mathord{@}\mathord{\text{IsLocalRing}}\left(\mathord{\text{LocInt}}\left(w\right), \mathord{\text{CommRing.toCommSemiring.toSemiring}}\right)
$$

**Lean declaration (line 61)**

```lean
instance : @IsLocalRing (LocInt w) CommRing.toCommSemiring.toSemiring
```

## `ResField`

> The residue field of the completion E_w of E at the finite place w.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 64)**

```lean
@[instance_reducible] def ResField := ResidueField (LocInt w) deriving Field, Algebra (𝓞 E)
```

## `FinPlace.q`

> The absolute norm of the prime ideal w, that is, the order of its residue field.

**Abbreviation**

define $\mathord{\text{FinPlace.q}}$ as $\mathord{\text{w.1.absNorm}}$.

$$
\mathord{\text{FinPlace.q}} = \mathord{\text{w.1.absNorm}}
$$

**Lean declaration (line 67)**

```lean
abbrev FinPlace.q := w.1.absNorm
```

## `FinPlace.one_lt_q`

**Lemma**

$1$ is less than $\mathord{\text{w.q}}$.

$$
1 < \mathord{\text{w.q}}
$$

**Lean declaration (line 69)**

```lean
@[simp] lemma FinPlace.one_lt_q : 1 < w.q
```

## `FinPlace.q_bounds`

**Lemma**

$0$ is less than $\mathord{\text{w.q}} - 1$ and ($\mathord{\text{w.q}}$ does not equal $0$ and ($1$ is less than or equal to $\mathord{\text{w.q}}$ and $0$ is less than $\mathord{\text{w.q}}$)).

$$
0 < \mathord{\text{w.q}} - 1 \land \mathord{\text{w.q}} \ne 0 \land 1 \le \mathord{\text{w.q}} \land 0 < \mathord{\text{w.q}}
$$

**Lean declaration (line 71)**

```lean
@[simp] lemma FinPlace.q_bounds : 0 < w.q - 1 ∧ w.q ≠ 0 ∧ 1 ≤ w.q ∧ 0 < w.q
```

## `uniformizer`

> A chosen uniformiser of the completion of E at the finite place w.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 74)**

```lean
def uniformizer :=
  Units.mk0 (w.valuedAdicCompletion_surjective E (exp (-1))).choose (by grind [exp_pos])
```

## `v_uniformizer`

**Lemma**

$v\left(\mathord{\text{uniformizer}}\left(w\right).1\right)$ equals $\mathord{\text{exp}}\left(-1\right)$.

$$
v\left(\mathord{\text{uniformizer}}\left(w\right).1\right) = \mathord{\text{exp}}\left(-1\right)
$$

**Lean declaration (line 77)**

```lean
@[simp] lemma v_uniformizer : v (uniformizer w).1 = exp (-1)
```

## `evalAt`

> The ring homomorphism sending a finite adele to its component in E_w.

**Definition**

define $\mathord{\text{evalAt}}$ as $\mathord{\text{evalRingHom}}\left(v \mapsto \mathord{\text{LocField}}\left(v\right), w\right)$ with values of type $\mathord{\text{𝔸f}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{LocField}}\left(w\right)$.

$$
\mathord{\text{evalAt}} = \mathord{\text{evalRingHom}}\left(v \mapsto \mathord{\text{LocField}}\left(v\right), w\right)
$$

**Lean declaration (line 80)**

```lean
def evalAt : 𝔸f E →+* LocField w := evalRingHom (fun v ↦ LocField v) w
```

## `evalAt_apply`

**Lemma**

For any parameter $x$, $\mathord{\text{evalAt}}\left(w, x\right)$ equals $x\left(w\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{evalAt}}\left(w, x\right) = x\left(w\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
@[simp] lemma evalAt_apply x : evalAt w x = x w
```

## `singleAdele`

> The map sending a in E_w to the finite adele with component a at w and 0 elsewhere, a ring
> homomorphism that does not preserve 1.

This declaration is shown in the original Lean. Unsupported term *.

**Lean declaration (line 87)**

```lean
def singleAdele : LocField w →ₙ+* 𝔸f E :=
    ⟨⟨.single LocInt w, (Subtype.ext <| Pi.single_mul w · ·)⟩, single_zero .., single_add _ _⟩
```

## `singleAdele_same`

**Lemma**

For any parameter $x$, $\mathord{\text{singleAdele}}\left(w, x, w\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{singleAdele}}\left(w, x, w\right) = x
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
@[simp] lemma singleAdele_same x : singleAdele w x w = x
```

## `singleAdele_of_ne`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $v$, $w$, parameter $x$, assuming $v$ does not equal $w$ (denoted by $h$), $\mathord{\text{singleAdele}}\left(w, x, v\right)$ equals $0$.

$$
\begin{gathered}
\forall\, v, w : \mathord{\text{FinPlace}}\left(E\right),\; h : v \ne w,\; x, \\
\mathord{\text{singleAdele}}\left(w, x, v\right) = 0
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
@[simp] lemma singleAdele_of_ne {v w : FinPlace E} (h : v ≠ w) x : singleAdele w x v = 0
```

## `Ô`

> The subring Ô of finite adeles of E that are integral at every finite place.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 96)**

```lean
def Ô (E : Type*) [Field E] [NumberField E] := ⨅ w : FinPlace E, (LocInt w).1.comap (evalAt w)
```

## `mem_Ô`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$ if and only if (For any parameter $w$, $v\left(x\left(w\right)\right)$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{Ô}}\left(E\right) \iff \left(\forall\, w,\quad v\left(x\left(w\right)\right) \le 1\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma mem_Ô {x} : x ∈ Ô E ↔ ∀ w, v (x w) ≤ 1
```

## `reduceAt`

> Reduction modulo w: the ring homomorphism from the integral finite adeles to the residue
> field at w.

**Definition**

define $\mathord{\text{reduceAt}}$ as $\mathord{\text{residue}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{evalAt}}\left(w\right).\mathord{\text{domRestrict}}\left(\mathord{\text{\_}}\right).\mathord{\text{codRestrict}}\left(\mathord{\text{\_}}, \left(\mathord{\text{mem\_Ô.1}}\left(\mathord{\cdot}.2, w\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{Ô}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{ResField}}\left(w\right)$.

$$
\mathord{\text{reduceAt}} = \mathord{\text{residue}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\left(\mathord{\text{evalAt}}\left(w\right).\mathord{\text{domRestrict}}\left(\mathord{\text{\_}}\right).\mathord{\text{codRestrict}}\left(\mathord{\text{\_}}, \left(\mathord{\text{mem\_Ô.1}}\left(\mathord{\cdot}.2, w\right)\right)\right)\right)\right)
$$

**Lean declaration (line 102)**

```lean
def reduceAt : Ô E →+* ResField w :=
  (residue _).comp (((evalAt w).domRestrict _).codRestrict _ (mem_Ô.1 ·.2 w))
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasurableSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)$.

$$
\mathord{\text{MeasurableSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)
$$

**Lean declaration (line 105)**

```lean
instance : MeasurableSpace (LocField w)
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{BorelSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)$.

$$
\mathord{\text{BorelSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)
$$

**Lean declaration (line 107)**

```lean
instance : BorelSpace (LocField w)
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{MeasurableSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{MeasurableSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 109)**

```lean
instance : MeasurableSpace (𝔸f E)
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{BorelSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{BorelSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 111)**

```lean
instance : BorelSpace (𝔸f E)
```

## `starRingOfInvolution`

> The structure of ring with involution on a commutative ring R given by a ring endomorphism
> whose square is the identity.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 115)**

```lean
abbrev starRingOfInvolution {R} [CommRing R] (star : R →+* R) (star_involutive :
  (⇑star).Involutive) : StarRing R := by refine' { star, .. } <;> grind
```

## `v_algebraMap_eq_valuation`

**Lemma**

$v\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(w'\right), x\right)\right)$ equals $\mathord{\text{w'.valuation}}\left(K, x\right)$.

$$
v\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(w'\right), x\right)\right) = \mathord{\text{w'.valuation}}\left(K, x\right)
$$

**Lean declaration (line 118)**

```lean
@[local simp] lemma v_algebraMap_eq_valuation : v (algebraMap K (LocField w') x) =
  w'.valuation K x
```

## `mem_LocInt`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{LocInt}}\left(w'\right)$ if and only if $v\left(x\right)$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{LocInt}}\left(w'\right) \iff v\left(x\right) \le 1
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma mem_LocInt {x} : x ∈ LocInt w' ↔ v x ≤ 1
```

## `v_algebraMap_eq_intValuation`

**Lemma**

$v\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(w\right), x\right)\right)$ equals $\mathord{\text{w.intValuation}}\left(x\right)$.

$$
v\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(w\right), x\right)\right) = \mathord{\text{w.intValuation}}\left(x\right)
$$

**Lean declaration (line 125)**

```lean
lemma v_algebraMap_eq_intValuation : v (algebraMap K (LocField w) x) =
  w.intValuation x
```

## `v_algebraMap_eq_one`

**Lemma**

For any parameter $x$, assuming $x$ does not belong to $\mathord{\text{w.1}}$ (denoted by $h$), $v\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(w\right), x\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x,\; h : x \notin \mathord{\text{w.1}}, \\
v\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(w\right), x\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma v_algebraMap_eq_one {x} (h : x ∉ w.1) : v (algebraMap K (LocField w) x) = 1
```

## `continuous_v`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(v : \mathord{\text{LocField}}\left(w\right) \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(v : \mathord{\text{LocField}}\left(w\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 132)**

```lean
@[local fun_prop] lemma continuous_v : Continuous (v : LocField w → _)
```

## `finite_natCast_mem`

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 135)**

```lean
lemma finite_natCast_mem n [NeZero n] : {v : FinPlace K | Nat.cast n ∈ v.1}.Finite := by
  simp [← dvd_span_singleton, finite_factors, NeZero.ne]
```

## `FinPlace.comap`

> For f: K → L and a finite place w of L, the finite place of K below w: the preimage under f
> of the prime ideal w.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 140)**

```lean
def FinPlace.comap (w : FinPlace L) : FinPlace K := let := f.toAlgebra; w.under _
```

## `FinPlace.below`

> For an extension L/K, the finite place of K below the finite place w of L.

**Abbreviation**

Given parameter $K$, $K$ is a field, an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available, parameter $w$, define $\mathord{\text{FinPlace.below}}\left(K, w\right)$ as $\mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\left(K, L\right), w\right)$.

$$
\mathord{\text{FinPlace.below}}\left(K, w\right) = \mathord{\text{comap}}\left(\mathord{\text{algebraMap}}\left(K, L\right), w\right)
$$

**Lean declaration (line 145)**

```lean
abbrev FinPlace.below K [Field K] [Algebra K L] w := comap (algebraMap K L) w
```

## `DenseRange.eq`

> Two continuous maps to a Hausdorff space that agree on the image of a map with dense range
> are equal.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 149)**

```lean
lemma DenseRange.eq {X Y ι} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {e : ι → X}
  (D : DenseRange e) {f g : X → Y} (h : ∀ a, f (e a) = g (e a) := by aesop) (a : Continuous f := by
  fun_prop) (b : Continuous g := by fun_prop) x : f x = g x := D.induction_on x (isClosed_eq a b) h
```

## `locMap`

> For f: K → L and a finite place w of L above u, the continuous ring homomorphism K_u → L_w
> extending f.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 155)**

```lean
def locMap := let := f.toAlgebra; have := LiesOver.mk congr($h.1).symm
  (equiv L w).symm.toRingHom.comp ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L
    ..).continuous).comp (equiv K u).toRingHom)
```

## `continuous_locMap`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{locMap}}\left(f, h\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{locMap}}\left(f, h\right)\right)
$$

**Lean declaration (line 159)**

```lean
@[fun_prop] lemma continuous_locMap :
    Continuous (locMap f h)
```

## `locMap_algebraMap`

**Lemma**

$\mathord{\text{locMap}}\left(f, h, \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}, x\right)\right)$ equals $\mathord{\text{algebraMap}}\left(L, \mathord{\text{\_}}, f\left(x\right)\right)$.

$$
\mathord{\text{locMap}}\left(f, h, \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}, x\right)\right) = \mathord{\text{algebraMap}}\left(L, \mathord{\text{\_}}, f\left(x\right)\right)
$$

**Lean declaration (line 162)**

```lean
@[simp] lemma locMap_algebraMap : locMap f h (algebraMap K _ x) = algebraMap L _ (f x)
```

## `exists_v_locMap_eq_pow`

**Lemma**

There exists parameter $e$ such that $e$ does not equal $0$ and (For any parameter $x$, $v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right)$ equals $v\left(x\right)^{e}$).

$$
\exists\, e,\quad e \ne 0 \land \left(\forall\, x,\quad v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right) = v\left(x\right)^{e}\right)
$$

**Lean declaration (line 167)**

```lean
lemma exists_v_locMap_eq_pow : ∃ e ≠ 0, ∀ x, v (locMap f h x) = v x ^ e
```

## `v_locMap_le_one`

**Lemma**

For any parameter $x$, $v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right)$ is less than or equal to $1$ if and only if $v\left(x\right)$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, x, \\
v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right) \le 1 \iff v\left(x\right) \le 1
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
@[simp] lemma v_locMap_le_one {x} : v (locMap f h x) ≤ 1 ↔ v x ≤ 1
```

## `isEquiv_comap_locMap`

**Lemma**

$\mathord{\text{v.comap}}\left(\mathord{\text{locMap}}\left(f, h\right)\right).\mathord{\text{IsEquiv}}\left(v\right)$ holds.

$$
\mathord{\text{v.comap}}\left(\mathord{\text{locMap}}\left(f, h\right)\right).\mathord{\text{IsEquiv}}\left(v\right)
$$

**Lean declaration (line 174)**

```lean
lemma isEquiv_comap_locMap : (v.comap (locMap f h)).IsEquiv v
```

## `v_locMap_eq_of_isUnit_log`

**Lemma**

For any parameter $x$, assuming There exists parameter $z$ such that $\mathord{\text{IsUnit}}\left(v\left(\mathord{\text{locMap}}\left(f, h, z\right)\right).\mathord{\text{log}}\right)$ holds (denoted by $s$), $v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right)$ equals $v\left(x\right)$.

$$
\begin{gathered}
\forall\, s : \exists\, z,\quad \mathord{\text{IsUnit}}\left(v\left(\mathord{\text{locMap}}\left(f, h, z\right)\right).\mathord{\text{log}}\right),\; x, \\
v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right) = v\left(x\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma v_locMap_eq_of_isUnit_log (s : ∃ z, IsUnit (v (locMap f h z)).log) x : v (locMap f h x) =
  v x
```

## `v_locMap_eq_of_surjective`

**Lemma**

For any parameter of type $\Uparrow f.\mathord{\text{Surjective}}$ $s$, For any parameter $x$, $v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right)$ equals $v\left(x\right)$.

$$
\begin{gathered}
\forall\, s : \Uparrow f.\mathord{\text{Surjective}}, \\
\forall\, x, \\
v\left(\mathord{\text{locMap}}\left(f, h, x\right)\right) = v\left(x\right)
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma v_locMap_eq_of_surjective (s : (⇑f).Surjective) : ∀ x, v (locMap f h x) = v x
```

## `tendsto_place_comap_cofinite`

**Lemma**

$\mathord{\text{Tendsto}}\left(\mathord{\text{FinPlace.comap}}\left(f\right), \mathord{\text{cofinite}}, \mathord{\text{cofinite}}\right)$ holds.

$$
\mathord{\text{Tendsto}}\left(\mathord{\text{FinPlace.comap}}\left(f\right), \mathord{\text{cofinite}}, \mathord{\text{cofinite}}\right)
$$

**Lean declaration (line 184)**

```lean
lemma tendsto_place_comap_cofinite :
  Tendsto (FinPlace.comap f) cofinite cofinite
```

## `adeleMap`

> For an embedding f: K → L of number fields, the induced ring homomorphism from the finite
> adeles of K to those of L; it gives base change and the Galois action.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 191)**

```lean
def adeleMap : 𝔸f K →+* 𝔸f L := mapAlongRingHom LocField LocField _ (tendsto_place_comap_cofinite f)
  (fun _ ↦ locMap f rfl) (by simp [MapsTo, mem_LocInt])
```

## `finAdeleIncl`

> For an extension of number fields L over K, the inclusion of the finite adeles of K in those
> of L.

**Abbreviation**

Given an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available, define $\mathord{\text{finAdeleIncl}}$ as $\mathord{\text{adeleMap}}\left(\mathord{\text{algebraMap}}\left(K, L\right)\right)$.

$$
\mathord{\text{finAdeleIncl}} = \mathord{\text{adeleMap}}\left(\mathord{\text{algebraMap}}\left(K, L\right)\right)
$$

**Lean declaration (line 197)**

```lean
abbrev finAdeleIncl [Algebra K L] := adeleMap (algebraMap K L)
```

## `adeleMap_apply`

**Lemma**

For any parameter $x$, $\mathord{\text{adeleMap}}\left(f, x, w\right)$ equals $\mathord{\text{locMap}}\left(f, h, x\left(u\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{adeleMap}}\left(f, x, w\right) = \mathord{\text{locMap}}\left(f, h, x\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma adeleMap_apply x : adeleMap f x w = locMap f h (x u)
```

## `continuous_adeleMap`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{adeleMap}}\left(f\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{adeleMap}}\left(f\right)\right)
$$

**Lean declaration (line 201)**

```lean
@[fun_prop] lemma continuous_adeleMap : Continuous (adeleMap f)
```

## `adeleMap_algebraMap`

**Lemma**

$\mathord{\text{adeleMap}}\left(f, x\right)$ equals $f\left(x\right)$.

$$
\mathord{\text{adeleMap}}\left(f, x\right) = f\left(x\right)
$$

**Lean declaration (line 204)**

```lean
@[simp] lemma adeleMap_algebraMap : adeleMap f x = f x
```

## `Instance 10`

**Typeclass instance**

provide an instance of $\mathord{\text{StarRing}}\left(\mathord{\text{𝓞}}\left(E\right)\right)$.

$$
\mathord{\text{StarRing}}\left(\mathord{\text{𝓞}}\left(E\right)\right)
$$

**Lean declaration (line 206)**

```lean
instance : StarRing (𝓞 E)
```

## `coe_star_ringOfIntegers`

**Lemma**

For any parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $x$, $\mathord{\text{star}}\left(x\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{x.val}}\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝓞}}\left(E\right), \\
\mathord{\text{star}}\left(x\right) = \mathord{\text{star}}\left(\mathord{\text{x.val}}\right)
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
@[simp, norm_cast] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val
```

## `map_star_complex`

**Lemma**

For any parameter of type $E \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, parameter $x$, $\varphi\left(\mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{star}}\left(\varphi\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \varphi : E \mathbin{\text{→+*}} \mathbb{C},\; x, \\
\varphi\left(\mathord{\text{star}}\left(x\right)\right) = \mathord{\text{star}}\left(\varphi\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
@[simp] lemma map_star_complex (φ : E →+* ℂ) x :
    φ (star x) = star (φ x)
```

## `map_star_CM`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{IsCMField}}\left(K\right)$ is available and an instance of $\mathord{\text{IsCMField}}\left(L\right)$ is available, $f\left(\mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{star}}\left(f\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(K\right)\right],\; \left[\mathord{\text{IsCMField}}\left(L\right)\right],\; x, \\
f\left(\mathord{\text{star}}\left(x\right)\right) = \mathord{\text{star}}\left(f\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 214)**

```lean
lemma map_star_CM [IsCMField K] [IsCMField L] x : f (star x) = star (f x)
```

## `Instance 11`

**Typeclass instance**

provide an instance of $\mathord{\text{InvolutiveStar}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$.

$$
\mathord{\text{InvolutiveStar}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)
$$

**Lean declaration (line 217)**

```lean
instance : InvolutiveStar (FinPlace E)
```

## `FinPlace.IsSplit`

> The finite place w of the CM field E is split over the maximal real subfield: it differs
> from its complex conjugate.

**Definition of the proposition**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, $\mathord{\text{star}}\left(w\right)$ does not equal $w$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{FinPlace}}\left(E\right), \\
\mathord{\text{star}}\left(w\right) \ne w
\end{gathered}
$$

**Lean declaration (line 222)**

```lean
abbrev FinPlace.IsSplit (w : FinPlace E) := star w ≠ w
```

## `mem_star_place`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{star}}\left(w\right).1$ if and only if $\mathord{\text{star}}\left(x\right)$ belongs to $\mathord{\text{w.1}}$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{star}}\left(w\right).1 \iff \mathord{\text{star}}\left(x\right) \in \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 226)**

```lean
@[simp] lemma mem_star_place {x} : x ∈ (star w).1 ↔ star x ∈ w.1
```

## `StablyUnram`

> The hypothesis on a CM field E, called stably unramified, that E contains a primitive root
> of unity of order 5040 = 7!.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 231)**

```lean
class StablyUnram [IsCMField E] where exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040
```

## `StablyUnram.exists_i_c₀`

> If the CM field E contains a primitive 5040-th root of unity, then O_E contains i with i² =
> −1, ī = −i, and ω with ω + ω̄ = 1, ωω̄ = 2.

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, There exists parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $i$, $\omega$ such that $i \cdot i$ equals $-1$ and ($\mathord{\text{star}}\left(i\right)$ equals $-i$ and ($\omega + \mathord{\text{star}}\left(\omega\right)$ equals $1$ and $\omega \cdot \mathord{\text{star}}\left(\omega\right)$ equals $2$)).

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{StablyUnram}}\left(E\right)\right], \\
\exists\, i, \omega : \mathord{\text{𝓞}}\left(E\right),\quad i \cdot i = -1 \land \mathord{\text{star}}\left(i\right) = -i \land \omega + \mathord{\text{star}}\left(\omega\right) = 1 \land \omega \cdot \mathord{\text{star}}\left(\omega\right) = 2
\end{gathered}
$$

**Lean declaration (line 235)**

```lean
lemma StablyUnram.exists_i_c₀ [h : StablyUnram E] : ∃ i ω : 𝓞 E, i * i = -1 ∧ star i = -i ∧
  ω + star ω = 1 ∧ ω * star ω = 2
```

## `StablyUnram.exists_isUnit_sub_star`

**Lemma**

assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, There exists parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $y$ such that $\mathord{\text{IsUnit}}\left(y - \mathord{\text{star}}\left(y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right], \\
\exists\, y : \mathord{\text{𝓞}}\left(E\right),\quad \mathord{\text{IsUnit}}\left(y - \mathord{\text{star}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 245)**

```lean
lemma StablyUnram.exists_isUnit_sub_star [StablyUnram E] : ∃ y : 𝓞 E, IsUnit (y - star y)
```

## `conjLoc`

> For finite places u, w with ū = w, the homomorphism E_u → E_w of completions induced by
> complex conjugation.

**Definition**

define $\mathord{\text{conjLoc}}$ as $\mathord{\text{locMap}}\left(\mathord{\text{starRingEnd}}\left(E\right), \mathord{\text{star\_eq\_iff\_star\_eq.1}}\left(h\right)\right)$.

$$
\mathord{\text{conjLoc}} = \mathord{\text{locMap}}\left(\mathord{\text{starRingEnd}}\left(E\right), \mathord{\text{star\_eq\_iff\_star\_eq.1}}\left(h\right)\right)
$$

**Lean declaration (line 250)**

```lean
def conjLoc := locMap (starRingEnd E) (star_eq_iff_star_eq.1 h)
```

## `v_conjLoc`

**Lemma**

For any parameter $x$, $v\left(\mathord{\text{conjLoc}}\left(h, x\right)\right)$ equals $v\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
v\left(\mathord{\text{conjLoc}}\left(h, x\right)\right) = v\left(x\right)
\end{gathered}
$$

**Lean declaration (line 252)**

```lean
@[simp] lemma v_conjLoc x : v (conjLoc h x) = v x
```

## `valuation_star`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, parameter $x$, $\mathord{\text{star}}\left(w\right).\mathord{\text{valuation}}\left(E, \mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{w.valuation}}\left(E, x\right)$.

$$
\begin{gathered}
\forall\, w : \mathord{\text{FinPlace}}\left(E\right),\; x, \\
\mathord{\text{star}}\left(w\right).\mathord{\text{valuation}}\left(E, \mathord{\text{star}}\left(x\right)\right) = \mathord{\text{w.valuation}}\left(E, x\right)
\end{gathered}
$$

**Lean declaration (line 255)**

```lean
@[simp] lemma valuation_star (w : FinPlace E) x : (star w).valuation E (star x) = w.valuation E
  x
```

## `Nat.Coprime.valuation_eq_one`

**Lemma**

For any parameter $\Omega$, parameter of type $\mathord{\text{ValuationSubring}}\left(\Omega\right)$ $B$, natural number $p$, $q$, parameter of type $\mathord{\text{p.Coprime}}\left(q\right)$ $\mathord{\text{hq}}$, assuming $\Omega$ is a field and $\mathord{\text{B.valuation}}\left(p\right)$ is less than $1$ (denoted by $h$), $\mathord{\text{B.valuation}}\left(q\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \Omega,\; \left[\mathord{\text{Field}}\left(\Omega\right)\right],\; B : \mathord{\text{ValuationSubring}}\left(\Omega\right),\; p, q\in \mathbb{N},\; \mathord{\text{hq}} : \mathord{\text{p.Coprime}}\left(q\right),\; h : \mathord{\text{B.valuation}}\left(p\right) < 1, \\
\mathord{\text{B.valuation}}\left(q\right) = 1
\end{gathered}
$$

**Lean declaration (line 260)**

```lean
lemma Nat.Coprime.valuation_eq_one {Ω} [Field Ω] {B : ValuationSubring Ω} {p q : ℕ} (hq :
  p.Coprime q) (h : B.valuation p < 1) : B.valuation q = 1
```

## Lean context

```lean
noncomputable section

open Ideal _root_.IsDedekindDomain Set Classical Filter IsLocalRing NumberField RestrictedProduct
  Valued WithZero WithZeroTopology Ideal.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  UniformSpace.Completion adicCompletion

attribute [simp] mk_Φ

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E) {K L : Type*} [Field K]
  [NumberField K] [Field L] [NumberField L] (f : K →+* L) {w' : FinPlace K} (x : 𝓞 K) (x : K)

set_option synthInstance.maxHeartbeats 200000 in

variable {w : FinPlace K} (x : 𝓞 K)

section

variable {u} {w : FinPlace L} (h : w.comap f = u) (x : K) [IsCMField E]

attribute [irreducible] locMap

variable (K L) in

variable {u w : FinPlace E} (h : star u = w)

variable (E) in

end
```
