# Mathematical notes on `NameModulus.lean`

Source file `src/Lib/Weil/MixedModel/NameModulus.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: Moduli prime to their conjugate; theta kernel of a polynomial and function modulo m.
> Reduction of integral adeles modulo m, lifted functions, primitive additive character modulo m.

## `Modulus`

> A modulus: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible
> by both w and w̄.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 19)**

```lean
structure Modulus E [Field E] [NumberField E] [IsCMField E] where
  ideal : Ideal (𝓞 E)
  ne_bot : ideal ≠ ⊥
  not_le_star (w : FinPlace E) : ideal ≤ w → ¬ideal ≤ star w
```

## `ResRing`

> The residue ring O_E/𝔪 of the modulus 𝔪.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 33)**

```lean
abbrev ResRing (𝔪 : Modulus E) := _ ⧸ 𝔪.ideal
```

## `Instance 1`

**Typeclass instance**

Given parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{𝔪.ResRing}}\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{𝔪.ResRing}}\right)
$$

**Lean declaration (line 35)**

```lean
instance (𝔪 : Modulus E) : Fintype 𝔪.ResRing
```

## `places`

> The set of finite places of E that divide 𝔪.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 39)**

```lean
def places (𝔪 : Modulus E) := {w : FinPlace E | 𝔪.ideal ≤ w}
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{\_root\_.Finite}}\left(\mathord{\text{𝔪.places}}\right)$.

$$
\mathord{\text{\_root\_.Finite}}\left(\mathord{\text{𝔪.places}}\right)
$$

**Lean declaration (line 50)**

```lean
instance :
  _root_.Finite 𝔪.places
```

## `reduction`

> A chosen ring homomorphism Ô → O_E/𝔪 extending reduction on O_E, with kernel tÔ for an
> integral idele t equal to 1 off 𝔪.

**Definition**

define $\mathord{\text{reduction}}$ as $\mathord{\text{exists\_reduction\_and\_idele\_generator}}\left(\mathord{\text{𝔪.ne\_bot}}\right).\mathord{\text{choose}}$ with values of type $\mathord{\text{Ô}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{𝔪.ResRing}}$.

$$
\mathord{\text{reduction}} = \mathord{\text{exists\_reduction\_and\_idele\_generator}}\left(\mathord{\text{𝔪.ne\_bot}}\right).\mathord{\text{choose}}
$$

**Lean declaration (line 55)**

```lean
def reduction : Ô E →+* 𝔪.ResRing := (exists_reduction_and_idele_generator 𝔪.ne_bot).choose
```

## `liftFn`

> The function on finite adelic vectors equal to Ψ(x mod 𝔪) if x is integral at the places
> dividing 𝔪, read on those components, and 0 otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 59)**

```lean
@[simps -isSimp] def liftFn {n : Type _} : ((n → 𝔪.ResRing) → ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ := ⟨⟨fun Ψ
  x ↦ if h : ∀ i, idem 𝔪.places * x i ∈ _ then Ψ (𝔪.reduction ⟨_, h ·⟩) else 0, by aesop⟩, by aesop⟩
```

## `_root_.modDatum`

> The datum v ⊗ Ψ ⊗ vac on Hom(S,T): real part v, the function Ψ on matrices modulo 𝔪 named at
> the places dividing 𝔪, the vacuum elsewhere.

**Definition**

Given parameter $\Psi$, $v$, define $\mathord{\text{\_root\_.modDatum}}\left(\Psi, v\right)$ as $\mathord{\text{S.hom}}\left(T\right).\mathord{\text{integrated}}\left(v, \mathord{\text{Space.name}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi \circ \mathord{\text{vecToMat}}\right), \mathord{\text{Space.vacElem}}\left(\mathord{\text{\_}}\right)\right)\right)$.

$$
\mathord{\text{\_root\_.modDatum}}\left(\Psi, v\right) = \mathord{\text{S.hom}}\left(T\right).\mathord{\text{integrated}}\left(v, \mathord{\text{Space.name}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi \circ \mathord{\text{vecToMat}}\right), \mathord{\text{Space.vacElem}}\left(\mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 66)**

```lean
def _root_.modDatum Ψ v :=
  (S.hom T).integrated v (Space.name _ (𝔪.places) (𝔪.liftFn (Ψ ∘ vecToMat)) (Space.vacElem _))
```

## `_root_.modKernel`

> The theta kernel θ^{S,T}_{a,b}[Ψ, P](g, h) = θ(ω_{a,b}(g,h)(v_P ⊗ Ψ ⊗ vac)) of a function Ψ
> on matrices modulo 𝔪 and a polynomial P.

**Definition**

Given parameter $a$, $b$, $\mathord{\text{𝔪}}$, $\Psi$, $P$, define $\mathord{\text{\_root\_.modKernel}}\left(a, b, \mathord{\text{𝔪}}, \Psi, P\right)$ as $\left(\mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right), \left\langle \mathord{\cdot}, \mathord{\cdot} \right\rangle\right)\right)$.

$$
\mathord{\text{\_root\_.modKernel}}\left(a, b, \mathord{\text{𝔪}}, \Psi, P\right) = \left(\mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right), \left\langle \mathord{\cdot}, \mathord{\cdot} \right\rangle\right)\right)
$$

**Lean declaration (line 71)**

```lean
def _root_.modKernel a b 𝔪 Ψ P := (pairTheta S T a b (modDatum S T 𝔪 Ψ (polyVector _ P)) ⟨·, ·⟩)
```

## `generator`

> A chosen integral finite idele t, equal to 1 off 𝔪, such that tÔ is the kernel of reduction
> modulo 𝔪.

**Definition**

define $\mathord{\text{generator}}$ as $\mathord{\text{exists\_reduction\_and\_idele\_generator}}\left(\mathord{\text{𝔪.2}}\right).\mathord{\text{choose\_spec.2.2.choose}}$.

$$
\mathord{\text{generator}} = \mathord{\text{exists\_reduction\_and\_idele\_generator}}\left(\mathord{\text{𝔪.2}}\right).\mathord{\text{choose\_spec.2.2.choose}}
$$

**Lean declaration (line 80)**

```lean
def generator := (exists_reduction_and_idele_generator 𝔪.2).choose_spec.2.2.choose
```

## `disjoint_places_star`

**Lemma**

$\mathord{\text{𝔪.places.IsConjDisjoint}}$ holds.

$$
\mathord{\text{𝔪.places.IsConjDisjoint}}
$$

**Lean declaration (line 84)**

```lean
lemma disjoint_places_star : 𝔪.places.IsConjDisjoint
```

## `reduction_algebraMap`

> For a in O_E, the reduction map Ô → O_E/𝔪 sends the image of a in Ô to the class of a modulo
> 𝔪.

**Lemma**

For any parameter $a$, $\mathord{\text{𝔪.reduction}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_}}, a\right)\right)$ equals $a$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{𝔪.reduction}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_}}, a\right)\right) = a
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
@[simp] lemma reduction_algebraMap a : 𝔪.reduction (algebraMap (𝓞 E) _ a) = a
```

## `reduction_surjective`

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{𝔪.reduction}}\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{𝔪.reduction}}\right)
$$

**Lean declaration (line 90)**

```lean
lemma reduction_surjective : Surjective 𝔪.reduction
```

## `isValuationPair_resRing`

> For any a, b in O_E/𝔪 there is an idempotent e of O_E/𝔪 such that a and b both lie in the
> principal ideal generated by (1 − e)a + eb.

**Lemma**

$\mathord{@}\mathord{\text{IsValuationPair}}\left(\mathord{\text{𝔪.ResRing}}, \mathord{\text{\_}}, \top\right)$ holds.

$$
\mathord{@}\mathord{\text{IsValuationPair}}\left(\mathord{\text{𝔪.ResRing}}, \mathord{\text{\_}}, \top\right)
$$

**Lean declaration (line 94)**

```lean
lemma isValuationPair_resRing : @IsValuationPair 𝔪.ResRing _ ⊤
```

## `generator_spec`

> The chosen idele 𝗆 of the modulus 𝔪 is integral, has component 1 at every place not dividing
> 𝔪, and x in Ô reduces to 0 modulo 𝔪 if and only if 𝗆⁻¹x lies in Ô.

**Lemma**

$\uparrow \mathord{\text{𝔪.generator}}$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and ((For any parameter $w$, if $w$ does not belong to $\mathord{\text{𝔪.places}}$, then $\mathord{\text{𝔪.generator.1}}\left(w\right)$ equals $1$) and (For any parameter $x$, $\mathord{\text{𝔪.reduction}}\left(x\right)$ equals $0$ if and only if $\mathord{\text{𝔪.generator}}^{-1}.1 \cdot x$ belongs to $\mathord{\text{Ô}}\left(E\right)$)).

$$
\uparrow \mathord{\text{𝔪.generator}} \in \mathord{\text{Ô}}\left(E\right) \land \left(\forall\, w,\quad w \notin \mathord{\text{𝔪.places}} \Longrightarrow \mathord{\text{𝔪.generator.1}}\left(w\right) = 1\right) \land \left(\forall\, x,\quad \mathord{\text{𝔪.reduction}}\left(x\right) = 0 \iff \mathord{\text{𝔪.generator}}^{-1}.1 \cdot x \in \mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 99)**

```lean
lemma generator_spec : ↑𝔪.generator ∈ Ô E ∧ (∀ w ∉ 𝔪.places, 𝔪.generator.1 w = 1) ∧
    ∀ x, 𝔪.reduction x = 0 ↔ 𝔪.generator⁻¹.1 * x ∈ Ô E
```

## `valued_generator`

**Lemma**

For any parameter $w$, $\mathord{\text{Valued.v}}\left(\mathord{\text{𝔪.generator.1}}\left(w\right)\right)$ equals $\mathord{\text{.exp}}\left(-\mathord{\text{multiplicity}}\left(\mathord{\text{w.1}}, \mathord{\text{𝔪.ideal}}\right)\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{Valued.v}}\left(\mathord{\text{𝔪.generator.1}}\left(w\right)\right) = \mathord{\text{.exp}}\left(-\mathord{\text{multiplicity}}\left(\mathord{\text{w.1}}, \mathord{\text{𝔪.ideal}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma valued_generator w : Valued.v (𝔪.generator.1 w) = .exp (-multiplicity w.1 𝔪.ideal)
```

## `reduction_eq_zero_iff`

> An integral finite adele z reduces to zero in O_E/𝔪 if and only if it lies in the ideal of Ô
> generated by 𝔪.

**Lemma**

For any parameter $z$, $\mathord{\text{𝔪.reduction}}\left(z\right)$ equals $0$ if and only if $z$ belongs to $\mathord{\text{𝔪.ideal.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{𝔪.reduction}}\left(z\right) = 0 \iff z \in \mathord{\text{𝔪.ideal.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma reduction_eq_zero_iff {z} : 𝔪.reduction z = 0 ↔ z ∈ 𝔪.ideal.map (algebraMap ..)
```

## `reduction_congr`

**Lemma**

For any parameter $x$, $y$, assuming For any parameter $w$, if $w$ belongs to $\mathord{\text{𝔪.places}}$, then $\mathord{\text{x.1}}\left(w\right)$ equals $\mathord{\text{y.1}}\left(w\right)$ (denoted by $h$), $\mathord{\text{𝔪.reduction}}\left(x\right)$ equals $\mathord{\text{𝔪.reduction}}\left(y\right)$.

$$
\begin{gathered}
\forall\, x, y,\; h : \forall\, w,\quad w \in \mathord{\text{𝔪.places}} \Longrightarrow \mathord{\text{x.1}}\left(w\right) = \mathord{\text{y.1}}\left(w\right), \\
\mathord{\text{𝔪.reduction}}\left(x\right) = \mathord{\text{𝔪.reduction}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma reduction_congr {x y} (h : ∀ w ∈ 𝔪.places, x.1 w = y.1 w) : 𝔪.reduction x =
  𝔪.reduction y
```

## `reduction_idem_mul`

**Lemma**

$\mathord{\text{𝔪.reduction}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{idem\_mem\_Ô}}\left(\mathord{\text{𝔪.places}}\right) \right\rangle \cdot x\right)$ equals $\mathord{\text{𝔪.reduction}}\left(x\right)$.

$$
\mathord{\text{𝔪.reduction}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{idem\_mem\_Ô}}\left(\mathord{\text{𝔪.places}}\right) \right\rangle \cdot x\right) = \mathord{\text{𝔪.reduction}}\left(x\right)
$$

**Lean declaration (line 115)**

```lean
lemma reduction_idem_mul : 𝔪.reduction (⟨_, idem_mem_Ô 𝔪.places⟩ * x) = 𝔪.reduction x
```

## `liftFn_one`

**Lemma**

$\mathord{\text{𝔪.liftFn}}\left(1\right)$ equals $\mathord{\text{boxIndicator}}\left(n, \mathord{\text{𝔪.places}}\right)$.

$$
\mathord{\text{𝔪.liftFn}}\left(1\right) = \mathord{\text{boxIndicator}}\left(n, \mathord{\text{𝔪.places}}\right)
$$

**Lean declaration (line 119)**

```lean
lemma liftFn_one : 𝔪.liftFn 1 = boxIndicator n 𝔪.places
```

## `liftFn_single`

**Lemma**

For any parameter of type $n \to \mathord{\text{\_}}$ $\mathord{\text{x₀}}$, $\mathord{\text{𝔪.liftFn}}\left(\mathord{\text{Pi.single}}\left(\mathord{\text{𝔪.reduction}} \circ \mathord{\text{x₀}}, 1\right)\right)$ equals $\mathord{\text{cosetIndicator}}\left(\mathord{\text{𝔪.places}}, \mathord{\text{𝔪.generator}}, \left(\mathord{\text{x₀}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{x₀}} : n \to \mathord{\text{\_}}, \\
\mathord{\text{𝔪.liftFn}}\left(\mathord{\text{Pi.single}}\left(\mathord{\text{𝔪.reduction}} \circ \mathord{\text{x₀}}, 1\right)\right) = \mathord{\text{cosetIndicator}}\left(\mathord{\text{𝔪.places}}, \mathord{\text{𝔪.generator}}, \left(\mathord{\text{x₀}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma liftFn_single (x₀ : n → _) : 𝔪.liftFn (Pi.single (𝔪.reduction ∘ x₀) 1) =
  cosetIndicator 𝔪.places 𝔪.generator (x₀ ·)
```

## `apply_reduction_eq_of_algebraMap`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 127)**

```lean
lemma apply_reduction_eq_of_algebraMap {S} [CommRing S] {f : 𝔪.ResRing →+* S} {g : _ →+* S} (h :
  ∀ a : 𝓞 E, f a = g (algebraMap _
  _ a) := by aesop) : f (𝔪.reduction x) = g x := have ⟨_, a, d⟩ := 𝔪.ideal.ne_bot_iff.1 𝔪.2
  (exists_dvd_sub_algebraMap d x).rec fun _ ⟨_, e⟩ ↦
    sub_eq_iff_comm.1 e ▸ by simp_all [← h, eq_zero_iff_mem.2]
```

## `factor_reduction`

**Lemma**

For any parameter $\mathord{\text{𝔫}}$, parameter $h$, $\mathord{\text{factor}}\left(h, \mathord{\text{reduction}}\left(\mathord{\text{𝔫}}, x\right)\right)$ equals $\mathord{\text{𝔪.reduction}}\left(x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔫}},\; h, \\
\mathord{\text{factor}}\left(h, \mathord{\text{reduction}}\left(\mathord{\text{𝔫}}, x\right)\right) = \mathord{\text{𝔪.reduction}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
@[simp] lemma factor_reduction {𝔫} h : factor h (reduction 𝔫 x) = 𝔪.reduction x
```

## `isSchwartzBruhat_liftFn`

**Typeclass instance**

provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(\mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(\mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi\right)\right)
$$

**Lean declaration (line 146)**

```lean
instance isSchwartzBruhat_liftFn : IsSchwartzBruhat 𝔪.places (𝔪.liftFn Ψ)
```

## `localInner_liftFn`

> The inner product, over the places dividing 𝔪, of the lifts of two functions Ψ, Ψ' on
> (O_E/𝔪)^n is the mean over y ∈ (O_E/𝔪)^n of the conjugate of Ψ(y) times Ψ'(y).

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 154)**

```lean
lemma localInner_liftFn Ψ' : localInner 𝔪.places (𝔪.liftFn Ψ) (𝔪.liftFn Ψ') =
  star Ψ ⬝ᵥ Ψ' / Fintype.card (n → 𝔪.ResRing) := by
  let F := star Ψ * Ψ'
  have := (fourier_boxIndicator 0 0 (univ.sum F)
    (by simp [(AddGroup.addRight_bijective _).sum_comp])).symm.trans
    ((integral_finsetSum ⊤ fun y _ ↦ (isSchwartzBruhat_liftFn _ (F <| y + ·)).integrableOn
    continuous_one).trans (sum_eq_card_nsmul (𝔪.reduction_surjective.comp_left.forall.2 fun y ↦ by
    simpa [Pi.add_def, ← 𝔪.reduction_idem_mul (y _), ← map_add, -map_mul] using!
    setIntegral_add_mem (𝔪.liftFn F) (m := (y ·)) (by simp))))
  simp_all [localInner, F, dotProduct]
```

## `primAddChar`

> The additive character r ↦ ψ_f(ȷ α ᾱ t⁻¹ r̃) of O_E/𝔪, where t is the chosen idele
> generating 𝔪 and r̃ ∈ Ô lifts r.

**Definition**

define $\mathord{\text{primAddChar}}$ as $\mathord{\text{exists\_primitive\_residue\_addChar}}\left(\left\langle \mathord{\text{𝔪.reduction\_surjective}}, \mathord{\text{𝔪.generator\_spec.2.2}} \right\rangle, \mathord{\text{forall\_psi₀\_mul\_eq\_one\_iff}}\right).\mathord{\text{choose}}$.

$$
\mathord{\text{primAddChar}} = \mathord{\text{exists\_primitive\_residue\_addChar}}\left(\left\langle \mathord{\text{𝔪.reduction\_surjective}}, \mathord{\text{𝔪.generator\_spec.2.2}} \right\rangle, \mathord{\text{forall\_psi₀\_mul\_eq\_one\_iff}}\right).\mathord{\text{choose}}
$$

**Lean declaration (line 167)**

```lean
def primAddChar := (exists_primitive_residue_addChar ⟨𝔪.reduction_surjective,
  𝔪.generator_spec.2.2⟩ forall_psi₀_mul_eq_one_iff).choose
```

## `primAddChar_reduction`

> For x in Ô, the character ψ′ of O_E/𝔪 takes at the reduction of x the value ψ₀(𝗆⁻¹x), with 𝗆
> the chosen idele of 𝔪 and ψ₀ = ψ_f(ȷαᾱ·).

**Lemma**

$\mathord{\text{𝔪.primAddChar}}\left(\mathord{\text{𝔪.reduction}}\left(x\right)\right)$ equals $\mathord{\text{psi₀}}\left(E, \mathord{\text{𝔪.generator}}^{-1} \cdot x\right)$.

$$
\mathord{\text{𝔪.primAddChar}}\left(\mathord{\text{𝔪.reduction}}\left(x\right)\right) = \mathord{\text{psi₀}}\left(E, \mathord{\text{𝔪.generator}}^{-1} \cdot x\right)
$$

**Lean declaration (line 172)**

```lean
@[simp] lemma primAddChar_reduction : 𝔪.primAddChar (𝔪.reduction x) =
  psi₀ E (𝔪.generator⁻¹ * x)
```

## `isPrimitive_primAddChar`

> The additive character `Modulus.primAddChar` of O_E/𝔪 is primitive: for every nonzero a in
> O_E/𝔪, the character x ↦ ψ(ax) is nontrivial.

**Lemma**

$\mathord{\text{𝔪.primAddChar.IsPrimitive}}$ holds.

$$
\mathord{\text{𝔪.primAddChar.IsPrimitive}}
$$

**Lean declaration (line 177)**

```lean
lemma isPrimitive_primAddChar : 𝔪.primAddChar.IsPrimitive
```

## `name_char_eq_translate_projOn`

> Let S be the places dividing 𝔪, u in Ô^n, Ψ(x) = ψ′(∑ xᵢuᵢ) modulo 𝔪, ψ′ =
> `Modulus.primAddChar`. Then Ψ⊗f = ϱ(αb̄)P^S f for all f, where b is the part above S of 𝗆⁻¹u, 𝗆 =
> `Modulus.generator`.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 182)**

```lean
lemma name_char_eq_translate_projOn {s} (V : Space E n s) {f} u :
  V.name 𝔪.places (𝔪.liftFn (𝔪.primAddChar <| · ⬝ᵥ 𝔪.reduction ∘ u)) f =
  V.ϱ (finVec (star (idem 𝔪.places • 𝔪.generator⁻¹.1 • (↑) ∘ u))) (V.projOn 𝔪.places f) := by
  rw [star_smul, (by aesop : star _ = idem 𝔪.places.conjClosure * star (idem 𝔪.places)), mul_smul,
    ← name_schrodingerAct_boxIndicator, IsSchwartzBruhat.schrodingerAct_star] <;> congr! <;>
    simp [disjoint_places_star, dotProduct, ← map_mul, ← map_sum, mul_sum]; ac_nf
```

## Lean context

```lean
noncomputable section

open NumberField Finset RingHom MeasureTheory Ideal Quotient Function Space stdLattice

variable {E : Type _} [Field E] [CMType E] [WeilData E]

namespace Modulus

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E]

end

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s)
  (T : Space E n' s') (𝔪 : Modulus E)

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E)

end

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] {n : Type _} [Fintype n]
  (𝔪 : Modulus E) (Ψ : (n → _) → ℂ) (x : ↥(Ô E))

attribute [local grind] reduction places not_le_star generator

attribute [local simp] generator_spec liftFn_apply mul_add mul_mem mem_integralBox
  add_mem_cancel_left idem_apply

omit [Fintype n] in

end

attribute [local grind] reduction places not_le_star generator

attribute [local simp] generator_spec liftFn_apply mul_add mul_mem mem_integralBox
  add_mem_cancel_left idem_apply

variable {E : Type _} [Field E] [CMType E] {n : Type _} [Fintype n] (𝔪 : Modulus E)
  (Ψ : (n → _) → ℂ) (x : ↥(Ô E)) [WeilData E]
```
