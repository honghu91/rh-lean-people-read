# Mathematical notes on `WeilDataOfE.lean`

Source file `src/New/Data/WeilDataOfE.lean`

Declarations identified: 32.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Decomposition of primes and Frobenius in a cyclotomic extension of an imaginary quadratic
> field. Weil data for E: cyclotomic unit, idele of half the different, splitting character.

## `galOfPlaceInt`

> The ring endomorphism of 𝓞_E given by the element σ_v of Gal(E/K) attached to the infinite
> place v.

**Definition**

Given parameter $v$, define $\mathord{\text{galOfPlaceInt}}\left(v\right)$ as $\mathord{\text{MulSemiringAction.toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{𝓞}}\left(\mathord{\text{P.E}}\left(s\right)\right), \mathord{\text{P.galOfPlace}}\left(s, v\right)\right)$.

$$
\mathord{\text{galOfPlaceInt}}\left(v\right) = \mathord{\text{MulSemiringAction.toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{𝓞}}\left(\mathord{\text{P.E}}\left(s\right)\right), \mathord{\text{P.galOfPlace}}\left(s, v\right)\right)
$$

**Lean declaration (line 24)**

```lean
noncomputable def galOfPlaceInt v := MulSemiringAction.toRingHom _ (𝓞 (P.E s)) (P.galOfPlace s v)
```

## `coe_galOfPlaceInt`

**Lemma**

For any parameter $x$, $\mathord{\text{galOfPlaceInt}}\left(v, x\right)$ equals $\mathord{\text{P.galOfPlace}}\left(s, v, x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{galOfPlaceInt}}\left(v, x\right) = \mathord{\text{P.galOfPlace}}\left(s, v, x\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
@[simp] lemma coe_galOfPlaceInt x : galOfPlaceInt v x = P.galOfPlace s v x
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SMul}}\left(\mathord{\text{P.Φ}}\left(s\right), \mathord{\text{FinPlace}}\left(\mathord{\text{P.E}}\left(s\right)\right)\right)$.

$$
\mathord{\text{SMul}}\left(\mathord{\text{P.Φ}}\left(s\right), \mathord{\text{FinPlace}}\left(\mathord{\text{P.E}}\left(s\right)\right)\right)
$$

**Lean declaration (line 28)**

```lean
noncomputable instance : SMul (P.Φ s) (FinPlace (P.E s))
```

## `mem_smul`

> An integer x of E lies in the prime v • w if and only if σ_v x lies in w, where σ_v ∈
> Gal(E/K) is attached to the infinite place v.

**Lemma**

For any parameter $x$, $x$ belongs to $\left(v \cdot w\right).1$ if and only if $\mathord{\text{galOfPlaceInt}}\left(v, x\right)$ belongs to $\mathord{\text{w.1}}$.

$$
\begin{gathered}
\forall\, x, \\
x \in \left(v \cdot w\right).1 \iff \mathord{\text{galOfPlaceInt}}\left(v, x\right) \in \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
@[simp] lemma mem_smul {x} : x ∈ (v • w).1 ↔ galOfPlaceInt v x ∈ w.1
```

## `frobElem`

> The pair (place named by (p/d)·p, Legendre symbol (p/d)) in Φ × ℤ; for primes p ∤ N₁d it is
> the Frobenius element at p in Gal(E/ℚ) = Φ × {±1}.

**Definition**

Given natural number $p$, define $\mathord{\text{frobElem}}\left(p\right)$ as $\left(\mathord{\text{P.placeOfInt}}\left(n, \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) \cdot p\right), \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)\right)$.

$$
\mathord{\text{frobElem}}\left(p\right) = \left(\mathord{\text{P.placeOfInt}}\left(n, \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) \cdot p\right), \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)\right)
$$

**Lean declaration (line 36)**

```lean
@[simp] noncomputable def frobElem (p : ℕ) := (P.placeOfInt n (chiK P.d p * p), chiK P.d p)
```

## `isCoprime_N₀_of_not_dvd`

**Lemma**

$\mathord{\text{IsCoprime}}\left(\left(p : \mathbb{Z}\right), \mathord{\text{P.N₀}}\right)$ holds.

$$
\mathord{\text{IsCoprime}}\left(\left(p : \mathbb{Z}\right), \mathord{\text{P.N₀}}\right)
$$

**Lean declaration (line 39)**

```lean
lemma isCoprime_N₀_of_not_dvd :
  IsCoprime (p : ℤ) P.N₀
```

## `frob_ext`

> Let p ∤ N₁ be prime, φ : 𝓞_E → R, char R = p, (c, e) = (identity, 1) or (conjugation, −1). Then
> φ(σ_v x) = φ(cx)^{pⁿ} for all x iff φ(σ_v ζ) = φ(σ_u ζ), u the place named by epⁿ, and (p/d)ⁿ e
> φ(√−d) = φ(√−d).

**Lemma**

(For any parameter $x$, $\varphi\left(\mathord{\text{galOfPlaceInt}}\left(v, x\right)\right)$ equals $\varphi\left(c\left(x\right)\right)^{p^{n}}$) if and only if ($\varphi\left(\mathord{\text{galOfPlaceInt}}\left(v, \mathord{\text{P.zetaInt}}\left(s\right)\right)\right)$ equals $\varphi\left(\mathord{\text{galOfPlaceInt}}\left(\mathord{\text{P.placeOfInt}}\left(s, e \cdot p^{n}\right), \mathord{\text{P.zetaInt}}\left(s\right)\right)\right)$ and $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)^{n} \cdot e \cdot \varphi\left(\mathord{\text{P.sqrtNegDInE}}\left(s\right)\right)$ equals $\varphi\left(\mathord{\text{P.sqrtNegDInE}}\left(s\right)\right)$).

$$
\left(\forall\, x,\quad \varphi\left(\mathord{\text{galOfPlaceInt}}\left(v, x\right)\right) = \varphi\left(c\left(x\right)\right)^{p^{n}}\right) \iff \varphi\left(\mathord{\text{galOfPlaceInt}}\left(v, \mathord{\text{P.zetaInt}}\left(s\right)\right)\right) = \varphi\left(\mathord{\text{galOfPlaceInt}}\left(\mathord{\text{P.placeOfInt}}\left(s, e \cdot p^{n}\right), \mathord{\text{P.zetaInt}}\left(s\right)\right)\right) \land \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)^{n} \cdot e \cdot \varphi\left(\mathord{\text{P.sqrtNegDInE}}\left(s\right)\right) = \varphi\left(\mathord{\text{P.sqrtNegDInE}}\left(s\right)\right)
$$

**Lean declaration (line 46)**

```lean
lemma frob_ext : (∀ x, φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔ φ (galOfPlaceInt v
  (P.zetaInt s)) = φ (galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s)) ∧ chiK P.d p ^ n *
  e * φ (P.sqrtNegDInE s) = φ (P.sqrtNegDInE s)
```

## `frob_iff_eq_frobElem_pow`

**Lemma**

assuming an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available, (For any parameter $x$, $\varphi\left(\mathord{\text{galOfPlaceInt}}\left(v, x\right)\right)$ equals $\varphi\left(c\left(x\right)\right)^{p^{n}}$) if and only if $\left(v, e\right)$ equals $\mathord{\text{P.frobElem}}\left(s, p\right)^{n}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(R\right)\right], \\
\left(\forall\, x,\quad \varphi\left(\mathord{\text{galOfPlaceInt}}\left(v, x\right)\right) = \varphi\left(c\left(x\right)\right)^{p^{n}}\right) \iff \left(v, e\right) = \mathord{\text{P.frobElem}}\left(s, p\right)^{n}
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma frob_iff_eq_frobElem_pow [IsDomain R] : (∀ x, φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
  (v, e) = P.frobElem s p ^ n
```

## `smul_eq_iff_exists_frobElem_pow`

> Decomposition group: let w lie above a prime p ∤ N₁d, and (w', e) = (w, 1) or (w̄, −1). Then
> v ∈ Φ, acting by preimage of prime ideals, sends w to w' iff (v, e) is a power of the
> Frobenius element `Parameters.frobElem`.

**Lemma**

$v \cdot w$ equals $\mathord{\text{comap}}\left(c, \mathord{\text{c.surjective}}, w\right)$ if and only if (There exists parameter $n$ such that $\left(v, e\right)$ equals $\mathord{\text{P.frobElem}}\left(s, p\right)^{n}$).

$$
v \cdot w = \mathord{\text{comap}}\left(c, \mathord{\text{c.surjective}}, w\right) \iff \left(\exists\, n,\quad \left(v, e\right) = \mathord{\text{P.frobElem}}\left(s, p\right)^{n}\right)
$$

**Lean declaration (line 77)**

```lean
lemma smul_eq_iff_exists_frobElem_pow : v • w = comap c c.surjective w ↔ ∃ n, (v, e) =
  P.frobElem s p ^ n
```

## `q_eq_pow`

> For a place w of E above a prime p ∤ N₁d, the norm of w is p^o, with o the order of the
> Frobenius element `Parameters.frobElem` at p.

**Lemma**

assuming $\uparrow p$ belongs to $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hw}}$) and it is not the case that $p$ divides $\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{w.q}}$ equals $p^{\mathord{\text{orderOf}}\left(\mathord{\text{P.frobElem}}\left(s, p\right)\right)}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \uparrow p \in \mathord{\text{w.1}},\; \mathord{\text{hc}} : \neg p \mid \mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}, \\
\mathord{\text{w.q}} = p^{\mathord{\text{orderOf}}\left(\mathord{\text{P.frobElem}}\left(s, p\right)\right)}
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma q_eq_pow (hw : ↑p ∈ w.1) (hc : ¬p ∣ P.N₁ s * P.d) : w.q = p ^ orderOf (P.frobElem s p)
```

## `natCast_notMem_sq`

**Lemma**

$\uparrow p$ does not belong to $\mathord{\text{w.1}}^{2}$.

$$
\uparrow p \notin \mathord{\text{w.1}}^{2}
$$

**Lean declaration (line 94)**

```lean
lemma natCast_notMem_sq : ↑p ∉ w.1 ^ 2
```

## `intValuation_p`

> If p is a prime not dividing N₁d and w is a finite place of E above p, then p has order
> exactly 1 at w (multiplicative valuation exp(−1)); so p is unramified at w.

**Lemma**

$\mathord{\text{w.intValuation}}\left(p\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$.

$$
\mathord{\text{w.intValuation}}\left(p\right) = \mathord{\text{.exp}}\left(-1\right)
$$

**Lean declaration (line 100)**

```lean
lemma intValuation_p : w.intValuation p = .exp (-1)
```

## `exists_smul_eq_or_star`

> If the finite places w and w' of E lie above the same prime p, then some element of Φ =
> Gal(E/K), named by an infinite place v, sends w to w' or to its complex conjugate.

**Lemma**

assuming $\uparrow p$ belongs to $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hw}}$) and $\uparrow p$ belongs to $\mathord{\text{w'.1}}$ (denoted by $h$), There exists parameter of type $\mathord{\text{P.Φ}}\left(s\right)$ $v$ such that $v \cdot w$ equals $w'$ or $\mathord{\text{star}}\left(v \cdot w\right)$ equals $w'$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \uparrow p \in \mathord{\text{w.1}},\; h : \uparrow p \in \mathord{\text{w'.1}}, \\
\exists\, v : \mathord{\text{P.Φ}}\left(s\right),\quad v \cdot w = w' \lor \mathord{\text{star}}\left(v \cdot w\right) = w'
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma exists_smul_eq_or_star (hw : ↑p ∈ w.1) (h : ↑p ∈ w'.1) : ∃ v : P.Φ s, v • w = w' ∨
  star (v • w) = w'
```

## `not_dvd_N₁_mul_d_of_inert`

**Lemma**

assuming $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ equals $-1$ (denoted by $\mathord{\text{hL}}$), it is not the case that $p$ divides $\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hL}} : \mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) = -1, \\
\neg p \mid \mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
@[local simp] lemma not_dvd_N₁_mul_d_of_inert (hL : chiK P.d p = -1) : ¬p ∣ P.N₁ s * P.d
```

## `smul_eq_iff_inert`

> Let p be a prime with (p/d) = −1 and w a place of E above p. An element v of Φ = Gal(E/K)
> fixes w if and only if v is an even power of the class of −p.

**Lemma**

$v \cdot w$ equals $w$ if and only if (There exists parameter $n$ such that $v$ equals $\mathord{\text{P.placeOfInt}}\left(s, -p\right)^{n}$ and $\mathord{\text{Even}}\left(n\right)$ holds).

$$
v \cdot w = w \iff \left(\exists\, n,\quad v = \mathord{\text{P.placeOfInt}}\left(s, -p\right)^{n} \land \mathord{\text{Even}}\left(n\right)\right)
$$

**Lean declaration (line 119)**

```lean
lemma smul_eq_iff_inert : v • w = w ↔ ∃ n, v = P.placeOfInt s (-p) ^ n ∧ Even n
```

## `smul_eq_star_iff_inert`

> Let p be a prime with (p/d) = −1 and w a place of E above p. An element v of Φ = Gal(E/K)
> sends w to w̄ if and only if v is an odd power of the class of −p.

**Lemma**

$v \cdot w$ equals $\mathord{\text{star}}\left(w\right)$ if and only if (There exists parameter $n$ such that $v$ equals $\mathord{\text{P.placeOfInt}}\left(s, -p\right)^{n}$ and $\mathord{\text{Odd}}\left(n\right)$ holds).

$$
v \cdot w = \mathord{\text{star}}\left(w\right) \iff \left(\exists\, n,\quad v = \mathord{\text{P.placeOfInt}}\left(s, -p\right)^{n} \land \mathord{\text{Odd}}\left(n\right)\right)
$$

**Lean declaration (line 124)**

```lean
lemma smul_eq_star_iff_inert : v • w = star w ↔ ∃ n, v = P.placeOfInt s (-p) ^ n ∧ Odd n
```

## `q_eq_inert`

> Let p be a prime with (p/d) = −1 and w a place of E above p. Then Nw = p^{lcm(o, 2)}, where
> o is the order of the class of −p in Φ = (ℤ/N₁)^×.

**Lemma**

$\mathord{\text{w.q}}$ equals $p^{\mathord{\text{orderOf}}\left(\mathord{\text{P.placeOfInt}}\left(s, -p\right)\right).\mathord{\text{lcm}}\left(2\right)}$.

$$
\mathord{\text{w.q}} = p^{\mathord{\text{orderOf}}\left(\mathord{\text{P.placeOfInt}}\left(s, -p\right)\right).\mathord{\text{lcm}}\left(2\right)}
$$

**Lean declaration (line 129)**

```lean
lemma q_eq_inert : w.q =
  p ^ (orderOf (P.placeOfInt s (-p))).lcm 2
```

## `chiK_eq_one_of_modEq_one`

**Lemma**

$\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ equals $1$.

$$
\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) = 1
$$

**Lean declaration (line 137)**

```lean
lemma chiK_eq_one_of_modEq_one : chiK P.d p = 1
```

## `not_dvd_N₁_mul_d_of_modEq_one`

**Lemma**

it is not the case that $p$ divides $\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}$.

$$
\neg p \mid \mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}
$$

**Lean declaration (line 139)**

```lean
@[local simp] lemma not_dvd_N₁_mul_d_of_modEq_one : ¬p ∣ P.N₁ s * P.d
```

## `frobElem_eq_one`

> For p ≡ 1 mod N₁d, the Frobenius element `Parameters.frobElem` at p is trivial.

**Lemma**

$\mathord{\text{P.frobElem}}\left(s, p\right)$ equals $1$.

$$
\mathord{\text{P.frobElem}}\left(s, p\right) = 1
$$

**Lean declaration (line 144)**

```lean
lemma frobElem_eq_one : P.frobElem s p = 1
```

## `smul_ne_star`

> If w is a place of E above a prime p ≡ 1 mod N₁d, then no element of Φ = Gal(E/K) sends w to
> its complex conjugate w̄.

**Lemma**

$v \cdot w$ does not equal $\mathord{\text{star}}\left(w\right)$.

$$
v \cdot w \ne \mathord{\text{star}}\left(w\right)
$$

**Lean declaration (line 151)**

```lean
lemma smul_ne_star : v • w ≠ star
  w
```

## `smul_eq_self_iff_eq_one`

**Lemma**

$v \cdot w$ equals $w$ if and only if $v$ equals $1$.

$$
v \cdot w = w \iff v = 1
$$

**Lean declaration (line 154)**

```lean
lemma smul_eq_self_iff_eq_one : v • w = w ↔ v = 1
```

## `q_eq_of_modEq_one`

> If p is a prime ≡ 1 mod N₁d, every finite place w of E above p has absolute norm p.

**Lemma**

$\mathord{\text{w.q}}$ equals $p$.

$$
\mathord{\text{w.q}} = p
$$

**Lean declaration (line 158)**

```lean
lemma q_eq_of_modEq_one : w.q = p
```

## `star_mem_iff`

> Let w be a place of E above a prime p ≡ 1 mod N₁d, and a ∈ 𝓞_E with aā = pc, c a natural
> number prime to p. Then w divides exactly one of a and ā.

**Lemma**

$\mathord{\text{star}}\left(a\right)$ belongs to $\mathord{\text{w.1}}$ if and only if $a$ does not belong to $\mathord{\text{w.1}}$.

$$
\mathord{\text{star}}\left(a\right) \in \mathord{\text{w.1}} \iff a \notin \mathord{\text{w.1}}
$$

**Lean declaration (line 164)**

```lean
lemma star_mem_iff : star a ∈ w.1 ↔ a ∉ w.1
```

## `intValuation_eq_of_mul_star`

> Let p ≡ 1 mod N₁d be prime, w a place of E above p, and a ∈ O_E with aā = pc for a natural
> number c prime to p. If a lies in w, then a has valuation exactly 1 at w.

**Lemma**

assuming $a$ belongs to $\mathord{\text{w.1}}$ (denoted by $k$), $\mathord{\text{w.intValuation}}\left(a\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, k : a \in \mathord{\text{w.1}}, \\
\mathord{\text{w.intValuation}}\left(a\right) = \mathord{\text{.exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma intValuation_eq_of_mul_star (k : a ∈ w.1) : w.intValuation a = .exp (-1)
```

## `nonempty_infinitePlace_equiv_finPlace`

> Let p ≡ 1 mod N₁d be prime and a ∈ O_E with aā = pc, c a natural number prime to p. Then the
> infinite places of E are in bijection with the finite places containing both a and p.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 178)**

```lean
lemma nonempty_infinitePlace_equiv_finPlace : Nonempty (P.Φ s ≃ {w : FinPlace _ // a ∈ w.1 ∧
  ↑p ∈ w.1}) := by refine (FinPlace.exists_natCast_mem _ p).rec fun w _ ↦
  ⟨.ofBijective (fun v ↦ ⟨ite (a ∈ (v • w).1) (v • w) (star (v • w)), ?_⟩)
  ⟨fun u v ↦ have : v • w = (u⁻¹ * v) • u • w := by ext; simp [galOfPlaceInt, smul_smul]
  ?_, fun _ ↦ ?_⟩⟩ <;> grind [mem_star_place, star_mem_iff, mem_smul, map_natCast, star_natCast,
  exists_smul_eq_or_star, star_star, smul_ne_star, smul_eq_self_iff_eq_one, inv_mul_eq_one]
```

## `Parameters.valuation_map_relDifferentGen`

> For every injective ring endomorphism φ of 𝓞_E and every finite place w of E, the elements
> φ(P'(ζ)) and P'(ζ) have the same w-adic valuation, where P'(ζ) = `Parameters.relDifferentGen`
> generates the different of E/K.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→+*}} \mathord{\text{𝓞}}\left(\mathord{\text{P.E}}\left(s\right)\right)$ $f$, parameter of type $\Uparrow f.\mathord{\text{Injective}}$ $h$, parameter of type $\mathord{\text{FinPlace}}\left(\mathord{\text{P.E}}\left(s\right)\right)$ $w$, $\mathord{\text{w.valuation}}\left(\mathord{\text{\_}}, f\left(\mathord{\text{P.relDifferentGen}}\left(s\right)\right).\mathord{\text{val}}\right)$ equals $\mathord{\text{w.valuation}}\left(\mathord{\text{\_}}, \mathord{\text{P.relDifferentGen}}\left(s\right).\mathord{\text{val}}\right)$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{\_}} \mathbin{\text{→+*}} \mathord{\text{𝓞}}\left(\mathord{\text{P.E}}\left(s\right)\right),\; h : \Uparrow f.\mathord{\text{Injective}},\; w : \mathord{\text{FinPlace}}\left(\mathord{\text{P.E}}\left(s\right)\right), \\
\mathord{\text{w.valuation}}\left(\mathord{\text{\_}}, f\left(\mathord{\text{P.relDifferentGen}}\left(s\right)\right).\mathord{\text{val}}\right) = \mathord{\text{w.valuation}}\left(\mathord{\text{\_}}, \mathord{\text{P.relDifferentGen}}\left(s\right).\mathord{\text{val}}\right)
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma Parameters.valuation_map_relDifferentGen (f : _ →+* 𝓞 (P.E s)) (h : (⇑f).Injective) (w :
  FinPlace (P.E s)) : w.valuation _ (f (P.relDifferentGen s)).val =
  w.valuation _ (P.relDifferentGen s).val
```

## `Parameters.α`

> The finite idele α with component 1/P'(ζ) at the places dividing c₀ = (1 + √−d)/2 and 1
> elsewhere, P'(ζ) = `Parameters.relDifferentGen`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 200)**

```lean
noncomputable def Parameters.α P s := let e := idem {w | c₀InE P s ∈ w.1}
  (Units.mk0 _ (P.relDifferentGen_ne_zero s))⁻¹.map
    ⟨⟨(e * algebraMap _ _ · + (1 - e)), by simp⟩, by grind [idem_mul_self]⟩
```

## `Parameters.inv_α_mem`

**Lemma**

$\mathord{\text{P.α}}\left(s\right)^{-1}.1$ belongs to $\mathord{\text{Ô}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{P.α}}\left(s\right)^{-1}.1 \in \mathord{\text{Ô}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 207)**

```lean
lemma Parameters.inv_α_mem : (P.α s)⁻¹.1 ∈ Ô _
```

## `Parameters.v_alpha_mul_relDifferentGen`

> At every finite place w of E, the w-component of α·ᾱ·P'(ζ) is a unit, where α = `Parameters.α`
> and P'(ζ) = `Parameters.relDifferentGen` generates the different of E/K.

**Lemma**

For any parameter $w$, $\mathord{\text{Valued.v}}\left(\left(\mathord{\text{P.α}}\left(s\right) \cdot \mathord{\text{star}}\left(\mathord{\text{P.α}}\left(s\right).1\right) \cdot \mathord{\text{P.relDifferentGen}}\left(s\right)\right)\left(w\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{Valued.v}}\left(\left(\mathord{\text{P.α}}\left(s\right) \cdot \mathord{\text{star}}\left(\mathord{\text{P.α}}\left(s\right).1\right) \cdot \mathord{\text{P.relDifferentGen}}\left(s\right)\right)\left(w\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma Parameters.v_alpha_mul_relDifferentGen w :
  Valued.v ((P.α s * star (P.α s).1 * P.relDifferentGen s) w) = 1
```

## `Parameters.N₁_mul_α_mem`

**Lemma**

$\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.α}}\left(s\right).1$ belongs to $\mathord{\text{Ô}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.α}}\left(s\right).1 \in \mathord{\text{Ô}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 219)**

```lean
lemma Parameters.N₁_mul_α_mem : P.N₁ s * (P.α s).1 ∈ Ô _
```

## `Parameters.instWeilDataE`

> `-1/√(-d)`, `P.α s` and a splitting character `υ` are Weil data for `E`. For `υ`: every root of
> unity is `δ/δ̄` for a unit `δ` of norm `1` over `K`; `i (ζ - 1)` is such a unit, and its conjugate
> is `ζ⁻¹` times it; take powers.

**Typeclass instance**

provide an instance of $\mathord{\text{WeilData}}\left(\mathord{\text{P.E}}\left(s\right)\right)$.

$$
\mathord{\text{WeilData}}\left(\mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 225)**

```lean
noncomputable instance Parameters.instWeilDataE : WeilData (P.E s)
```

## Lean context

```lean
open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers

namespace Parameters

attribute [local simp] coe_frobeniusAlgHom ne placeOfInt_pow map_ofNat neg_one_pow_eq_ite

variable {P : Parameters} {s} {p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p] {v :
  P.Φ s} {w w' : FinPlace (P.E s)} (h : ¬p ∣ P.N₁ s) (φ : 𝓞 (P.E s) →+* R) (n) {c e} (he : c =
  RingEquiv.refl (𝓞 (P.E s))
  ∧ e = 1 ∨ c = starRingAut ∧ e = -1) (g : p ≡ 1 [MOD P.N₁ s * P.d]) (hw : ↑p ∈ w.1) (hc : ¬p ∣ P.N₁
  s * P.d) (hL : chiK P.d p = -1) {a : 𝓞 (P.E s)} (ha : ∃ c : ℕ, a * star a = p * c ∧ p.Coprime c)

include h in

include h he in

include he hc in

attribute [local instance] Quotient.field ZMod.algebra

include he hw hc in

include hw hc in

include hw hc in

include hw hL

omit hw hL

include g

omit [Fact p.Prime] in

omit [Fact p.Prime] in

include hw

include ha

omit hw

end Parameters

variable {P : Parameters} {s}

attribute [local simp] valuation_le_one Parameters.star_c₀InE Parameters.α idem_apply mem_Ô
  mul_le_one'
```
