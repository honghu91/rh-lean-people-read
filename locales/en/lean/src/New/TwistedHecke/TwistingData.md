# Mathematical notes on `TwistingData.lean`

Source file `src/New/TwistedHecke/TwistingData.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
> New.Columns.TwistedHeckeType).
> 
> This file: Frobenius-twisted circle of letters: action, depth, excess, weight conditions, basic
> properties.

## `twoBlock`

> For natural r, the labelling of indices b in {0,…,k−1} equal to 0 if b < r and 1 otherwise.

**Definition**

Given parameter $r$, parameter of type $\mathord{\text{Fin}}\left(k\right)$ $b$, define $\mathord{\text{twoBlock}}\left(r, b\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{b.1}} < r, 0, 1\right)$.

$$
\mathord{\text{twoBlock}}\left(r, b\right) = \mathord{\text{ite}}\left(\mathord{\text{b.1}} < r, 0, 1\right)
$$

**Lean declaration (line 21)**

```lean
def twoBlock r (b : Fin k) := ite (b.1 < r) 0 1
```

## `TwistingData`

> Twisting data: p prime, P = p^o₀ ≥ 5, W with P^N residues, alternately even and odd ring maps
> ι_s: W → R (s in ℤ/N, the letters), ι_{s+1} ≡ ι_s^P mod p, and w² = p in R.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 25)**

```lean
structure TwistingData where
  (p o₀ : ℕ) ι : ZMod N → W →+* R
  isEven : ZMod N → _
  w : R
  prime : p.Prime
  five_le_P : 5 ≤ p ^ o₀
  w_sq : w ^ 2 = p
  frobenius_congr s x : ↑p ∣ ι (s + 1) x - ι s x ^ p ^ o₀
  isEven_succ s : isEven (s + 1) = !isEven s
  card_residueField : .card (ResidueField W) = (p ^ o₀) ^ N
```

## `P`

> The prime power P = p^o₀ of the twisting data.

**Abbreviation**

define $P$ as $\mathord{\text{T.p}}^{\mathord{\text{T.o₀}}}$.

$$
P = \mathord{\text{T.p}}^{\mathord{\text{T.o₀}}}
$$

**Lean declaration (line 42)**

```lean
abbrev P := T.p ^ T.o₀
```

## `q`

> The number q = P^N = p^{o₀N} of elements of the residue field of W.

**Abbreviation**

define $q$ as $\mathord{\text{T.P}}^{N}$.

$$
q = \mathord{\text{T.P}}^{N}
$$

**Lean declaration (line 45)**

```lean
abbrev q := T.P ^ N
```

## `map`

> For twisting data over R and a ring map φ: R→R', the twisting data over R' obtained by
> composing each ι_s with φ and replacing w by φ(w).

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 49)**

```lean
def map := {T with
  ι := φ.comp ∘ T.ι, w := φ T.w, w_sq := by simp [← map_pow, w_sq]
  frobenius_congr := by simpa using (map_dvd φ <| T.frobenius_congr · ·)}
```

## `letterMatrix`

> The homomorphism sending g in GL_k(W) to the matrix g_s over R: ι_s(g) if the letter s is
> even, ι_s of the inverse transpose if s is odd.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 55)**

```lean
@[simps -isSimp] def letterMatrix := MonoidHom.mk ⟨fun g : GL (Fin k) W ↦
  (ite (T.isEven s) ↑g g⁻¹.1ᵀ).map (T.ι s), by simp⟩ (by bound)
```

## `polyAction`

> The action of GL_k(W) on polynomials in the variables x_{bs}: g sends x_{bs} to ∑_c
> (g_s)_{cb} x_{cs}, with g_s = `TwistingData.letterMatrix` s g.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 60)**

```lean
def polyAction := MonoidHom.mk ⟨fun g ↦ linSubst (blockDiagonal (T.letterMatrix (k := k) · g)),
  by simp [← Pi.one_def]⟩ (by simp)
```

## `letterRep`

> The matrix ρ(g) of g in GL_k(W) on forms of degree n in each letter: the Kronecker product
> over s of the n-th symmetric powers of `TwistingData.letterMatrix` s g.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 65)**

```lean
@[simps -isSimp] def letterRep := MonoidHom.mk ⟨fun g ↦
  kroneckerPi (symPowMatrix n <| T.letterMatrix (k := k) · g), by simp⟩ (by simp [kroneckerPi_mul])
```

## `deepIndicator`

> The indicator of the deep variables (b,s), b counted from 0: 1 if s is even and b ≥ r, or s
> is odd and b < r; else 0.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 70)**

```lean
def deepIndicator := if T.isEven x.2 ↔ r ≤ x.1 then 1 else 0
```

## `depth`

> The depth of a family β of degree-n exponents: the total degree of the monomial x^β in the
> variables that are deep for r (`TwistingData.deepIndicator`).

**Definition**

Given parameter $k$, $n$, $r$, $\beta$, define $\mathord{\text{depth}}\left(k, n, r, \beta\right)$ as $\mathord{\text{exponentOf}}\left(\left(a := n\right), \beta\right).\mathord{\text{weight}}\left(\mathord{\text{T.deepIndicator}}\left(\left(k := k\right), r\right)\right)$.

$$
\mathord{\text{depth}}\left(k, n, r, \beta\right) = \mathord{\text{exponentOf}}\left(\left(a := n\right), \beta\right).\mathord{\text{weight}}\left(\mathord{\text{T.deepIndicator}}\left(\left(k := k\right), r\right)\right)
$$

**Lean declaration (line 74)**

```lean
def depth k n r β := (exponentOf (a := n) β).weight (T.deepIndicator (k := k) r)
```

## `rootVar`

> For indices a,a' and letter s, the variable index (a',s) if s is even and (a,s) if s is odd.

**Definition**

define $\mathord{\text{rootVar}}$ as $\left(\mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), a', a\right), s\right)$.

$$
\mathord{\text{rootVar}} = \left(\mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), a', a\right), s\right)
$$

**Lean declaration (line 77)**

```lean
@[simps] def rootVar := (ite (T.isEven s) a' a, s)
```

## `excessWeight`

> The weight on variables defining the excess at letter i: ±P^{(s−i) mod N}/q at u_s =
> `TwistingData.rootVar` a a' s, ū_s = `TwistingData.rootVar` a' a s, plus 1−1/q at u_i.

**Definition**

define $\mathord{\text{excessWeight}}$ as $\frac{\left(\mathord{\text{ite}}\left(x = \mathord{\text{T.rootVar}}\left(a, a', \mathord{\text{x.2}}\right), \mathord{\text{T.P}}^{1 + \left(\mathord{\text{x.2}} - 1 - i\right).\mathord{\text{val}}}, 0\right) - \mathord{\text{ite}}\left(x = \mathord{\text{T.rootVar}}\left(a', a, \mathord{\text{x.2}}\right), \mathord{\text{T.P}}^{\left(\mathord{\text{x.2}} - i\right).\mathord{\text{val}}}, 0\right) : \mathbb{R}\right)}{\mathord{\text{T.q}}}$.

$$
\mathord{\text{excessWeight}} = \frac{\left(\mathord{\text{ite}}\left(x = \mathord{\text{T.rootVar}}\left(a, a', \mathord{\text{x.2}}\right), \mathord{\text{T.P}}^{1 + \left(\mathord{\text{x.2}} - 1 - i\right).\mathord{\text{val}}}, 0\right) - \mathord{\text{ite}}\left(x = \mathord{\text{T.rootVar}}\left(a', a, \mathord{\text{x.2}}\right), \mathord{\text{T.P}}^{\left(\mathord{\text{x.2}} - i\right).\mathord{\text{val}}}, 0\right) : \mathbb{R}\right)}{\mathord{\text{T.q}}}
$$

**Lean declaration (line 81)**

```lean
def excessWeight := (ite (x = T.rootVar a a' x.2) (T.P ^ (1 + (x.2 - 1 - i).val)) 0 -
  ite (x = T.rootVar a' a x.2) (T.P ^ (x.2 - i).val) 0 : ℝ) / T.q
```

## `translatesIn`

> The submodule of vectors F with (ρ(g)F)_β in the ideal I for all β in B and all g in the
> Levi subgroup of τ, ρ acting in degree n.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 86)**

```lean
def translatesIn τ (I : Ideal R) (B : Set _) := (⟨⟨⟨{F | ∀ g ∈ @levi k W _ τ, ∀ β ∈ B,
  (T.letterRep n g *ᵥ F) β ∈ I}, by aesop⟩, by simp⟩, by simp_all [mul_mem_left]⟩ : Submodule R _)
```

## `excessCond`

> Columns F such that (ρ(g)F)_β lies in I whenever g is block diagonal with blocks a', k−a'
> and β has excess (`TwistingData.excessWeight`) above h at some letter.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 91)**

```lean
abbrev excessCond I h :=
  T.translatesIn n (twoBlock k a') I {β | ∃ i, h < (exponentOf β).weight (T.excessWeight i a a')}
```

## `deepForms`

> The space V_d of forms F of degree n in each letter such that, for all g in GL_k(W), ρ(g)F
> has only monomials of depth at least d.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 96)**

```lean
abbrev deepForms k n r d := T.translatesIn n 0 ⊥ {β | T.depth k n r β < d}
```

## `one_lt_P`

**Lemma**

$\left(1 : \mathbb{R}\right)$ is less than $\mathord{\text{T.P}}$.

$$
\left(1 : \mathbb{R}\right) < \mathord{\text{T.P}}
$$

**Lean declaration (line 103)**

```lean
lemma one_lt_P : (1 : ℝ) < T.P
```

## `one_lt_q`

**Lemma**

$\left(1 : \mathbb{R}\right)$ is less than $\mathord{\text{T.q}}$.

$$
\left(1 : \mathbb{R}\right) < \mathord{\text{T.q}}
$$

**Lean declaration (line 105)**

```lean
lemma one_lt_q : (1 : ℝ) < T.q
```

## `frobenius_pow_congr`

**Lemma**

For any parameter $x$, $\uparrow \mathord{\text{T.p}}$ divides $\mathord{\text{T.ι}}\left(s + n, x\right) - \mathord{\text{T.ι}}\left(s, x\right)^{\mathord{\text{T.P}}^{n}}$.

$$
\begin{gathered}
\forall\, x, \\
\uparrow \mathord{\text{T.p}} \mid \mathord{\text{T.ι}}\left(s + n, x\right) - \mathord{\text{T.ι}}\left(s, x\right)^{\mathord{\text{T.P}}^{n}}
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma frobenius_pow_congr x : ↑T.p ∣ T.ι (s + n) x - T.ι s x ^ T.P ^ n
```

## `w_ne_zero`

**Lemma**

assuming an instance of $\mathord{\text{CharZero}}\left(R\right)$ is available, $\mathord{\text{T.w}}$ does not equal $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CharZero}}\left(R\right)\right], \\
\mathord{\text{T.w}} \ne 0
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma w_ne_zero [CharZero R] : T.w ≠ 0
```

## `p_dvd_letterMatrix_of_mem_parahoric`

**Lemma**

For any parameter $i$, $j$, parameter of type $\mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), \tau\left(i\right) < \tau\left(j\right), \tau\left(j\right) < \tau\left(i\right)\right)$ $h$, assuming $g$ belongs to $\mathord{\text{parahoric}}\left(W, \tau\right)$ (denoted by $\mathord{\text{hg}}$), $\uparrow \mathord{\text{T.p}}$ divides $\mathord{\text{T.letterMatrix}}\left(s, g, i, j\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : g \in \mathord{\text{parahoric}}\left(W, \tau\right),\; i, j,\; h : \mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), \tau\left(i\right) < \tau\left(j\right), \tau\left(j\right) < \tau\left(i\right)\right), \\
\uparrow \mathord{\text{T.p}} \mid \mathord{\text{T.letterMatrix}}\left(s, g, i, j\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma p_dvd_letterMatrix_of_mem_parahoric (hg : g ∈ parahoric W τ) i j (h : ite (T.isEven s)
  (τ i < τ j) (τ j < τ i)) : ↑T.p ∣ T.letterMatrix s g i j
```

## `polyAction_X`

> An element g of GL_k(W) sends the variable x = x_{cs} to ∑_b (g_s)_{bc} x_{bs}, where g_s =
> `TwistingData.letterMatrix` s g.

**Lemma**

$\mathord{\text{T.polyAction}}\left(g, X\left(x\right)\right)$ equals $\sum_{b} C\left(\mathord{\text{T.letterMatrix}}\left(\mathord{\text{x.2}}, g, b, \mathord{\text{x.1}}\right)\right) \cdot X\left(\left(b, \mathord{\text{x.2}}\right)\right)$.

$$
\mathord{\text{T.polyAction}}\left(g, X\left(x\right)\right) = \sum_{b} C\left(\mathord{\text{T.letterMatrix}}\left(\mathord{\text{x.2}}, g, b, \mathord{\text{x.1}}\right)\right) \cdot X\left(\left(b, \mathord{\text{x.2}}\right)\right)
$$

**Lean declaration (line 128)**

```lean
lemma polyAction_X : T.polyAction g (X x) = ∑ b,
  C (T.letterMatrix x.2 g b x.1) * X (b, x.2)
```

## `diagonal_pow_depth`

**Lemma**

For any parameter of type $R$ $x$, $\mathord{\text{diagonal}}\left(\left(x^{\mathord{\text{T.depth}}\left(k, n, r, \mathord{\cdot}\right)}\right)\right)$ equals $\mathord{\text{kroneckerPi}}\left(s \mapsto \mathord{\text{symPowMatrix}}\left(n, \left(\mathord{\text{diagonal}}\left(\left(n := \mathord{\text{Fin}}\left(k\right)\right), \left(x^{\mathord{\text{T.deepIndicator}}\left(r, \left\langle \mathord{\cdot}, s \right\rangle\right)}\right)\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x : R, \\
\mathord{\text{diagonal}}\left(\left(x^{\mathord{\text{T.depth}}\left(k, n, r, \mathord{\cdot}\right)}\right)\right) = \mathord{\text{kroneckerPi}}\left(s \mapsto \mathord{\text{symPowMatrix}}\left(n, \left(\mathord{\text{diagonal}}\left(\left(n := \mathord{\text{Fin}}\left(k\right)\right), \left(x^{\mathord{\text{T.deepIndicator}}\left(r, \left\langle \mathord{\cdot}, s \right\rangle\right)}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma diagonal_pow_depth (x : R) : diagonal (x ^ T.depth k n r ·) = kroneckerPi fun s ↦
  symPowMatrix n (diagonal (n := Fin k) (x ^ T.deepIndicator r ⟨·, s⟩))
```

## `polyAction_polyOfCoeffs`

> For a coefficient vector F, g sends ∑_β F(β) x^β to ∑_β (ρ(g)F)(β) x^β: the matrix ρ(g) =
> `TwistingData.letterRep` n g represents the action on forms of degree n in each letter.

**Lemma**

For any parameter $F$, $\mathord{\text{T.polyAction}}\left(g, \mathord{\text{polyOfCoeffs}}\left(F\right)\right)$ equals $\mathord{\text{polyOfCoeffs}}\left(\mathord{\text{T.letterRep}}\left(n, g\right) \cdot \mathord{\text{ᵥ}}\left(F\right)\right)$.

$$
\begin{gathered}
\forall\, F, \\
\mathord{\text{T.polyAction}}\left(g, \mathord{\text{polyOfCoeffs}}\left(F\right)\right) = \mathord{\text{polyOfCoeffs}}\left(\mathord{\text{T.letterRep}}\left(n, g\right) \cdot \mathord{\text{ᵥ}}\left(F\right)\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma polyAction_polyOfCoeffs F : T.polyAction g (polyOfCoeffs F) =
  polyOfCoeffs (T.letterRep n g *ᵥ F)
```

## `letterRep_map`

**Lemma**

$\mathord{\text{T.map}}\left(\varphi\right).\mathord{\text{letterRep}}\left(n, g\right)$ equals $\mathord{\text{T.letterRep}}\left(n, g\right).\mathord{\text{map}}\left(\varphi\right)$.

$$
\mathord{\text{T.map}}\left(\varphi\right).\mathord{\text{letterRep}}\left(n, g\right) = \mathord{\text{T.letterRep}}\left(n, g\right).\mathord{\text{map}}\left(\varphi\right)
$$

**Lean declaration (line 142)**

```lean
lemma letterRep_map : (T.map φ).letterRep n g = (T.letterRep n g).map φ
```

## `one_add_val_sub_one_sub`

**Lemma**

$1 + \left(s - 1 - i\right).\mathord{\text{val}}$ equals $\mathord{\text{ite}}\left(s = i, N, \left(s - i\right).\mathord{\text{val}}\right)$.

$$
1 + \left(s - 1 - i\right).\mathord{\text{val}} = \mathord{\text{ite}}\left(s = i, N, \left(s - i\right).\mathord{\text{val}}\right)
$$

**Lean declaration (line 144)**

```lean
@[simp] lemma one_add_val_sub_one_sub : 1 + (s - 1 - i).val = ite (s = i) N (s - i).val
```

## `five_mul_P_pow_le_q`

**Lemma**

$5 \cdot \mathord{\text{T.P}}^{\mathord{\text{s.val}}}$ is less than or equal to $\mathord{\text{T.q}}$.

$$
5 \cdot \mathord{\text{T.P}}^{\mathord{\text{s.val}}} \le \mathord{\text{T.q}}
$$

**Lean declaration (line 147)**

```lean
lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤
  T.q
```

## `excessWeight_mem_Icc`

**Lemma**

$\mathord{\text{T.excessWeight}}\left(i, a, a', x\right)$ belongs to $\mathord{\text{Set.Icc}}\left(-5^{-1}, 1\right)$.

$$
\mathord{\text{T.excessWeight}}\left(i, a, a', x\right) \in \mathord{\text{Set.Icc}}\left(-5^{-1}, 1\right)
$$

**Lean declaration (line 150)**

```lean
lemma excessWeight_mem_Icc : T.excessWeight i a a' x ∈ Set.Icc (-5⁻¹) 1
```

## Lean context

```lean
noncomputable section

open Fintype Finset MvPolynomial Matrix IsLocalRing Ideal

variable (k N) (W R R' : Type) [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R')

attribute [local simp ←] prod_pow_eq_pow_sum add_assoc coeff_map Quotient.eq_zero_iff_dvd

attribute [local simp] polyOfCoeffs exponentOf Finsupp.weight_eq_sum prod_prod_type_right
  Fintype.prod_ite_zero prod_univ_sum sum_prod_type_right diagonal_apply linSubst_mul map_bind₁
  AlgHom.ext_iff smul_eq_C_mul

namespace TwistingData

variable {k N W R R'} [NeZero N] (T : TwistingData N W R) (n r : ℕ) (i) (a a' :
  Fin k) {τ} (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × _)

attribute [local simp] symPowMatrix linSubst polyAction kroneckerPi letterRep pow_mul' excessWeight
  depth blockDiagonal mulVec_eq_sum

attribute [local grind!] TwistingData le_self_pow NeZero

omit [NeZero N] in

omit [NeZero N] in

variable {n r i a a' g x}

omit [NeZero N] in

omit [NeZero N] in

include T in lemma finite_residueField : Finite (ResidueField W) := by grind [Nat.card_pos_iff]
```
