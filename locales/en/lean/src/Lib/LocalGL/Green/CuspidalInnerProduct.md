# Mathematical notes on `CuspidalInnerProduct.lean`

Source file `src/Lib/LocalGL/Green/CuspidalInnerProduct.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Known result: The Brauer lift is a virtual character, and cuspidal times Steinberg is induced
> from a torus. Without Brauer induction, the character induced from the Coxeter torus is divided by
> the Steinberg character, taken as a Möbius function on semisimple classes, compatibly with the
> Galois action. Only the vanishing half of Crapo's theorem appears. Source: Green 1955, Thm 1; T. A.
> Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; for Steinberg times torus character, R. Carter,
> Finite groups of Lie type (1985), 7.4.5, as cited by Hiss-Zalesski; for the vanishing of the Möbius
> number off semisimple modules, P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
> Crapo's complementation theorem (1966).
> 
> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Naming characters of F_Q^× by field elements; multiplicativity and norm compatibility.
> Cuspidal character times Steinberg is induced from the Coxeter torus.

## `thetaChar_spec`

> Let T be a multiplicative character K → ℂ, Q ≥ 2, and x^(Q−1) = 1. Then there is a natural
> number e with θ_x = T^e (θ_x taken for Q) and T(x) = exp(2πi/(Q−1))^e.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 29)**

```lean
lemma thetaChar_spec : ∃ e, thetaChar T Q x = T ^ e ∧ T x = exp (2 * Real.pi * I / (Q - 1 :)) ^ e :=
  have : NeZero (Q - 1) := ⟨by lia⟩; ⟨_, rfl, @Classical.epsilon_spec _ (_ = _ ^ ·) (by
    grind [(isPrimitiveRoot_exp _ this.1).eq_pow_of_pow_eq_one, congr(T $hx)])⟩
```

## `thetaChar_apply_pow`

> Let Q ≥ 2, N ≠ 0 with N = (Q − 1)m, and x^{Q−1} = 1. If T(z) = exp(2πi/N)^a, then
> θ_x(z^m) = T(x)^a, where θ_x is formed with Q.

**Lemma**

For any parameter $m$, $a$, $N$, assuming $N$ does not equal $0$ (denoted by $\mathord{\text{hN}}$) and $N$ equals $\left(Q - 1\right) \cdot m$ (denoted by $\mathord{\text{hm}}$) and $T\left(z\right)$ equals $\mathord{\text{exp}}\left(\frac{2 \cdot \mathord{\text{Real.pi}} \cdot I}{N}\right)^{a}$ (denoted by $h$), $\mathord{\text{thetaChar}}\left(T, Q, x, z^{m}\right)$ equals $\left(T^{a}\right)\left(x\right)$.

$$
\begin{gathered}
\forall\, m, a, N,\; \mathord{\text{hN}} : N \ne 0,\; \mathord{\text{hm}} : N = \left(Q - 1\right) \cdot m,\; h : T\left(z\right) = \mathord{\text{exp}}\left(\frac{2 \cdot \mathord{\text{Real.pi}} \cdot I}{N}\right)^{a}, \\
\mathord{\text{thetaChar}}\left(T, Q, x, z^{m}\right) = \left(T^{a}\right)\left(x\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma thetaChar_apply_pow {m a N} (hN : N ≠ 0) (hm : N = (Q - 1) * m)
    (h : T z = exp (2 * Real.pi * I / N) ^ a) : thetaChar T Q x (z ^ m) = (T ^ a) x
```

## `thetaChar_mul`

**Lemma**

if $y^{Q - 1}$ equals $1$ and $z^{Q - 1}$ equals $1$, then $\mathord{\text{thetaChar}}\left(T, Q, x \cdot y, z\right)$ equals $\mathord{\text{thetaChar}}\left(T, Q, x, z\right) \cdot \mathord{\text{thetaChar}}\left(T, Q, y, z\right)$.

$$
\begin{gathered}
y^{Q - 1} = 1\;\Longrightarrow \\
z^{Q - 1} = 1\;\Longrightarrow \\
\mathord{\text{thetaChar}}\left(T, Q, x \cdot y, z\right) = \mathord{\text{thetaChar}}\left(T, Q, x, z\right) \cdot \mathord{\text{thetaChar}}\left(T, Q, y, z\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma thetaChar_mul : y ^ (Q - 1) = 1 → z ^ (Q - 1) = 1 → thetaChar T Q (x * y) z =
  thetaChar T Q x z * thetaChar T Q y z
```

## `thetaChar_eq_apply_norm_pow`

**Lemma**

For any parameter $m$, $r$, $a$, assuming $2$ is less than or equal to $m$ (denoted by $h$) and $m$ equals $Q^{r}$ (denoted by $e$) and $x^{a}$ equals $y$ (denoted by $o$), if $z^{m - 1}$ equals $1$, then $\mathord{\text{thetaChar}}\left(T, m, y, z\right)$ equals $\mathord{\text{thetaChar}}\left(T, Q, x, z^{\sum_{i \in \mathord{\text{.range}}\left(r\right)} Q^{i}}\right)^{a}$.

$$
\begin{gathered}
\forall\, m, r, a,\; h : 2 \le m,\; e : m = Q^{r},\; o : x^{a} = y, \\
z^{m - 1} = 1\;\Longrightarrow \\
\mathord{\text{thetaChar}}\left(T, m, y, z\right) = \mathord{\text{thetaChar}}\left(T, Q, x, z^{\sum_{i \in \mathord{\text{.range}}\left(r\right)} Q^{i}}\right)^{a}
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma thetaChar_eq_apply_norm_pow {m r a} (h : 2 ≤ m) (e : m = Q ^ r) (o : x ^ a = y) :
  z ^ (m - 1) = 1 → thetaChar T m y z = thetaChar T Q x (z ^ ∑ i ∈ .range r,
  Q ^ i) ^ a
```

## `charName`

> For T injective, the group isomorphism χ ↦ x_χ from the multiplicative characters of k to
> k^×, inverse to a ↦ θ_a restricted to k, with θ_a taken for Q = |k|.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 55)**

```lean
noncomputable def charName : MulChar k ℂ ≃* kˣ := .symm (.ofBijective (F := _ →* _)
    (.mk' (fun a ↦ ⟨(thetaChar T (.card k) (algebraMap k K a)).comp (algebraMap k K), by simp⟩) (by
    simp [MulChar.ext_iff, thetaChar_mul T Finite.one_lt_card])) (((injective_iff_map_eq_one
  _).2 fun a h ↦ (thetaChar_spec T Finite.one_lt_card (algebraMap_pow_card_pred_eq_one a)).elim
  fun e ⟨p, q⟩ ↦ by rw [← Nat.card_units, ← IsCyclic.exponent_eq_card, ((isPrimitiveRoot_exp _
  NeZero.out).pow_eq_one_iff_dvd e).2 (Monoid.exponent_dvd_of_forall_pow_eq_one _)] at q <;> cases e
  <;> simp_all [pow_apply', ← map_pow, IsFaithfulMulChar.injective, map_eq_one_iff, MulChar.ext_iff,
  ← val_eq_one]).bijective_of_nat_card_le (card_eq_card_units_of_hasEnoughRootsOfUnity ..).le))
```

## `thetaChar_charName`

> For T injective, every multiplicative character χ of k is the restriction to k of θ_{x_χ},
> formed with Q = |k|: θ_{x_χ}(y) = χ(y) for all y ∈ k.

**Lemma**

For any parameter $\chi$, $y$, $\mathord{\text{thetaChar}}\left(T, \mathord{\text{.card}}\left(k\right), \mathord{\text{algebraMap}}\left(k, K, \mathord{\text{charName}}\left(T, \chi\right)\right), \mathord{\text{algebraMap}}\left(k, K, y\right)\right)$ equals $\chi\left(y\right)$.

$$
\begin{gathered}
\forall\, \chi, y, \\
\mathord{\text{thetaChar}}\left(T, \mathord{\text{.card}}\left(k\right), \mathord{\text{algebraMap}}\left(k, K, \mathord{\text{charName}}\left(T, \chi\right)\right), \mathord{\text{algebraMap}}\left(k, K, y\right)\right) = \chi\left(y\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma thetaChar_charName χ y : thetaChar T (.card k) (algebraMap k K (charName T χ))
  (algebraMap k K y) = χ y
```

## `charName_pow_eq_one`

**Lemma**

For any parameter $T$, parameter $\chi$, $M$, assuming an instance of $\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)$ is available and $\chi^{M}$ equals $1$ (denoted by $h$), $\mathord{\text{charName}}\left(T, \chi\right).1^{M}$ equals $\left(1 : k\right)$.

$$
\begin{gathered}
\forall\, T,\; \left[\mathord{\text{IsFaithfulMulChar}}\left(K, T\right)\right],\; \chi, M,\; h : \chi^{M} = 1, \\
\mathord{\text{charName}}\left(T, \chi\right).1^{M} = \left(1 : k\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma charName_pow_eq_one {T} [IsFaithfulMulChar K T] {χ M} (h : χ ^ M = 1) :
    (charName T χ).1 ^ M = (1 : k)
```

## `rankInner_greenCuspidal_mulMu`

> For a finite extension L of k embedded by φ in K, the inner product on GL_{[L:k]}(k) of C_η with
> B·μ is the mean over z ∈ L^× of conj η(φz) times B at multiplication by z.
> 
> Known result: The Brauer lift is a virtual character; cuspidal times Steinberg is induced from a
> torus.

**Lemma**

For any parameter $L$, parameter of type $L \mathbin{\text{→ₐ}_{k}} K$ $\varphi$, parameter of type $\mathord{\text{Hall}}\left(k\right)$ $B$, assuming $L$ is a field and an instance of $\mathord{\text{Finite}}\left(L\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(k, L\right)$ is available, $\mathord{\text{rankInner}}\left(\mathord{\text{finrank}}\left(k, L\right), \mathord{\text{greenCuspidal}}\left(k, \eta\right), \mathord{\text{B.mulMu}}\right)$ equals $\mathord{\text{finMean}}\left(z : \mathord{\text{Lˣ}} \mapsto \mathord{\text{conj}}\left(\eta\left(\varphi\left(z\right)\right)\right) \cdot B\left(\mathord{\text{simClassOf}}\left(\mathord{\text{LinearMap.mulLeft}}\left(k, \mathord{\text{z.1}}\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, L,\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{Finite}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, L\right)\right],\; \varphi : L \mathbin{\text{→ₐ}_{k}} K,\; B : \mathord{\text{Hall}}\left(k\right), \\
\mathord{\text{rankInner}}\left(\mathord{\text{finrank}}\left(k, L\right), \mathord{\text{greenCuspidal}}\left(k, \eta\right), \mathord{\text{B.mulMu}}\right) = \mathord{\text{finMean}}\left(z : \mathord{\text{Lˣ}} \mapsto \mathord{\text{conj}}\left(\eta\left(\varphi\left(z\right)\right)\right) \cdot B\left(\mathord{\text{simClassOf}}\left(\mathord{\text{LinearMap.mulLeft}}\left(k, \mathord{\text{z.1}}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma rankInner_greenCuspidal_mulMu {L} [Field L] [Finite L] [Algebra k L] (φ : L →ₐ[k] K) (B :
  Hall k) : rankInner (finrank k L) (greenCuspidal k η) B.mulMu = finMean fun z :
  Lˣ ↦ conj (η (φ z)) * B (simClassOf (LinearMap.mulLeft k z.1))
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{ringChar}}\left(k\right).\mathord{\text{Prime}}\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{ringChar}}\left(k\right).\mathord{\text{Prime}}\right)
$$

**Lean declaration (line 116)**

```lean
instance : Fact (ringChar k).Prime
```

## Lean context

```lean
open IntermediateField Complex ComplexConjugate Finset Hall IsGalois LinearEquiv Module MulChar
  Polynomial Units LinearMap.GeneralLinearGroup

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T) [IsFaithfulMulChar K T]
  {Q m} {x y z : K} (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) (η : K → ℂ)

include hQ hx

omit [IsFaithfulMulChar K T] in

omit [IsFaithfulMulChar K T] in

omit [IsFaithfulMulChar K T] in

omit [IsFaithfulMulChar K T] in

omit hQ hx

open Fint
```
