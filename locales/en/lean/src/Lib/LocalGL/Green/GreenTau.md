# Mathematical notes on `GreenTau.lean`

Source file `src/Lib/LocalGL/Green/GreenTau.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Cuspidality, independence of choices and orthogonality of the characters of irreducible
> polynomials.

## `labelChar_eq_greenTau`

**Lemma**

For any parameter of type $\mathord{\text{MulChar}}\left(K, \mathbb{C}\right)$ $T$, parameter of type $\mathord{\text{Irreducible}}\left(P\right)$ $\mathord{\text{hP}}$, parameter of type $\mathord{\text{P.Monic}}$ $\mathord{\text{hm}}$, $\mathord{\text{labelChar}}\left(T, P\right)$ equals $\mathord{\text{greenTau}}\left(T, P\right)$.

$$
\begin{gathered}
\forall\, T : \mathord{\text{MulChar}}\left(K, \mathbb{C}\right),\; \mathord{\text{hP}} : \mathord{\text{Irreducible}}\left(P\right),\; \mathord{\text{hm}} : \mathord{\text{P.Monic}}, \\
\mathord{\text{labelChar}}\left(T, P\right) = \mathord{\text{greenTau}}\left(T, P\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
@[simp] lemma labelChar_eq_greenTau (T : MulChar K ℂ) (hP : Irreducible P) (hm : P.Monic) :
  labelChar T P = greenTau T P
```

## `isCuspidal_greenTau`

> For every polynomial P and multiplicative character T of K, τ_P is cuspidal: its mean over block
> triangular matrices with given diagonal blocks vanishes whenever both blocks have nonzero
> dimension.

**Lemma**

$\mathord{\text{greenTau}}\left(T, P\right).\mathord{\text{IsCuspidal}}$ holds.

$$
\mathord{\text{greenTau}}\left(T, P\right).\mathord{\text{IsCuspidal}}
$$

**Lean declaration (line 26)**

```lean
lemma isCuspidal_greenTau : (greenTau T P).IsCuspidal
```

## `greenTau_eq_zero_of_dim_ne`

**Lemma**

For any parameter $c$, if $\mathord{\text{c.dim}}$ does not equal $\mathord{\text{P.natDegree}}$, then $\mathord{\text{greenTau}}\left(T, P, c\right)$ equals $0$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{c.dim}} \ne \mathord{\text{P.natDegree}}\;\Longrightarrow \\
\mathord{\text{greenTau}}\left(T, P, c\right) = 0
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma greenTau_eq_zero_of_dim_ne c : c.dim ≠ P.natDegree → greenTau T P c = 0
```

## `aroots_map_frobenius_pow`

> If the endomorphism σ of L is y ↦ y^(q^i) with q = |k|, then the roots of σP in the
> algebraically closed field K are the q^i-th powers of the roots of P, with multiplicity.

**Lemma**

For any parameter $L$, parameter $i$, parameter of type $L \mathbin{\text{→+*}} L$ $\sigma$, parameter of type $L\left[X\right]$ $P$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available and $L$ is a field and an instance of $\mathord{\text{Algebra}}\left(L, K\right)$ is available and For any parameter $y$, $\sigma\left(y\right)$ equals $y^{\mathord{\text{.card}}\left(k\right)^{i}}$ (denoted by $h$), $\mathord{\text{P.map}}\left(\sigma\right).\mathord{\text{aroots}}\left(K\right)$ equals $\mathord{\text{P.aroots}}\left(K\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}^{\mathord{\text{.card}}\left(k\right)^{i}}\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\; L,\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(L, K\right)\right],\; i,\; \sigma : L \mathbin{\text{→+*}} L,\; h : \forall\, y,\quad \sigma\left(y\right) = y^{\mathord{\text{.card}}\left(k\right)^{i}},\; P : L\left[X\right], \\
\mathord{\text{P.map}}\left(\sigma\right).\mathord{\text{aroots}}\left(K\right) = \mathord{\text{P.aroots}}\left(K\right).\mathord{\text{map}}\left(\left(\mathord{\cdot}^{\mathord{\text{.card}}\left(k\right)^{i}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma aroots_map_frobenius_pow [IsAlgClosed K] {L} [Field L] [Algebra L K] {i} (σ : L →+* L)
    (h : ∀ y, σ y = y ^ .card k ^ i) (P : L[X]) :
    (P.map σ).aroots K = (P.aroots K).map (· ^ .card k ^ i)
```

## `root_pow_card_pow_pred_eq_one`

**Lemma**

$x^{\mathord{\text{.card}}\left(k\right)^{\mathord{\text{P.natDegree}}} - 1}$ equals $1$ and $2$ is less than or equal to $\mathord{\text{.card}}\left(k\right)^{\mathord{\text{P.natDegree}}}$.

$$
x^{\mathord{\text{.card}}\left(k\right)^{\mathord{\text{P.natDegree}}} - 1} = 1 \land 2 \le \mathord{\text{.card}}\left(k\right)^{\mathord{\text{P.natDegree}}}
$$

**Lean declaration (line 42)**

```lean
lemma root_pow_card_pow_pred_eq_one : x ^ (.card k ^ P.natDegree - 1) = 1 ∧ 2 ≤
  .card k ^ P.natDegree
```

## `rankPart_greenCuspidal_pow`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 47)**

```lean
lemma rankPart_greenCuspidal_pow {a} [NeZero a] : let d := P.natDegree; (greenCuspidal k
    (thetaChar T (.card k ^ d) (x ^ a))).rankPart d = (greenCuspidal k (thetaChar T (.card k ^ d)
    x <| · ^ a)).rankPart d := by
  simp [Hall.ext_iff]; intros; split_ifs <;> [subst_vars; rfl]
  rw [greenCuspidal_congr, one_mul]; intro z; by_cases z =
  0 <;> simp_all [thetaChar_eq_apply_norm_pow T _ _ _ (pow_one _).symm rfl,
  root_pow_card_pow_pred_eq_one hP h0 hx, MulChar.map_zero, NeZero.ne]
```

## `greenTau_eq`

> For T injective, P irreducible of degree d over the finite field k with P(0) ≠ 0, and any
> root x of P in the algebraically closed field K: τ_P = (−1)^d times the rank d part of
> C_{θ_x}, θ_x taken for Q = |k|^d.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 58)**

```lean
lemma greenTau_eq : let d := P.natDegree
  greenTau T P = (-1 : ℂ) ^ d • (greenCuspidal k (thetaChar T (.card k ^ d) x)).rankPart d := by
  rw [greenTau, ← (exists_pow_card_pow_eq_of_root hP hx (@epsilon_spec _ (P.aeval · = 0) ⟨x,
    hx⟩)).choose_spec.2, rankPart_greenCuspidal_pow hP h0 hx]
  delta greenCuspidal brauerLift; congr! 6
  open Fint in erw [← Multiset.map_map, ← aroots_map_frobenius_pow (.id k)] <;> simp [pow_card_pow]
```

## `rankInner_greenTau`

> Let T be injective, P monic irreducible, P(0) ≠ 0. On GL_{deg P}(k), ⟨τ_P,τ_S⟩ is 1 if P =
> S, else 0, for S monic irreducible with S(0) ≠ 0; if P(1) ≠ 0, `Hall.skew` of τ_P in
> degree deg P kills the constant function 1.

**Lemma**

For any parameter of type $\mathord{\text{P.Monic}}$ $\mathord{\text{hm}}$, (For any parameter $S$, if $\mathord{\text{Irreducible}}\left(S\right)$ holds and $\mathord{\text{S.Monic}}$ holds and $\mathord{\text{S.coeff}}\left(0\right)$ does not equal $0$, then $\mathord{\text{rankInner}}\left(\mathord{\text{P.natDegree}}, \mathord{\text{greenTau}}\left(T, P\right), \mathord{\text{greenTau}}\left(T, S\right)\right)$ equals $\mathord{\text{ite}}\left(P = S, 1, 0\right)$) and (if $\mathord{\text{P.eval}}\left(1\right)$ does not equal $0$, then $\mathord{\text{skew}}\left(\mathord{\text{P.natDegree}}, \mathord{\text{greenTau}}\left(T, P\right), \mathord{\text{constOne}}\right)$ equals $0$).

$$
\begin{gathered}
\forall\, \mathord{\text{hm}} : \mathord{\text{P.Monic}}, \\
\left(\forall\, S,\quad \mathord{\text{Irreducible}}\left(S\right) \Longrightarrow \mathord{\text{S.Monic}} \Longrightarrow \mathord{\text{S.coeff}}\left(0\right) \ne 0 \Longrightarrow \mathord{\text{rankInner}}\left(\mathord{\text{P.natDegree}}, \mathord{\text{greenTau}}\left(T, P\right), \mathord{\text{greenTau}}\left(T, S\right)\right) = \mathord{\text{ite}}\left(P = S, 1, 0\right)\right) \land \left(\mathord{\text{P.eval}}\left(1\right) \ne 0 \Longrightarrow \mathord{\text{skew}}\left(\mathord{\text{P.natDegree}}, \mathord{\text{greenTau}}\left(T, P\right), \mathord{\text{constOne}}\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma rankInner_greenTau (hm : P.Monic) : (∀ S, Irreducible S → S.Monic → S.coeff 0 ≠ 0 →
  rankInner P.natDegree (greenTau T P) (greenTau T S) = ite (P = S) 1 0) ∧
  (P.eval 1 ≠ 0 → skew P.natDegree (greenTau T P) constOne = 0)
```

## Lean context

```lean
open Polynomial Hall IsAlgClosed Classical FiniteField LinearMap Finset minpoly Multiset Module
  UniqueFactorizationMonoid ComplexConjugate AdjoinRoot

variable {k K : Type _} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ}
  {P : k[X]} (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) {x : K}
  (hx : P.aeval x = 0)

attribute [local simp] greenTau rankInner Hall.ext_iff charpoly_natDegree thetaChar_charName
  blockAverage Finite.one_lt_card aeval_algHom_apply coe_frobeniusAlgHom

variable [IsFaithfulMulChar K T]

include hP h0 hx

omit [IsFaithfulMulChar K T] in

omit hx
seal rankInner finrank
```
