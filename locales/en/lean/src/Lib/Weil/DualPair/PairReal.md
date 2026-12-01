# Mathematical notes on `PairReal.lean`

Source file `src/Lib/Weil/DualPair/PairReal.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known result;
> see Lib.Weil.Fock.OscillatorPair).
> 
> This file: Real dual pair on Fock space; maximal compact subgroups act by substitution and
> character.

## `PairFock`

> The Fock space for the signs s′_i s_j of Hom(S,T), repeated at every infinite place.

**Abbreviation**

define $\mathord{\text{PairFock}}$ as $\mathord{\text{fockSpace}}\left(\mathord{\text{realSigns}}\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right)\right)$.

$$
\mathord{\text{PairFock}} = \mathord{\text{fockSpace}}\left(\mathord{\text{realSigns}}\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right)\right)
$$

**Lean declaration (line 24)**

```lean
abbrev PairFock := fockSpace (realSigns E (homSigns s s'))
```

## `pairHomInf`

> The homomorphism sending real points (x, y) to the action z ↦ y_w z x_w⁻¹ on matrices at
> each infinite place w, as one block diagonal unitary matrix.

**Definition**

define $\mathord{\text{pairHomInf}}$ as $\mathord{\text{blockU.comp}}\left(\left(\mathord{\text{.pi}}\left(w \mapsto \mathord{\text{pairHom}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, w\right).\mathord{\text{prodMap}}\left(\mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, w\right)\right)\right)\right) : \mathord{\text{GInf}}\,\ldots \times \mathord{\text{GInf}}\,\ldots \mathbin{\text{→*}} \mathord{\text{GInf}}\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right)\right)\right)$.

$$
\mathord{\text{pairHomInf}} = \mathord{\text{blockU.comp}}\left(\left(\mathord{\text{.pi}}\left(w \mapsto \mathord{\text{pairHom}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, w\right).\mathord{\text{prodMap}}\left(\mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, w\right)\right)\right)\right) : \mathord{\text{GInf}}\,\ldots \times \mathord{\text{GInf}}\,\ldots \mathbin{\text{→*}} \mathord{\text{GInf}}\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right)\right)\right)
$$

**Lean declaration (line 30)**

```lean
def pairHomInf := blockU.comp (.pi fun w ↦ (pairHom ..).comp ((Pi.evalMonoidHom _ w).prodMap
  (Pi.evalMonoidHom _ w)) : GInf .. × GInf .. →* GInf E (homSigns s s'))
```

## `realPairWeil`

> The real Weil representation of the pair with weights γ, γ′: (x, y) acts by ∏_w (det
> y_w)^{γ_w} (det x_w)^{−γ′_w} times the Fock operator of z ↦ y z x⁻¹.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 35)**

```lean
@[simps! -isSimp apply_apply] def realPairWeil := (⟨⟨fun p ↦ (∏ w, (p.2 w).1.1.det ^ γ w *
  (p.1 w).1.1.det ^ (-γ' w)) • realWeil (pairHomInf p), by simp⟩, by
  simp_intro .. [mul_zpow]; module⟩ : _ →* PairFock E s s' →L[ℂ] PairFock ..)
```

## `continuous_realPairWeil`

**Lemma**

$\mathord{\text{Continuous}}\left(q : \mathord{\text{\_}} \times \mathord{\text{PairFock}}\left(E, s, s'\right) \mapsto \mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}, \mathord{\text{q.1}}, \mathord{\text{q.2}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(q : \mathord{\text{\_}} \times \mathord{\text{PairFock}}\left(E, s, s'\right) \mapsto \mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}, \mathord{\text{q.1}}, \mathord{\text{q.2}}\right)\right)
$$

**Lean declaration (line 39)**

```lean
@[fun_prop] lemma continuous_realPairWeil : Continuous fun q : _ × PairFock E s s' ↦
  realPairWeil γ γ' q.1 q.2
```

## `det_eq_prod_principalMinor`

**Lemma**

For any parameter of type $\mathord{\text{USign}}\left(s\right)$ $u$, assuming $\uparrow u$ belongs to $\mathord{\text{blockDiagAlg}}\left(s\right)$ (denoted by $h$), $\mathord{\text{u.1.1.det}}$ equals $\prod_{\sigma} \mathord{\text{principalMinor}}\left(u, \left(s\left(\mathord{\cdot}\right) = \sigma\right)\right)$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{USign}}\left(s\right),\; h : \uparrow u \in \mathord{\text{blockDiagAlg}}\left(s\right), \\
\mathord{\text{u.1.1.det}} = \prod_{\sigma} \mathord{\text{principalMinor}}\left(u, \left(s\left(\mathord{\cdot}\right) = \sigma\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma det_eq_prod_principalMinor {u : USign s} (h : ↑u ∈ blockDiagAlg s) : u.1.1.det = ∏ σ,
  principalMinor u (s · = σ)
```

## `realPairWeil_polyVector`

> For x, y block diagonal for signs s, s′ of signatures (p,q), (p′,q′): Ω(x,y)v_P = ∏_w (det
> y⁺)^{γ−q}(det y⁻)^{γ−p}(det x⁺)^{q′−γ′}(det x⁻)^{p′−γ′} v_Q, Q from P by X_{ab} ↦ ∑
> y_{ia}(x⁻¹)_{bj}X_{ij} if s′_a = s_b, else ∑ (y⁻¹)_{ai}x_{jb}X_{ij}.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 54)**

```lean
lemma realPairWeil_polyVector (hx : ∀ w, ↑(x w) ∈ blockDiagAlg s) (hy : ∀ w,
  ↑(y w) ∈ blockDiagAlg s') P : realPairWeil γ γ' (x, y) (polyVector _ P) =
  (∏ w, ∏ σ ∈ {1, -1}, principalMinor (y w) (s' · = σ) ^ (γ w - Nat.card {i //
  s i = -σ}) * principalMinor (x w) (s · = σ) ^ (Nat.card {i // s' i = -σ} - γ' w)) •
  polyVector _ (aeval (fun c ↦ ∑ i, ∑ j, ite (s' c.2.1 = s c.2.2) ((y c.1).1.1 i c.2.1 *
  (x c.1)⁻¹.1.1 c.2.2 j) ((y c.1)⁻¹.1.1 c.2.1 i * (x c.1).1.1 j c.2.2) • X (c.1, i, j)) P) := by
  have e := maxCompactU.coe_inv ⟨pairHomInf (x, y), ?_⟩
  erw [_root_.smul_apply, weilRep_eq_integral, ← integrated_vacElem (polyVector _ (aeval _ P)),
    smul_smul, congr(_ * $(realMultiplier_blockU _)), ← prod_mul_distrib]
  congrm (∏ w, ?_) • ∫ _, ?_ • _ ∂_
  rw [realMultiplier, ← U.principalMinor_coe_inv,
    ← div_eq_of_eq_mul _ (principalMinor_mul (b := y w ⊗ₖ 1) _)]
  pick_goal 4
  simp [realVac, star_mulVec_dotProduct, *]
  simp [← e]; convert! (eval₂Hom_bind₁ ..).symm
  nth_rw 1 [holCoord_eq, e]; norm_cast
  repeat simp [← map_inv, principalMinor_kronecker_one, one_kronecker, pairHom, blockDiagonal_apply,
    sum_prod_type, holCoord_eq, ← fun w ↦ prod_fiberwise' s fun c ↦
    principalMinor (y w) (s' · * c = -1), mul_zpow, zpow_sub₀, pairHomInf, pairSign, ← fun w ↦
    prod_fiberwise' s' fun c ↦ principalMinor (x w) (c * s · = -1), det_eq_prod_principalMinor, *,
    entrywise, mem_blockDiagAlg, mem_maxCompactU, mul_eq_one_iff_eq_inv,
    apply_ite] <;> (try split) <;> grind [mul_eq_zero, mem_blockDiagAlg, → blockDiagAlg.inv_mem]
```

## `pairThetaKer`

> The theta kernel of the pair S, T with characters a, b: the representation ω_{a,b} on
> 𝒮(Hom(S,T)) and the theta functional of Hom(S,T), as a `ThetaKernel`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 88)**

```lean
@[simps] abbrev pairThetaKer : ThetaKernel (𝒮 (S.hom T)) S T :=
  ⟨pairWeil S T a b, θ _, by fun_prop, by simp_all [← Prod.mk_mul_mk, pairWeil_of_mem_Gamma]⟩
```

## `pairWeil_integrated`

> If a has weight γ and b has weight γ' (with tame parts ψ, ψ'), then for real points x, y,
> ω_{a,b}(x,y)(v⊗f) = (Ω(x,y)v)⊗f, where Ω is the real Weil representation of the pair for the
> weights γ, γ'.

**Lemma**

For any parameter $x$, $y$, $v$, $f$, assuming an instance of $\mathord{\text{HasWeight}}\left(a, \gamma, \psi\right)$ is available and an instance of $\mathord{\text{HasWeight}}\left(b, \mathord{\text{γ'}}, \mathord{\text{ψ'}}\right)$ is available, $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(x, 1\right), y, 1\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right)$ equals $\mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}, \left(x, y\right), v\right), f\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{HasWeight}}\left(a, \gamma, \psi\right)\right],\; \left[\mathord{\text{HasWeight}}\left(b, \mathord{\text{γ'}}, \mathord{\text{ψ'}}\right)\right],\; x, y, v, f, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(x, 1\right), y, 1\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right) = \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}, \left(x, y\right), v\right), f\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma pairWeil_integrated [HasWeight a γ ψ] [HasWeight b γ' ψ'] x y v f :
  pairWeil S T a b ((x, 1), y, 1) (integrated _ v f) =
  integrated _ (realPairWeil γ γ' (x, y) v) f
```

## `pairWeil_integrated_fin`

**Lemma**

For any parameter $k$, $k'$, $v$, $f$, $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, k\right), 1, k'\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right)$ equals $\mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, k\right), 1, k'\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, k, k', v, f, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, k\right), 1, k'\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right) = \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, k\right), 1, k'\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
@[simp] lemma pairWeil_integrated_fin k k' v f : pairWeil S T a b ((1, k), 1, k') (integrated _ v
  f) = integrated _ v (pairWeil S T a b ((1, k), 1, k') f)
```

## `pairWeil_integrated_right`

**Lemma**

For any parameter $f$, parameter $h$, $v$, assuming an instance of $\mathord{\text{HasWeight}}\left(a, \gamma, \psi\right)$ is available, $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(1, h, 1\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right)$ equals $\mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{realPairWeil}}\left(\gamma, 0, \left(1, h\right), v\right), f\right)$.

$$
\begin{gathered}
\forall\, f,\; \left[\mathord{\text{ha}} : \mathord{\text{HasWeight}}\left(a, \gamma, \psi\right)\right],\; h, v, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(1, h, 1\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right) = \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{realPairWeil}}\left(\gamma, 0, \left(1, h\right), v\right), f\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma pairWeil_integrated_right {f} [ha : HasWeight a γ ψ] h v : pairWeil S T a b (1, h, 1)
  (integrated _ v f) = integrated _ (realPairWeil γ 0 (1, h) v) f
```

## `pairWeil_integrated_all`

**Lemma**

For any parameter $a$, $b$, parameter $x$, $k$, $y$, $k'$, $v$, $f$, assuming an instance of $\mathord{\text{HasWeight}}\left(a, \gamma, \psi\right)$ is available and an instance of $\mathord{\text{HasWeight}}\left(b, \mathord{\text{γ'}}, \mathord{\text{ψ'}}\right)$ is available, $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(x, k\right), y, k'\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right)$ equals $\mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}, \left(x, y\right), v\right), \mathord{\text{pairWeil}}\left(S, T, a, b, \left(k, k'\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, a, b,\; \left[\mathord{\text{HasWeight}}\left(a, \gamma, \psi\right)\right],\; \left[\mathord{\text{HasWeight}}\left(b, \mathord{\text{γ'}}, \mathord{\text{ψ'}}\right)\right],\; x, k, y, k', v, f, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(x, k\right), y, k'\right), \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, f\right)\right) = \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{realPairWeil}}\left(\gamma, \mathord{\text{γ'}}, \left(x, y\right), v\right), \mathord{\text{pairWeil}}\left(S, T, a, b, \left(k, k'\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma pairWeil_integrated_all {a b} [HasWeight a γ ψ] [HasWeight b γ' ψ'] x k y k' v f :
  pairWeil S T a b ((x, k), y, k')
  (integrated _ v f) = integrated _ (realPairWeil γ γ' (x, y) v) (pairWeil S T a b (k, k') f)
```

## Lean context

```lean
noncomputable section

section

variable (E : Type) [Field E] [NumberField E] {n n' : Type} [Fintype n] [Fintype n'] (s : n → ℤˣ)
  (s' : n' → ℤˣ) (γ γ' : _ → ℤ) {x : GInf E s} {y : GInf E s'}

open Matrix Kronecker Fintype Finset Space MvPolynomial Heisenberg.IsVacuum AutChar

variable {E s s'}

attribute [simp] principalMinor_of_forall principalMinor_of_forall_not

end

open Matrix Kronecker Fintype Finset Space MvPolynomial Heisenberg.IsVacuum AutChar

variable {E : Type} [Field E] [CMType E] {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {γ γ' : _ → ℤ} {x : GInf E s} {y : GInf E s'} [WeilData E] (S : Space E n s)
  (T : Space E n' s') (a b : AutChar E) {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

attribute [local simp] pairWeil omega_integrated G.onHom_eq realPairWeil HasWeight.apply_eq
  pairHomInf MonoidHom.pi

variable {S T}
```
