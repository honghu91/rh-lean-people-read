# Mathematical notes on `Ainf.lean`

Source file `src/Lib/PadicHodge/PeriodRings/Ainf.lean`

Declarations identified: 42.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: Tilt of O_C, A_inf, theta, epsilon, xi, mu, actions; tilt is algebraically closed.

## `mk_complex_eq_mk_padicAlgCl`

**Lemma**

For any parameter $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, $\#\mathbb{C}$ equals $\#\mathord{\text{PadicAlgCl}}\left(p\right)$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right], \\
\#\mathbb{C} = \#\mathord{\text{PadicAlgCl}}\left(p\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma mk_complex_eq_mk_padicAlgCl {p} [Fact p.Prime] : #ℂ = #(PadicAlgCl p)
```

## `FrobGal`

> The monoid ℕ × G_p, with G_p the absolute Galois group of Q_p; on the period rings with a
> Frobenius φ, the pair (n, g) acts as φ^n g.

**Abbreviation**

define $\mathord{\text{FrobGal}}$ as $\mathord{\text{Multiplicative}}\left(\mathbb{N}\right) \times \mathord{\text{Gp}}\left(p\right)$.

$$
\mathord{\text{FrobGal}} = \mathord{\text{Multiplicative}}\left(\mathbb{N}\right) \times \mathord{\text{Gp}}\left(p\right)
$$

**Lean declaration (line 24)**

```lean
abbrev FrobGal := Multiplicative ℕ × Gp p
```

## `OFlat`

> The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring of integers of
> C_p.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 28)**

```lean
@[instance_reducible] def OFlat := PreTilt OC p
deriving CommRing, CharP _ p, PerfectRing _ p, IsDomain, ValuationRing
```

## `Ainf`

> The ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring of integers of C_p.

**Abbreviation**

define $\mathord{\text{Ainf}}$ as $\mathord{\text{WittVector}}\left(p, \mathord{\text{OFlat}}\right)$.

$$
\mathord{\text{Ainf}} = \mathord{\text{WittVector}}\left(p, \mathord{\text{OFlat}}\right)
$$

**Lean declaration (line 32)**

```lean
abbrev Ainf := WittVector p OFlat
```

## `CFlat`

> The fraction field C^♭ of the tilt O^♭ of the ring of integers of C_p.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 35)**

```lean
@[instance_reducible] def CFlat := FractionRing OFlat
deriving Field, Algebra OFlat, IsFractionRing OFlat, FaithfulSMul OFlat, CharP _ p
```

## `WittCFlat`

> The ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of O^♭.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 39)**

```lean
@[instance_reducible] def WittCFlat := WittVector p CFlat deriving CommRing, IsDomain
```

## `theta`

> Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p, sending the
> Teichmüller lift [x] to x^♯.

**Abbreviation**

define $\mathord{\text{theta}}$ as $\mathord{\text{fontaineTheta}}\,\ldots$ with values of type $\mathord{\text{Ainf}} \mathbin{\text{→+*}} \mathord{\text{OC}}$.

$$
\mathord{\text{theta}} = \mathord{\text{fontaineTheta}}\,\ldots
$$

**Lean declaration (line 43)**

```lean
abbrev theta : Ainf →+* OC := fontaineTheta ..
```

## `theta_teichmuller`

**Lemma**

For any parameter $x$, $\mathord{\text{theta}}\left(\mathord{\text{teichmuller}}\left(p, x\right)\right)$ equals $\mathord{\text{x.untilt}}$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{theta}}\left(\mathord{\text{teichmuller}}\left(p, x\right)\right) = \mathord{\text{x.untilt}}
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
@[simp] lemma theta_teichmuller x : theta (teichmuller p x) = x.untilt
```

## `Instance 1`

**Typeclass instance**

Given parameter $G$, $G$ is an additive commutative monoid, an instance of $\mathord{\text{Module}}\left(\mathbb{Q}\right) \ge 0\left(G\right)$ is available, provide an instance of $\mathord{\text{PerfectRing}}\left(\mathord{\text{Multiplicative}}\left(G\right), p\right)$.

$$
\mathord{\text{PerfectRing}}\left(\mathord{\text{Multiplicative}}\left(G\right), p\right)
$$

**Lean declaration (line 48)**

```lean
instance {G} [AddCommMonoid G] [Module ℚ≥0 G] : PerfectRing (Multiplicative G) p
```

## `exists_tilt_lift_of_character`

> Every homomorphism a from the additive group ℚ to the multiplicative monoid of C_p with a(1)
> = 1 lifts to the tilt: some homomorphism χ: ℚ → O^♭ has χ(s)^♯ = a(s) for all s.

**Lemma**

For any parameter of type $\mathord{\text{Multiplicative}}\left(\mathbb{Q}\right) \mathbin{\text{→*}} \mathord{\text{ℂ\_}}\left[p\right]$ $a$, assuming $a\left(\mathord{\text{.ofAdd}}\left(1\right)\right)$ equals $1$ (denoted by $k$), There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→*}} \mathord{\text{OFlat}}$ $\chi$ such that For any parameter $s$, $\chi\left(s\right).\mathord{\text{untilt}}$ equals $a\left(s\right)$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{Multiplicative}}\left(\mathbb{Q}\right) \mathbin{\text{→*}} \mathord{\text{ℂ\_}}\left[p\right],\; k : a\left(\mathord{\text{.ofAdd}}\left(1\right)\right) = 1, \\
\exists\, \chi : \mathord{\text{\_}} \mathbin{\text{→*}} \mathord{\text{OFlat}},\quad \forall\, s,\quad \chi\left(s\right).\mathord{\text{untilt}} = a\left(s\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma exists_tilt_lift_of_character (a : Multiplicative ℚ →* ℂ_[p]) (k : a (.ofAdd 1) = 1) : ∃ χ : _
  →* OFlat, ∀ s, (χ s).untilt = a s
```

## `epsPow`

> The map s ↦ ε^s: a chosen homomorphism from ℚ to the multiplicative monoid of O^♭ with
> (ε^s)^♯ a primitive root of unity of order the denominator of s.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 60)**

```lean
def epsPow :=
  (exists_tilt_lift_of_character ⟨⟨(algebraMap _ _ <| (IsAlgClosed.ringEquiv_of_equiv_of_charZero
  (mk_complex ▸ cantor _) (Quotient.exact (@mk_complex_eq_mk_padicAlgCl p _))).some <|
  exp <| 2 * Real.pi * I * ·.toAdd), by simp⟩, by simp [mul_add, exp_add]⟩ (by simp)).choose
```

## `isPrimitiveRoot_untilt_epsPow`

> For every rational number s, the untilt (ε^s)^♯ of the element ε^s of O^♭ (`epsPow`)
> is a primitive root of unity of order the denominator of s.

**Lemma**

For any parameter $s$, $\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{epsPow}}\left(s\right).\mathord{\text{untilt}}, \mathord{\text{s.toAdd.den}}\right)$ holds.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{epsPow}}\left(s\right).\mathord{\text{untilt}}, \mathord{\text{s.toAdd.den}}\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma isPrimitiveRoot_untilt_epsPow s : IsPrimitiveRoot (epsPow s).untilt s.toAdd.den
```

## `epsRoot`

> A chosen element e of O^♭ with (e^p)^♯ = 1 and e^♯ ≠ 1; it is ε^{1/p} for a compatible
> system ε = (1, ζ_p, ζ_{p²}, …).

**Definition**

define $\mathord{\text{epsRoot}}$ as $\mathord{\text{epsPow}}\left(\mathord{\text{.ofAdd}}\left(p^{-1}\right)\right)$.

$$
\mathord{\text{epsRoot}} = \mathord{\text{epsPow}}\left(\mathord{\text{.ofAdd}}\left(p^{-1}\right)\right)
$$

**Lean declaration (line 73)**

```lean
def epsRoot := epsPow (.ofAdd p⁻¹)
```

## `epsTilt`

> The element ε = (1, ζ_p, ζ_{p²}, …) of O^♭, defined as the p-th power of the chosen element
> ε^{1/p}.

**Definition**

define $\mathord{\text{epsTilt}}$ as $\mathord{\text{epsRoot}}^{p}$.

$$
\mathord{\text{epsTilt}} = \mathord{\text{epsRoot}}^{p}
$$

**Lean declaration (line 77)**

```lean
def epsTilt := epsRoot ^ p
```

## `epsPow_one`

**Lemma**

$\mathord{\text{epsPow}}\left(\mathord{\text{.ofAdd}}\left(1\right)\right)$ equals $\mathord{\text{epsTilt}}$.

$$
\mathord{\text{epsPow}}\left(\mathord{\text{.ofAdd}}\left(1\right)\right) = \mathord{\text{epsTilt}}
$$

**Lean declaration (line 79)**

```lean
@[simp] lemma epsPow_one : epsPow (.ofAdd 1) = epsTilt
```

## `untilt_epsTilt`

> The element ε = (1, ζ_p, ζ_{p²}, …) of O^♭ has untilt ε^♯ = 1.

**Lemma**

$\mathord{\text{epsTilt.untilt}}$ equals $1$.

$$
\mathord{\text{epsTilt.untilt}} = 1
$$

**Lean declaration (line 83)**

```lean
@[simp] lemma untilt_epsTilt :
  epsTilt.untilt = 1
```

## `tau`

> The element τ = [ε^{1/p}] − 1 of A_inf, where the brackets denote the Teichmüller lift.

**Definition**

define $\mathord{\text{tau}}$ as $\mathord{\text{teichmuller}}\left(p, \mathord{\text{epsRoot}}\right) - 1$ with values of type $\mathord{\text{Ainf}}$.

$$
\mathord{\text{tau}} = \mathord{\text{teichmuller}}\left(p, \mathord{\text{epsRoot}}\right) - 1
$$

**Lean declaration (line 87)**

```lean
def tau : Ainf := teichmuller p epsRoot - 1
```

## `mu`

> The element μ = [ε] − 1 of A_inf, where the brackets denote the Teichmüller lift.

**Definition**

define $\mathord{\text{mu}}$ as $\mathord{\text{teichmuller}}\left(p, \mathord{\text{epsTilt}}\right) - 1$ with values of type $\mathord{\text{Ainf}}$.

$$
\mathord{\text{mu}} = \mathord{\text{teichmuller}}\left(p, \mathord{\text{epsTilt}}\right) - 1
$$

**Lean declaration (line 90)**

```lean
def mu : Ainf := teichmuller p epsTilt - 1
```

## `xi`

> The element ξ of A_inf equal to the sum of [ε^{1/p}]^i for 0 ≤ i < p, so that ξτ = μ.

**Definition**

define $\mathord{\text{xi}}$ as $\sum_{i \in \mathord{\text{.range}}\left(p\right)} \mathord{\text{teichmuller}}\left(p, \mathord{\text{epsRoot}}\right)^{i}$ with values of type $\mathord{\text{Ainf}}$.

$$
\mathord{\text{xi}} = \sum_{i \in \mathord{\text{.range}}\left(p\right)} \mathord{\text{teichmuller}}\left(p, \mathord{\text{epsRoot}}\right)^{i}
$$

**Lean declaration (line 93)**

```lean
def xi : Ainf := ∑ i ∈ .range p, teichmuller p epsRoot ^ i
```

## `xi_mul_tau`

> In A_inf one has ξτ = μ, where τ = [ε^{1/p}] − 1 and μ = [ε] − 1.

**Lemma**

$\mathord{\text{xi}} \cdot \mathord{\text{tau}}$ equals $\mathord{\text{mu}}$.

$$
\mathord{\text{xi}} \cdot \mathord{\text{tau}} = \mathord{\text{mu}}
$$

**Lean declaration (line 96)**

```lean
lemma xi_mul_tau : xi * tau = mu
```

## `OFlat.isAIC`

> Every monic polynomial of positive degree over O^♭, the tilt of the ring of integers of C_p,
> has a root in O^♭.

**Lemma**

$\mathord{\text{IsAIC}}\left(\mathord{\text{OFlat}}\right)$ holds.

$$
\mathord{\text{IsAIC}}\left(\mathord{\text{OFlat}}\right)
$$

**Lean declaration (line 100)**

```lean
lemma OFlat.isAIC : IsAIC OFlat
```

## `frobEnd`

> For a ring A with an action of ℕ × G_p, the ring endomorphism given by the generator of ℕ
> paired with the identity of G_p, the Frobenius φ.

**Definition**

define $\mathord{\text{frobEnd}}$ as $\mathord{\text{toRingHom}}\left(\mathord{\text{FrobGal}}, A, \left(\mathord{\text{.ofAdd}}\left(1\right), 1\right)\right)$.

$$
\mathord{\text{frobEnd}} = \mathord{\text{toRingHom}}\left(\mathord{\text{FrobGal}}, A, \left(\mathord{\text{.ofAdd}}\left(1\right), 1\right)\right)
$$

**Lean declaration (line 122)**

```lean
def frobEnd := toRingHom FrobGal A (.ofAdd 1, 1)
```

## `Instance 2`

> `W(R)` is a `ℤ_p = W(𝔽_p)`-algebra for every ring `R` of characteristic `p`.

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, R\right)\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, R\right)\right)
$$

**Lean declaration (line 125)**

```lean
instance : Algebra ℤ_[p] (WittVector p R)
```

## `Instance 3`

> `W(S)` is a `W(A)`-algebra for every `A`-algebra `S`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 129)**

```lean
instance (priority := low) [Algebra A S] : Algebra (WittVector p A) (WittVector p S) :=
  (WittVector.map (algebraMap ..)).toAlgebra
```

## `actOFlat`

> Frobenius and `G_p` act on `O^♭`.

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{OFlat}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGal}}, \mathord{\text{OFlat}}\right)
$$

**Lean declaration (line 133)**

```lean
instance actOFlat :
  MulSemiringAction FrobGal OFlat
```

## `Instance 4`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 138)**

```lean
instance (priority := 100) FrobGal.galAct : MulSemiringAction (Gp p) A :=
  compHom (M := FrobGal) _ (.inr ..)
```

## `FrobGal.smulCommClass_gal`

**Lemma**

assuming an instance of $\mathord{\text{SMulCommClass}}\left(\mathord{\text{FrobGal}}, N, A\right)$ is available, $\mathord{\text{SMulCommClass}}\left(\mathord{\text{Gp}}\left(p\right), N, A\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{SMulCommClass}}\left(\mathord{\text{FrobGal}}, N, A\right)\right], \\
\mathord{\text{SMulCommClass}}\left(\mathord{\text{Gp}}\left(p\right), N, A\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
@[instance 100] lemma FrobGal.smulCommClass_gal [SMulCommClass FrobGal N A] :
  SMulCommClass (Gp p) N A
```

## `FrobGal.smul_def`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 144)**

```lean
@[local simp] lemma FrobGal.smul_def (x : A) : (Multiplicative.ofAdd n, g) • x =
  frobEnd^[n] (g • x) := by erw [smul_iterate_apply, smul_smul]; congr <;> simp
```

## `smul_frobEnd`

**Lemma**

For any parameter of type $A$ $x$, $g \cdot \mathord{\text{frobEnd}}\left(x\right)$ equals $\mathord{\text{frobEnd}}\left(g \cdot x\right)$.

$$
\begin{gathered}
\forall\, x : A, \\
g \cdot \mathord{\text{frobEnd}}\left(x\right) = \mathord{\text{frobEnd}}\left(g \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
@[simp] lemma smul_frobEnd (x : A) : g • frobEnd x = frobEnd (g • x)
```

## `OFlat.untiltRoot`

> For n and x in O^♭, the element (x^{1/p^n})^♯ of the ring of integers of C_p, the untilt of
> the p^n-th root of x.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 151)**

```lean
def OFlat.untiltRoot := untilt ((frobeniusEquiv _ p).symm^[n] x)
```

## `OFlat.mk_untiltRoot`

**Lemma**

$\uparrow \mathord{\text{untiltRoot}}\left(n, x\right)$ equals $\mathord{\text{x.coeff}}\left(n\right)$.

$$
\uparrow \mathord{\text{untiltRoot}}\left(n, x\right) = \mathord{\text{x.coeff}}\left(n\right)
$$

**Lean declaration (line 153)**

```lean
lemma OFlat.mk_untiltRoot : ↑(untiltRoot n x) = x.coeff n
```

## `wittVector_map_algebraMap`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $f$, parameter of type $\mathord{\text{ℤ\_}}\left[p\right]$ $a$, assuming an instance of $\mathord{\text{CharP}}\left(S, p\right)$ is available, $\mathord{\text{map}}\left(\left(p := p\right), f, a\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CharP}}\left(S, p\right)\right],\; f : R \mathbin{\text{→+*}} S,\; a : \mathord{\text{ℤ\_}}\left[p\right], \\
\mathord{\text{map}}\left(\left(p := p\right), f, a\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma wittVector_map_algebraMap [CharP S p] (f : R →+* S) (a : ℤ_[p]) : map (p := p) f a =
  algebraMap _ _ a
```

## `Instance 5`

**Typeclass instance**

Given an instance of $\mathord{\text{MulSemiringAction}}\left(M, R\right)$ is available, provide an instance of $\mathord{\text{SMulCommClass}}\left(M, \mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, R\right)\right)$.

$$
\mathord{\text{SMulCommClass}}\left(M, \mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, R\right)\right)
$$

**Lean declaration (line 160)**

```lean
instance [MulSemiringAction M R] : SMulCommClass M ℤ_[p] (WittVector p R)
```

## `Instance 6`

**Typeclass instance**

Given an instance of $\mathord{\text{MulSemiringAction}}\left(M, \mathord{\text{Ainf}}\right)$ is available, an instance of $\mathord{\text{MulSemiringAction}}\left(M, S\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{ℤ\_}}\left[p\right], S\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, S\right)$ is available, an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{Ainf}}, S\right)$ is available, an instance of $\mathord{\text{SMulCommClass}}\left(M, \mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{Ainf}}\right)$ is available, an instance of $\mathord{\text{SMulDistribClass}}\left(M, \mathord{\text{Ainf}}, S\right)$ is available, provide an instance of $\mathord{\text{SMulCommClass}}\left(M, \mathord{\text{ℤ\_}}\left[p\right], S\right)$.

$$
\mathord{\text{SMulCommClass}}\left(M, \mathord{\text{ℤ\_}}\left[p\right], S\right)
$$

**Lean declaration (line 163)**

```lean
instance [MulSemiringAction M Ainf] [MulSemiringAction M S] [Algebra ℤ_[p] S] [Algebra Ainf S]
    [IsScalarTower ℤ_[p] Ainf S] [SMulCommClass M ℤ_[p] Ainf] [SMulDistribClass M Ainf S] :
    SMulCommClass M ℤ_[p] S
```

## `Instance 7`

**Typeclass instance**

Given an instance of $\mathord{\text{CharP}}\left(S, p\right)$ is available, an instance of $\mathord{\text{Algebra}}\left(R, S\right)$ is available, provide an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, R\right), \mathord{\text{WittVector}}\left(p, S\right)\right)$.

$$
\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, R\right), \mathord{\text{WittVector}}\left(p, S\right)\right)
$$

**Lean declaration (line 167)**

```lean
instance [CharP S p] [Algebra R S] : IsScalarTower ℤ_[p] (WittVector p R) (WittVector p S)
```

## `OFlat.frobEnd_apply`

**Lemma**

$\mathord{\text{frobEnd}}\left(x\right)$ equals $x^{p}$.

$$
\mathord{\text{frobEnd}}\left(x\right) = x^{p}
$$

**Lean declaration (line 170)**

```lean
lemma OFlat.frobEnd_apply : frobEnd x = x ^ p
```

## `Instance 8`

**Typeclass instance**

Given an instance of $\mathord{\text{SMul}}\left(S, A\right)$ is available, an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, S, A\right)$ is available, provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), S, A\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), S, A\right)
$$

**Lean declaration (line 174)**

```lean
instance [SMul S A] [SMulDistribClass FrobGal S A] : SMulDistribClass (Gp p) S A
```

## `frobEnd_algebraMap`

**Lemma**

For any parameter of type $S$ $x$, assuming an instance of $\mathord{\text{Algebra}}\left(S, A\right)$ is available and an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, S, A\right)$ is available, $\mathord{\text{frobEnd}}\left(\left(x : A\right)\right)$ equals $\mathord{\text{frobEnd}}\left(x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(S, A\right)\right],\; \left[\mathord{\text{SMulDistribClass}}\left(\mathord{\text{FrobGal}}, S, A\right)\right],\; x : S, \\
\mathord{\text{frobEnd}}\left(\left(x : A\right)\right) = \mathord{\text{frobEnd}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
@[simp] lemma frobEnd_algebraMap [Algebra S A] [SMulDistribClass FrobGal S A] (x : S) :
    frobEnd (x : A) = frobEnd x
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(G, \mathord{\text{CFlat}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(G, \mathord{\text{CFlat}}\right)
$$

**Lean declaration (line 180)**

```lean
instance : MulSemiringAction G CFlat
```

## `Instance 10`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(G, \mathord{\text{Ainf}}, \mathord{\text{WittCFlat}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(G, \mathord{\text{Ainf}}, \mathord{\text{WittCFlat}}\right)
$$

**Lean declaration (line 185)**

```lean
instance : SMulDistribClass G Ainf WittCFlat
```

## `Instance 11`

**Typeclass instance**

provide an instance of $\mathord{\text{CharP}}\left(\mathord{\text{IsLocalRing.ResidueField}}\left(\mathord{\text{OFlat}}\right), p\right)$.

$$
\mathord{\text{CharP}}\left(\mathord{\text{IsLocalRing.ResidueField}}\left(\mathord{\text{OFlat}}\right), p\right)
$$

**Lean declaration (line 188)**

```lean
instance : CharP (IsLocalRing.ResidueField OFlat) p
```

## `Instance 12`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAlgClosed}}\left(\mathord{\text{CFlat}}\right)$.

$$
\mathord{\text{IsAlgClosed}}\left(\mathord{\text{CFlat}}\right)
$$

**Lean declaration (line 190)**

```lean
instance : IsAlgClosed CFlat
```

## Lean context

```lean
noncomputable section

attribute [-simp] IsUnit.dvd pow_left_inj₀ map_smul

open MulSemiringAction Polynomial PreTilt IsOfFinOrder nonZeroDivisors WittVector Perfection
  NeZero Ideal.Quotient Fact ZMod ValuationRing Cardinal Complex IsPrimitiveRoot

variable {p} [ThePrime p]

variable {A R N S} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R] [CharP R p]
  [CommRing S] {M} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

open algebraMap

variable {G} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]
```
