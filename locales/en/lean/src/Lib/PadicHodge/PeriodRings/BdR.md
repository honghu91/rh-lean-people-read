# Mathematical notes on `BdR.lean`

Source file `src/Lib/PadicHodge/PeriodRings/BdR.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
> stands in place of B_cris, the period t is built without logarithms, and regularity is proved
> through a Kummer chart. Source: P. Colmez, Théorie d'Iwasawa des représentations de de Rham d'un
> corps local, Ann. of Math. 148 (1998), III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques,
> Astérisque 223 (1994); X. Caruso, An introduction to p-adic period rings (2019), §3.
> 
> This file: The ideal W(m♭) and continuity of the Galois action on W(C♭) modulo p^m. Galois acts on
> [ε]−1 by the cyclotomic character modulo its square. Existence of Fontaine's period t with φt = pt,
> gt = χ(g)t, without logarithm. Frobenius contraction: solutions of ξ^n v = uφ(w) in A_max lie in
> A_inf[1/p]. B_dR with Galois action, embedding of Q̄_p; surjectivity in the fundamental exact
> sequence.

## `wittMaxIdeal`

> The ideal W(𝔪^♭) of A_inf: the kernel of the map from A_inf to the Witt vectors of the
> residue field of O^♭.

**Definition**

define $\mathord{\text{wittMaxIdeal}}$ as $\mathord{\text{ker}}\left(\mathord{\text{toWittResidue}}\right)$.

$$
\mathord{\text{wittMaxIdeal}} = \mathord{\text{ker}}\left(\mathord{\text{toWittResidue}}\right)
$$

**Lean declaration (line 27)**

```lean
def wittMaxIdeal := ker toWittResidue
```

## `mem_wittMaxIdeal`

**Lemma**

For any parameter $a$, $a$ belongs to $\mathord{\text{wittMaxIdeal}}$ if and only if (For any parameter $n$, it is not the case that $\mathord{\text{IsUnit}}\left(\mathord{\text{a.coeff}}\left(n\right)\right)$ holds).

$$
\begin{gathered}
\forall\, a, \\
a \in \mathord{\text{wittMaxIdeal}} \iff \left(\forall\, n,\quad \neg \mathord{\text{IsUnit}}\left(\mathord{\text{a.coeff}}\left(n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma mem_wittMaxIdeal {a} : a ∈ wittMaxIdeal ↔ ∀ n,
  ¬IsUnit (a.coeff n)
```

## `teichmuller_mem_wittMaxIdeal`

**Lemma**

For any parameter $x$, assuming it is not the case that $\mathord{\text{IsUnit}}\left(x\right)$ holds (denoted by $h$), $\mathord{\text{teichmuller}}\left(p, x\right)$ belongs to $\mathord{\text{wittMaxIdeal}}$.

$$
\begin{gathered}
\forall\, x,\; h : \neg \mathord{\text{IsUnit}}\left(x\right), \\
\mathord{\text{teichmuller}}\left(p, x\right) \in \mathord{\text{wittMaxIdeal}}
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma teichmuller_mem_wittMaxIdeal {x} (h : ¬IsUnit x) : teichmuller p x ∈ wittMaxIdeal
```

## `WittCFlat.eventually_smul_sub_mem`

> For a, d in W(C^♭) and m ≥ 0: for all g near 1 in G_p, (ga − a)d lies in W(𝔪^♭) + p^m
> W(C^♭).

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 37)**

```lean
lemma WittCFlat.eventually_smul_sub_mem (a d : WittCFlat) m : ∀ᶠ g : Gp p in nhds 1,
  ∃ b ∈ wittMaxIdeal, p.cast ^ m ∣ (g • a - a) * d - b := by
  delta WittCFlat at *; let := mk' (ValuationRing.valuation OFlat CFlat)
  have A (x : OFlat) : Continuous (· • x : Gp p → CFlat) := .of_at fun g s t ↦ (mem_nhds.1 t).rec
    fun γ h ↦ ((restrict₀_surjective _).comp (mk'_surjective OFlat⁰) γ.1).elim fun (c, e) k ↦
    (not_forall.1 ((γ.ne_zero <| k ▸ by simp [·] : c ≠ 0) ∘ ext)).elim fun n H ↦
    (tendsto_nhds.1 (continuousAt_id.smul_const (x.untiltRoot n).1) ‖(p : OC)‖ (by simp [ne])).mono
    fun a b ↦ h (k ▸ v.restrict_lt_iff.2 (not_le.1 fun ⟨s, i⟩ ↦ H (by
    simp [eq_div_iff, smul_def, ← map_mul, ← map_sub, dist_eq_norm] at *
    erw [← i, map_mul, map_mul, map_sub, map_pow, map_pow, map_zero]
    simp [← coeff_tiltMap _ (x.mk_untiltRoot n), ← map_sub, (Quotient.eq_zero_iff_dvd ..).2,
      dvd_iff_norm_le, b.le, -map_smul])))
  let Z :=
    (mk p (fun i ↦ (⟨(· • a.1 i), (mk'_surjective OFlat⁰ (a.1 i)).rec fun (c, e) ↦ (· ▸ by simpa
    [smul_div₀'] using! ((A c).div (A e) (by simp [smul_eq_zero_iff_eq])))⟩ : C(Gp p, _))) - a) * d
  have E g : Z.map (ContinuousMap.evalAlgHom ℤ _ g).1 = (g • a - a) * d := by aesop
  filter_upwards [(Finset.range m).eventually_all.2 fun i _ ↦ (Z.1 i).2.tendsto 1 (mem_nhds.2
    ⟨1, fun y h ↦ ((v.restrict_lt_one_iff.1 h).rec fun ⟨c, e⟩ h ↦ ⟨⟨c, (h ⟨·.unit.inv,
    e ▸ by simp [smul_smul]⟩)⟩, e⟩ : ∃ c : maximalIdeal OFlat, c.1 • 1 = y - _)⟩)] with g h
  choose! c _ using h; use ⟨(c ·)⟩, mem_wittMaxIdeal.2 (c · |>.2)
  simp_all [pow_dvd_sub_iff_coeff_eq, algebraMap_toAlgebra, WittVector.ext_iff, Algebra.cast,
    smul_def]
```

## `Lift.iterate_frobEnd_teichmuller`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 64)**

```lean
@[simp] lemma Lift.iterate_frobEnd_teichmuller (x : OFlat) n : frobEnd^[n] (WittVector.teichmuller p
  x) = .teichmuller p x ^ p ^ n := by induction n <;> simp_all; ring
```

## `Lift.pow_p_pow_sub_mem_of_xi_dvd`

> For x, y in A_inf with x ≡ y modulo ξ, and every m, one has x^(p^m) ≡ y^(p^m) modulo the
> ideal (p, ξ)^m.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 69)**

```lean
lemma Lift.pow_p_pow_sub_mem_of_xi_dvd {x y} (h : xi ∣ x - y) m :
    x ^ p ^ m - y ^ p ^ m ∈ Ideal.span {↑p, xi} ^ m := Ideal.mul_le_left (SModEq.sub_mem.1
    ((SModEq.sub_mem.2 (Ideal.mem_of_dvd _ h (by bound))).pow_pow_add_one (by bound) _))
```

## `Lift.mu_sq_dvd_smul_mu_sub`

> For g in G_p, gμ ≡ χ(g)μ modulo μ² in A_inf, where μ = [ε] − 1 and χ is the cyclotomic
> character.

**Lemma**

For any parameter $g$, $\mathord{\text{mu}}^{2}$ divides $g \cdot \mathord{\text{mu}} - \mathord{\text{cyclotomicGp}}\left(g\right).1 \cdot \mathord{\text{mu}}$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{mu}}^{2} \mid g \cdot \mathord{\text{mu}} - \mathord{\text{cyclotomicGp}}\left(g\right).1 \cdot \mathord{\text{mu}}
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma Lift.mu_sq_dvd_smul_mu_sub g : mu ^ 2 ∣ g • mu - (cyclotomicGp g).1 • mu
```

## `Amax.exists_sub_mul_frobEnd_eq`

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{Amax}}$ $u$, parameter $w$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and $\uparrow p$ divides $u$ (denoted by $h$), There exists parameter $c$ such that $c - u \cdot \mathord{\text{frobEnd}}\left(c\right)$ equals $w$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; u : \mathord{\text{Amax}},\; h : \uparrow p \mid u,\; w, \\
\exists\, c,\quad c - u \cdot \mathord{\text{frobEnd}}\left(c\right) = w
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma Amax.exists_sub_mul_frobEnd_eq {p} [ThePrime p] {u : Amax} (h : ↑p ∣ u) w : ∃ c,
  c - u * frobEnd c = w
```

## `exists_tPeriod`

> There is t in the period ring A, equal to pμ up to a unit of A, with φ(t) = pt and g(t) =
> χ(g)t for all g in G_p, χ the cyclotomic character.

**Lemma**

For any parameter $p$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, There exists parameter $t$ such that $\mathord{\text{Associated}}\left(\left(\mathord{\text{mu}} \cdot p : \mathord{\text{Amax}}\right), t\right)$ holds and ($\mathord{\text{frobEnd}}\left(t\right)$ equals $p \cdot t$ and (For any parameter $g$, $g \cdot t$ equals $\mathord{\text{cyclotomicGp}}\left(g\right).1 \cdot t$)).

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right], \\
\exists\, t,\quad \mathord{\text{Associated}}\left(\left(\mathord{\text{mu}} \cdot p : \mathord{\text{Amax}}\right), t\right) \land \mathord{\text{frobEnd}}\left(t\right) = p \cdot t \land \left(\forall\, g,\quad g \cdot t = \mathord{\text{cyclotomicGp}}\left(g\right).1 \cdot t\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma exists_tPeriod {p} [ThePrime p] : ∃ t, Associated (mu * p : Amax) t ∧ frobEnd t = p * t ∧ ∀ g,
  g • t = (cyclotomicGp g).1 • t
```

## `tPeriod`

> The period t: the image in B_dR^+ of a chosen element t of A, a unit multiple of pμ, with
> φ(t) = pt and g(t) = χ(g)t on G_p.

**Definition**

Given parameter $p$, an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, define $\mathord{\text{tPeriod}}\left(p\right)$ as $\mathord{\text{exists\_tPeriod.choose}}$ with values of type $\mathord{\text{BdRPlus}}$.

$$
\mathord{\text{tPeriod}}\left(p\right) = \mathord{\text{exists\_tPeriod.choose}}
$$

**Lean declaration (line 111)**

```lean
def tPeriod {p} [ThePrime p] : BdRPlus := exists_tPeriod.choose
```

## `exists_Ainf_eq_of_contraction`

> Contraction: let V ⊂ B^+ lie in the image of A, let u be in A_inf, and suppose every v in V
> satisfies ξ^n v = u φ(w) for some w in V. Then p^(n+1) V lies in the image of A_inf.

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{Set}}\left(\mathord{\text{\_}}\right)$ $V$, parameter $n$, parameter of type $\mathord{\text{Ainf}}$ $u$, parameter $v$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and For any parameter $v$, if $v$ belongs to $V$, then $v$ belongs to $\mathord{\text{amaxImage}}$ (denoted by $\mathord{\text{hV}}$) and For any parameter $v$, if $v$ belongs to $V$, then There exists parameter $w$ such that $w$ belongs to $V$ and $\mathord{\text{xi}}^{n} \cdot v$ equals $u \cdot \mathord{\text{frobEnd}}\left(w\right)$ (denoted by $h$) and $v$ belongs to $V$ (denoted by $\mathord{\text{hv}}$), There exists parameter of type $\mathord{\text{Ainf}}$ $a$ such that $a$ equals $p^{\mathord{\text{n.succ}}} \cdot v$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; V : \mathord{\text{Set}}\left(\mathord{\text{\_}}\right),\; n,\; u : \mathord{\text{Ainf}},\; \mathord{\text{hV}} : \forall\, v,\quad v \in V \Longrightarrow v \in \mathord{\text{amaxImage}},\; h : \forall\, v,\quad v \in V \Longrightarrow \left(\exists\, w,\quad w \in V \land \mathord{\text{xi}}^{n} \cdot v = u \cdot \mathord{\text{frobEnd}}\left(w\right)\right),\; v,\; \mathord{\text{hv}} : v \in V, \\
\exists\, a : \mathord{\text{Ainf}},\quad a = p^{\mathord{\text{n.succ}}} \cdot v
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma exists_Ainf_eq_of_contraction {p} [ThePrime p] (V : Set _) n (u : Ainf) (hV : ∀ v ∈ V,
  v ∈ amaxImage) (h : ∀ v ∈ V, ∃ w ∈ V, xi ^ n • v = u • frobEnd w) v (hv : v ∈ V) : ∃ a : Ainf, a =
  p ^ n.succ * v
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulCommClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{Bcris}}\right)$.

$$
\mathord{\text{SMulCommClass}}\left(\mathord{\text{FrobGal}}, \mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{Bcris}}\right)
$$

**Lean declaration (line 143)**

```lean
instance : SMulCommClass FrobGal ℚ_[p] Bcris
```

## `actBdRPlus`

> `G_p` acts on `B_dR⁺`.

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 147)**

```lean
instance actBdRPlus : MulSemiringAction (Gp p) BdRPlus
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), R, \mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), R, \mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 152)**

```lean
instance : SMulDistribClass (Gp p) R BdRPlus
```

## `BdR`

> The de Rham period field B_dR, defined as the fraction field of the ring B_dR^+.

**Definition**

define $\mathord{\text{BdR}}$ as $\mathord{\text{FractionRing}}\left(\mathord{\text{BdRPlus}}, \mathord{\text{deriving}}, \mathord{\text{Field}}\right)$.

$$
\mathord{\text{BdR}} = \mathord{\text{FractionRing}}\left(\mathord{\text{BdRPlus}}, \mathord{\text{deriving}}, \mathord{\text{Field}}\right)
$$

**Lean declaration (line 156)**

```lean
@[instance_reducible] def BdR := FractionRing BdRPlus deriving Field
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{CharZero}}\left(\mathord{\text{BdR}}\right)$.

$$
\mathord{\text{CharZero}}\left(\mathord{\text{BdR}}\right)
$$

**Lean declaration (line 162)**

```lean
instance : CharZero BdR
```

## `actBdR`

> `G_p` acts on `B_dR`.

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 165)**

```lean
instance actBdR : MulSemiringAction (Gp p) BdR
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), R, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), R, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 167)**

```lean
instance : SMulDistribClass (Gp p) R BdR
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 169)**

```lean
instance : Algebra Bcris BdR
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsScalarTower}}\left(R, \mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{IsScalarTower}}\left(R, \mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 172)**

```lean
instance : IsScalarTower R Bcris BdR
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{FaithfulSMul}}\left(\mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{FaithfulSMul}}\left(\mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 174)**

```lean
instance : FaithfulSMul Bcris BdR
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 179)**

```lean
instance : Algebra (PadicAlgCl p) BdRPlus
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{IsScalarTower}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 182)**

```lean
instance : IsScalarTower ℤ_[p] (PadicAlgCl p) BdRPlus
```

## `BdRPlus.associated_xi_tPeriod`

> In B_dR^+ the period t equals ξ times a unit.

**Lemma**

$\mathord{\text{Associated}}\left(\uparrow \mathord{\text{xi}}, \mathord{\text{tPeriod}}\right)$ holds.

$$
\mathord{\text{Associated}}\left(\uparrow \mathord{\text{xi}}, \mathord{\text{tPeriod}}\right)
$$

**Lean declaration (line 185)**

```lean
lemma BdRPlus.associated_xi_tPeriod : Associated ↑xi tPeriod
```

## `thetaBdR_algebraMap_qpBar`

> For x in Q̄_p, the map θ: B_dR^+ → ℂ_p sends the image of x in B_dR^+ to x itself, viewed in
> ℂ_p.

**Lemma**

$\mathord{\text{thetaBdR}}\left(x\right)$ equals $\mathord{\text{.coe'}}\left(x\right)$.

$$
\mathord{\text{thetaBdR}}\left(x\right) = \mathord{\text{.coe'}}\left(x\right)
$$

**Lean declaration (line 190)**

```lean
@[simp] lemma thetaBdR_algebraMap_qpBar : thetaBdR x = .coe' x
```

## `thetaBdR_smul`

**Lemma**

For any parameter $x$, $\mathord{\text{thetaBdR}}\left(g \cdot x\right)$ equals $g \cdot \mathord{\text{thetaBdR}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{thetaBdR}}\left(g \cdot x\right) = g \cdot \mathord{\text{thetaBdR}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 193)**

```lean
@[simp] lemma thetaBdR_smul x : thetaBdR (g • x) = g • thetaBdR x
```

## `Instance 10`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{Bcris}}, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 196)**

```lean
instance : SMulDistribClass (Gp p) Bcris BdR
```

## `BdR.smul_algebraMap_qpBar`

> The embedding of Q̄_p in B_dR is G_p-equivariant: g applied to the image of x is the image
> of g(x).

**Lemma**

$g \cdot \left(x : \mathord{\text{BdR}}\right)$ equals $g\left(x\right)$.

$$
g \cdot \left(x : \mathord{\text{BdR}}\right) = g\left(x\right)
$$

**Lean declaration (line 201)**

```lean
@[simp] lemma BdR.smul_algebraMap_qpBar : g • (x : BdR) = g x
```

## `Bcris.fundamental_sequence_surjective`

> Surjectivity in the fundamental exact sequence: for a in B and β in B_dR there is y in B
> with φ(y) − y = a and y − β in B_dR^+.
> 
> Known result: Fontaine's period rings and the fundamental exact sequence.

**Lemma**

For any parameter $a$, $\beta$, There exists parameter of type $\mathord{\text{Bcris}}$ $y$ such that There exists parameter of type $\mathord{\text{BdRPlus}}$ $x$ such that $\mathord{\text{frobEnd}}\left(y\right) - y$ equals $a$ and $\left(x : \mathord{\text{BdR}}\right)$ equals $y - \beta$.

$$
\begin{gathered}
\forall\, a, \beta, \\
\exists\, y : \mathord{\text{Bcris}},\quad \exists\, x : \mathord{\text{BdRPlus}},\quad \mathord{\text{frobEnd}}\left(y\right) - y = a \land \left(x : \mathord{\text{BdR}}\right) = y - \beta
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma Bcris.fundamental_sequence_surjective a β : ∃ y : Bcris, ∃ x : BdRPlus, frobEnd y - y = a ∧
  (x : BdR) = y - β
```

## Lean context

```lean
noncomputable section

namespace Lift

open WittVector Ideal RingHom Algebra algebraMap Valued IsLocalRing IsLocalization
  MonoidWithZeroHom.ValueGroup₀ Witt NeZero Metric Perfection OC nonZeroDivisors

variable {p} [ThePrime p]

end Lift

variable {p} [ThePrime p]

open Algebra NeZero algebraMap Ideal Amax IsScalarTower MulSemiringAction nonZeroDivisors
  AdicCompletion IsLocalization Away BdRPlus FormallySmooth BPlus IsFractionRing

variable {p : _} [ThePrime p] (g : Gp p) {R} [CommRing R] [SMul (Gp p) R] [Algebra R BPlus]
  [SMulDistribClass (Gp p) R BPlus] (x : PadicAlgCl p) {S} [CommRing S] [SMul R S]

attribute [local simp ←] xi_mul_tau IsScalarTower.algebraMap_apply

attribute [-simp] map_smul smul_algebraMap p_mul_X

variable [Algebra R BdRPlus] [Algebra S BdRPlus] [IsScalarTower R S BdRPlus]
  [FaithfulSMul R BdRPlus] in
deriving instance Algebra R, IsScalarTower R S, IsFractionRing BdRPlus, FaithfulSMul R for @BdR p _

attribute [local instance] FormallyEtale.of_isSeparable
```
