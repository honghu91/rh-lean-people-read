# Mathematical notes on `CokernelKillers.lean`

Source file `src/New/Lift/CokernelKillers.lean`

Declarations identified: 23.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).
> 
> This file: Low and far weight windows, gap condition, sum of valuations over two intervals.
> Annihilators p^κ E^s of cokernels of Kisin modules on crystalline extensions. S ⊂ A_inf is the
> power series ring of the Kummer chart, z its variable, E = z^e·(unit) + p; a letter is a unit of
> the field with p^f elements (`Lift.KummerChart.Letter`).

## `IsInJumpWindow`

> The condition that the finite set U of integers lies in [−η, η] ∪ ε·[b, b + W], the union of
> a low and a far window, for a sign ε.

**Definition of the proposition**

For any natural number $\eta$, parameter of type $\mathord{\text{ℤˣ}}$ $\varepsilon$, natural number $b$, $W$, parameter of type $\mathord{\text{Finset}}\left(\mathbb{Z}\right)$ $U$, For any parameter $u$, if $u$ belongs to $U$, then ($-\eta$ is less than or equal to $u$ and $u$ is less than or equal to $\eta$) or (($\mathord{\text{ε.1}}$ equals $1$ and ($b$ is less than or equal to $u$ and $u$ is less than or equal to $b + W$)) or ($\mathord{\text{ε.1}}$ equals $-1$ and ($b$ is less than or equal to $-u$ and $-u$ is less than or equal to $b + W$))).

$$
\begin{gathered}
\forall\, \eta\in \mathbb{N},\; \varepsilon : \mathord{\text{ℤˣ}},\; b, W\in \mathbb{N},\; U : \mathord{\text{Finset}}\left(\mathbb{Z}\right), \\
\forall\, u, \\
u \in U\;\Longrightarrow \\
-\eta \le u \land u \le \eta \lor \mathord{\text{ε.1}} = 1 \land b \le u \land u \le b + W \lor \mathord{\text{ε.1}} = -1 \land b \le -u \land -u \le b + W
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
abbrev IsInJumpWindow (η : ℕ) (ε : ℤˣ) (b W : ℕ) (U : Finset ℤ) := ∀ u ∈ U, -η ≤ u ∧ u ≤ η ∨
  ε.1 = 1 ∧ b ≤ u ∧ u ≤ b + W ∨ ε.1 = -1 ∧ b ≤ -u ∧ -u ≤ b + W
```

## `raisedAtE`

> For an integer t, the system of exponents (a, u) ↦ t − u for a = 0 and −u for a > 0.

**Definition**

Given integer $t$, parameter $a$, $u$, define $\mathord{\text{raisedAtE}}\left(t, a, u\right)$ as $\mathord{\text{ite}}\left(a = 0, t, 0\right) - u$.

$$
\mathord{\text{raisedAtE}}\left(t, a, u\right) = \mathord{\text{ite}}\left(a = 0, t, 0\right) - u
$$

**Lean declaration (line 23)**

```lean
@[grind] def raisedAtE (t : ℤ) a u := ite (a = 0) t 0 - u
```

## `twoWindows`

> The finite set of integers [−n, n] ∪ [i − n, i + n], two windows of radius n centred at 0
> and at i.

**Abbreviation**

Given natural number $n$, integer $i$, define $\mathord{\text{twoWindows}}\left(n, i\right)$ as $\mathord{\text{Icc}}\left(-\uparrow n, \uparrow n\right) \cup \mathord{\text{Icc}}\left(i - n, i + n\right)$.

$$
\mathord{\text{twoWindows}}\left(n, i\right) = \mathord{\text{Icc}}\left(-\uparrow n, \uparrow n\right) \cup \mathord{\text{Icc}}\left(i - n, i + n\right)
$$

**Lean declaration (line 27)**

```lean
noncomputable abbrev twoWindows (n : ℕ) (i : ℤ) := Icc (-↑n) ↑n ∪ Icc (i - n) (i + n)
```

## `NoMultipleNear`

> The prime-to-p gap condition: p divides no nonzero integer within distance n of 0, b or −b.

**Definition of the proposition**

For any natural number $p$, $n$, parameter $b$, For any parameter $y$, if $y$ belongs to $\mathord{\text{twoWindows}}\left(n, b\right) \cup \mathord{\text{twoWindows}}\left(n, -b\right)$ and $\uparrow p$ divides $y$, then $y$ equals $0$.

$$
\begin{gathered}
\forall\, p, n\in \mathbb{N},\; b, \\
\forall\, y, \\
y \in \mathord{\text{twoWindows}}\left(n, b\right) \cup \mathord{\text{twoWindows}}\left(n, -b\right)\;\Longrightarrow \\
\uparrow p \mid y\;\Longrightarrow \\
y = 0
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
def NoMultipleNear (p n : ℕ) b := ∀ y ∈ twoWindows n b ∪ twoWindows n (-b), ↑p ∣ y → y = 0
```

## `sum_twoWindows_le`

**Lemma**

For any parameter $n$, $p$, $d$, integer $c$, natural number $m$, $H$, assuming $n$ is less than or equal to $p \cdot m$ (denoted by $e$) and $\left\lvert c \right\rvert + n$ is less than or equal to $H$ (denoted by $\mathord{\text{hH}}$), $\mathord{\text{twoWindows}}\left(n, c\right).\mathord{\text{sum}}\left(\left(\mathord{\text{padicValInt}}\left(p, \mathord{\cdot}\right) + d\right)\right)$ is less than or equal to $\left(4 \cdot m + 2\right) \cdot \mathord{\text{p.log}}\left(H\right) + \left(4 \cdot n + 2\right) \cdot d$.

$$
\begin{gathered}
\forall\, n, p, d,\; c\in \mathbb{Z},\; m, H\in \mathbb{N},\; e : n \le p \cdot m,\; \mathord{\text{hH}} : \left\lvert c \right\rvert + n \le H, \\
\mathord{\text{twoWindows}}\left(n, c\right).\mathord{\text{sum}}\left(\left(\mathord{\text{padicValInt}}\left(p, \mathord{\cdot}\right) + d\right)\right) \le \left(4 \cdot m + 2\right) \cdot \mathord{\text{p.log}}\left(H\right) + \left(4 \cdot n + 2\right) \cdot d
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma sum_twoWindows_le {n p d} {c : ℤ} (m H : ℕ) (e : n ≤ p * m) (hH : |c| + n ≤ H) :
    (twoWindows n c).sum (padicValInt p · + d) ≤ (4 * m + 2) * p.log H + (4 * n + 2) * d
```

## `Lift.KummerChart.JumpLattice.tau_pow_smul_mem_ainfLattice_of_chi`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 46)**

```lean
lemma Lift.KummerChart.JumpLattice.tau_pow_smul_mem_ainfLattice_of_chi (c : ℕ) {x i} (hx :
  x ∈ L.withExponents i (stdExponent 0)) (hc : ∀ g x, L.ρ g x =
  χ g ^ (c : ℤ) • x := by simp) : tau ^ c • x ∈ L.ainfLattice := pow_mem_of_pow_mem
  (L.ainfLattice.comap (.toSpanSingleton ..)) (frame_theorem.2.1 _
  (frobKisinAinf_zero.le (mem_withExponents_stdExponent_iff.1 hx).1)) (Nat.sInf_le (by
  simp [hasJumps_of_cyclotomicGp_zpow c _ _, *, Units.smul_def, Multiset.mem_replicate]))
```

## `constantAt`

> For c in C and a letter i, the image of 1⊗c in W(C^♭)⊗C under the projector to the letter i.

**Definition**

define $\mathord{\text{constantAt}}$ as $\mathord{\text{S.trivLattice.letterProj}}\left(i\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{\_}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{DiagTensor.mk}}, \left(\rho := \mathord{\text{.of}}\left(\mathord{\text{\_}}\right)\right), 1\right)$ with values of type $\mathord{\text{S.C}} \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{S.trivLattice.Ambient}}$.

$$
\mathord{\text{constantAt}} = \mathord{\text{S.trivLattice.letterProj}}\left(i\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{\_}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{DiagTensor.mk}}, \left(\rho := \mathord{\text{.of}}\left(\mathord{\text{\_}}\right)\right), 1\right)
$$

**Lean declaration (line 57)**

```lean
noncomputable def constantAt : S.C →ₗ[ℤ_[p]] S.trivLattice.Ambient :=
  (S.trivLattice.letterProj i).restrictScalars _ ∘ₗ DiagTensor.mk (ρ := .of _) 1
```

## `liftIdeal`

> The ideal of A_inf generated by r and the a that multiply the letter-i part of A_inf ⊗ C
> into the image of the extension's module of standard exponents of level l.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 62)**

```lean
noncomputable def liftIdeal (S : PairingSide O) (r l : ℕ) i :=
  span {↑r} ⊔ ((withExponents i (stdExponent l)).map (S.projTriv.wittMap.restrictScalars _)).colon
  (S.trivLattice.ainfLattice.map ((letterProj i).restrictScalars _))
```

## `KillsCokernel`

> p^κE^s kills the cokernel at the letter i: it multiplies the letter-i part of A_inf ⊗ C into
> the image of the extension's module of standard exponents of level 0.

**Definition of the proposition**

For any parameter of type $\mathord{\text{PairingSide}}\left(O\right)$ $S$, parameter $i$, natural number $\kappa$, $s$, $\uparrow \left(p^{\kappa} \cdot \mathord{\text{k.E}}^{s}\right)$ belongs to $\mathord{\text{S.liftIdeal}}\left(0, 0, i\right)$.

$$
\begin{gathered}
\forall\, S : \mathord{\text{PairingSide}}\left(O\right),\; i,\; \kappa, s\in \mathbb{N}, \\
\uparrow \left(p^{\kappa} \cdot \mathord{\text{k.E}}^{s}\right) \in \mathord{\text{S.liftIdeal}}\left(0, 0, i\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
def KillsCokernel (S : PairingSide O) i (κ s : ℕ) := ↑(p ^ κ * k.E ^ s) ∈ S.liftIdeal 0 0 i
```

## `mem_liftIdeal_iff`

> s lies in `Lift.KummerChart.PairingSide.liftIdeal` iff for some t in A_inf and every c in C, (s
> − rt) times the letter-i part of 1⊗c lifts to an element of the extension with the standard
> exponents of level l at i.

**Lemma**

$s$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, l, i\right)$ if and only if (There exists parameter $t$ such that For any parameter $c$, There exists parameter $x$ such that $x$ belongs to $\mathord{\text{S.extLattice.withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right)$ and $\mathord{\text{S.projTriv.wittMap}}\left(x\right)$ equals $\left(s - r \cdot t\right) \cdot \mathord{\text{S.constantAt}}\left(i, c\right)$).

$$
s \in \mathord{\text{S.liftIdeal}}\left(r, l, i\right) \iff \left(\exists\, t,\quad \forall\, c,\quad \exists\, x,\quad x \in \mathord{\text{S.extLattice.withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right) \land \mathord{\text{S.projTriv.wittMap}}\left(x\right) = \left(s - r \cdot t\right) \cdot \mathord{\text{S.constantAt}}\left(i, c\right)\right)
$$

**Lean declaration (line 73)**

```lean
lemma mem_liftIdeal_iff : s ∈ S.liftIdeal r l i ↔ ∃ t, ∀ c, ∃ x ∈ S.extLattice.withExponents i
  (stdExponent l), S.projTriv.wittMap x = (s - r • t) • S.constantAt i c
```

## `p_pow_mem_liftIdeal_self`

**Lemma**

$\mathord{\text{p.cast}}^{\kappa}$ belongs to $\mathord{\text{S.liftIdeal}}\left(p^{\kappa}, l, i\right)$.

$$
\mathord{\text{p.cast}}^{\kappa} \in \mathord{\text{S.liftIdeal}}\left(p^{\kappa}, l, i\right)
$$

**Lean declaration (line 78)**

```lean
lemma p_pow_mem_liftIdeal_self : p.cast ^ κ ∈ S.liftIdeal (p ^ κ) l i
```

## `phi_pow_smul_constantAt`

**Lemma**

For any parameter $c$, $\mathord{\text{FrobGroup.φ}}^{l} \cdot \mathord{\text{S.constantAt}}\left(i, c\right)$ equals $\mathord{\text{S.constantAt}}\left(\left(\mathord{\text{letterFrob}}^{l}\right)\left(i\right), c\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{FrobGroup.φ}}^{l} \cdot \mathord{\text{S.constantAt}}\left(i, c\right) = \mathord{\text{S.constantAt}}\left(\left(\mathord{\text{letterFrob}}^{l}\right)\left(i\right), c\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma phi_pow_smul_constantAt c : FrobGroup.φ ^ l • S.constantAt i c = S.constantAt
  ((letterFrob ^ l) i) c
```

## `mul_E_pow_mem_liftIdeal_one`

**Lemma**

assuming $s$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 0, i\right)$ (denoted by $H$) and For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(i\right)$, then $u$ is less than or equal to $n$ (denoted by $\mathord{\text{hn}}$), $s \cdot \mathord{\text{k.E}}^{n}$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, i\right)$.

$$
\begin{gathered}
\forall\, H : s \in \mathord{\text{S.liftIdeal}}\left(r, 0, i\right),\; \mathord{\text{hn}} : \forall\, u,\quad u \in \mathord{\text{S.U}}\left(i\right) \Longrightarrow u \le n, \\
s \cdot \mathord{\text{k.E}}^{n} \in \mathord{\text{S.liftIdeal}}\left(r, 1, i\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma mul_E_pow_mem_liftIdeal_one (H : s ∈ S.liftIdeal r 0 i) (hn : ∀ u ∈ S.U i, u ≤ n) :
    s * k.E ^ n ∈ S.liftIdeal r 1 i
```

## `liftIdeal_le_of_p_pow_mem`

> Nakayama step: if p^c lies in the ideal J_l(i) taken modulo p^{c+1}
> (`Lift.KummerChart.PairingSide.liftIdeal`), then this ideal is contained in the ideal taken modulo
> 0, of the multipliers that lift constants exactly.

**Lemma**

assuming $\mathord{\text{p.cast}}^{c}$ belongs to $\mathord{\text{S.liftIdeal}}\left(p^{c + 1}, l, i\right)$ (denoted by $H$), $\mathord{\text{S.liftIdeal}}\left(p^{c + 1}, l, i\right)$ is less than or equal to $\mathord{\text{S.liftIdeal}}\left(0, l, i\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{p.cast}}^{c} \in \mathord{\text{S.liftIdeal}}\left(p^{c + 1}, l, i\right), \\
\mathord{\text{S.liftIdeal}}\left(p^{c + 1}, l, i\right) \le \mathord{\text{S.liftIdeal}}\left(0, l, i\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma liftIdeal_le_of_p_pow_mem (H : p.cast ^ c ∈ S.liftIdeal (p ^ (c + 1)) l i) :
  S.liftIdeal (p ^ (c + 1)) l i ≤ S.liftIdeal 0 l i
```

## `constantAt_mem_locLetterPart`

**Lemma**

For any parameter $c$, $\mathord{\text{S.constantAt}}\left(i, c\right)$ belongs to $\mathord{\text{S.trivLattice.locLetterPart}}\left(l, i\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{S.constantAt}}\left(i, c\right) \in \mathord{\text{S.trivLattice.locLetterPart}}\left(l, i\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma constantAt_mem_locLetterPart c : S.constantAt i c ∈ S.trivLattice.locLetterPart l i
```

## `phi_pow_mem_liftIdeal_iff`

**Lemma**

For any parameter $l$, $\mathord{\text{FrobGroup.φ}}^{l} \cdot s$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, l, \left(\mathord{\text{letterFrob}}^{l}\right)\left(i\right)\right)$ if and only if $s$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 0, i\right)$.

$$
\begin{gathered}
\forall\, l, \\
\mathord{\text{FrobGroup.φ}}^{l} \cdot s \in \mathord{\text{S.liftIdeal}}\left(r, l, \left(\mathord{\text{letterFrob}}^{l}\right)\left(i\right)\right) \iff s \in \mathord{\text{S.liftIdeal}}\left(r, 0, i\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma phi_pow_mem_liftIdeal_iff l : FrobGroup.φ ^ l • s ∈ S.liftIdeal r l ((letterFrob ^ l) i) ↔
  s ∈ S.liftIdeal r 0 i
```

## `p_pow_mul_z_pow_mem_liftIdeal_iff`

**Lemma**

$p^{c} \cdot \mathord{\text{k.z.1}}^{p \cdot a}$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, \mathord{\text{k.letterFrob}}\left(i\right)\right)$ if and only if $p^{c} \cdot \mathord{\text{k.z.1}}^{a}$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 0, i\right)$.

$$
p^{c} \cdot \mathord{\text{k.z.1}}^{p \cdot a} \in \mathord{\text{S.liftIdeal}}\left(r, 1, \mathord{\text{k.letterFrob}}\left(i\right)\right) \iff p^{c} \cdot \mathord{\text{k.z.1}}^{a} \in \mathord{\text{S.liftIdeal}}\left(r, 0, i\right)
$$

**Lean declaration (line 113)**

```lean
lemma p_pow_mul_z_pow_mem_liftIdeal_iff : p ^ c * k.z.1 ^ (p * a) ∈ S.liftIdeal r 1
  (k.letterFrob i) ↔ p ^ c * k.z.1 ^ a ∈ S.liftIdeal r 0 i
```

## `exists_lift_of_mem_liftIdeal`

> If f in S lies in the ideal `Lift.KummerChart.PairingSide.liftIdeal` (modulus r, level l, letter
> i), there is t in S such that (f − rt)y lifts to φ^{l*}N of the extension at i for every y in
> φ^{l*}N(C) at i.

**Lemma**

assuming $\uparrow f$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, l, i\right)$ (denoted by $H$), There exists parameter $t$ such that For any parameter $y$, if $y$ belongs to $\mathord{\text{S.trivLattice.locLetterPart}}\left(l, i\right)$, then There exists parameter $x$ such that $x$ belongs to $\mathord{\text{S.extLattice.locLetterPart}}\left(l, i\right)$ and $\mathord{\text{S.projTriv.wittMap}}\left(x\right)$ equals $\left(f - r \cdot t\right).1 \cdot y$.

$$
\begin{gathered}
\forall\, H : \uparrow f \in \mathord{\text{S.liftIdeal}}\left(r, l, i\right), \\
\exists\, t,\quad \forall\, y,\quad y \in \mathord{\text{S.trivLattice.locLetterPart}}\left(l, i\right) \Longrightarrow \left(\exists\, x,\quad x \in \mathord{\text{S.extLattice.locLetterPart}}\left(l, i\right) \land \mathord{\text{S.projTriv.wittMap}}\left(x\right) = \left(f - r \cdot t\right).1 \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma exists_lift_of_mem_liftIdeal (H : ↑f ∈ S.liftIdeal r l i) : ∃ t, ∀ y ∈
  S.trivLattice.locLetterPart l i, ∃ x ∈ S.extLattice.locLetterPart l i, S.projTriv.wittMap x =
  (f - r • t).1 • y
```

## `mem_liftIdeal_of_derivation`

> If f in S lies in the level-one ideal `Lift.KummerChart.PairingSide.liftIdeal` at the letter i
> and zτE(s + βf) = α(gf − f) with g in Γ' and s, α, β in A_inf, then s lies in the same ideal
> (τ = [ε^{1/p}] − 1; Γ' is the subgroup of the chart).

**Lemma**

For any parameter $\alpha$, $\beta$, parameter of type $\mathord{\text{k.galMonoid}}$ $g$, assuming $\uparrow f$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, i\right)$ (denoted by $H$) and $\mathord{\text{k.zTau}} \cdot \mathord{\text{k.E}} \cdot \left(s + \beta \cdot f\right)$ equals $\alpha \cdot \left(g \cdot f - f\right)$ (denoted by $e$), $s$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, i\right)$.

$$
\begin{gathered}
\forall\, \alpha, \beta,\; g : \mathord{\text{k.galMonoid}},\; H : \uparrow f \in \mathord{\text{S.liftIdeal}}\left(r, 1, i\right),\; e : \mathord{\text{k.zTau}} \cdot \mathord{\text{k.E}} \cdot \left(s + \beta \cdot f\right) = \alpha \cdot \left(g \cdot f - f\right), \\
s \in \mathord{\text{S.liftIdeal}}\left(r, 1, i\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma mem_liftIdeal_of_derivation α β (g : k.galMonoid) (H : ↑f ∈ S.liftIdeal r 1 i) (e : k.zTau *
  k.E * (s + β * f) = α * (g • f - f)) : s ∈ S.liftIdeal r 1 i
```

## `mem_liftIdeal_zero_of_mem_one`

> For the ideals J_l = `Lift.KummerChart.PairingSide.liftIdeal` with one modulus r: if p^c z^n
> lies in J_1 at the letter i^p, pa ≤ n and c + v_p(n!) ≤ κ + v_p((pa)!), then p^κ z^a lies in J_0 at
> i.

**Lemma**

For any parameter $c$, $\kappa$, assuming $p \cdot a$ is less than or equal to $n$ (denoted by $\mathord{\text{hm}}$) and $\uparrow \left(p^{c} \cdot \mathord{\text{k.z}}^{n}\right)$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, \mathord{\text{k.letterFrob}}\left(i\right)\right)$ (denoted by $H$) and $c + \mathord{\text{padicValNat}}\left(p, \mathord{\text{n.factorial}}\right)$ is less than or equal to $\kappa + \mathord{\text{padicValNat}}\left(p, \left(p \cdot a\right).\mathord{\text{factorial}}\right)$ (denoted by $e$), $p^{\kappa} \cdot \mathord{\text{k.z.1}}^{a}$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 0, i\right)$.

$$
\begin{gathered}
\forall\, c, \kappa,\; \mathord{\text{hm}} : p \cdot a \le n,\; H : \uparrow \left(p^{c} \cdot \mathord{\text{k.z}}^{n}\right) \in \mathord{\text{S.liftIdeal}}\left(r, 1, \mathord{\text{k.letterFrob}}\left(i\right)\right),\; e : c + \mathord{\text{padicValNat}}\left(p, \mathord{\text{n.factorial}}\right) \le \kappa + \mathord{\text{padicValNat}}\left(p, \left(p \cdot a\right).\mathord{\text{factorial}}\right), \\
p^{\kappa} \cdot \mathord{\text{k.z.1}}^{a} \in \mathord{\text{S.liftIdeal}}\left(r, 0, i\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma mem_liftIdeal_zero_of_mem_one c κ (hm : p * a ≤ n) (H :
  ↑(p ^ c * k.z ^ n) ∈ S.liftIdeal r 1 (k.letterFrob i)) (e : c + padicValNat p
  n.factorial ≤ κ + padicValNat p (p * a).factorial) : p ^ κ * k.z.1 ^ a ∈ S.liftIdeal r 0 i
```

## `mem_liftIdeal_of_mul_E_pow`

> If p^c z^a E^n lies in the level-one ideal `Lift.KummerChart.PairingSide.liftIdeal` at the
> letter i, then so does p^b z^κ whenever b ≥ c + dn + v_p(n!) and κ ≥ a + n, where
> d = `Lift.KummerChart.differentExp`.

**Lemma**

For any parameter $b$, assuming $\uparrow \left(p^{c} \cdot \mathord{\text{k.z}}^{a} \cdot \mathord{\text{k.E}}^{n}\right)$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, i\right)$ (denoted by $H$) and $c + \mathord{\text{k.differentExp}} \cdot n + \mathord{\text{padicValNat}}\left(p, \mathord{\text{n.factorial}}\right)$ is less than or equal to $b$ and $a + n$ is less than or equal to $\kappa$ (denoted by $e$), $p^{b} \cdot \mathord{\text{k.z.1}}^{\kappa}$ belongs to $\mathord{\text{S.liftIdeal}}\left(r, 1, i\right)$.

$$
\begin{gathered}
\forall\, b,\; H : \uparrow \left(p^{c} \cdot \mathord{\text{k.z}}^{a} \cdot \mathord{\text{k.E}}^{n}\right) \in \mathord{\text{S.liftIdeal}}\left(r, 1, i\right),\; e : c + \mathord{\text{k.differentExp}} \cdot n + \mathord{\text{padicValNat}}\left(p, \mathord{\text{n.factorial}}\right) \le b \land a + n \le \kappa, \\
p^{b} \cdot \mathord{\text{k.z.1}}^{\kappa} \in \mathord{\text{S.liftIdeal}}\left(r, 1, i\right)
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
lemma mem_liftIdeal_of_mul_E_pow {b} (H : ↑(p ^ c * k.z ^ a * k.E ^ n) ∈ S.liftIdeal r 1 i) (e :
  c + k.differentExp * n + padicValNat p
  n.factorial ≤ b ∧ a + n ≤ κ) : p ^ b * k.z.1 ^ κ ∈ S.liftIdeal r 1 i
```

## `exists_z_pow_mem_liftIdeal`

> If all allowed jumps are ≤ n, then for each κ some power z^a with (p − 1)a ≤ e(n + κ) lies,
> at every letter, in the level-zero ideal `Lift.KummerChart.PairingSide.liftIdeal` of modulus p^κ.

**Lemma**

For any parameter $\kappa$, assuming For any parameter $i$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(i\right)$, then $u$ is less than or equal to $n$ (denoted by $\mathord{\text{hn}}$), There exists parameter $a$ such that (For any parameter $i$, $\mathord{\text{k.z.1}}^{a}$ belongs to $\mathord{\text{S.liftIdeal}}\left(p^{\kappa}, 0, i\right)$) and $a \cdot p$ is less than or equal to $\mathord{\text{k.e}} \cdot \left(n + \kappa\right) + a$.

$$
\begin{gathered}
\forall\, \mathord{\text{hn}} : \forall\, i,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(i\right) \Longrightarrow u \le n,\; \kappa, \\
\exists\, a,\quad \left(\forall\, i,\quad \mathord{\text{k.z.1}}^{a} \in \mathord{\text{S.liftIdeal}}\left(p^{\kappa}, 0, i\right)\right) \land a \cdot p \le \mathord{\text{k.e}} \cdot \left(n + \kappa\right) + a
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma exists_z_pow_mem_liftIdeal (hn : ∀ i, ∀ u ∈ S.U i, u ≤ n) κ : ∃ a, (∀ i, k.z.1 ^ a ∈
  S.liftIdeal (p ^ κ) 0 i) ∧ a * p ≤ k.e * (n + κ) + a
```

## `killsCokernel_of_isUnramified`

> Unramified chart, p ≥ 5: if all allowed jumps are ≤ (p − 3)(s + t), then p^s E^t times the part
> of A_inf ⊗ C at the letter i lifts to the extension's module of standard exponents of level 0.

**Lemma**

For any natural number $s$, $t$, parameter of type $\mathord{\text{IsUnramified}}$ $\mathord{\text{hk}}$, assuming For any parameter $i$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(i\right)$, then $u$ is less than or equal to $\uparrow \left(\left(p - 3\right) \cdot \left(s + t\right)\right)$ (denoted by $\mathord{\text{hn}}$) and $5$ is less than or equal to $p$ (denoted by $\mathord{\text{hp}}$), $\mathord{\text{S.KillsCokernel}}\left(i, s, t\right)$ holds.

$$
\begin{gathered}
\forall\, s, t\in \mathbb{N},\; \mathord{\text{hn}} : \forall\, i,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(i\right) \Longrightarrow u \le \uparrow \left(\left(p - 3\right) \cdot \left(s + t\right)\right),\; \mathord{\text{hk}} : \mathord{\text{IsUnramified}},\; \mathord{\text{hp}} : 5 \le p, \\
\mathord{\text{S.KillsCokernel}}\left(i, s, t\right)
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma killsCokernel_of_isUnramified (s t : ℕ) (hn : ∀ i, ∀ u ∈ S.U i, u ≤
  ↑((p - 3) * (s + t))) (hk : IsUnramified) (hp : 5 ≤ p) :
  S.KillsCokernel i s t
```

## Lean context

```lean
open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice

namespace Lift

attribute [scoped grind =] Units.val_neg

end Lift

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {S :
  Lift.KummerChart.PairingSide O} {r l : ℕ} {i : Lift.KummerChart.Letter} {a c n κ : ℕ} {f :
  k.S} {s : Ainf} {L : Lift.KummerChart.JumpLattice O}

namespace Lift.KummerChart.PairingSide

variable (S i) in

attribute [local simp] Chart.frobE p_pow_mem_liftIdeal_self stdExponent zTau mul_dvd_mul mul_pow
  pow_dvd_pow pow_mul
```
