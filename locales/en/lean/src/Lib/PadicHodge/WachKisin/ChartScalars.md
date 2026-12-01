# Mathematical notes on `ChartScalars.lean`

Source file `src/Lib/PadicHodge/WachKisin/ChartScalars.lean`

Declarations identified: 37.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> This file: Maps θφ^{-n}; tilt elements fixed by the fixer of S approximated from S (Ax). S-linear
> maps extend from A_inf to B+; closure of S[1/p] and its properties.

## `Lift.thetaPhiInv`

> The ring homomorphism θ ∘ φ^{−n} from A_inf to O_C.

**Definition**

define $\mathord{\text{Lift.thetaPhiInv}}$ as $\mathord{\text{theta.comp}}\left(\left(\left(\mathord{\text{ofBijective}}\left(\mathord{\text{\_}}, \mathord{\text{frobEnd\_bijective}}\right)^{-1}\right)^{n}\right).\mathord{\text{toRingHom}}\right)$.

$$
\mathord{\text{Lift.thetaPhiInv}} = \mathord{\text{theta.comp}}\left(\left(\left(\mathord{\text{ofBijective}}\left(\mathord{\text{\_}}, \mathord{\text{frobEnd\_bijective}}\right)^{-1}\right)^{n}\right).\mathord{\text{toRingHom}}\right)
$$

**Lean declaration (line 16)**

```lean
noncomputable def Lift.thetaPhiInv := theta.comp ((ofBijective _ frobEnd_bijective)⁻¹ ^ n).toRingHom
```

## `Lift.thetaPhiInv_succ`

**Lemma**

For any parameter $a$, $\mathord{\text{thetaPhiInv}}\left(n + 1, \mathord{\text{frobEnd}}\left(a\right)\right)$ equals $\mathord{\text{thetaPhiInv}}\left(n, a\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{thetaPhiInv}}\left(n + 1, \mathord{\text{frobEnd}}\left(a\right)\right) = \mathord{\text{thetaPhiInv}}\left(n, a\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
@[simp] lemma Lift.thetaPhiInv_succ a :
    thetaPhiInv (n + 1) (frobEnd a) = thetaPhiInv n a
```

## `Lift.mk_thetaPhiInv_eq_coeff`

**Lemma**

For any parameter $a$, $\mathord{\text{thetaPhiInv}}\left(n, a\right)$ equals $\mathord{\text{PreTilt.coeff}}\left(n, \mathord{\text{a.constantCoeff}}\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{thetaPhiInv}}\left(n, a\right) = \mathord{\text{PreTilt.coeff}}\left(n, \mathord{\text{a.constantCoeff}}\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma Lift.mk_thetaPhiInv_eq_coeff : ∀ a, thetaPhiInv n a = PreTilt.coeff n a.constantCoeff
```

## `Lift.thetaPhiInv_smul`

**Lemma**

For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, For any parameter $a$, $\mathord{\text{thetaPhiInv}}\left(n, g \cdot a\right)$ equals $g \cdot \mathord{\text{thetaPhiInv}}\left(n, a\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gp}}\left(p\right), \\
\forall\, a, \\
\mathord{\text{thetaPhiInv}}\left(n, g \cdot a\right) = g \cdot \mathord{\text{thetaPhiInv}}\left(n, a\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
@[simp] lemma Lift.thetaPhiInv_smul (g : Gp p) : ∀ a, thetaPhiInv n (g • a) = g • thetaPhiInv n a
```

## `Lift.frobE_dvd_iff`

**Lemma**

For any parameter of type $\mathord{\text{Lift.Chart}}$ $c$, parameter $n$, $a$, $\mathord{\text{c.frobE}}\left(n\right).1$ divides $a$ if and only if $\mathord{\text{thetaPhiInv}}\left(n, a\right)$ equals $0$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{Lift.Chart}},\; n, a, \\
\mathord{\text{c.frobE}}\left(n\right).1 \mid a \iff \mathord{\text{thetaPhiInv}}\left(n, a\right) = 0
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma Lift.frobE_dvd_iff {c : Lift.Chart} {n a} : (c.frobE n).1 ∣ a ↔
  thetaPhiInv n a = 0
```

## `exists_frobE_dvd_sub_of_dvd`

> Let f: A_inf → S be S-linear, α in S, r in A_inf, and θ_n = θ∘φ^{−n}. If θ_n(α) divides
> θ_n(r) in O_C, then θ_n(f(r)) = θ_n(αx) for some x in S.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{c.S}}}} \mathord{\text{\_}}$ $f$, parameter $\alpha$, $r$, assuming $\mathord{\text{thetaPhiInv}}\left(n, \mathord{\text{α.1}}\right)$ divides $\mathord{\text{thetaPhiInv}}\left(n, r\right)$ (denoted by $h$), There exists parameter $x$ such that $\mathord{\text{c.frobE}}\left(n\right)$ divides $f\left(r\right) - \alpha \cdot x$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{c.S}}}} \mathord{\text{\_}},\; \alpha, r,\; h : \mathord{\text{thetaPhiInv}}\left(n, \mathord{\text{α.1}}\right) \mid \mathord{\text{thetaPhiInv}}\left(n, r\right), \\
\exists\, x,\quad \mathord{\text{c.frobE}}\left(n\right) \mid f\left(r\right) - \alpha \cdot x
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma exists_frobE_dvd_sub_of_dvd (f : _ →ₗ[c.S] _) α r (h : thetaPhiInv n α.1 ∣ thetaPhiInv n r) :
  ∃ x, c.frobE n ∣ f r - α * x
```

## `thetaPhiInvS`

> For a chart and n, the Z_p-algebra homomorphism S → C_p given by restricting θ ∘ φ^{−n} to
> S.

**Abbreviation**

define $\mathord{\text{thetaPhiInvS}}$ as $\mathord{\text{toPadicIntAlgHom}}\left(\mathord{\text{thetaPhiInv}}\left(n\right).\mathord{\text{comp}}\left(\mathord{\text{c.S.val}}\right)\right)$ with values of type $\mathord{\text{c.S}} \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right]$.

$$
\mathord{\text{thetaPhiInvS}} = \mathord{\text{toPadicIntAlgHom}}\left(\mathord{\text{thetaPhiInv}}\left(n\right).\mathord{\text{comp}}\left(\mathord{\text{c.S.val}}\right)\right)
$$

**Lean declaration (line 42)**

```lean
noncomputable abbrev thetaPhiInvS : c.S →ₐ[ℤ_[p]] ℂ_[p] :=
  toPadicIntAlgHom ((thetaPhiInv n).comp c.S.val)
```

## `mem_of_fixed_thetaPhiInvS`

> Let K be a Q_p-subalgebra of C_p and y in Q̄_p. If every g in G_p fixing all those
> θφ^{−n}(s), n ≥ 0, s in S, that lie in K also fixes y, then y lies in K.

**Lemma**

For any parameter of type $\mathord{\text{Subalgebra}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{\_}}\right)$ $K$, parameter $y$, assuming For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, if (For any parameter $n$, For any parameter $x$, if $x$ belongs to $\mathord{\text{c.thetaPhiInvS}}\left(n\right).\mathord{\text{range}}$ and $x$ belongs to $K$, then $g \cdot x$ equals $x$), then $g\left(y\right)$ equals $y$ (denoted by $h$), $\uparrow y$ belongs to $K$.

$$
\begin{gathered}
\forall\, K : \mathord{\text{Subalgebra}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{\_}}\right),\; y,\; h : \forall\, g : \mathord{\text{Gp}}\left(p\right),\quad \left(\forall\, n,\quad \forall\, x,\quad x \in \mathord{\text{c.thetaPhiInvS}}\left(n\right).\mathord{\text{range}} \Longrightarrow x \in K \Longrightarrow g \cdot x = x\right) \Longrightarrow g\left(y\right) = y, \\
\uparrow y \in K
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma mem_of_fixed_thetaPhiInvS {K : Subalgebra ℚ_[p] _} {y} (h : ∀ g : Gp p,
  (∀ n, ∀ x ∈ (c.thetaPhiInvS n).range, x ∈ K → g • x = x) → g y = y) : ↑y ∈ K
```

## `eventually_exists_coeff_eq_of_fixed`

> Let y in O^♭ be fixed by every g in G_p fixing S pointwise. For every N and all large n, the
> N-th component of y in O_C/p is the n-th component of the reduction modulo p of some s in S.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 59)**

```lean
lemma eventually_exists_coeff_eq_of_fixed {y : OFlat} (h : ∀ g : Gp p, (∀ s : c.S, g • s.1 = s) →
  g • y = y) N : ∀ᶠ n in .atTop,
  ∃ s : c.S, y.coeff N = PreTilt.coeff n s.1.constantCoeff := let t := teichmuller p y
  have ⟨_, ⟨x, hx, rfl⟩, e⟩ := SeminormedAddCommGroup.mem_closure_iff.1 (@ax_exists_near_fixed p _
    (fixingSubgroup _ c.S) (thetaPhiInv N t) (by erw [← coe_smul, ← thetaPhiInv_smul,
       smul_teichmuller, h · ·])) ‖(p : ℂ_[p])‖ (by simp [ne])
  have m := @monotone_nat_of_le_succ _ _ (c.thetaPhiInvS · |>.range) fun _ _ ↦
    .imp' c.φ (by simp [«φ»])
  (multiple_mem_adjoin_of_mem_localization_adjoin _⁰ _ _ _ (c.mem_of_fixed_thetaPhiInvS fun g G ↦
    hx ⟨g, fun s ↦ sub_eq_zero.1 (zero_dvd_iff.1 (dvd_of_mem_of_constantCoeff_dvd (⨅ n,
    ker (thetaPhiInv n)).zero_mem (by simp [ne]) (fun a h ↦ ⟨0, Perfection.ext
    (mk_thetaPhiInv_eq_coeff · a ▸ by aesop)⟩) _ (by simpa [Subtype.ext_iff] using (G · _
    ⟨_, rfl⟩ (subset_adjoin (Algebra.mem_iSup_of_mem _ ⟨_, rfl⟩))))))⟩)).elim fun ⟨a, _⟩ h ↦
  Filter.mem_atTop_sets.2 ((mem_iUnion.1 ((Subalgebra.coe_iSup_of_directed m.directed_le).le
  (adjoin_le le_rfl h))).imp fun _ w n l ↦ (m l w).elim fun s u ↦ ((c.thetaPhiInvS n).range.smul_mem
    (one_mem _) a).elim fun α v ↦ (c.exists_frobE_dvd_sub_of_dvd n c.coord₀ α s ⟨thetaPhiInv N t -
    ⟨_, mem_OC.2 (e.trans norm_p_lt_one).le⟩, by aesop⟩).imp fun s d ↦ mk_thetaPhiInv_eq_coeff N
    t ▸ by simp_all [↓← mk_thetaPhiInv_eq_coeff, coord₀_coe, dvd_iff_coe_dvd, frobE_dvd_iff,
    mk_span_eq_iff_dvd_sub, e.le, ne_zero, OC.dvd_iff_norm_le, ← algebraMap_smul ℚ_[p] a])
```

## `_root_.Lift.eq_zero_of_p_pow_amaxImage`

**Lemma**

assuming For any parameter $n$, There exists parameter $w$ such that $w$ belongs to $\mathord{\text{amaxImage}}$ and $y$ equals $p^{n} \cdot w$ (denoted by $h$), $y$ equals $0$.

$$
\begin{gathered}
\forall\, h : \forall\, n,\quad \exists\, w,\quad w \in \mathord{\text{amaxImage}} \land y = p^{n} \cdot w, \\
y = 0
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma _root_.Lift.eq_zero_of_p_pow_amaxImage (h : ∀ n, ∃ w ∈ amaxImage, y = p ^ n * w) :
  y = 0
```

## `_root_.Lift.map_p_pow_mul`

**Lemma**

For any parameter $F$, parameter of type $F$ $G$, parameter $n$, $y$, assuming an instance of $\mathord{\text{FunLike}}\left(F, \mathord{\text{BPlus}}, \mathord{\text{BPlus}}\right)$ is available and an instance of $\mathord{\text{AddMonoidHomClass}}\left(F, \mathord{\text{\_}}, \mathord{\text{\_}}\right)$ is available, $G\left(p^{n} \cdot y\right)$ equals $p^{n} \cdot G\left(y\right)$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{FunLike}}\left(F, \mathord{\text{BPlus}}, \mathord{\text{BPlus}}\right)\right],\; \left[\mathord{\text{AddMonoidHomClass}}\left(F, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right],\; G : F,\; n, y, \\
G\left(p^{n} \cdot y\right) = p^{n} \cdot G\left(y\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma _root_.Lift.map_p_pow_mul {F} [FunLike F BPlus BPlus] [AddMonoidHomClass F _ _] (G : F) n y :
    G (p ^ n * y) = p ^ n * G y
```

## `_root_.Lift.smul_mem_amaxImage`

**Lemma**

For any parameter $y$, if $y$ belongs to $\mathord{\text{amaxImage}}$, then $m \cdot y$ belongs to $\mathord{\text{amaxImage}}$.

$$
\begin{gathered}
\forall\, y, \\
y \in \mathord{\text{amaxImage}}\;\Longrightarrow \\
m \cdot y \in \mathord{\text{amaxImage}}
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma _root_.Lift.smul_mem_amaxImage : ∀ y ∈ amaxImage, m • y ∈ amaxImage
```

## `ainfToBPlus`

> The structure ring homomorphism from A_inf to B^+.

**Abbreviation**

define $\mathord{\text{ainfToBPlus}}$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{Ainf}}, \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{ainfToBPlus}} = \mathord{\text{algebraMap}}\left(\mathord{\text{Ainf}}, \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 94)**

```lean
noncomputable abbrev ainfToBPlus := algebraMap Ainf BPlus
```

## `theta_z_dvd_p`

**Lemma**

$\mathord{\text{theta}}\left(\mathord{\text{c.z}}\right)$ divides $p$.

$$
\mathord{\text{theta}}\left(\mathord{\text{c.z}}\right) \mid p
$$

**Lean declaration (line 96)**

```lean
lemma theta_z_dvd_p : theta c.z ∣ p
```

## `theta_z_ne_zero`

**Lemma**

$\mathord{\text{theta}}\left(\mathord{\text{c.z}}\right)$ does not equal $0$.

$$
\mathord{\text{theta}}\left(\mathord{\text{c.z}}\right) \ne 0
$$

**Lean declaration (line 98)**

```lean
lemma theta_z_ne_zero : theta c.z ≠ 0
```

## `bicommutant`

> The S-subalgebra S_B of those y in B^+ whose multiplication commutes with every S-linear
> endomorphism of B^+ that maps the image of A into itself.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 102)**

```lean
noncomputable def bicommutant :=
  Subalgebra.comap (lmul c.S _) (.centralizer _ {G | ∀ y ∈ amaxImage, G y ∈ amaxImage})
```

## `ainfToBPlus_mem_bicommutant`

**Lemma**

For any parameter of type $\mathord{\text{Chart}}$ $c$, parameter of type $\mathord{\text{c.S}}$ $s$, $\mathord{\text{ainfToBPlus}}\left(s\right)$ belongs to $\mathord{\text{c.bicommutant}}$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{Chart}},\; s : \mathord{\text{c.S}}, \\
\mathord{\text{ainfToBPlus}}\left(s\right) \in \mathord{\text{c.bicommutant}}
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
@[simp] lemma ainfToBPlus_mem_bicommutant {c : Chart} (s : c.S) : ainfToBPlus s ∈ c.bicommutant
```

## `exists_extendToBPlus`

> Every S-linear map f from A_inf to itself extends, along A_inf → B^+, to an S-linear map
> from B^+ to itself that sends the image of A into itself.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{c.S}}}} \mathord{\text{\_}}$ $f$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{c.S}}}} \mathord{\text{\_}}$ $G$ such that (For any parameter $a$, $G\left(\mathord{\text{ainfToBPlus}}\left(a\right)\right)$ equals $\mathord{\text{ainfToBPlus}}\left(f\left(a\right)\right)$) and (For any parameter $y$, if $y$ belongs to $\mathord{\text{amaxImage}}$, then $G\left(y\right)$ belongs to $\mathord{\text{amaxImage}}$).

$$
\begin{gathered}
\forall\, f : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{c.S}}}} \mathord{\text{\_}}, \\
\exists\, G : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{c.S}}}} \mathord{\text{\_}},\quad \left(\forall\, a,\quad G\left(\mathord{\text{ainfToBPlus}}\left(a\right)\right) = \mathord{\text{ainfToBPlus}}\left(f\left(a\right)\right)\right) \land \left(\forall\, y,\quad y \in \mathord{\text{amaxImage}} \Longrightarrow G\left(y\right) \in \mathord{\text{amaxImage}}\right)
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma exists_extendToBPlus (f : _ →ₗ[c.S] _) : ∃ G :
  _ →ₗ[c.S] _, (∀ a, G (ainfToBPlus a) = ainfToBPlus (f a)) ∧ ∀ y ∈ amaxImage, G y ∈ amaxImage
```

## `extendToBPlus`

> For an S-linear map f: A_inf → A_inf, a chosen S_B-linear extension f̂: B^+ → B^+ that maps
> the image of A into itself.

**Definition**

Given parameter $f$, define $\mathord{\text{extendToBPlus}}\left(f\right)$ as $\mathord{\text{c.exists\_extendToBPlus}}\left(f\right).\mathord{\text{choose}}$.

$$
\mathord{\text{extendToBPlus}}\left(f\right) = \mathord{\text{c.exists\_extendToBPlus}}\left(f\right).\mathord{\text{choose}}
$$

**Lean declaration (line 133)**

```lean
noncomputable def extendToBPlus f := (c.exists_extendToBPlus f).choose
```

## `extendToBPlus_ainfToBPlus`

**Lemma**

For any parameter $f$, $a$, $\mathord{\text{c.extendToBPlus}}\left(f, \mathord{\text{ainfToBPlus}}\left(a\right)\right)$ equals $\mathord{\text{ainfToBPlus}}\left(f\left(a\right)\right)$.

$$
\begin{gathered}
\forall\, f, a, \\
\mathord{\text{c.extendToBPlus}}\left(f, \mathord{\text{ainfToBPlus}}\left(a\right)\right) = \mathord{\text{ainfToBPlus}}\left(f\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma extendToBPlus_ainfToBPlus f a : c.extendToBPlus f (ainfToBPlus a) =
  ainfToBPlus (f a)
```

## `extendToBPlus_mem_amaxImage`

**Lemma**

For any parameter $f$, For any parameter $y$, if $y$ belongs to $\mathord{\text{amaxImage}}$, then $\mathord{\text{c.extendToBPlus}}\left(f, y\right)$ belongs to $\mathord{\text{amaxImage}}$.

$$
\begin{gathered}
\forall\, f, \\
\forall\, y, \\
y \in \mathord{\text{amaxImage}}\;\Longrightarrow \\
\mathord{\text{c.extendToBPlus}}\left(f, y\right) \in \mathord{\text{amaxImage}}
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma extendToBPlus_mem_amaxImage f : ∀ y ∈ amaxImage,
  c.extendToBPlus f y ∈ amaxImage
```

## `extendToBPlus_mul`

> The extension to B^+ of an S-linear map f on A_inf is S_B-linear: it commutes with
> multiplication by every y in S_B.

**Lemma**

For any parameter $f$, parameter $x$, assuming $y$ belongs to $\mathord{\text{c.bicommutant}}$ (denoted by $h$), $\mathord{\text{c.extendToBPlus}}\left(f, y \cdot x\right)$ equals $y \cdot \mathord{\text{c.extendToBPlus}}\left(f, x\right)$.

$$
\begin{gathered}
\forall\, f,\; h : y \in \mathord{\text{c.bicommutant}},\; x, \\
\mathord{\text{c.extendToBPlus}}\left(f, y \cdot x\right) = y \cdot \mathord{\text{c.extendToBPlus}}\left(f, x\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma extendToBPlus_mul f (h : y ∈ c.bicommutant) x : c.extendToBPlus f (y * x) =
  y * c.extendToBPlus f x
```

## `extendedCoord`

> For a chart and an index i, the S-linear endomorphism λ̂_i of B^+ extending the coordinate
> λ_i: A_inf → S ⊂ A_inf (`Lift.Chart.extendToBPlus`).

**Abbreviation**

Given parameter $i$, define $\mathord{\text{extendedCoord}}\left(i\right)$ as $\mathord{\text{c.extendToBPlus}}\left(\mathord{\text{Algebra.linearMap}}\,\ldots \circ \mathord{\text{ₗ}}\left(\mathord{\text{c.adicBasis.coord}}, i\right)\right)$.

$$
\mathord{\text{extendedCoord}}\left(i\right) = \mathord{\text{c.extendToBPlus}}\left(\mathord{\text{Algebra.linearMap}}\,\ldots \circ \mathord{\text{ₗ}}\left(\mathord{\text{c.adicBasis.coord}}, i\right)\right)
$$

**Lean declaration (line 148)**

```lean
noncomputable abbrev extendedCoord i :=
  c.extendToBPlus (Algebra.linearMap .. ∘ₗ c.adicBasis.coord i)
```

## `eq_zero_of_ainfToBPlus`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}}$ $G$, assuming For any parameter $y$, if $y$ belongs to $\mathord{\text{amaxImage}}$, then $G\left(y\right)$ belongs to $\mathord{\text{amaxImage}}$ (denoted by $\mathord{\text{hA}}$) and For any parameter $a$, $G\left(\mathord{\text{ainfToBPlus}}\left(a\right)\right)$ equals $0$ (denoted by $h$), $G\left(y\right)$ equals $0$.

$$
\begin{gathered}
\forall\, G : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{\_}},\; \mathord{\text{hA}} : \forall\, y,\quad y \in \mathord{\text{amaxImage}} \Longrightarrow G\left(y\right) \in \mathord{\text{amaxImage}},\; h : \forall\, a,\quad G\left(\mathord{\text{ainfToBPlus}}\left(a\right)\right) = 0, \\
G\left(y\right) = 0
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma eq_zero_of_ainfToBPlus (G : _ →+ _) (hA : ∀ y ∈ amaxImage, G y ∈ amaxImage) (h : ∀ a,
  G (ainfToBPlus a) = 0) : G y = 0
```

## `smul_extendToBPlus_mem_bicommutant`

**Lemma**

For any parameter $f$, assuming For any parameter $a$, $m \cdot f\left(a\right)$ belongs to $\mathord{\text{c.S}}$ (denoted by $h$), $m \cdot \mathord{\text{c.extendToBPlus}}\left(f, y\right)$ belongs to $\mathord{\text{c.bicommutant}}$.

$$
\begin{gathered}
\forall\, f,\; h : \forall\, a,\quad m \cdot f\left(a\right) \in \mathord{\text{c.S}}, \\
m \cdot \mathord{\text{c.extendToBPlus}}\left(f, y\right) \in \mathord{\text{c.bicommutant}}
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma smul_extendToBPlus_mem_bicommutant {f} (h : ∀ a, m • f a ∈ c.S) : m • c.extendToBPlus f y ∈
  c.bicommutant
```

## `extendedCoord_mem_bicommutant`

> For each coordinate λ_i: A_inf → S of the chosen topological basis of A_inf over S, its
> extension to B^+ takes all its values in S_B.

**Lemma**

For any parameter $i$, $y$, $\mathord{\text{c.extendedCoord}}\left(i, y\right)$ belongs to $\mathord{\text{c.bicommutant}}$.

$$
\begin{gathered}
\forall\, i, y, \\
\mathord{\text{c.extendedCoord}}\left(i, y\right) \in \mathord{\text{c.bicommutant}}
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma extendedCoord_mem_bicommutant i y : c.extendedCoord i y ∈ c.bicommutant
```

## `mem_bicommutant_of_mul`

**Lemma**

For any parameter $u$, $v$, if $v$ belongs to $\mathord{\text{c.bicommutant}}$ and $v$ does not equal $0$ and $v \cdot u$ belongs to $\mathord{\text{c.bicommutant}}$, then $u$ belongs to $\mathord{\text{c.bicommutant}}$.

$$
\begin{gathered}
\forall\, u, v, \\
v \in \mathord{\text{c.bicommutant}}\;\Longrightarrow \\
v \ne 0\;\Longrightarrow \\
v \cdot u \in \mathord{\text{c.bicommutant}}\;\Longrightarrow \\
u \in \mathord{\text{c.bicommutant}}
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma mem_bicommutant_of_mul {u v} : v ∈ c.bicommutant → v ≠ 0 → v * u ∈ c.bicommutant →
  u ∈ c.bicommutant
```

## `exists_bicommutant_mul_p_eq_one`

**Lemma**

There exists parameter $u$ such that $u$ belongs to $\mathord{\text{c.bicommutant}}$ and $u \cdot p$ equals $1$.

$$
\exists\, u,\quad u \in \mathord{\text{c.bicommutant}} \land u \cdot p = 1
$$

**Lean declaration (line 172)**

```lean
lemma exists_bicommutant_mul_p_eq_one : ∃ u ∈ c.bicommutant, u * p = 1
```

## `extendedCoord_oneIndex_eq_self`

> The extension to B^+ of the coordinate λ₀ at the distinguished index i₀ of the topological
> basis of A_inf over S is the identity on S_B.

**Lemma**

assuming $y$ belongs to $\mathord{\text{c.bicommutant}}$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{c.extendedCoord}}\left(\mathord{\text{c.oneIndex}}, y\right)$ equals $y$.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : y \in \mathord{\text{c.bicommutant}}, \\
\mathord{\text{c.extendedCoord}}\left(\mathord{\text{c.oneIndex}}, y\right) = y
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma extendedCoord_oneIndex_eq_self (hy : y ∈ c.bicommutant) : c.extendedCoord c.oneIndex y =
  y
```

## `eventually_approx_sum_extendedCoord`

> For y in B^+ and m ≥ 0, for all sufficiently large finite sets F of indices, y − Σ_{i∈F} b_i
> λ̂_i(y) lies in p^m A, where λ̂_i extends the i-th coordinate of the topological basis (b_i)
> to B^+.

**Lemma**

For any parameter $y$, $m$, For any parameter $\mathord{\text{ᶠ}}$, $F$, $\mathord{\text{in}}$, $\mathord{\text{Filter.atTop}}$, There exists parameter $w$ such that $w$ belongs to $\mathord{\text{amaxImage}}$ and $y - \sum_{i \in F} \mathord{\text{c.adicBasis.b}}\left(i\right) \cdot \mathord{\text{c.extendedCoord}}\left(i, y\right)$ equals $p^{m} \cdot w$.

$$
\begin{gathered}
\forall\, y, m, \\
\forall\, \mathord{\text{ᶠ}}, F, \mathord{\text{in}}, \mathord{\text{Filter.atTop}}, \\
\exists\, w,\quad w \in \mathord{\text{amaxImage}} \land y - \sum_{i \in F} \mathord{\text{c.adicBasis.b}}\left(i\right) \cdot \mathord{\text{c.extendedCoord}}\left(i, y\right) = p^{m} \cdot w
\end{gathered}
$$

**Lean declaration (line 184)**

```lean
lemma eventually_approx_sum_extendedCoord y m : ∀ᶠ F in Filter.atTop, ∃ w ∈ amaxImage, y - ∑ i ∈ F,
  c.adicBasis.b i • c.extendedCoord i y = p ^ m * w
```

## `frobEnd_mem_bicommutant`

> For a chart, the Frobenius φ of B^+ maps the subring S_B into itself.

**Lemma**

if $y$ belongs to $\mathord{\text{c.bicommutant}}$, then $\mathord{\text{frobEnd}}\left(y\right)$ belongs to $\mathord{\text{c.bicommutant}}$.

$$
\begin{gathered}
y \in \mathord{\text{c.bicommutant}}\;\Longrightarrow \\
\mathord{\text{frobEnd}}\left(y\right) \in \mathord{\text{c.bicommutant}}
\end{gathered}
$$

**Lean declaration (line 193)**

```lean
lemma frobEnd_mem_bicommutant : y ∈ c.bicommutant → frobEnd y ∈ c.bicommutant
```

## `exists_bicommutant_mul_phi_E_eq_one`

**Lemma**

There exists parameter $u$ such that $u$ belongs to $\mathord{\text{c.bicommutant}}$ and $u \cdot \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.φ}}\left(\mathord{\text{c.E}}\right)\right)$ equals $1$.

$$
\exists\, u,\quad u \in \mathord{\text{c.bicommutant}} \land u \cdot \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.φ}}\left(\mathord{\text{c.E}}\right)\right) = 1
$$

**Lean declaration (line 196)**

```lean
lemma exists_bicommutant_mul_phi_E_eq_one : ∃ u ∈ c.bicommutant, u * ainfToBPlus
  (c.φ c.E) = 1
```

## `exists_pow_mul_extendedCoord_eq_add`

> Let ν in S have ξ ∈ (p, ν)A_inf, and let λ₀ be the coordinate that is the identity on S. For
> b in A and M ≥ 0, p^M λ̂₀(b) = s + ν^M w with s in S, w in S_B.

**Lemma**

For any parameter of type $\mathord{\text{c.S}}$ $\nu$, parameter of type $\mathord{\text{Amax}}$ $b$, parameter $M$, assuming There exists parameter $b$ such that $\mathord{\text{ν.1}}$ divides $\mathord{\text{xi}} - p \cdot b$ (denoted by $h$), There exists parameter of type $\mathord{\text{c.S}}$ $s$ such that There exists parameter $w$ such that $w$ belongs to $\mathord{\text{c.bicommutant}}$ and $p^{M} \cdot \mathord{\text{c.extendedCoord}}\left(\mathord{\text{c.oneIndex}}, \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, b\right)\right)$ equals $\mathord{\text{ainfToBPlus}}\left(s\right) + \mathord{\text{ainfToBPlus}}\left(\nu\right)^{M} \cdot w$.

$$
\begin{gathered}
\forall\, \nu : \mathord{\text{c.S}},\; h : \exists\, b,\quad \mathord{\text{ν.1}} \mid \mathord{\text{xi}} - p \cdot b,\; b : \mathord{\text{Amax}},\; M, \\
\exists\, s : \mathord{\text{c.S}},\quad \exists\, w,\quad w \in \mathord{\text{c.bicommutant}} \land p^{M} \cdot \mathord{\text{c.extendedCoord}}\left(\mathord{\text{c.oneIndex}}, \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, b\right)\right) = \mathord{\text{ainfToBPlus}}\left(s\right) + \mathord{\text{ainfToBPlus}}\left(\nu\right)^{M} \cdot w
\end{gathered}
$$

**Lean declaration (line 203)**

```lean
lemma exists_pow_mul_extendedCoord_eq_add (ν : c.S) (h : ∃ b, ν.1 ∣ xi - p * b) (b : Amax) M : ∃ s :
  c.S, ∃ w ∈ c.bicommutant, p ^ M * c.extendedCoord c.oneIndex (algebraMap _ _ b) =
  ainfToBPlus s + ainfToBPlus ν ^ M * w
```

## `eventually_exists_pow_mul_eq_add_z_mul`

> For every y in S_B there are m ≥ 0, w in the coefficient ring Λ of the chart and y' in B^+
> with p^m y = w + zy'.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 211)**

```lean
lemma eventually_exists_pow_mul_eq_add_z_mul (hy : y ∈ c.bicommutant) : ∀ᶠ m in .atTop, ∃ w,
  ∃ x ∈ c.bicommutant, p ^ m * y = ainfToBPlus (algebraMap (WittFq c.f) _
  w) + ainfToBPlus c.z * x := y.exists_p_pow_mul_eq_amax.rec fun k ⟨b, hb⟩ ↦
  .mono (Filter.Ioi_mem_atTop k) fun _ h ↦ h.dest.rec fun n q ↦
  q ▸ let ⟨s, _, hx, e⟩ := c.exists_pow_mul_extendedCoord_eq_add _ c.xi_mem_span_p_z (p ^ n * b) 1
  (c.exists_z_dvd_sub_const s).imp fun _ ⟨r, h⟩ ↦ ⟨_, add_mem (ainfToBPlus_mem_bicommutant r) hx, by
    simpa [extendedCoord_oneIndex_eq_self, hy, h, mul_add, add_assoc, ← hb, mul_left_comm] using e⟩
```

## `z_dvd_sub`

> If g in G_p fixes the image of Λ in A_inf pointwise and y lies in S_B, then z divides gy − y
> in B^+.

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{FixesLambda}}\left(\mathord{\text{c.f}}, g\right)$ $h$, assuming $y$ belongs to $\mathord{\text{c.bicommutant}}$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)$ divides $g \cdot y - y$.

$$
\begin{gathered}
\forall\, g,\; h : \mathord{\text{FixesLambda}}\left(\mathord{\text{c.f}}, g\right),\; \mathord{\text{hy}} : y \in \mathord{\text{c.bicommutant}}, \\
\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right) \mid g \cdot y - y
\end{gathered}
$$

**Lean declaration (line 221)**

```lean
lemma z_dvd_sub {g} (h : FixesLambda c.f g) (hy : y ∈ c.bicommutant) :
  ainfToBPlus c.z ∣ g • y - y
```

## `eq_zero_of_z_pow_dvd`

**Lemma**

assuming For any parameter $n$, $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)^{n}$ divides $y$ (denoted by $h$), $y$ equals $0$.

$$
\begin{gathered}
\forall\, h : \forall\, n,\quad \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)^{n} \mid y, \\
y = 0
\end{gathered}
$$

**Lean declaration (line 228)**

```lean
lemma eq_zero_of_z_pow_dvd (h : ∀ n, ainfToBPlus c.z ^ n ∣ y) : y = 0
```

## `z_dvd_of_dvd_E_pow_mul`

> For a chart and a in A_inf: if z divides E^k a in B^+, then z divides a in A_inf.

**Lemma**

For any parameter $k$, $a$, assuming $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)$ divides $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.E}}^{k} \cdot a\right)$ (denoted by $h$), $\uparrow \mathord{\text{c.z}}$ divides $a$.

$$
\begin{gathered}
\forall\, k, a,\; h : \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right) \mid \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.E}}^{k} \cdot a\right), \\
\uparrow \mathord{\text{c.z}} \mid a
\end{gathered}
$$

**Lean declaration (line 233)**

```lean
lemma z_dvd_of_dvd_E_pow_mul {k a} (h : ainfToBPlus c.z ∣ ainfToBPlus (c.E ^ k * a)) : ↑c.z ∣ a
```

## Lean context

```lean
open Algebra _root_.RingHom Amax BPlus Ideal NeZero OC RingEquiv Set Witt WittVector nonZeroDivisors

attribute [-simp] map_smul

variable {p : ℕ} [ThePrime p] (c : Lift.Chart) {m : FrobGal} {y : BPlus} (n : ℕ)

namespace Lift.Chart

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule Subalgebra.isScalarTower_left

attribute [-simp] IsEmpty.forall_iff LinearMap.map_smul_of_tower isUnit_map_iff

attribute [local simp] mem_span_singleton IsUnit.ne_zero IsUnit.pow map_p_pow_mul ne pow_mem

attribute [local simp] smul_def extendToBPlus_mem_amaxImage extendToBPlus_ainfToBPlus
  extendToBPlus_mul smul_mem_amaxImage mul_assoc pow_add
```
