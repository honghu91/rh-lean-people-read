# Mathematical notes on `ThetaKernel.lean`

Source file `src/Lib/PadicHodge/PeriodRings/ThetaKernel.lean`

Declarations identified: 50.
Declarations shown in the original Lean: 12.

See the Lean context at the end for file-level parameters and notation.

> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: A_inf: kernel of θ, divisibility by μ and τ, φ-equations, completeness.

## `toWittResidue`

> The ring homomorphism A_inf = W(O^♭) → W(k), k the residue field of O^♭, that reduces each
> Witt coordinate.

**Definition**

define $\mathord{\text{toWittResidue}}$ as $\left\langle \mathord{\text{map}}\left(\mathord{\text{residue}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{wittVector\_map\_algebraMap}}\left(\mathord{\text{\_}}\right) \right\rangle$ with values of type $\mathord{\text{Ainf}} \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{WittVector}}\left(p, \mathord{\text{ResidueField}}\left(\mathord{\text{OFlat}}\right)\right)$.

$$
\mathord{\text{toWittResidue}} = \left\langle \mathord{\text{map}}\left(\mathord{\text{residue}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{wittVector\_map\_algebraMap}}\left(\mathord{\text{\_}}\right) \right\rangle
$$

**Lean declaration (line 18)**

```lean
noncomputable def toWittResidue : Ainf →ₐ[ℤ_[p]] WittVector p (ResidueField OFlat) :=
  ⟨map (residue _), wittVector_map_algebraMap _⟩
```

## `Witt.p_dvd_iff`

**Lemma**

$\uparrow p$ divides $a$ if and only if $\mathord{\text{constantCoeff}}\left(a\right)$ equals $0$.

$$
\uparrow p \mid a \iff \mathord{\text{constantCoeff}}\left(a\right) = 0
$$

**Lean declaration (line 23)**

```lean
lemma Witt.p_dvd_iff : ↑p ∣ a ↔ constantCoeff a = 0
```

## `Ainf.isUnit_iff_isUnit_constantCoeff`

**Lemma**

$\mathord{\text{IsUnit}}\left(a\right)$ holds if and only if $\mathord{\text{IsUnit}}\left(\mathord{\text{constantCoeff}}\left(a\right)\right)$ holds.

$$
\mathord{\text{IsUnit}}\left(a\right) \iff \mathord{\text{IsUnit}}\left(\mathord{\text{constantCoeff}}\left(a\right)\right)
$$

**Lean declaration (line 27)**

```lean
lemma Ainf.isUnit_iff_isUnit_constantCoeff : IsUnit a ↔ IsUnit (constantCoeff a)
```

## `Witt.exists_map_sub_mul_map_eq`

**Lemma**

For any parameter of type $k \mathbin{\text{→+*}} k$ $F$, $G$, parameter $s$, parameter of type $\left(F - \mathord{\text{constantCoeff}}\left(s\right) \cdot \Uparrow G\right).\mathord{\text{Surjective}}$ $h$, There exists parameter $b$ such that $\mathord{\text{map}}\left(F, b\right) - s \cdot \mathord{\text{map}}\left(G, b\right)$ equals $a$.

$$
\begin{gathered}
\forall\, F, G : k \mathbin{\text{→+*}} k,\; s,\; h : \left(F - \mathord{\text{constantCoeff}}\left(s\right) \cdot \Uparrow G\right).\mathord{\text{Surjective}}, \\
\exists\, b,\quad \mathord{\text{map}}\left(F, b\right) - s \cdot \mathord{\text{map}}\left(G, b\right) = a
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma Witt.exists_map_sub_mul_map_eq (F G : k →+* k) s (h : (F - constantCoeff s • ⇑G).Surjective) :
  ∃ b, map F b - s * map G b = a
```

## `Witt.artin_schreier_witt`

> Artin–Schreier–Witt equations: if k is a non-zero perfect, absolutely integrally closed ring
> of characteristic p, then for all a, s in W(k) the equation φ(y) − sy = a has a solution y
> in W(k), φ the Frobenius.

**Lemma**

For any parameter $s$, $a$, assuming an instance of $\mathord{\text{Nontrivial}}\left(k\right)$ is available and an instance of $\mathord{\text{IsAIC}}\left(k\right)$ is available, There exists parameter of type $\mathord{\text{WittVector}}\left(p, k\right)$ $y$ such that $\mathord{\text{frobenius}}\left(y\right) - s \cdot y$ equals $a$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nontrivial}}\left(k\right)\right],\; \left[h : \mathord{\text{IsAIC}}\left(k\right)\right],\; s, a, \\
\exists\, y : \mathord{\text{WittVector}}\left(p, k\right),\quad \mathord{\text{frobenius}}\left(y\right) - s \cdot y = a
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma Witt.artin_schreier_witt [Nontrivial k] [h : IsAIC k] s a : ∃ y : WittVector p k,
  frobenius y - s * y = a
```

## `Witt.pow_dvd_sub_iff_coeff_eq`

**Lemma**

For any parameter $m$, $\mathord{\text{p.cast}}^{m}$ divides $a - c$ if and only if (For any parameter $i$, if $i$ is less than $m$, then $\mathord{\text{a.1}}\left(i\right)$ equals $\mathord{\text{c.1}}\left(i\right)$).

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{p.cast}}^{m} \mid a - c \iff \left(\forall\, i,\quad i < m \Longrightarrow \mathord{\text{a.1}}\left(i\right) = \mathord{\text{c.1}}\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma Witt.pow_dvd_sub_iff_coeff_eq {m} : p.cast ^ m ∣ a - c ↔ ∀ i < m, a.1 i = c.1 i
```

## `Witt.mem_span_pair_iff`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 47)**

```lean
lemma Witt.mem_span_pair_iff : a ∈ span {↑p, c} ↔ constantCoeff c ∣ constantCoeff a := by
  simp [span_insert, ← ker_constantCoeff, sup_comm, mem_span_singleton,
  ← comap_map_of_surjective', constantCoeff_surjective]
```

## `Witt.dvd_of_mem_of_constantCoeff_dvd`

> Let I be an ideal of W(k), k perfect of characteristic p, such that px ∈ I implies x ∈ I. If
> c ∈ I and its zeroth Witt coordinate divides that of every element of I, then c generates I.

**Lemma**

For any parameter of type $\mathord{\text{Ideal}}\left(\mathord{\text{\_}}\right)$ $I$, assuming $c$ belongs to $I$ (denoted by $\mathord{\text{hc}}$) and For any parameter $x$, if $\mathord{\text{p.cast}} \cdot x$ belongs to $I$, then $x$ belongs to $I$ (denoted by $\mathord{\text{hp}}$) and For any parameter $a$, if $a$ belongs to $I$, then $\mathord{\text{constantCoeff}}\left(c\right)$ divides $\mathord{\text{constantCoeff}}\left(a\right)$ (denoted by $h$), For any parameter $a$, if $a$ belongs to $I$, then $c$ divides $a$.

$$
\begin{gathered}
\forall\, I : \mathord{\text{Ideal}}\left(\mathord{\text{\_}}\right),\; \mathord{\text{hc}} : c \in I,\; \mathord{\text{hp}} : \forall\, x,\quad \mathord{\text{p.cast}} \cdot x \in I \Longrightarrow x \in I,\; h : \forall\, a,\quad a \in I \Longrightarrow \mathord{\text{constantCoeff}}\left(c\right) \mid \mathord{\text{constantCoeff}}\left(a\right), \\
\forall\, a, \\
a \in I\;\Longrightarrow \\
c \mid a
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma Witt.dvd_of_mem_of_constantCoeff_dvd {I : Ideal _} (hc : c ∈ I) (hp : ∀ x, p.cast * x ∈ I →
  x ∈ I) (h : ∀ a ∈ I, constantCoeff c ∣ constantCoeff a) : ∀ a ∈ I, c ∣ a
```

## `frobEnd_eq_frobenius`

**Lemma**

$\mathord{\text{frobEnd}}\left(a\right)$ equals $\mathord{\text{frobenius}}\left(a\right)$.

$$
\mathord{\text{frobEnd}}\left(a\right) = \mathord{\text{frobenius}}\left(a\right)
$$

**Lean declaration (line 61)**

```lean
lemma frobEnd_eq_frobenius : frobEnd a = frobenius a
```

## `smul_teichmuller`

**Lemma**

$m \cdot \mathord{\text{teichmuller}}\left(p, t\right)$ equals $\mathord{\text{teichmuller}}\left(p, m \cdot t\right)$.

$$
m \cdot \mathord{\text{teichmuller}}\left(p, t\right) = \mathord{\text{teichmuller}}\left(p, m \cdot t\right)
$$

**Lean declaration (line 63)**

```lean
lemma smul_teichmuller : m • teichmuller p t = teichmuller p (m • t)
```

## `frobEnd_teichmuller`

**Lemma**

$\mathord{\text{frobEnd}}\left(\mathord{\text{teichmuller}}\left(p, t\right)\right)$ equals $\mathord{\text{teichmuller}}\left(p, t\right)^{p}$.

$$
\mathord{\text{frobEnd}}\left(\mathord{\text{teichmuller}}\left(p, t\right)\right) = \mathord{\text{teichmuller}}\left(p, t\right)^{p}
$$

**Lean declaration (line 65)**

```lean
@[simp] lemma frobEnd_teichmuller : frobEnd (teichmuller p t) = teichmuller p t ^ p
```

## `untilt_frobGal_smul`

**Lemma**

$\left(m \cdot t\right).\mathord{\text{untilt}}$ equals $\left(\mathord{\text{m.2}} \cdot \mathord{\text{t.untilt}}\right)^{p^{\mathord{\text{m.1.toAdd}}}}$.

$$
\left(m \cdot t\right).\mathord{\text{untilt}} = \left(\mathord{\text{m.2}} \cdot \mathord{\text{t.untilt}}\right)^{p^{\mathord{\text{m.1.toAdd}}}}
$$

**Lean declaration (line 68)**

```lean
lemma untilt_frobGal_smul : (m • t).untilt =
  (m.2 • t.untilt) ^ p ^ m.1.toAdd
```

## `theta_smul`

**Lemma**

$\mathord{\text{theta}}\left(g \cdot a\right)$ equals $g \cdot \mathord{\text{theta}}\left(a\right)$.

$$
\mathord{\text{theta}}\left(g \cdot a\right) = g \cdot \mathord{\text{theta}}\left(a\right)
$$

**Lean declaration (line 71)**

```lean
@[simp] lemma theta_smul : theta (g • a) = g • theta a
```

## `constantCoeff_frobEnd`

**Lemma**

$\mathord{\text{constantCoeff}}\left(\mathord{\text{frobEnd}}\left(a\right)\right)$ equals $\mathord{\text{constantCoeff}}\left(a\right)^{p}$.

$$
\mathord{\text{constantCoeff}}\left(\mathord{\text{frobEnd}}\left(a\right)\right) = \mathord{\text{constantCoeff}}\left(a\right)^{p}
$$

**Lean declaration (line 74)**

```lean
lemma constantCoeff_frobEnd : constantCoeff (frobEnd a) = constantCoeff a ^ p
```

## `associated_smul_of_dvd`

**Lemma**

assuming For any parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, $a$ divides $g \cdot a$ (denoted by $h$), $\mathord{\text{Associated}}\left(g \cdot a, a\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, g : \mathord{\text{Gp}}\left(p\right),\quad a \mid g \cdot a, \\
\mathord{\text{Associated}}\left(g \cdot a, a\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma associated_smul_of_dvd (h : ∀ g : Gp p, a ∣ g • a) : Associated (g • a) a
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{FaithfulSMul}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, k\right)\right)$.

$$
\mathord{\text{FaithfulSMul}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{WittVector}}\left(p, k\right)\right)
$$

**Lean declaration (line 86)**

```lean
instance : FaithfulSMul ℤ_[p] (WittVector p k)
```

## `theta_eq_zero_iff_dvd_of_untilt_dvd`

> Let c ∈ A_inf with θ(c) = 0, and let c₀ ∈ O^♭ be its reduction modulo p. If c₀^♯ divides p
> in the integers of C_p, then c generates the kernel of θ.

**Lemma**

assuming $\mathord{\text{theta}}\left(c\right)$ equals $0$ (denoted by $h$) and $\mathord{\text{constantCoeff}}\left(c\right).\mathord{\text{untilt}}$ divides $p$ (denoted by $h'$), $\mathord{\text{theta}}\left(a\right)$ equals $0$ if and only if $c$ divides $a$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{theta}}\left(c\right) = 0,\; h' : \mathord{\text{constantCoeff}}\left(c\right).\mathord{\text{untilt}} \mid p, \\
\mathord{\text{theta}}\left(a\right) = 0 \iff c \mid a
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma theta_eq_zero_iff_dvd_of_untilt_dvd (h : theta c = 0) (h' : (constantCoeff c).untilt ∣ p) :
  theta a = 0 ↔ c ∣ a
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{FaithfulSMul}}\left(\mathord{\text{Ainf}}, \mathord{\text{WittCFlat}}\right)$.

$$
\mathord{\text{FaithfulSMul}}\left(\mathord{\text{Ainf}}, \mathord{\text{WittCFlat}}\right)
$$

**Lean declaration (line 96)**

```lean
instance : FaithfulSMul Ainf WittCFlat
```

## `isUnit_WittCFlat_of_not_p_dvd`

**Lemma**

assuming it is not the case that $\uparrow p$ divides $a$ (denoted by $h$), $\mathord{\text{IsUnit}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{WittCFlat}}, a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \neg \uparrow p \mid a, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{WittCFlat}}, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma isUnit_WittCFlat_of_not_p_dvd (h : ¬↑p ∣ a) :
  IsUnit (algebraMap _ WittCFlat a)
```

## `exists_algebraMap_eq_of_frobenius_eq`

> Let k be a domain of characteristic p. Every p-typical Witt vector a in W(k) fixed by the Witt
> vector Frobenius is the image of some c in ℤ_p under the structure map ℤ_p → W(k).

**Lemma**

For any parameter $k$, parameter of type $\mathord{\text{WittVector}}\left(p, k\right)$ $a$, assuming $k$ is a commutative ring and an instance of $\mathord{\text{IsDomain}}\left(k\right)$ is available and an instance of $\mathord{\text{CharP}}\left(k, p\right)$ is available and $\mathord{\text{frobenius}}\left(a\right)$ equals $a$ (denoted by $h$), There exists parameter $c$ such that $\mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}, c\right)$ equals $a$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{CommRing}}\left(k\right)\right],\; \left[\mathord{\text{IsDomain}}\left(k\right)\right],\; \left[\mathord{\text{CharP}}\left(k, p\right)\right],\; a : \mathord{\text{WittVector}}\left(p, k\right),\; h : \mathord{\text{frobenius}}\left(a\right) = a, \\
\exists\, c,\quad \mathord{\text{algebraMap}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}, c\right) = a
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma exists_algebraMap_eq_of_frobenius_eq {k} [CommRing k] [IsDomain k] [CharP k p] (a : WittVector
  p k) (h : frobenius a = a) : ∃ c, algebraMap ℤ_[p] _ c = a
```

## `frobEnd_bijective`

**Lemma**

$\mathord{\text{Bijective}}\left(\left(\mathord{\text{frobEnd}} : \mathord{\text{Ainf}} \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Bijective}}\left(\left(\mathord{\text{frobEnd}} : \mathord{\text{Ainf}} \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 108)**

```lean
lemma frobEnd_bijective : Bijective (frobEnd : Ainf → _)
```

## `theta_surjective`

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{theta}}\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{theta}}\right)
$$

**Lean declaration (line 111)**

```lean
lemma theta_surjective : Surjective theta
```

## `frobEnd_tau`

**Lemma**

$\mathord{\text{frobEnd}}\left(\mathord{\text{tau}}\right)$ equals $\mathord{\text{mu}}$.

$$
\mathord{\text{frobEnd}}\left(\mathord{\text{tau}}\right) = \mathord{\text{mu}}
$$

**Lean declaration (line 113)**

```lean
@[simp] lemma frobEnd_tau : frobEnd tau = mu
```

## `theta_tau_ne_zero`

**Lemma**

$\mathord{\text{theta}}\left(\mathord{\text{tau}}\right)$ does not equal $0$.

$$
\mathord{\text{theta}}\left(\mathord{\text{tau}}\right) \ne 0
$$

**Lean declaration (line 115)**

```lean
@[simp] lemma theta_tau_ne_zero :
  theta tau ≠ 0
```

## `theta_iterate_frobEnd_mu`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 118)**

```lean
@[simp] lemma theta_iterate_frobEnd_mu j :
  theta (frobEnd^[j] mu) = 0 := by induction j <;> simp_all [-epsTilt]
```

## `theta_iterate_frobEnd_xi`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 121)**

```lean
lemma theta_iterate_frobEnd_xi j : theta (frobEnd^[j + 1] xi) = p := by
  have := theta_iterate_frobEnd_mu j; simp_all [← coe_pow, xi]
```

## `theta_xi`

**Lemma**

$\mathord{\text{theta}}\left(\mathord{\text{xi}}\right)$ equals $0$.

$$
\mathord{\text{theta}}\left(\mathord{\text{xi}}\right) = 0
$$

**Lean declaration (line 124)**

```lean
@[simp] lemma theta_xi :
  theta xi = 0
```

## `toWittResidue_tau`

**Lemma**

$\mathord{\text{toWittResidue}}\left(\mathord{\text{tau}}\right)$ equals $0$.

$$
\mathord{\text{toWittResidue}}\left(\mathord{\text{tau}}\right) = 0
$$

**Lean declaration (line 127)**

```lean
lemma toWittResidue_tau : toWittResidue tau = 0
```

## `associated_p_xi_sub_teichmuller`

**Lemma**

$\mathord{\text{Associated}}\left(\uparrow p, \mathord{\text{xi}} - \mathord{\text{teichmuller}}\left(p, \mathord{\text{constantCoeff}}\left(\mathord{\text{xi}}\right)\right)\right)$ holds.

$$
\mathord{\text{Associated}}\left(\uparrow p, \mathord{\text{xi}} - \mathord{\text{teichmuller}}\left(p, \mathord{\text{constantCoeff}}\left(\mathord{\text{xi}}\right)\right)\right)
$$

**Lean declaration (line 130)**

```lean
lemma associated_p_xi_sub_teichmuller : Associated ↑p (xi - teichmuller p (constantCoeff xi))
```

## `untilt_constantCoeff_xi_dvd_p`

**Lemma**

$\mathord{\text{xi.constantCoeff.untilt}}$ divides $p$.

$$
\mathord{\text{xi.constantCoeff.untilt}} \mid p
$$

**Lean declaration (line 137)**

```lean
lemma untilt_constantCoeff_xi_dvd_p : xi.constantCoeff.untilt ∣ p
```

## `toWittResidue_smul_of_isFrob`

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), p^{m}, g^{-1}\right)$ $h$, parameter $a$, $\mathord{\text{toWittResidue}}\left(\left(\mathord{\text{ofAdd}}\left(m\right), g\right) \cdot a\right)$ equals $\mathord{\text{toWittResidue}}\left(a\right)$.

$$
\begin{gathered}
\forall\, m,\; h : \mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), p^{m}, g^{-1}\right),\; a, \\
\mathord{\text{toWittResidue}}\left(\left(\mathord{\text{ofAdd}}\left(m\right), g\right) \cdot a\right) = \mathord{\text{toWittResidue}}\left(a\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma toWittResidue_smul_of_isFrob {m} (h : IsFrob (intQpBar p) (p ^ m) g⁻¹) a :
  toWittResidue ((ofAdd m, g) • a) = toWittResidue a
```

## `not_p_dvd_tau`

**Lemma**

it is not the case that $\uparrow p$ divides $\mathord{\text{tau}}$.

$$
\neg \uparrow p \mid \mathord{\text{tau}}
$$

**Lean declaration (line 150)**

```lean
lemma not_p_dvd_tau : ¬↑p ∣ tau
```

## `constantCoeff_mu_ne_zero`

**Lemma**

$\mathord{\text{constantCoeff}}\left(\mathord{\text{mu}}\right)$ does not equal $0$.

$$
\mathord{\text{constantCoeff}}\left(\mathord{\text{mu}}\right) \ne 0
$$

**Lean declaration (line 154)**

```lean
lemma constantCoeff_mu_ne_zero : constantCoeff mu ≠ 0
```

## `theta_eq_zero_iff_xi_dvd`

> For a in A_inf, θ(a) = 0 if and only if ξ divides a; that is, the kernel of Fontaine's map θ
> is generated by ξ.

**Lemma**

$\mathord{\text{theta}}\left(a\right)$ equals $0$ if and only if $\mathord{\text{xi}}$ divides $a$.

$$
\mathord{\text{theta}}\left(a\right) = 0 \iff \mathord{\text{xi}} \mid a
$$

**Lean declaration (line 159)**

```lean
lemma theta_eq_zero_iff_xi_dvd : theta a = 0 ↔ xi ∣ a
```

## `not_p_dvd_xi`

**Lemma**

it is not the case that $\uparrow p$ divides $\mathord{\text{xi}}$.

$$
\neg \uparrow p \mid \mathord{\text{xi}}
$$

**Lean declaration (line 164)**

```lean
@[simp] lemma not_p_dvd_xi : ¬↑p ∣ xi
```

## `OFlat.exists_dvd_pow`

**Lemma**

For any parameter $u$, assuming it is not the case that $\mathord{\text{IsUnit}}\left(u\right)$ holds (denoted by $h$) and $t$ does not equal $0$ (denoted by $k$), There exists parameter $n$ such that $t$ divides $u^{n}$.

$$
\begin{gathered}
\forall\, u,\; h : \neg \mathord{\text{IsUnit}}\left(u\right),\; k : t \ne 0, \\
\exists\, n,\quad t \mid u^{n}
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma OFlat.exists_dvd_pow {u} (h : ¬IsUnit u) (k : t ≠ 0) : ∃ n, t ∣ u ^ n
```

## `OFlat.isHausdorff_and_shiftDiff_surjective`

> If t in O^♭ is not a unit, then O^♭ is t-adically separated, and the map (x_j) ↦ (x_j − t
> x_{j+1}) on sequences in O^♭ is surjective.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 171)**

```lean
lemma OFlat.isHausdorff_and_shiftDiff_surjective (h : ¬IsUnit t) : IsHausdorff (span {t}) OFlat ∧
  Surjective (shiftDiff OFlat t) := by
  choose N H using fun k ↦ (exists_dvd_pow h (pow_ne_zero (p ^ k) constantCoeff_mu_ne_zero)).imp
    fun _ ↦ (by simpa [OFlat, ← iterate_frobenius, PreTilt.coeff_iterate_frobenius',
    constantCoeff_apply, id theta_xi] using map_dvd (PreTilt.coeff k) ·)
  use ⟨fun x e ↦ Perfection.ext fun k ↦ by
    simpa [H] using! map_dvd (PreTilt.coeff k) (smodEq_span_pow_iff_dvd.1 (e (N k)))⟩, fun b ↦ ?_
  choose u hu U using fun k ↦ ((Module.End.isUnit_iff (1 - t.coeff k • LinearMap.funLeft (ModP OC
    p) _ .succ)).1 (IsNilpotent.isUnit_one_sub ⟨N k, by simp [smul_pow, H]⟩)).existsUnique
    (b · |>.coeff k)
  exact ⟨(⟨_, fun k ↦ congrFun (U k _ (by simpa [funext_iff, sub_pow_char] using congr($(hu k.succ)
    ^ p))) ·⟩), funext fun n ↦ Perfection.ext (congr($(hu ·) n))⟩
```

## `mu_dvd_of_theta_frobEnd`

> If a ∈ A_inf satisfies θ(φ^j a) = 0 for all j ≥ 0, then μ divides a in A_inf.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 185)**

```lean
lemma mu_dvd_of_theta_frobEnd (h : ∀ j, theta (frobEnd^[j] a) = 0) : mu ∣ a := by
  apply dvd_of_mem_of_constantCoeff_dvd (I := ⨅ j, ker (theta.comp (frobEnd ^ j))) <;>
    simp [ne p, h, iterate_fixed, -xi_mul_tau]
  by_contra! ⟨a, h, this⟩; choose c e using (ValuationRing.dvd_total ..).resolve_left this
  refine constantCoeff_mu_ne_zero ((c.isHausdorff_and_shiftDiff_surjective (by aesop)).1.1 _
    fun n ↦ ?_)
  grw [smodEq_span_pow_iff_dvd, @n.lt_pow_self p out]; clear this
  induction' n with _ ih generalizing a c; aesop
  obtain ⟨b, rfl⟩ := theta_eq_zero_iff_xi_dvd.1 (h 0)
  exact pow_mul' c .. ▸ ih (frobEnd b)
    (by simpa [-iterate_succ, theta_iterate_frobEnd_xi, ne] using! h ·.succ) _
    (frobEnd_tau ▸ by simp_all [← p_dvd_iff, -frobEnd_tau])
```

## `tau_dvd_of_theta_frobEnd`

> If a in A_inf satisfies θ(φ^j a) = 0 for all j ≥ 1, then τ = [ε^{1/p}] − 1 divides a in
> A_inf.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 200)**

```lean
lemma tau_dvd_of_theta_frobEnd (h : ∀ j, theta (frobEnd^[j + 1] a) = 0) : tau ∣ a := (map_dvd_iff
  (MulEquiv.ofBijective _ frobEnd_bijective)).1 (frobEnd_tau ▸ mu_dvd_of_theta_frobEnd h)
```

## `Ainf.prime_p`

> The prime number p is a prime element of the ring A_inf = W(O^♭).

**Lemma**

$\mathord{\text{Prime}}\left(\left(p : \mathord{\text{Ainf}}\right)\right)$ holds.

$$
\mathord{\text{Prime}}\left(\left(p : \mathord{\text{Ainf}}\right)\right)
$$

**Lean declaration (line 204)**

```lean
lemma Ainf.prime_p : Prime (p : Ainf)
```

## `Ainf.mem_radical_of_not_isUnit`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 206)**

```lean
lemma Ainf.mem_radical_of_not_isUnit (h : ¬IsUnit a) (hδ : ¬↑p ∣ δ) : a ∈ radical (span {↑p,
  δ}) := by simp_all [radical, exists_dvd_pow, ↓isUnit_iff_isUnit_constantCoeff]
```

## `Ainf.exists_frobEnd_sub_xi_pow_mul_eq`

**Lemma**

For any parameter $n$, $x$, There exists parameter $c$ such that $\mathord{\text{frobEnd}}\left(c\right) - \mathord{\text{xi}}^{n} \cdot c$ equals $x$.

$$
\begin{gathered}
\forall\, n, x, \\
\exists\, c,\quad \mathord{\text{frobEnd}}\left(c\right) - \mathord{\text{xi}}^{n} \cdot c = x
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma Ainf.exists_frobEnd_sub_xi_pow_mul_eq n x : ∃ c, frobEnd c - xi ^ n * c =
  x
```

## `dvd_of_approx`

> Let a, c be non-units of A_inf and δ, y ∈ A_inf with δ not divisible by p. If for every m
> there is x with y − δx ∈ (a, c)^m, then δ divides y.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 214)**

```lean
lemma dvd_of_approx (ha : ¬IsUnit a) (hc : ¬IsUnit c) (hδ : ¬↑p ∣ δ) (h : ∀ m, ∃ x, y - δ * x ∈ span
  {a, c} ^ m) : δ ∣ y := dvd_of_mem_of_constantCoeff_dvd (I := ⨅ m, span {↑(p ^ m), δ}) (by aesop)
  (by simpa [mem_span_insert', mem_span_singleton] using fun _ h m ↦ (h m.succ).imp fun _ _ ↦
  (prime_p.left_dvd_or_dvd_right_of_dvd_mul (by grind)).resolve_left hδ) (fun _ ↦ (by
  simpa using mem_iInf.1 · 1)) y (mem_iInf.2 fun m ↦ (Submodule.sub_mem_iff_left _ (mul_mem_right _
  _ (by bound))).1 ((exists_pow_le_of_le_radical_of_fg (span_le.2 fun _ _ ↦ radical_le_radical_iff.2
  (span_le.2 (pair_subset ⟨m, by bound⟩ ⟨1, by bound⟩)) (mem_radical_of_not_isUnit (by
  grind) hδ)) ⟨{a, c}, by simp⟩).choose_spec (h _).choose_spec))
```

## `Ainf.shiftDiff_surjective`

**Lemma**

assuming it is not the case that $\mathord{\text{IsUnit}}\left(a\right)$ holds (denoted by $h$), $\mathord{\text{Surjective}}\left(\mathord{\text{shiftDiff}}\left(\mathord{\text{Ainf}}, a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \neg \mathord{\text{IsUnit}}\left(a\right), \\
\mathord{\text{Surjective}}\left(\mathord{\text{shiftDiff}}\left(\mathord{\text{Ainf}}, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
lemma Ainf.shiftDiff_surjective (h : ¬IsUnit a) : Surjective (shiftDiff Ainf a)
```

## `Ainf.prime_xi`

> The element ξ, the sum of [ε^{1/p}]^i for 0 ≤ i < p, is a prime element of the ring A_inf.

**Lemma**

$\mathord{\text{Prime}}\left(\mathord{\text{xi}}\right)$ holds.

$$
\mathord{\text{Prime}}\left(\mathord{\text{xi}}\right)
$$

**Lean declaration (line 230)**

```lean
lemma Ainf.prime_xi : Prime xi
```

## `associated_smul_tau`

**Lemma**

$\mathord{\text{Associated}}\left(g \cdot \mathord{\text{tau}}, \mathord{\text{tau}}\right)$ holds.

$$
\mathord{\text{Associated}}\left(g \cdot \mathord{\text{tau}}, \mathord{\text{tau}}\right)
$$

**Lean declaration (line 232)**

```lean
lemma associated_smul_tau : Associated (g • tau) tau
```

## `smul_xi_mem_span`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 235)**

```lean
lemma smul_xi_mem_span : m • xi ∈ span {↑p, xi} := mem_span_pair_iff.2
  ((map_dvd _ (by simp : xi ∣ m.2 • xi)).trans (pow_dvd_pow _ one_le))
```

## `Ainf.isAdicComplete_span_pair`

> If a and c are non-units of A_inf, then A_inf is complete and separated for the adic
> topology of the ideal (a, c).

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 240)**

```lean
lemma Ainf.isAdicComplete_span_pair (h : ¬IsUnit a) (k : ¬IsUnit c) :
  IsAdicComplete (span {a, c}) Ainf := { isPrecomplete_of_shiftDiff_surjective
  (shiftDiff_surjective h) (shiftDiff_surjective k) with haus' x e := by_contra (by
  choose n y _ _ using exists_eq_pow_p_mul x ·
  have := dvd_of_approx h k (prime_p.not_dvd_mul not_p_dvd_xi (by simpa))
    (⟨0, by simpa [zero] using e ·⟩)
  simp_all [mul_dvd_mul_iff_right]) }
```

## `Ainf.isAdicComplete_span_singleton`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 248)**

```lean
lemma Ainf.isAdicComplete_span_singleton (h : ¬IsUnit a) :
  IsAdicComplete (span {a}) Ainf := by simpa using isAdicComplete_span_pair h h
```

## `Instance 3`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 251)**

```lean
instance : IsAdicComplete (span {↑p, xi}) Ainf := by simp [isAdicComplete_span_pair]
```

## Lean context

```lean
attribute [local instance high] RingHomClass.toMonoidHomClass SubringClass.toSubsemiringClass

attribute [-simp] pow_eq_one_iff IsUnit.dvd map_eq_zero map_smul

open WittVector IsLocalRing MulSemiringAction ZMod Set

variable {p} [ThePrime p]

variable {k} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

omit [PerfectRing k p] in

open Ideal Witt Function RingHom PadicComplex Pi OFlat NeZero Fact SModEq IsUltrametricDist

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

variable {c a δ y : Ainf}

open Ainf Multiplicative

attribute [local simp] p_dvd_iff epsTilt tau constantCoeff_frobEnd algebraMap_toAlgebra
  Ainf.isUnit_iff_isUnit_constantCoeff mem_span_pair_iff toWittResidue map_sub
  associated_smul_of_dvd mu epsRoot faithfulSMul_iff_algebraMap_injective

attribute [local simp] mul_assoc mul_pow isUnit_iff_dvd_one

variable {t g}

attribute [-simp] constantCoeff_apply tau mu

attribute [local simp ←] theta_eq_zero_iff_xi_dvd xi_mul_tau mk_fontaineTheta
```
