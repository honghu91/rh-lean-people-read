# Mathematical notes on `IntegralParameter.lean`

Source file `src/Lib/CM/LocalHeight/IntegralParameter.lean`

Declarations identified: 39.
Declarations shown in the original Lean: 11.

See the Lean context at the end for file-level parameters and notation.

> Local heights and Tate's trick, and integrality of CM theta functions and torsion translates.
> For prime discriminant with 2 split, all primes are covered here, including 2 and the supersingular
> ones. By good reduction the naive height is exactly quadratic under doubling, so no limit is taken,
> and Tate's trick bounds translates and isogeny pull-backs. Source: J. Silverman, Advanced Topics
> (1994), VI; K. Bannai, S. Kobayashi, Algebraic theta functions and p-adic interpolation of
> Eisenstein-Kronecker numbers, Duke Math. J. 153 (2010), 2.14-2.16; B. Mazur, J. Tate, The p-adic
> sigma function, Duke Math. J. 62 (1991).
> 
> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Known result: Good reduction of CM curves, and Weber's unit for discriminants 1 modulo 8. For prime
> discriminant with 2 split, an explicit cubic has unit discriminant at every prime. The proof uses a
> monotone quantity along the cycle of 2-isogenies, without modular polynomials or Tate modules.
> Source: J. Milne, Complex Multiplication (2020); for the unit, M. Deuring, Die Klassenkörper der
> komplexen Multiplikation (1958), S. Lang, Elliptic Functions, B. Birch, Weber's class invariants,
> Mathematika 16 (1969).
> 
> This file: Exponential of formal series; Legendre bounds for valuations of factorials. Normalised CM
> cubic has unit discriminant at every prime; ultrametric bounds. Local height of the curve; Tate's
> trick under torsion translation and isogeny. Rings of integral power series in a parameter;
> stability for the curve's parameter.

## `expSubst`

> The series exp(a): a substituted into the exponential series over ℂ_p (meaningful when a has
> no constant term).

**Abbreviation**

define $\mathord{\text{expSubst}}$ as $\mathord{\text{exp}}\left(\mathord{\text{ℂ\_}}\left[p\right]\right).\mathord{\text{subst}}\left(a\right)$.

$$
\mathord{\text{expSubst}} = \mathord{\text{exp}}\left(\mathord{\text{ℂ\_}}\left[p\right]\right).\mathord{\text{subst}}\left(a\right)
$$

**Lean declaration (line 32)**

```lean
noncomputable abbrev expSubst := (exp ℂ_[p]).subst a
```

## `constantCoeff_subst_mv`

**Lemma**

For any parameter $f$, assuming $\mathord{\text{a.constantCoeff}}$ equals $0$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{subst}}\left(a, f\right).\mathord{\text{constantCoeff}}$ equals $\mathord{\text{constantCoeff}}\left(f\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ha}} : \mathord{\text{a.constantCoeff}} = 0,\; f, \\
\mathord{\text{subst}}\left(a, f\right).\mathord{\text{constantCoeff}} = \mathord{\text{constantCoeff}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma constantCoeff_subst_mv (ha : a.constantCoeff = 0) f : (subst a f).constantCoeff =
    constantCoeff f
```

## `expSubst_add`

**Lemma**

For any parameter $b$, assuming $\mathord{\text{a.constantCoeff}}$ equals $0$ (denoted by $\mathord{\text{ha}}$) and $\mathord{\text{b.constantCoeff}}$ equals $0$ (denoted by $\mathord{\text{hb}}$), $\mathord{\text{expSubst}}\left(a + b\right)$ equals $\mathord{\text{expSubst}}\left(a\right) \cdot \mathord{\text{expSubst}}\left(b\right)$.

$$
\begin{gathered}
\forall\, b,\; \mathord{\text{ha}} : \mathord{\text{a.constantCoeff}} = 0,\; \mathord{\text{hb}} : \mathord{\text{b.constantCoeff}} = 0, \\
\mathord{\text{expSubst}}\left(a + b\right) = \mathord{\text{expSubst}}\left(a\right) \cdot \mathord{\text{expSubst}}\left(b\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma expSubst_add {b} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) : expSubst (a + b) =
  expSubst a * expSubst b
```

## `expSubst_sum`

**Lemma**

For any parameter $I$, $t$, parameter of type $I \to \mathord{\text{\_}}$ $a$, assuming For any parameter $i$, $a\left(i\right).\mathord{\text{constantCoeff}}$ equals $0$ (denoted by $h$), $\mathord{\text{expSubst}}\left(\mathord{\text{t.sum}}\left(a\right)\right)$ equals $\prod_{i \in t} \mathord{@}\mathord{\text{expSubst}}\left(p, \mathord{\text{\_}}, \sigma, a\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, I, t,\; a : I \to \mathord{\text{\_}},\; h : \forall\, i,\quad a\left(i\right).\mathord{\text{constantCoeff}} = 0, \\
\mathord{\text{expSubst}}\left(\mathord{\text{t.sum}}\left(a\right)\right) = \prod_{i \in t} \mathord{@}\mathord{\text{expSubst}}\left(p, \mathord{\text{\_}}, \sigma, a\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma expSubst_sum {I t} {a : I → _} (h : ∀ i, (a i).constantCoeff = 0) : expSubst (t.sum a) =
  ∏ i ∈ t, @expSubst p _ σ (a i)
```

## `norm_natCast_eq_inv_pow_padicValNat`

**Lemma**

if $n$ does not equal $0$, then $\left\lVert \left(n : \mathord{\text{ℂ\_}}\left[p\right]\right) \right\rVert$ equals $\left(\left(\uparrow p\right)^{-1}\right)^{\mathord{\text{padicValNat}}\left(p, n\right)}$.

$$
\begin{gathered}
n \ne 0\;\Longrightarrow \\
\left\lVert \left(n : \mathord{\text{ℂ\_}}\left[p\right]\right) \right\rVert = \left(\left(\uparrow p\right)^{-1}\right)^{\mathord{\text{padicValNat}}\left(p, n\right)}
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma norm_natCast_eq_inv_pow_padicValNat : n ≠ 0 → ‖(n : ℂ_[p])‖ = (↑p)⁻¹ ^ padicValNat p n
```

## `padicValNat_factorial_mem_Icc`

> For p prime and n < p^K, one has 0 ≤ n/(p−1) − v_p(n!) ≤ K, a consequence of Legendre's
> formula.

This declaration is shown in the original Lean. Expected ), found !.

**Lean declaration (line 51)**

```lean
lemma padicValNat_factorial_mem_Icc (hn : n < p ^ K) : ↑(padicValNat p n !) ∈
    Set.Icc ((n : ℝ) / (p - 1) - K) (n / (p - 1)) := have := hp.1.one_lt; by
  simp_all [div_le_iff₀', le_div_iff₀', ← cast_pred this.le, ← digits_length_le_iff]; norm_cast
  grw [mul_add, sub_one_mul_padicValNat_factorial, List.sum_le_length_nsmul _ (p - 1), hn] <;>
    grind [→ digits_lt_base]
```

## `rpow_le_norm_factorial`

This declaration is shown in the original Lean. Expected ), found !.

**Lean declaration (line 57)**

```lean
lemma rpow_le_norm_factorial :
  p ^ (-(n / (p - 1)) : ℝ) ≤ ‖(n ! : ℂ_[p])‖ := by grw [norm_natCast_eq_inv_pow_padicValNat,
  ← (padicValNat_factorial_mem_Icc (n.lt_pow_self Fact.out)).2] <;> simp [NeZero.one_le]
```

## `subst_rescale_eq_subst_smul`

**Lemma**

For any parameter of type $\mathord{\text{HasSubst}}\left(a\right)$ $h$, parameter $f$, $\mathord{\text{rescale}}\left(c, f\right).\mathord{\text{subst}}\left(a\right)$ equals $\mathord{\text{f.subst}}\left(c \cdot a\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HasSubst}}\left(a\right),\; f, \\
\mathord{\text{rescale}}\left(c, f\right).\mathord{\text{subst}}\left(a\right) = \mathord{\text{f.subst}}\left(c \cdot a\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma subst_rescale_eq_subst_smul (h : HasSubst a) f : (rescale c f).subst a = f.subst (c •
  a)
```

## `constantCoeff_taylorVia`

**Lemma**

For any parameter $f$, $\mathord{\text{constantCoeff}}\left(\mathord{\text{taylorVia}}\left(\iota, f\right)\right)$ equals $\iota\left(f\left(0\right)\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{constantCoeff}}\left(\mathord{\text{taylorVia}}\left(\iota, f\right)\right) = \iota\left(f\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
@[simp ↓] lemma constantCoeff_taylorVia f :
    constantCoeff (taylorVia ι f) = ι (f 0)
```

## `derivative_taylorVia`

This declaration is shown in the original Lean. Unsupported symbol ⁄.

**Lean declaration (line 72)**

```lean
lemma derivative_taylorVia [CharZero K] f : d⁄dX (taylorVia ι f) = taylorVia ι (deriv f) := ext
    (by simp [coeff_derivative, iteratedDeriv_succ', factorial, field])
```

## `taylorAtZero_congr`

**Lemma**

For any parameter $f$, $g$, assuming For any parameter $z$, if $z + \mathord{\text{C.t}}$ does not belong to $\mathord{\text{C.Λ}}$, then $f\left(z\right)$ equals $g\left(z\right)$ (denoted by $h$), $\mathord{\text{taylorAtZero}}\left(f\right)$ equals $\mathord{\text{taylorAtZero}}\left(g\right)$.

$$
\begin{gathered}
\forall\, f, g,\; h : \forall\, z,\quad z + \mathord{\text{C.t}} \notin \mathord{\text{C.Λ}} \Longrightarrow f\left(z\right) = g\left(z\right), \\
\mathord{\text{taylorAtZero}}\left(f\right) = \mathord{\text{taylorAtZero}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma taylorAtZero_congr {f g} (h : ∀ z, z + C.t ∉ C.Λ → f z = g z) : taylorAtZero f =
  taylorAtZero g
```

## `taylorVia_curve_eq`

**Lemma**

$\mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWpDeriv}}\right)^{2} + \mathord{\text{.C}}\left(\iota\left(\mathord{\text{C.a₁}}\right)\right) \cdot \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWp}}\right) \cdot \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWpDeriv}}\right)$ equals $\mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWp}}\right)^{3} + \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWp}}\right)$.

$$
\mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWpDeriv}}\right)^{2} + \mathord{\text{.C}}\left(\iota\left(\mathord{\text{C.a₁}}\right)\right) \cdot \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWp}}\right) \cdot \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWpDeriv}}\right) = \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWp}}\right)^{3} + \mathord{\text{taylorVia}}\left(\iota, \mathord{\text{C.translatedWp}}\right)
$$

**Lean declaration (line 81)**

```lean
lemma taylorVia_curve_eq : taylorVia ι C.translatedWpDeriv ^ 2 + .C (ι C.a₁) * taylorVia ι
  C.translatedWp * taylorVia ι C.translatedWpDeriv = taylorVia ι C.translatedWp ^ 3 + taylorVia ι
  C.translatedWp
```

## `derivative_taylorVia_translatedWp`

This declaration is shown in the original Lean. Unsupported symbol ⁄.

**Lean declaration (line 86)**

```lean
@[simp] lemma derivative_taylorVia_translatedWp [CharZero K] :
    d⁄dX (taylorVia ι C.translatedWp) = 2 *
  taylorVia ι C.translatedWpDeriv + .C (ι C.a₁) * taylorVia ι C.translatedWp := by
  simp (disch := fun_prop) [funext C.deriv_translatedWp]
```

## `derivative_taylorVia_translatedWpDeriv`

This declaration is shown in the original Lean. Unsupported symbol ⁄.

**Lean declaration (line 91)**

```lean
@[simp] lemma derivative_taylorVia_translatedWpDeriv [CharZero K] :
    d⁄dX (taylorVia ι C.translatedWpDeriv) =
  1 + 3 * taylorVia ι C.translatedWp ^ 2 - .C (ι C.a₁) * taylorVia ι C.translatedWpDeriv := by
  simp (disch := fun_prop) [← neg_mul, C.taylorAtZero_congr @C.deriv_translatedWpDeriv_eq]
```

## `CMLattice.norm_disc_eq_one`

> For d a prime ≡ 7 mod 8, the discriminant a₁⁴ − 64 of a CM datum is a p-adic unit under
> every ι : ℂ → ℂ_p; so the curve has good reduction everywhere.
> 
> Known result: Good reduction of CM curves; Weber's unit for discriminants 1 modulo 8.

**Lemma**

For any parameter of type $\mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[p\right]$ $\iota$, assuming an instance of $\mathord{\text{PrimeSevenModEight}}\left(d\right)$ is available, $\left\lVert \iota\left(\mathord{\text{C.a₁}}\right)^{4} - 64 \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PrimeSevenModEight}}\left(d\right)\right],\; \iota : \mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[p\right], \\
\left\lVert \iota\left(\mathord{\text{C.a₁}}\right)^{4} - 64 \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma CMLattice.norm_disc_eq_one [PrimeSevenModEight d] (ι : ℂ →+* ℂ_[p]) : ‖ι
  C.a₁ ^ 4 - 64‖ = 1
```

## `norm_lt_one_of_eq_mul_add_mul`

**Lemma**

if $\left\lVert x \right\rVert$ is less than or equal to $1$ and $\left\lVert y \right\rVert$ is less than or equal to $1$, then For any parameter $u$, $v$, $z$, if $z$ equals $x \cdot u + y \cdot v$ and $\left\lVert u \right\rVert$ is less than $1$ and $\left\lVert v \right\rVert$ is less than $1$, then $\left\lVert z \right\rVert$ is less than $1$.

$$
\begin{gathered}
\left\lVert x \right\rVert \le 1\;\Longrightarrow \\
\left\lVert y \right\rVert \le 1\;\Longrightarrow \\
\forall\, u, v, z, \\
z = x \cdot u + y \cdot v\;\Longrightarrow \\
\left\lVert u \right\rVert < 1\;\Longrightarrow \\
\left\lVert v \right\rVert < 1\;\Longrightarrow \\
\left\lVert z \right\rVert < 1
\end{gathered}
$$

**Lean declaration (line 139)**

```lean
lemma norm_lt_one_of_eq_mul_add_mul : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ {u v z}, z =
  x * u + y * v → ‖u‖ < 1 → ‖v‖ < 1 → ‖z‖ < 1
```

## `CMLattice.norm_a₁_le_one`

> For d a prime ≡ 7 mod 8, a CM lattice and any embedding ι: ℂ → ℂ_p, the invariant a₁ is
> p-adically integral: |ι(a₁)| ≤ 1.

**Lemma**

$\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C.a₁}}\right) \right\rVert$ is less than or equal to $1$.

$$
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C.a₁}}\right) \right\rVert \le 1
$$

**Lean declaration (line 153)**

```lean
lemma CMLattice.norm_a₁_le_one : ‖ιₚ C.a₁‖ ≤ 1
```

## `CMLattice.naiveHeight`

> The naive p-adic height h(w) = max(|ι(σ(w))|, |ι(θ(w))|) of the point w, for the functions σ
> and θ of C and a ring map ι : ℂ → ℂ_p.

This declaration is shown in the original Lean. Unsupported symbol ‖.

**Lean declaration (line 158)**

```lean
noncomputable abbrev CMLattice.naiveHeight := max ‖ιₚ (C.σ w)‖ ‖ιₚ (C.θ w)‖
```

## `CMLattice.naiveHeight_spec`

**Lemma**

$0$ is less than $\mathord{\text{C.naiveHeight}}\left(w\right)$ and ($\mathord{\text{C.naiveHeight}}\left(2 \cdot w\right)$ equals $\mathord{\text{C.naiveHeight}}\left(w\right)^{4}$ and $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C.phiThetaCube}}\left(w\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{C.naiveHeight}}\left(w\right)^{3}$).

$$
0 < \mathord{\text{C.naiveHeight}}\left(w\right) \land \mathord{\text{C.naiveHeight}}\left(2 \cdot w\right) = \mathord{\text{C.naiveHeight}}\left(w\right)^{4} \land \left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C.phiThetaCube}}\left(w\right)\right) \right\rVert \le \mathord{\text{C.naiveHeight}}\left(w\right)^{3}
$$

**Lean declaration (line 160)**

```lean
lemma CMLattice.naiveHeight_spec : 0 < C.naiveHeight w ∧ C.naiveHeight (2 * w) =
  C.naiveHeight w ^ 4 ∧ ‖ιₚ (C.phiThetaCube w)‖ ≤ C.naiveHeight w ^ 3
```

## `CMLattice.norm_monomialSection_le`

> For d a prime ≡ 7 mod 8, a ring map ι : ℂ → ℂ_p and x = (a, b, c), the monomial θ^a·σ^{2b}·G^c,
> G = `CMLattice.phiThetaCube`, satisfies |ι(value at w)| ≤ h(w)^{a+2b+3c}, with h the height
> `CMLattice.naiveHeight`.

**Lemma**

For any parameter $x$, $w$, $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C.monomialSection}}\left(x, w\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{C.naiveHeight}}\left(w\right)^{\mathord{\text{monomialDeg}}\left(x\right)}$.

$$
\begin{gathered}
\forall\, x, w, \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C.monomialSection}}\left(x, w\right)\right) \right\rVert \le \mathord{\text{C.naiveHeight}}\left(w\right)^{\mathord{\text{monomialDeg}}\left(x\right)}
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma CMLattice.norm_monomialSection_le x w : ‖ιₚ (C.monomialSection x w)‖ ≤
  C.naiveHeight w ^ monomialDeg x
```

## `CMLattice.norm_translate_le_naiveHeight_pow`

> Tate's trick. Let d ≡ 7 mod 8 be prime, a: C → C′ an isogeny of degree N, y torsion modulo
> Λ′, h, h′ the heights `CMLattice.naiveHeight` at a p-adic place ι. If |ιg| ≤ h′^m on ℂ, then
> |ι((U′^m_y g)(az))| ≤ h(z)^{mN} for all z.
> 
> Known result: Local heights and Tate's trick; integrality of CM theta functions and torsion
> translates.

**Lemma**

For any parameter $C'$, $a$, $g$, $N$, $m$, parameter of type $\mathord{\text{C.IsIsogeny}}\left(\mathord{@}\mathord{\text{periodPair}}\left(d, C'\right), a, N\right)$ $h$, parameter $y$, $n$, parameter $z$, assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$) and $n \cdot y$ belongs to $\mathord{\text{C'.Λ}}$ (denoted by $\mathord{\text{hl}}$) and For any parameter $w$, $\left\lVert \mathord{\text{ιₚ}}\left(g\left(w\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{C'.naiveHeight}}\left(w\right)^{m}$ (denoted by $\mathord{\text{hg}}$), $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C'.twistedTranslate}}\left(m, y, g, a \cdot z\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{C.naiveHeight}}\left(z\right)^{m \cdot N}$.

$$
\begin{gathered}
\forall\, C', a, g, N, m,\; h : \mathord{\text{C.IsIsogeny}}\left(\mathord{@}\mathord{\text{periodPair}}\left(d, C'\right), a, N\right),\; y, n,\; \mathord{\text{hn}} : n \ne 0,\; \mathord{\text{hl}} : n \cdot y \in \mathord{\text{C'.Λ}},\; \mathord{\text{hg}} : \forall\, w,\quad \left\lVert \mathord{\text{ιₚ}}\left(g\left(w\right)\right) \right\rVert \le \mathord{\text{C'.naiveHeight}}\left(w\right)^{m},\; z, \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{C'.twistedTranslate}}\left(m, y, g, a \cdot z\right)\right) \right\rVert \le \mathord{\text{C.naiveHeight}}\left(z\right)^{m \cdot N}
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
lemma CMLattice.norm_translate_le_naiveHeight_pow {C' a g N m} (h : C.IsIsogeny (@periodPair d C') a
  N) y n (hn : n ≠ 0) (hl : n • y ∈ C'.Λ) (hg : ∀ w, ‖ιₚ (g w)‖ ≤ C'.naiveHeight w ^ m) z : ‖ιₚ
  (C'.twistedTranslate m y g (a * z))‖ ≤ C.naiveHeight z ^ (m * N)
```

## `IsSeriesGenerator`

> The series T has constant term 0 and linear coefficient 1, and A = 𝔬[[T]] consists exactly
> of the g(T) with g an integral series.

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 222)**

```lean
def IsSeriesGenerator (A : Subring ℂ_[p]⟦X⟧) T := constantCoeff T = 0 ∧ T.coeff 1 = 1 ∧ ∀ f, f ∈ A ↔
  ∃ g : (valRingCp p)⟦X⟧, f = subst T (seriesToCp g)
```

## `constantCoeff_rescale`

**Lemma**

$\mathord{\text{rescale}}\left(a, f\right).\mathord{\text{constantCoeff}}$ equals $\mathord{\text{f.constantCoeff}}$.

$$
\mathord{\text{rescale}}\left(a, f\right).\mathord{\text{constantCoeff}} = \mathord{\text{f.constantCoeff}}
$$

**Lean declaration (line 228)**

```lean
@[simp] lemma constantCoeff_rescale : (rescale a f).constantCoeff =
  f.constantCoeff
```

## `rescale_smul`

**Lemma**

$\mathord{\text{rescale}}\left(a, c \cdot f\right)$ equals $c \cdot \mathord{\text{rescale}}\left(a, f\right)$.

$$
\mathord{\text{rescale}}\left(a, c \cdot f\right) = c \cdot \mathord{\text{rescale}}\left(a, f\right)
$$

**Lean declaration (line 231)**

```lean
@[simp] lemma rescale_smul : rescale a (c • f) = c • rescale a f
```

## `constantCoeff_subst_eq`

**Lemma**

assuming $\mathord{\text{T.constantCoeff}}$ equals $0$ (denoted by $k$), $\mathord{\text{constantCoeff}}\left(\mathord{\text{f.subst}}\left(T\right)\right)$ equals $\mathord{\text{f.constantCoeff}}$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{T.constantCoeff}} = 0, \\
\mathord{\text{constantCoeff}}\left(\mathord{\text{f.subst}}\left(T\right)\right) = \mathord{\text{f.constantCoeff}}
\end{gathered}
$$

**Lean declaration (line 233)**

```lean
@[simp] lemma constantCoeff_subst_eq (k : T.constantCoeff = 0) :
    constantCoeff (f.subst T) = f.constantCoeff
```

## `coeff_one_subst`

**Lemma**

$\mathord{\text{coeff}}\left(1, \mathord{\text{f.subst}}\left(T\right)\right)$ equals $\mathord{\text{f.coeff}}\left(1\right) \cdot \mathord{\text{T.coeff}}\left(1\right)$.

$$
\mathord{\text{coeff}}\left(1, \mathord{\text{f.subst}}\left(T\right)\right) = \mathord{\text{f.coeff}}\left(1\right) \cdot \mathord{\text{T.coeff}}\left(1\right)
$$

**Lean declaration (line 241)**

```lean
@[simp ↓] lemma coeff_one_subst : coeff 1 (f.subst T) = f.coeff 1 * T.coeff 1
```

## `rescale_subst`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 244)**

```lean
lemma rescale_subst (k : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    rescale a (f.subst T) = f.subst (rescale a T) := by simp_all [rescale_eq_subst]
```

## `continuous_subst`

**Lemma**

For any parameter of type $\mathord{\text{HasSubst}}\left(T\right)$ $h$, $\mathord{\text{Continuous}}\left(\mathord{\text{subst}}\left(\left(R := \mathord{\text{ℂ\_}}\left[p\right]\right), T\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HasSubst}}\left(T\right), \\
\mathord{\text{Continuous}}\left(\mathord{\text{subst}}\left(\left(R := \mathord{\text{ℂ\_}}\left[p\right]\right), T\right)\right)
\end{gathered}
$$

**Lean declaration (line 247)**

```lean
@[fun_prop] lemma continuous_subst (h : HasSubst T) : Continuous (subst (R := ℂ_[p]) T)
```

## `IsSeriesGenerator.exists_subst_inverse`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 253)**

```lean
lemma IsSeriesGenerator.exists_subst_inverse : ∃ Z :
    ℂ_[p]⟦X⟧, constantCoeff Z = 0 ∧ subst Z T = X ∧ subst T Z = X ∧ ∀ {f}, f ∈ B ↔ subst Z f ∈
    seriesToCp.range :=
  ⟨T.substInvOfIsUnit (by aesop), h.elim (by aesop (add safe (by apply exists_congr)))⟩
```

## `IsSeriesGenerator.generator_mem`

**Lemma**

$T$ belongs to $B$.

$$
T \in B
$$

**Lean declaration (line 258)**

```lean
lemma IsSeriesGenerator.generator_mem : T ∈ B
```

## `IsSeriesGenerator.smul_mem`

**Lemma**

if $\left\lVert c \right\rVert$ is less than or equal to $1$ and $f$ belongs to $B$, then $c \cdot f$ belongs to $B$.

$$
\begin{gathered}
\left\lVert c \right\rVert \le 1\;\Longrightarrow \\
f \in B\;\Longrightarrow \\
c \cdot f \in B
\end{gathered}
$$

**Lean declaration (line 260)**

```lean
lemma IsSeriesGenerator.smul_mem : ‖c‖ ≤ 1 → f ∈ B → c • f ∈ B
```

## `IsSeriesGenerator.norm_coeff_le_one`

**Lemma**

if $f$ belongs to $B$, then $\left\lVert \mathord{\text{f.constantCoeff}} \right\rVert$ is less than or equal to $1$ and $\left\lVert \mathord{\text{f.coeff}}\left(1\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
f \in B\;\Longrightarrow \\
\left\lVert \mathord{\text{f.constantCoeff}} \right\rVert \le 1 \land \left\lVert \mathord{\text{f.coeff}}\left(1\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 263)**

```lean
lemma IsSeriesGenerator.norm_coeff_le_one : f ∈ B → ‖f.constantCoeff‖ ≤ 1 ∧ ‖f.coeff 1‖ ≤ 1
```

## `IsSeriesGenerator.of_mem`

**Lemma**

if $f$ belongs to $B$ and $\mathord{\text{f.constantCoeff}}$ equals $0$ and $\mathord{\text{f.coeff}}\left(1\right)$ equals $1$, then $\mathord{\text{IsSeriesGenerator}}\left(B, f\right)$ holds.

$$
\begin{gathered}
f \in B\;\Longrightarrow \\
\mathord{\text{f.constantCoeff}} = 0\;\Longrightarrow \\
\mathord{\text{f.coeff}}\left(1\right) = 1\;\Longrightarrow \\
\mathord{\text{IsSeriesGenerator}}\left(B, f\right)
\end{gathered}
$$

**Lean declaration (line 266)**

```lean
lemma IsSeriesGenerator.of_mem : f ∈ B → f.constantCoeff = 0 → f.coeff 1 = 1 →
  IsSeriesGenerator B f
```

## `IsSeriesGenerator.exists_mul_eq_one`

**Lemma**

if $f$ belongs to $B$ and $\left\lVert \mathord{\text{f.constantCoeff}} \right\rVert$ equals $1$, then There exists parameter $v$ such that $v$ belongs to $B$ and $f \cdot v$ equals $1$.

$$
\begin{gathered}
f \in B\;\Longrightarrow \\
\left\lVert \mathord{\text{f.constantCoeff}} \right\rVert = 1\;\Longrightarrow \\
\exists\, v,\quad v \in B \land f \cdot v = 1
\end{gathered}
$$

**Lean declaration (line 272)**

```lean
lemma IsSeriesGenerator.exists_mul_eq_one : f ∈ B → ‖f.constantCoeff‖ = 1 → ∃ v ∈ B, f * v = 1
```

## `IsSeriesGenerator.rescale_mem`

**Lemma**

if $\mathord{\text{rescale}}\left(a, T\right)$ belongs to $B$ and $f$ belongs to $B$, then $\mathord{\text{rescale}}\left(a, f\right)$ belongs to $B$.

$$
\begin{gathered}
\mathord{\text{rescale}}\left(a, T\right) \in B\;\Longrightarrow \\
f \in B\;\Longrightarrow \\
\mathord{\text{rescale}}\left(a, f\right) \in B
\end{gathered}
$$

**Lean declaration (line 276)**

```lean
lemma IsSeriesGenerator.rescale_mem : rescale a T ∈ B → f ∈ B → rescale a f ∈ B
```

## `CMLattice.phiSeriesRing`

> The subring 𝔬[[φ]] of ℂ_p[[z]]: integral power series in the Taylor series of φ read through
> ι.

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 284)**

```lean
noncomputable def CMLattice.phiSeriesRing : Subring ℂ_[p]⟦X⟧ :=
  ((substAlgHom (a := taylorVia ιₚ C.translatedWpDeriv) (by simp)).1.comp (@seriesToCp p ..)).range
```

## `CMLattice.isSeriesGenerator_translatedWpDeriv`

**Lemma**

$\mathord{\text{IsSeriesGenerator}}\left(\mathord{\text{C.phiSeriesRing}}, \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.translatedWpDeriv}}\right)\right)$ holds.

$$
\mathord{\text{IsSeriesGenerator}}\left(\mathord{\text{C.phiSeriesRing}}, \mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.translatedWpDeriv}}\right)\right)
$$

**Lean declaration (line 290)**

```lean
lemma CMLattice.isSeriesGenerator_translatedWpDeriv : IsSeriesGenerator C.phiSeriesRing
  (taylorVia ιₚ C.translatedWpDeriv)
```

## `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing`

**Lemma**

$\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.translatedWp}}\right)$ belongs to $\mathord{\text{C.phiSeriesRing}}$.

$$
\mathord{\text{taylorVia}}\left(\mathord{\text{ιₚ}}, \mathord{\text{C.translatedWp}}\right) \in \mathord{\text{C.phiSeriesRing}}
$$

**Lean declaration (line 293)**

```lean
lemma CMLattice.taylorVia_translatedWp_mem_phiSeriesRing : taylorVia ιₚ C.translatedWp ∈
  C.phiSeriesRing
```

## `CMLattice.deriv_mem_phiSeriesRing`

> The ring 𝔬[[φ]] of integral power series in φ, viewed as series in z over ℂ_p, is stable
> under d/dz.

This declaration is shown in the original Lean. Unsupported symbol ⁄.

**Lean declaration (line 302)**

```lean
lemma CMLattice.deriv_mem_phiSeriesRing : f ∈ C.phiSeriesRing → d⁄dX f ∈ C.phiSeriesRing :=
  fun ⟨_, e⟩ ↦ by aesop (add 1% [taylorVia_translatedWp_mem_phiSeriesRing,
  C.isSeriesGenerator_translatedWpDeriv.generator_mem,
  C.isSeriesGenerator_translatedWpDeriv.smul_mem, norm_a₁_le_one, (by simp [derivative_subst,
  ← smul_eq_C_mul]), (by erw [← map_pderiv, C.isSeriesGenerator_translatedWpDeriv.2.2]; tauto)])
```

## Lean context

```lean
open Nat PowerSeries WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime] {σ} {c : ℂ_[p]} (a : MvPowerSeries σ ℂ_[p]) {n K : ℕ}

variable {d} (C : CMLattice d) {K : Type*} [Field K] (ι : ℂ →+* K) {p : ℕ}
  [Fact p.Prime] {x y : ℂ_[p]} [Fact n.Prime]

namespace CMLattice

attribute [local simp] CMLattice.derivative_taylorVia map_ofNat taylorVia sub_eq_add_neg

end CMLattice

section

open IsUltrametricDist QuadField NumberField PeriodPair Submodule

attribute [-simp] Asymptotics.isBigO_top sup_of_le_left sup_of_le_right

attribute [local simp] Asymptotics.IsBigO.add Asymptotics.IsBigO.const_mul_left
  Asymptotics.isBigO_zero thetaShift_apply CMLattice.monomialSection CMLattice.t_notMem abs_of_pos
  add_mem_cancel_left map_ofNat mul_assoc pow_le_one_iff_of_nonneg

variable [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] (w)

end

attribute [-simp] RingHomCompTriple.comp_apply add_eq_zero

variable {a c : ℂ_[p]} {B} {T : ℂ_[p]⟦X⟧} (h : IsSeriesGenerator B T) (k :
  T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧}

attribute [local simp ↓] IsSeriesGenerator HasSubst.of_constantCoeff_zero' coe_substAlgHom
  constantCoeff_substInvOfIsUnit isUnit_iff_constantCoeff map_subst subst_X subst_comp_subst_apply
  subst_smul subst_substInvOfIsUnit_left subst_substInvOfIsUnit_right mul_le_one₀

include k in

include h

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

omit h

omit [PrimeSevenModEight d] in
```
