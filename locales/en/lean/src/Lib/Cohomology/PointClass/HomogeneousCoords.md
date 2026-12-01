# Mathematical notes on `HomogeneousCoords.lean`

Source file `src/Lib/Cohomology/PointClass/HomogeneousCoords.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Homogeneous Noether normalisation and Galois closure of the cone over a variety.
> Homogeneous coordinates of points under a projective embedding; global functions constant on
> components.

## `evalForms`

> For polynomials Λ_0,…,Λ_d over k and a family v of elements of a k-algebra, the tuple of
> values Λ_j(v).

**Abbreviation**

Given parameter $v$, $j$, define $\mathord{\text{evalForms}}\left(v, j\right)$ as $\left(\Lambda\left(j\right).1.\mathord{\text{aeval}}\left(v\right) : A\right)$.

$$
\mathord{\text{evalForms}}\left(v, j\right) = \left(\Lambda\left(j\right).1.\mathord{\text{aeval}}\left(v\right) : A\right)
$$

**Lean declaration (line 23)**

```lean
noncomputable abbrev evalForms v j := ((Λ j).1.aeval v : A)
```

## `aeval_smul_of_isHomogeneous`

**Lemma**

For any parameter $n$, if $\mathord{\text{F.IsHomogeneous}}\left(n\right)$ holds, then $\mathord{\text{aeval}}\left(u \cdot v, F\right)$ equals $u^{n} \cdot \mathord{\text{aeval}}\left(v, F\right)$.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{F.IsHomogeneous}}\left(n\right)\;\Longrightarrow \\
\mathord{\text{aeval}}\left(u \cdot v, F\right) = u^{n} \cdot \mathord{\text{aeval}}\left(v, F\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[grind =>] lemma aeval_smul_of_isHomogeneous {n} : F.IsHomogeneous n → aeval (u • v) F =
  u ^ n * aeval v F
```

## `IsHomogSolution.of_ker`

**Lemma**

For any parameter $D$, parameter of type $A \mathbin{\text{→ₐ}_{k}} D$ $\psi$, assuming $D$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, D\right)$ is available, if (For any parameter $r$, if $\varphi\left(r\right)$ equals $0$, then $\psi\left(r\right)$ equals $0$) and $\mathord{\text{IsHomogSolution}}\left(k, g, \varphi \circ v\right)$ holds, then $\mathord{\text{IsHomogSolution}}\left(k, g, \psi \circ v\right)$ holds.

$$
\begin{gathered}
\forall\, D,\; \left[\mathord{\text{CommRing}}\left(D\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, D\right)\right],\; \psi : A \mathbin{\text{→ₐ}_{k}} D, \\
\left(\forall\, r,\quad \varphi\left(r\right) = 0 \Longrightarrow \psi\left(r\right) = 0\right)\;\Longrightarrow \\
\mathord{\text{IsHomogSolution}}\left(k, g, \varphi \circ v\right)\;\Longrightarrow \\
\mathord{\text{IsHomogSolution}}\left(k, g, \psi \circ v\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma IsHomogSolution.of_ker {D} [CommRing D] [Algebra k D] (ψ : A →ₐ[k] D) : (∀ r, φ r = 0 →
  ψ r = 0) → IsHomogSolution k g (φ ∘ v) →
  IsHomogSolution k g (ψ ∘ v)
```

## `IsHomogSolution.map`

**Lemma**

if $\mathord{\text{IsHomogSolution}}\left(k, g, v\right)$ holds, then $\mathord{\text{IsHomogSolution}}\left(k, g, \varphi \circ v\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsHomogSolution}}\left(k, g, v\right)\;\Longrightarrow \\
\mathord{\text{IsHomogSolution}}\left(k, g, \varphi \circ v\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma IsHomogSolution.map : IsHomogSolution k g v → IsHomogSolution k g (φ ∘ v)
```

## `IsHomogSolution.smul`

**Lemma**

For any parameter of type $C$ $u$, if $\mathord{\text{IsHomogSolution}}\left(k, g, v\right)$ holds, then $\mathord{\text{IsHomogSolution}}\left(k, g, u \cdot \varphi \circ v\right)$ holds.

$$
\begin{gathered}
\forall\, u : C, \\
\mathord{\text{IsHomogSolution}}\left(k, g, v\right)\;\Longrightarrow \\
\mathord{\text{IsHomogSolution}}\left(k, g, u \cdot \varphi \circ v\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma IsHomogSolution.smul (u : C) : IsHomogSolution k g v → IsHomogSolution k g (u • φ ∘ v)
```

## `evalForms_map`

**Lemma**

For any parameter $v$, $\mathord{\text{evalForms}}\left(\Lambda, \varphi \circ v\right)$ equals $\varphi \circ \mathord{\text{evalForms}}\left(\Lambda, v\right)$.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{evalForms}}\left(\Lambda, \varphi \circ v\right) = \varphi \circ \mathord{\text{evalForms}}\left(\Lambda, v\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
@[simp] lemma evalForms_map v : evalForms Λ (φ ∘ v) =
  φ ∘ evalForms Λ v
```

## `evalForms_smul`

**Lemma**

$\mathord{\text{evalForms}}\left(\Lambda, u \cdot v\right)$ equals $u \cdot \mathord{\text{evalForms}}\left(\Lambda, v\right)$.

$$
\mathord{\text{evalForms}}\left(\Lambda, u \cdot v\right) = u \cdot \mathord{\text{evalForms}}\left(\Lambda, v\right)
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma evalForms_smul : evalForms Λ (u • v) = u • evalForms Λ v
```

## `IsHomogSolution.aeval_eq_zero_of_transcendental`

**Lemma**

For any parameter of type $L$ $t$, parameter of type $\mathord{\text{Transcendental}}\left(B, t\right)$ $T$, parameter of type $\mathord{\text{IsHomogSolution}}\left(k, g, v\right)$ $h$, assuming an instance of $\mathord{\text{Algebra}}\left(B, L\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(k, B, L\right)$ is available and $\mathord{\text{aeval}}\left(t \cdot \mathord{\text{algebraMap}}\left(B, L\right) \circ g, F\right)$ equals $0$ (denoted by $e$), $\mathord{\text{aeval}}\left(v, F\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(B, L\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(k, B, L\right)\right],\; t : L,\; T : \mathord{\text{Transcendental}}\left(B, t\right),\; h : \mathord{\text{IsHomogSolution}}\left(k, g, v\right),\; e : \mathord{\text{aeval}}\left(t \cdot \mathord{\text{algebraMap}}\left(B, L\right) \circ g, F\right) = 0, \\
\mathord{\text{aeval}}\left(v, F\right) = 0
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma IsHomogSolution.aeval_eq_zero_of_transcendental [Algebra B L] [IsScalarTower k B L] {t :
  L} (T : Transcendental B t) (h : IsHomogSolution k g v)
  (e : aeval (t • algebraMap B L ∘ g) F = 0) : aeval v F = 0
```

## `IsHomogSolution.refl`

**Lemma**

$\mathord{\text{IsHomogSolution}}\left(k, v, v\right)$ holds.

$$
\mathord{\text{IsHomogSolution}}\left(k, v, v\right)
$$

**Lean declaration (line 53)**

```lean
lemma IsHomogSolution.refl : IsHomogSolution k v v
```

## `isIntegralElem_of_valuationSubring`

**Lemma**

For any parameter of type $A \mathbin{\text{→+*}} L$ $f$, parameter $x$, assuming For any parameter of type $\mathord{\text{ValuationSubring}}\left(L\right)$ $V$, if (For any parameter $a$, $f\left(a\right)$ belongs to $V$), then $x$ belongs to $V$ (denoted by $h$), $\mathord{\text{f.IsIntegralElem}}\left(x\right)$ holds.

$$
\begin{gathered}
\forall\, f : A \mathbin{\text{→+*}} L,\; x,\; h : \forall\, V : \mathord{\text{ValuationSubring}}\left(L\right),\quad \left(\forall\, a,\quad f\left(a\right) \in V\right) \Longrightarrow x \in V, \\
\mathord{\text{f.IsIntegralElem}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma isIntegralElem_of_valuationSubring {f : A →+* L} {x} (h : ∀ V : ValuationSubring L,
  (∀ a, f a ∈ V) → x ∈ V) : f.IsIntegralElem x
```

## `IsNoetherNormalization`

> Λ is a Noether normalisation of g: linear forms Λ_0, …, Λ_d, the Λ_j(g) without non-zero
> homogeneous relation, and field-valued solutions v of the homogeneous equations of g
> integral over any algebra image containing Λ(v).

**Definition of the proposition**

For any parameter of type $\iota \to L$ $g$, $\mathord{\text{IsHomogSolution}}\left(k, \mathord{\text{evalForms}}\left(\Lambda, g\right), \mathord{@}X\left(k, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$ holds and (For any type $K$, $R$, parameter of type $R \mathbin{\text{→ₐ}_{k}} K$ $\varphi$, parameter $p$, $v$, assuming $K$ is a field and an instance of $\mathord{\text{Algebra}}\left(k, K\right)$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, R\right)$ is available, if $\mathord{\text{IsHomogSolution}}\left(k, g, v\right)$ holds and $\mathord{\text{evalForms}}\left(\Lambda, v\right)$ equals $\varphi \circ p$, then For any parameter $i$, $\mathord{\text{φ.IsIntegralElem}}\left(v\left(i\right)\right)$ holds).

$$
\begin{gathered}
\forall\, g : \iota \to L, \\
\mathord{\text{IsHomogSolution}}\left(k, \mathord{\text{evalForms}}\left(\Lambda, g\right), \mathord{@}X\left(k, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right) \land \left(\forall\, K, R : \mathord{\text{Type}},\;\left[\mathord{\text{Field}}\left(K\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, K\right)\right],\;\left[\mathord{\text{CommRing}}\left(R\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, R\right)\right],\;\varphi : R \mathbin{\text{→ₐ}_{k}} K,\;p, v,\quad \mathord{\text{IsHomogSolution}}\left(k, g, v\right) \Longrightarrow \mathord{\text{evalForms}}\left(\Lambda, v\right) = \varphi \circ p \Longrightarrow \left(\forall\, i,\quad \mathord{\text{φ.IsIntegralElem}}\left(v\left(i\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
def IsNoetherNormalization (g : ι → L) := IsHomogSolution k (evalForms Λ g) (@X k _ _) ∧
  ∀ {K R : Type} [Field K] [Algebra k K] [CommRing R] [Algebra k R] (φ : R →ₐ[k] K) p v,
  IsHomogSolution k g v → evalForms Λ v = φ ∘ p → ∀ i, φ.IsIntegralElem (v i)
```

## `exists_algHom_comp_eq_of_integral`

**Lemma**

For any parameter of type $\mathord{\text{φ.IsIntegral}}$ $\mathord{\text{hf}}$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(L\right)$ is available and $\mathord{\text{ker}}\left(\varphi\right)$ is less than or equal to $\mathord{\text{ker}}\left(\psi\right)$ (denoted by $h$), There exists parameter $\chi$ such that $\mathord{\text{.comp}}\left(\chi, \varphi\right)$ equals $\psi$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(L\right)\right],\; \mathord{\text{hf}} : \mathord{\text{φ.IsIntegral}},\; h : \mathord{\text{ker}}\left(\varphi\right) \le \mathord{\text{ker}}\left(\psi\right), \\
\exists\, \chi,\quad \mathord{\text{.comp}}\left(\chi, \varphi\right) = \psi
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma exists_algHom_comp_eq_of_integral [IsAlgClosed L] (hf : φ.IsIntegral) (h : ker φ ≤ ker ψ) :
  ∃ χ, .comp χ φ = ψ
```

## `exists_galois_hull`

> Finitely many elements of an algebraically closed field, integral over a noetherian normal domain
> `A` of characteristic zero, lie in a finite `A`-algebra `B` whose ring of invariants is `A`.

**Lemma**

For any parameter of type $\forall\, i,\quad \mathord{\text{IsIntegral}}\left(A, g\left(i\right)\right)$ $I$, assuming an instance of $\mathord{\text{IsDomain}}\left(A\right)$ is available and an instance of $\mathord{\text{IsNoetherianRing}}\left(A\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(A\right)$ is available and an instance of $\mathord{\text{IsIntegrallyClosed}}\left(A\right)$ is available and an instance of $\mathord{\text{IsAlgClosed}}\left(L\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(A, L\right)$ is available and an instance of $\mathord{\text{FaithfulSMul}}\left(A, L\right)$ is available, There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{CommAlgCat}}.\{\text{0}\}\left(A\right)$ $B$, parameter of type $\mathord{\text{Fintype}}\left(\mathord{\text{Gal}}, \frac{B}{A}\right)$ $\mathord{\text{\_}}$, parameter of type $B \mathbin{\text{→ₐ}_{A}} L$ $j$, parameter $x$ such that $\mathord{\text{IsInvariant}}\left(A, B, \mathord{\text{Gal}}, \frac{B}{A}\right)$ holds and ($\mathord{\text{algebraMap}}\left(A, B\right).\mathord{\text{Finite}}$ holds and ($\mathord{\text{Injective}}\left(j\right)$ holds and $j \circ x$ equals $g$)).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(A\right)\right],\; \left[\mathord{\text{IsNoetherianRing}}\left(A\right)\right],\; \left[\mathord{\text{CharZero}}\left(A\right)\right],\; \left[\mathord{\text{IsIntegrallyClosed}}\left(A\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(A, L\right)\right],\; \left[\mathord{\text{FaithfulSMul}}\left(A, L\right)\right],\; I : \forall\, i,\quad \mathord{\text{IsIntegral}}\left(A, g\left(i\right)\right), \\
\exists\, \mathord{\text{ᵉ}},\;B : \mathord{\text{CommAlgCat}}.\{\text{0}\}\left(A\right),\;\mathord{\text{\_}} : \mathord{\text{Fintype}}\left(\mathord{\text{Gal}}, \frac{B}{A}\right),\;j : B \mathbin{\text{→ₐ}_{A}} L,\;x,\quad \mathord{\text{IsInvariant}}\left(A, B, \mathord{\text{Gal}}, \frac{B}{A}\right) \land \mathord{\text{algebraMap}}\left(A, B\right).\mathord{\text{Finite}} \land \mathord{\text{Injective}}\left(j\right) \land j \circ x = g
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma exists_galois_hull [IsDomain A] [IsNoetherianRing A] [CharZero A] [IsIntegrallyClosed A]
    [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] (I : ∀ i, IsIntegral A (g i)) :
    ∃ᵉ (B : CommAlgCat.{0} A) (_ : Fintype Gal(B/A)) (j : B →ₐ[A] L) (x), IsInvariant A B Gal(B/A) ∧
  (algebraMap A B).Finite ∧ Injective j ∧ j ∘ x = g
```

## `exists_isNoetherNormalization`

> Noether normalisation: for a non-zero finite tuple g in a field L over k of characteristic
> 0, there are d and Λ_0, …, Λ_d with Λ_0(g) ≠ 0 satisfying `CutsOutLocus.IsNoetherNormalization` for
> u·g, for every unit u of L.

**Lemma**

assuming $g$ does not equal $0$ (denoted by $h$), There exists parameter $d$, $\Lambda$ such that $\mathord{\text{evalForms}}\left(\Lambda, g, 0\right)$ does not equal $0$ and (For any parameter of type $\mathord{\text{Lˣ}}$ $u$, $\mathord{\text{IsNoetherNormalization}}\left(\left(k := k\right), \left(d := d\right), \Lambda, u \cdot g\right)$ holds).

$$
\begin{gathered}
\forall\, h : g \ne 0, \\
\exists\, d, \Lambda,\quad \mathord{\text{evalForms}}\left(\Lambda, g, 0\right) \ne 0 \land \left(\forall\, u : \mathord{\text{Lˣ}},\quad \mathord{\text{IsNoetherNormalization}}\left(\left(k := k\right), \left(d := d\right), \Lambda, u \cdot g\right)\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma exists_isNoetherNormalization (h : g ≠ 0) : ∃ d Λ, evalForms Λ g 0 ≠ 0 ∧ ∀ u : Lˣ,
  IsNoetherNormalization (k := k) (d := d) Λ (u • g)
```

## `IsNoetherNormalization.exists_galois_closure`

> Galois closure: a Noether normalisation Λ of g yields a finite group G, finite injective f:
> k[X] → B and solutions b_σ of the homogeneous equations of g with Λ(b_σ) = f(X), such that
> geometric points φ, ψ with ψf(X) = uφf(X) have ψ(b_σ) = uφ(b_{τσ}) for some τ.

**Lemma**

For any parameter of type $\mathord{\text{IsNoetherNormalization}}\left(\Lambda, g\right)$ $h$, There exists parameter of type $\mathord{\text{GrpCat}}.\{\text{0}\}$ $G$, parameter of type $\mathord{\text{CommAlgCat}}\left(k\right)$ $B$, parameter of type $\mathord{\text{Fintype}}\left(G\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{MvPolynomial}}\left(\mathord{\text{\_}}, k\right) \mathbin{\text{→ₐ}_{k}} B$ $f$, parameter of type $G \to \mathord{\text{\_}}$ $b$ such that (For any parameter $\sigma$, $\mathord{\text{IsHomogSolution}}\left(k, g, b\left(\sigma\right)\right)$ holds and $\mathord{\text{evalForms}}\left(\Lambda, b\left(\sigma\right)\right)$ equals $f \circ X$) and ($\mathord{\text{f.1.Finite}}$ holds and ($\mathord{\text{Injective}}\left(f\right)$ holds and (For any type $K$, parameter of type $B \mathbin{\text{→ₐ}_{k}} K$ $\varphi$, $\psi$, parameter of type $K$ $u$, assuming $K$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(k, K\right)$ is available, if $u \cdot \varphi \circ f \circ X$ equals $\psi \circ f \circ X$, then There exists parameter $\tau$ such that For any parameter $\sigma$, $\psi \circ b\left(\sigma\right)$ equals $u \cdot \varphi \circ b\left(\tau \cdot \sigma\right)$))).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsNoetherNormalization}}\left(\Lambda, g\right), \\
\exists\, G : \mathord{\text{GrpCat}}.\{\text{0}\},\;B : \mathord{\text{CommAlgCat}}\left(k\right),\;\mathord{\text{\_}} : \mathord{\text{Fintype}}\left(G\right),\;f : \mathord{\text{MvPolynomial}}\left(\mathord{\text{\_}}, k\right) \mathbin{\text{→ₐ}_{k}} B,\;b : G \to \mathord{\text{\_}},\quad \left(\forall\, \sigma,\quad \mathord{\text{IsHomogSolution}}\left(k, g, b\left(\sigma\right)\right) \land \mathord{\text{evalForms}}\left(\Lambda, b\left(\sigma\right)\right) = f \circ X\right) \land \mathord{\text{f.1.Finite}} \land \mathord{\text{Injective}}\left(f\right) \land \left(\forall\, K : \mathord{\text{Type}},\;\left[\mathord{\text{Field}}\left(K\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, K\right)\right],\;\varphi, \psi : B \mathbin{\text{→ₐ}_{k}} K,\;u : K,\quad u \cdot \varphi \circ f \circ X = \psi \circ f \circ X \Longrightarrow \left(\exists\, \tau,\quad \forall\, \sigma,\quad \psi \circ b\left(\sigma\right) = u \cdot \varphi \circ b\left(\tau \cdot \sigma\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma IsNoetherNormalization.exists_galois_closure (h : IsNoetherNormalization Λ g) :
  ∃ (G : GrpCat.{0}) (B : CommAlgCat k) (_ : Fintype G)
  (f : MvPolynomial _ k →ₐ[k] B) (b : G → _), (∀ σ, IsHomogSolution k g (b σ) ∧ evalForms Λ (b σ) =
  f ∘ X) ∧ f.1.Finite ∧ Injective f ∧ ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ
  : B →ₐ[k] K) (u : K), u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ, ∀ σ, ψ ∘ b σ = u • φ ∘ b (τ * σ)
```

## `IsUnimodCoords`

> The vector v in A^ι is a vector of homogeneous coordinates, for L, of the A-point x of Y,
> and some coordinate v_i is a unit.

**Definition of the proposition**

$\mathord{\text{L.IsHomogCoords}}\left(\mathord{\text{x.1.left}}, v\right)$ holds and (There exists parameter $i$ such that $\mathord{\text{IsUnit}}\left(v\left(i\right)\right)$ holds).

$$
\mathord{\text{L.IsHomogCoords}}\left(\mathord{\text{x.1.left}}, v\right) \land \left(\exists\, i,\quad \mathord{\text{IsUnit}}\left(v\left(i\right)\right)\right)
$$

**Lean declaration (line 180)**

```lean
abbrev IsUnimodCoords := L.IsHomogCoords x.1.left v ∧ ∃ i, IsUnit (v i)
```

## `IsUnimodCoords.exists_chart_coords`

**Lemma**

For any parameter of type $\mathord{\text{IsField}}\left(A\right)$ $\mathord{\text{hK}}$, parameter $d$, assuming an instance of $\mathord{\text{IsChartCovered}}\left(d, \mathord{\text{algPointsOf}}\left(k, R, Y\right)\right)$ is available, There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{EtaleChart}}\left(d, \mathord{\text{\_}}\right)$ $c$, parameter $\kappa$, parameter $w$ such that $\mathord{\text{.map}}\left(\kappa, \mathord{\text{c.point}}\right)$ equals $x$ and $\mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{c.point}}, w\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hK}} : \mathord{\text{IsField}}\left(A\right),\; d,\; \left[\mathord{\text{IsChartCovered}}\left(d, \mathord{\text{algPointsOf}}\left(k, R, Y\right)\right)\right], \\
\exists\, \mathord{\text{ᵉ}},\;c : \mathord{\text{EtaleChart}}\left(d, \mathord{\text{\_}}\right),\;\kappa,\;w,\quad \mathord{\text{.map}}\left(\kappa, \mathord{\text{c.point}}\right) = x \land \mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{c.point}}, w\right)
\end{gathered}
$$

**Lean declaration (line 183)**

```lean
lemma IsUnimodCoords.exists_chart_coords (hK :
  IsField A) {d} [IsChartCovered d (algPointsOf k R Y)] : ∃ᵉ (c : EtaleChart d _)
  (κ) (w), .map κ c.point = x ∧ IsUnimodCoords L c.point w
```

## `IsUnimodCoords.exists_unit_smul_eq`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 193)**

```lean
lemma IsUnimodCoords.exists_unit_smul_eq {w} : IsUnimodCoords L x v → IsUnimodCoords L x w → ∃ u :
  Aˣ, u • v = w | ⟨h, i, u⟩, ⟨H, _⟩ => ⟨(
  u.ringInverse.mul ((H i).1.1 ((h i).1.2 u))).unit, by ext; simp; grind [h i, H i]⟩
```

## `IsUnimodCoords.map_unit_smul`

**Lemma**

For any parameter of type $\mathord{\text{IsUnimodCoords}}\left(L, x, v\right)$ $h$, parameter of type $A \longrightarrow B$ $\varphi$, parameter of type $\mathord{\text{Bˣ}}$ $u$, $\mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{x.map}}\left(\varphi\right), u \cdot \varphi \circ v\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnimodCoords}}\left(L, x, v\right),\; \varphi : A \longrightarrow B,\; u : \mathord{\text{Bˣ}}, \\
\mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{x.map}}\left(\varphi\right), u \cdot \varphi \circ v\right)
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma IsUnimodCoords.map_unit_smul (h : IsUnimodCoords L x v) (φ : A ⟶ B) (u : Bˣ) :
  IsUnimodCoords L (x.map φ) (u • φ ∘ v)
```

## `IsUnimodCoords.comp`

**Lemma**

For any parameter of type $\mathord{\text{IsUnimodCoords}}\left(L, x, v\right)$ $h$, parameter of type $A \longrightarrow B$ $\varphi$, $\mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{x.map}}\left(\varphi\right), \varphi \circ v\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnimodCoords}}\left(L, x, v\right),\; \varphi : A \longrightarrow B, \\
\mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{x.map}}\left(\varphi\right), \varphi \circ v\right)
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma IsUnimodCoords.comp (h : IsUnimodCoords L x v) (φ : A ⟶ B) :
  IsUnimodCoords L (x.map φ) (φ ∘ v)
```

## `IsUnimodCoords.ext`

**Lemma**

For any parameter of type $\mathord{\text{IsUnimodCoords}}\left(L, x, v\right)$ $h$, parameter of type $\mathord{\text{IsUnimodCoords}}\left(L, x', v\right)$ $H$, $x$ equals $x'$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnimodCoords}}\left(L, x, v\right),\; H : \mathord{\text{IsUnimodCoords}}\left(L, x', v\right), \\
x = x'
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma IsUnimodCoords.ext (h : IsUnimodCoords L x v) (H : IsUnimodCoords L x' v) : x =
  x'
```

## `IsUnimodCoords.exists_descend_of_injective`

**Lemma**

For any parameter of type $A \longrightarrow \mathord{\text{\_}}$ $\varphi$, parameter of type $\mathord{\text{Injective}}\left(\varphi\right)$ $I$, assuming $g\left(i\right) \cdot \varphi \circ v$ equals $g$ (denoted by $e$), There exists parameter $x$ such that $\mathord{\text{IsUnimodCoords}}\left(L, x, v\right)$ holds and $\xi$ equals $\mathord{\text{x.map}}\left(\varphi\right)$.

$$
\begin{gathered}
\forall\, \varphi : A \longrightarrow \mathord{\text{\_}},\; I : \mathord{\text{Injective}}\left(\varphi\right),\; e : g\left(i\right) \cdot \varphi \circ v = g, \\
\exists\, x,\quad \mathord{\text{IsUnimodCoords}}\left(L, x, v\right) \land \xi = \mathord{\text{x.map}}\left(\varphi\right)
\end{gathered}
$$

**Lean declaration (line 216)**

```lean
lemma IsUnimodCoords.exists_descend_of_injective (φ : A ⟶ _) (I : Injective φ) (e : g i • φ ∘ v =
  g) : ∃ x, IsUnimodCoords L x v ∧ ξ = x.map φ
```

## `IsUnimodCoords.exists_universal_chart`

**Lemma**

For any parameter of type $\mathord{\text{IsHomogSolution}}\left(k, g, v\right)$ $\mathord{\text{hv}}$, assuming $v\left(i\right)$ does not equal $0$ (denoted by $h$), There exists parameter $D$, $y$ such that There exists parameter of type $D \longrightarrow \mathord{\text{of}}\left(k, F\right)$ $j$, parameter of type $D \to \mathord{\text{MvPolynomial}}\left(\iota, k\right)$ $G$ such that ($\mathord{\text{Injective}}\left(j\right)$ holds and $\xi$ equals $\mathord{\text{.map}}\left(j, y\right)$) and (For any parameter $C$, $w$, if $\mathord{\text{IsHomogSolution}}\left(k, g, w\right)$ holds and $\mathord{\text{IsUnit}}\left(w\left(i\right)\right)$ holds, then There exists parameter of type $D \longrightarrow C$ $\varphi$ such that (For any parameter $d$, $\mathord{\text{Associated}}\left(\mathord{\text{aeval}}\left(w, G\left(d\right)\right), \varphi\left(d\right)\right)$ holds) and $\mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{y.map}}\left(\varphi\right), w\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{hv}} : \mathord{\text{IsHomogSolution}}\left(k, g, v\right),\; h : v\left(i\right) \ne 0, \\
\exists\, D, y,\quad \exists\, j : D \longrightarrow \mathord{\text{of}}\left(k, F\right),\;G : D \to \mathord{\text{MvPolynomial}}\left(\iota, k\right),\quad \left(\mathord{\text{Injective}}\left(j\right) \land \xi = \mathord{\text{.map}}\left(j, y\right)\right) \land \left(\forall\, C, w,\quad \mathord{\text{IsHomogSolution}}\left(k, g, w\right) \Longrightarrow \mathord{\text{IsUnit}}\left(w\left(i\right)\right) \Longrightarrow \left(\exists\, \varphi : D \longrightarrow C,\quad \left(\forall\, d,\quad \mathord{\text{Associated}}\left(\mathord{\text{aeval}}\left(w, G\left(d\right)\right), \varphi\left(d\right)\right)\right) \land \mathord{\text{IsUnimodCoords}}\left(L, \mathord{\text{y.map}}\left(\varphi\right), w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 228)**

```lean
lemma IsUnimodCoords.exists_universal_chart (hv : IsHomogSolution k g v) (h : v i ≠ 0) : ∃ D y,
  ∃ (j : D ⟶ of k F) (G : D → MvPolynomial ι k), (Injective j ∧ ξ = .map j y) ∧ ∀ {C w},
  IsHomogSolution k g w → IsUnit (w i) → ∃ φ :
  D ⟶ C, (∀ d, Associated (aeval w (G d)) (φ d)) ∧ IsUnimodCoords L (y.map φ) w
```

## `IsUnimodCoords.exists_function_const`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \longrightarrow \mathord{\text{affineSpace}}\left(k, 1\right)$ $f$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available, There exists parameter $c$ such that For any parameter $A$, parameter $x$, $v$, assuming an instance of $\mathord{\text{Nontrivial}}\left(\mathord{\text{A.1}}\right)$ is available, if $\mathord{\text{IsUnimodCoords}}\left(L, x, v\right)$ holds and $\mathord{\text{IsHomogSolution}}\left(k, g, v\right)$ holds, then $f\left(A, x\right).1\left(0\right)$ equals $\mathord{\text{algebraMap}}\left(k, A, c\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; f : \mathord{\text{\_}} \longrightarrow \mathord{\text{affineSpace}}\left(k, 1\right), \\
\exists\, c,\quad \forall\, A,\;\left[\mathord{\text{Nontrivial}}\left(\mathord{\text{A.1}}\right)\right],\;x, v,\quad \mathord{\text{IsUnimodCoords}}\left(L, x, v\right) \Longrightarrow \mathord{\text{IsHomogSolution}}\left(k, g, v\right) \Longrightarrow f\left(A, x\right).1\left(0\right) = \mathord{\text{algebraMap}}\left(k, A, c\right)
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
lemma IsUnimodCoords.exists_function_const [IsAlgClosed k] (f : _ ⟶ affineSpace k 1) : ∃ c,
  ∀ {A} [Nontrivial A.1] {x v}, IsUnimodCoords L x v → IsHomogSolution k g v → (f A x).1 0 =
  algebraMap k A c
```

## `IsUnimodCoords.exists_mem_open_of_isUnit`

**Lemma**

For any parameter $V$, parameter of type $\mathord{\text{IsOpenSub}}\left(V\right)$ $\mathord{\text{hV}}$, assuming $\xi$ belongs to $V\left(\mathord{\text{\_}}\right)$ (denoted by $\mathord{\text{hx}}$), There exists parameter $b$ such that $\mathord{\text{aeval}}\left(\left(R := k\right), g, b\right)$ does not equal $0$ and (For any parameter $C$, $w$, if $\mathord{\text{IsHomogSolution}}\left(k, g, w\right)$ holds and $\mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(w, b\right)\right)$ holds, then There exists parameter $z$ such that $z$ belongs to $V\left(C\right)$ and $\mathord{\text{IsUnimodCoords}}\left(L, z, w\right)$ holds).

$$
\begin{gathered}
\forall\, V,\; \mathord{\text{hV}} : \mathord{\text{IsOpenSub}}\left(V\right),\; \mathord{\text{hx}} : \xi \in V\left(\mathord{\text{\_}}\right), \\
\exists\, b,\quad \mathord{\text{aeval}}\left(\left(R := k\right), g, b\right) \ne 0 \land \left(\forall\, C, w,\quad \mathord{\text{IsHomogSolution}}\left(k, g, w\right) \Longrightarrow \mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(w, b\right)\right) \Longrightarrow \left(\exists\, z,\quad z \in V\left(C\right) \land \mathord{\text{IsUnimodCoords}}\left(L, z, w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 257)**

```lean
lemma IsUnimodCoords.exists_mem_open_of_isUnit {V} (hV : IsOpenSub V) (hx : ξ ∈ V _) : ∃ b,
  aeval (R := k) g b ≠ 0 ∧ ∀ {C w}, IsHomogSolution k g w → IsUnit (aeval w b) → ∃ z ∈ V C,
  IsUnimodCoords L z w
```

## Lean context

```lean
open Fin MvPolynomial Finset Function Finite IsScalarTower FaithfulSMul Algebra Ideal RingHom

namespace CutsOutLocus

variable {k L ι A B C : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A] {u : A}
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] {g : ι → B} {v : ι → A} {d} (Λ : Fin (d
  + 1) → homogeneousSubmodule ι k 1) {F : MvPolynomial ι k} (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L)

variable (k g v) in def IsHomogSolution := ∀ ⦃n F⦄, @IsHomogeneous _ k _ F n → F.aeval g = 0 →
  F.aeval v = 0

attribute [local instance 10] FractionRing.liftAlgebra ker_isPrime

variable {Λ} {g : ι → L} [CharZero k] [Finite ι]

open IsIntegralClosure FiniteGaloisIntermediateField in

end CutsOutLocus

open CategoryTheory AlgebraicGeometry CutsOutLocus CommAlgCat ProjSpace Over Category

variable {k ι F} [Field k] {R} [Algebra R.1 k] {Y : Over (Spec R)} [Finite ι] (L : LineBundle _ ι)
  {A B : CommAlg k} (x x' : PointsIn Y A) (v : ι → A) [Field F] [Algebra k F] [hL :
  Fact (L.IsProjEmbedding Y.hom)]

omit [Finite ι] in

variable {L x x' v} {ξ : PointsIn Y (of k F)} {g i} (hξ : IsUnimodCoords L ξ g)

omit [Finite ι] [Fact (L.IsProjEmbedding Y.hom)] in

section

omit [Finite ι]

end

include hξ
```
