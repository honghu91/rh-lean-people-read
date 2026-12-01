# Mathematical notes on `Jumps.lean`

Source file `src/Lib/PadicHodge/Crystalline/Jumps.lean`

Declarations identified: 24.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
> (known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> This file: Diagonal Galois action on B tensor T written in matrix coordinates. Crystalline cocycles:
> functoriality, coboundaries, cocycle rule, saturation. Hodge–Tate weights under base change, twists,
> duals, subobjects, restriction of scalars.

## `repMatrix`

> The monoid homomorphism sending g in Γ to the matrix over Z_p of ρ(g) in a given finite
> Z_p-basis e of T.

**Definition**

define $\mathord{\text{repMatrix}}$ as $\mathord{\text{LinearMap.toMatrixAlgEquiv}}\left(e\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{overZp}}\left(\rho\right)\right)$.

$$
\mathord{\text{repMatrix}} = \mathord{\text{LinearMap.toMatrixAlgEquiv}}\left(e\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{overZp}}\left(\rho\right)\right)
$$

**Lean declaration (line 21)**

```lean
def repMatrix := (LinearMap.toMatrixAlgEquiv e).toMonoidHom.comp (overZp ρ)
```

## `coordAction`

> The action of Γ on B⊗T in the coordinates of the Z_p-basis e of T: on B^ι, g applies j(g)
> coordinatewise, then the matrix of ρ(g).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 25)**

```lean
def coordAction : Representation ℤ_[p] Γ (ι → B) := ⟨⟨fun g ↦
  ((repMatrix ρ e g).map (algebraMap _ B)).mulVecLin ∘ₗ actionRep _ _ toGp g, by aesop⟩, by
  simp [LinearMap.ext_iff, mul_smul, Matrix.mulVec_eq_sum, Finset.smul_sum]⟩
```

## `equivFun_tensorAction`

> For a Z_p-algebra B with G_p-action and a finite Z_p-basis e of T, the map b⊗x ↦ j(g)b⊗ρ(g)x
> on B⊗T becomes, in the coordinates given by e, the action `coordAction` for the matrices
> `repMatrix` of ρ in e.

**Lemma**

For any parameter $g$, $y$, $\mathord{\text{e.baseChange}}\left(B\right).\mathord{\text{equivFun}}\left(\mathord{\text{tensorAction}}\left(B, \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), y\right)\right)$ equals $\mathord{\text{coordAction}}\left(\rho, e, g, \mathord{\text{e.baseChange}}\left(B\right).\mathord{\text{equivFun}}\left(y\right)\right)$.

$$
\begin{gathered}
\forall\, g, y, \\
\mathord{\text{e.baseChange}}\left(B\right).\mathord{\text{equivFun}}\left(\mathord{\text{tensorAction}}\left(B, \mathord{\text{toGp}}\left(g\right), \rho\left(g\right), y\right)\right) = \mathord{\text{coordAction}}\left(\rho, e, g, \mathord{\text{e.baseChange}}\left(B\right).\mathord{\text{equivFun}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma equivFun_tensorAction g y : (e.baseChange B).equivFun (tensorAction B (toGp g) (ρ g) y) =
  coordAction ρ e g ((e.baseChange B).equivFun y)
```

## `crysCocycles.map`

**Lemma**

For any parameter of type $T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}}$ $f$, assuming $c$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$ (denoted by $h$) and For any parameter $g$, $x$, $f\left(\rho\left(g, x\right)\right)$ equals $\sigma\left(g, f\left(x\right)\right)$ (denoted by $e$), $f \circ c$ belongs to $\mathord{\text{crysCocycles}}\left(\sigma\right)$.

$$
\begin{gathered}
\forall\, h : c \in \mathord{\text{crysCocycles}}\left(\rho\right),\; f : T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}},\; e : \forall\, g, x,\quad f\left(\rho\left(g, x\right)\right) = \sigma\left(g, f\left(x\right)\right), \\
f \circ c \in \mathord{\text{crysCocycles}}\left(\sigma\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma crysCocycles.map (h : c ∈ crysCocycles ρ) (f : T →ₗ[ℤ_[p]] _) (e : ∀ g x, f (ρ g x) =
  σ g (f x)) : f ∘ c ∈ crysCocycles σ
```

## `crysCocycles.coboundary_mem`

> Coboundaries are crystalline: for every x in T, the map g ↦ gx − x lies in Z_f(T).

**Lemma**

For any parameter $x$, $\left(\rho\left(\mathord{\cdot}, x\right) - x\right)$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$.

$$
\begin{gathered}
\forall\, x, \\
\left(\rho\left(\mathord{\cdot}, x\right) - x\right) \in \mathord{\text{crysCocycles}}\left(\rho\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma crysCocycles.coboundary_mem x : (ρ · x - x) ∈ crysCocycles ρ
```

## `crysCocycles.apply_mul`

> If T is free over Z_p, every c in Z_f(T) is a cocycle: c(gh) = c(g) + g·c(h) for all g, h.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 52)**

```lean
lemma crysCocycles.apply_mul [Module.Free ℤ_[p] T] : c ∈ crysCocycles ρ → ∀ g h, c (g * h) = c g + ρ
  g (c h) | ⟨_, e⟩, _, _ => Module.Flat.tensorProduct_mk_injective ℤ_[p] _ Bcris (by simp [e,
  TensorProduct.tmul_add, ← tensorAction_tensorAction, ← sub_eq_iff_eq_add', ← map_sub]; simp [↓← e,
  tensorAction])
```

## `crysCocycles.of_smul`

> Saturation of Z_f(T): if a is a non-zero element of Z_p and a·c lies in Z_f(T), then c lies
> in Z_f(T).

**Lemma**

For any parameter of type $\mathord{\text{ℤ\_}}\left[p\right]$ $a$, assuming $a$ does not equal $0$ (denoted by $\mathord{\text{ha}}$), if $a \cdot c$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$, then $c$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{ℤ\_}}\left[p\right],\; \mathord{\text{ha}} : a \ne 0, \\
a \cdot c \in \mathord{\text{crysCocycles}}\left(\rho\right)\;\Longrightarrow \\
c \in \mathord{\text{crysCocycles}}\left(\rho\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma crysCocycles.of_smul {a : ℤ_[p]} (ha : a ≠ 0) : a • c ∈ crysCocycles ρ → c ∈ crysCocycles ρ
```

## `hodgeTateMaps.pull`

> For a φ-semilinear map i: T' → T equivariant near 1, the Q̄_p-linear map f ↦ f∘i between the
> spaces `hodgeTateMaps` for u, of T at γ and T' at γ' = γ∘φ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 77)**

```lean
def hodgeTateMaps.pull [RingHomCompTriple φ (toRingHom γ) γ'] (i : _ →ₛₗ[φ] T) (hi : ∀ᶠ g in nearOne
  Γ, ∀ x, i (σ g x) = ρ g (i x)) : hodgeTateMaps ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps σ γ' u :=
  ⟨⟨fun f ↦ ⟨f.1 ∘ₛₗ i, (i · |> f.2 |>.mp (hi.mp (by simp_all)))⟩, by tauto⟩, by tauto⟩
```

## `jump_baseChange`

> Extension of scalars: if f: T → T' is semilinear along φ: R → R', maps a basis to a basis
> and is equivariant near 1, R' algebraic over Z_p, then the jump u has the same multiplicity
> for T' at γ' as for T at γ'∘φ.

**Lemma**

For any parameter $\varphi$, parameter of type $T \mathbin{\text{→ₛₗ}_{\mathord{\text{toRingHom}}\left(\varphi\right)}} \mathord{\text{\_}}$ $f$, parameter of type $\mathord{\text{Basis}}\left(\iota, R, T\right)$ $b$, parameter of type $\mathord{\text{Basis}}\left(\iota, R', T'\right)$ $b'$, assuming For any parameter $i$, $f\left(b\left(i\right)\right)$ equals $b'\left(i\right)$ (denoted by $\mathord{\text{hb}}$) and For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, For any parameter $x$, $f\left(\rho\left(g, x\right)\right)$ equals $\sigma\left(g, f\left(x\right)\right)$ (denoted by $\mathord{\text{hf}}$) and an instance of $\mathord{\text{Algebra.IsAlgebraic}}\left(\mathord{\text{ℤ\_}}\left[p\right], R'\right)$ is available, $\mathord{\text{jump}}\left(\sigma, \mathord{\text{γ'}}, u\right)$ equals $\mathord{\text{jump}}\left(\rho, \mathord{\text{γ'.comp}}\left(\varphi\right), u\right)$.

$$
\begin{gathered}
\forall\, \varphi,\; f : T \mathbin{\text{→ₛₗ}_{\mathord{\text{toRingHom}}\left(\varphi\right)}} \mathord{\text{\_}},\; b : \mathord{\text{Basis}}\left(\iota, R, T\right),\; b' : \mathord{\text{Basis}}\left(\iota, R', T'\right),\; \mathord{\text{hb}} : \forall\, i,\quad f\left(b\left(i\right)\right) = b'\left(i\right),\; \mathord{\text{hf}} : \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma,\quad \forall\, x,\quad f\left(\rho\left(g, x\right)\right) = \sigma\left(g, f\left(x\right)\right),\; \left[\mathord{\text{Algebra.IsAlgebraic}}\left(\mathord{\text{ℤ\_}}\left[p\right], R'\right)\right], \\
\mathord{\text{jump}}\left(\sigma, \mathord{\text{γ'}}, u\right) = \mathord{\text{jump}}\left(\rho, \mathord{\text{γ'.comp}}\left(\varphi\right), u\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma jump_baseChange {φ} (f : T →ₛₗ[toRingHom φ] _) (b : Basis ι R T) (b' : Basis ι R' T') (hb :
  ∀ i, f (b i) = b' i) (hf : ∀ᶠ g in nearOne Γ, ∀ x, f (ρ g x) =
  σ g (f x)) [Algebra.IsAlgebraic ℤ_[p] R'] : jump σ γ' u = jump ρ (γ'.comp φ) u
```

## `jump_twist_of_period`

> If ρ'(g) = a(g)ρ(g) with scalars a(g) in R, and some nonzero y in C_p has γ(a(g))y =
> χ(g)^(−v)·g y near 1, then the multiplicity of the jump u+v of ρ' at γ equals that of u for
> ρ.

**Lemma**

For any parameter of type $\Gamma \to R$ $a$, parameter $v$, $y$, assuming $y$ does not equal $0$ (denoted by $\mathord{\text{hy}}$) and For any parameter $\mathord{\text{ᶠ}}$, $g$, $\mathord{\text{in}}$, $\mathord{\text{nearOne}}$, $\Gamma$, $\gamma\left(a\left(g\right)\right) \cdot y$ equals $\left(\chi\left(g\right)^{-v}\right).1 \cdot \mathord{\text{toGp}}\left(g\right) \cdot y$ (denoted by $h$) and For any parameter $g$, $x$, $\mathord{\text{ρ'}}\left(g, x\right)$ equals $a\left(g\right) \cdot \rho\left(g, x\right)$ (denoted by $e$), $\mathord{\text{jump}}\left(\mathord{\text{ρ'}}, \gamma, u + v\right)$ equals $\mathord{\text{jump}}\left(\rho, \gamma, u\right)$.

$$
\begin{gathered}
\forall\, a : \Gamma \to R,\; v, y,\; \mathord{\text{hy}} : y \ne 0,\; h : \forall\, \mathord{\text{ᶠ}}, g, \mathord{\text{in}}, \mathord{\text{nearOne}}, \Gamma,\quad \gamma\left(a\left(g\right)\right) \cdot y = \left(\chi\left(g\right)^{-v}\right).1 \cdot \mathord{\text{toGp}}\left(g\right) \cdot y,\; e : \forall\, g, x,\quad \mathord{\text{ρ'}}\left(g, x\right) = a\left(g\right) \cdot \rho\left(g, x\right), \\
\mathord{\text{jump}}\left(\mathord{\text{ρ'}}, \gamma, u + v\right) = \mathord{\text{jump}}\left(\rho, \gamma, u\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma jump_twist_of_period (a : Γ → R) {v y} (hy : y ≠ 0) (h : ∀ᶠ g in nearOne Γ, γ (a g) * y =
  (χ g ^ (-v)).1 • toGp g • y) (e : ∀ g x, ρ' g x = a g • ρ g x) : jump ρ' γ (u + v) = jump ρ γ u
```

## `jump_eq_zero_iff`

**Lemma**

$\mathord{\text{jump}}\left(\rho, \gamma, u\right)$ equals $0$ if and only if (For any parameter $f$, if $f$ belongs to $\mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right)$, then $f$ equals $0$).

$$
\mathord{\text{jump}}\left(\rho, \gamma, u\right) = 0 \iff \left(\forall\, f,\quad f \in \mathord{\text{hodgeTateMaps}}\left(\rho, \gamma, u\right) \Longrightarrow f = 0\right)
$$

**Lean declaration (line 104)**

```lean
lemma jump_eq_zero_iff : jump ρ γ u = 0 ↔ ∀ f ∈ hodgeTateMaps ρ γ u, f = 0
```

## `exists_jump_bound`

> For j with open image and T finitely generated over R, there is a natural number a such that
> every jump k of T at γ (nonzero multiplicity) satisfies −a ≤ k ≤ a.

**Lemma**

There exists natural number $a$ such that For any parameter $k$, if $\mathord{\text{jump}}\left(\rho, \gamma, k\right)$ does not equal $0$, then $-a$ is less than or equal to $k$ and $k$ is less than or equal to $a$.

$$
\exists\, a\in \mathbb{N},\quad \forall\, k,\quad \mathord{\text{jump}}\left(\rho, \gamma, k\right) \ne 0 \Longrightarrow -a \le k \land k \le a
$$

**Lean declaration (line 109)**

```lean
lemma exists_jump_bound : ∃ a : ℕ, ∀ k, jump ρ γ k ≠ 0 → -a ≤ k ∧ k ≤ a
```

## `jump_eq_of_pairing`

> For R algebraic over Z_p, j with open image, T finite free potentially crystalline, and b:
> T' → Hom_R(T,R) bijective with b(gx,gy) = χ(g)^c b(x,y), the jump −u−c of T' at γ has the
> multiplicity of the jump u of T.

**Lemma**

For any parameter $\sigma$, parameter of type $\mathord{\text{IsPotCrys}}\left(\rho\right)$ $h$, parameter of type $T' \mathbin{\text{≃ₗ}_{R}} T \mathbin{\text{→ₗ}_{R}} R$ $b$, parameter $c$, assuming an instance of $\mathord{\text{Module}}\left(R, T'\right)$ is available and For any parameter $g$, $x$, $y$, $b\left(\sigma\left(g, x\right), \rho\left(g, y\right)\right)$ equals $\left(\chi\left(g\right)^{c}\right).1 \cdot b\left(x, y\right)$ (denoted by $e$), $\mathord{\text{jump}}\left(\sigma, \gamma, u\right)$ equals $\mathord{\text{jump}}\left(\rho, \gamma, -u - c\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module}}\left(R, T'\right)\right],\; \sigma,\; h : \mathord{\text{IsPotCrys}}\left(\rho\right),\; b : T' \mathbin{\text{≃ₗ}_{R}} T \mathbin{\text{→ₗ}_{R}} R,\; c,\; e : \forall\, g, x, y,\quad b\left(\sigma\left(g, x\right), \rho\left(g, y\right)\right) = \left(\chi\left(g\right)^{c}\right).1 \cdot b\left(x, y\right), \\
\mathord{\text{jump}}\left(\sigma, \gamma, u\right) = \mathord{\text{jump}}\left(\rho, \gamma, -u - c\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma jump_eq_of_pairing [Module R T'] {σ} (h : IsPotCrys ρ) (b : T' ≃ₗ[R] T →ₗ[R] R) c (e :
  ∀ g x y, b (σ g x) (ρ g y) = (χ g ^ c).1 • b x y) : jump σ γ u = jump ρ γ (-u - c)
```

## `hasJumps_of_cyclotomicGp_zpow`

> For R algebraic over Z_p, j with open image and T finite free over R: if Γ acts on T through
> χ^c, the jumps at γ are −c, repeated rank T times.

**Lemma**

For any parameter $c$, assuming For any parameter $g$, $x$, $\rho\left(g, x\right)$ equals $\left(\chi\left(g\right)^{c}\right).1 \cdot x$ (denoted by $h$), $\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{.replicate}}\left(\mathord{\text{finrank}}\left(R, T\right), -c\right)\right)$ holds.

$$
\begin{gathered}
\forall\, c,\; h : \forall\, g, x,\quad \rho\left(g, x\right) = \left(\chi\left(g\right)^{c}\right).1 \cdot x, \\
\mathord{\text{HasJumps}}\left(\rho, \gamma, \mathord{\text{.replicate}}\left(\mathord{\text{finrank}}\left(R, T\right), -c\right)\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma hasJumps_of_cyclotomicGp_zpow c (h : ∀ g x, ρ g x = (χ g ^ c).1 • x) :
  HasJumps ρ γ (.replicate (finrank R T) (-c))
```

## `jump_twist_cyclotomicGp`

> If ρ' is the twist of ρ by χ^c on T, then the multiplicity of the jump u−c of ρ' at γ equals
> that of the jump u of ρ.

**Lemma**

For any parameter $c$, assuming For any parameter $g$, $x$, $\mathord{\text{ρ'}}\left(g, x\right)$ equals $\left(\chi\left(g\right)^{c}\right).1 \cdot \rho\left(g, x\right)$ (denoted by $e$), $\mathord{\text{jump}}\left(\mathord{\text{ρ'}}, \gamma, u - c\right)$ equals $\mathord{\text{jump}}\left(\rho, \gamma, u\right)$.

$$
\begin{gathered}
\forall\, c,\; e : \forall\, g, x,\quad \mathord{\text{ρ'}}\left(g, x\right) = \left(\chi\left(g\right)^{c}\right).1 \cdot \rho\left(g, x\right), \\
\mathord{\text{jump}}\left(\mathord{\text{ρ'}}, \gamma, u - c\right) = \mathord{\text{jump}}\left(\rho, \gamma, u\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma jump_twist_cyclotomicGp c (e : ∀ g x, ρ' g x = (χ g ^ c).1 • ρ g x) : jump ρ' γ (u - c)
    = jump ρ γ u
```

## `top_le_span_pullback`

**Lemma**

For any parameter $m$, parameter of type $\forall\, i,\quad \mathord{\text{Basis}}\left(\mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}} \mathbin{\text{→ₛₗ}_{\mathord{\text{toRingHom}}\left(\delta\left(i\right)\right)}} \mathord{\text{ℂ\_}}\left[p\right]\right)$ $b$, $\top$ is less than or equal to $\mathord{\text{span}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{.range}}\left(y : \mathord{\text{Sigma}}\left(m\right) \mapsto b\left(\mathord{\text{\_}}, \mathord{\text{y.2}}\right) \circ \mathord{\text{ₛₗ}}\left(f, \mathord{\text{\_}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, m,\; b : \forall\, i,\quad \mathord{\text{Basis}}\left(\mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{\_}} \mathbin{\text{→ₛₗ}_{\mathord{\text{toRingHom}}\left(\delta\left(i\right)\right)}} \mathord{\text{ℂ\_}}\left[p\right]\right), \\
\top \le \mathord{\text{span}}\left(\mathord{\text{ℂ\_}}\left[p\right], \mathord{\text{.range}}\left(y : \mathord{\text{Sigma}}\left(m\right) \mapsto b\left(\mathord{\text{\_}}, \mathord{\text{y.2}}\right) \circ \mathord{\text{ₛₗ}}\left(f, \mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma top_le_span_pullback {m} (b : ∀ i, Basis _ ℂ_[p] (_ →ₛₗ[toRingHom (δ i)] ℂ_[p])) : ⊤ ≤
  span ℂ_[p] (.range fun y : Sigma m ↦ b _ y.2 ∘ₛₗ f _)
```

## `exists_jump_of_linearIndependent`

> Let j(Γ) be open, R a domain algebraic over Z_p, S_i finite free potentially crystalline
> over R, γ_i∘φ = γ', f_i: T' → S_i φ-semilinear, equivariant near 1, with the vectors
> (γ_i(l(f_i e_a)))_{i,l} ℂ_p-independent, e a finite basis of T', l in the dual of S_i. Every
> jump of T' at γ' is a jump of some S_i at γ_i.

**Lemma**

if $\mathord{\text{jump}}\left(\sigma, \mathord{\text{γ'}}, u\right)$ does not equal $0$, then There exists parameter $i$ such that $\mathord{\text{jump}}\left(\tau\left(i\right), \delta\left(i\right), u\right)$ does not equal $0$.

$$
\begin{gathered}
\mathord{\text{jump}}\left(\sigma, \mathord{\text{γ'}}, u\right) \ne 0\;\Longrightarrow \\
\exists\, i,\quad \mathord{\text{jump}}\left(\tau\left(i\right), \delta\left(i\right), u\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
lemma exists_jump_of_linearIndependent : jump σ γ' u ≠ 0 → ∃ i, jump (τ i) (δ i) u ≠ 0
```

## `exists_jump_of_jointly_injective`

> Let R be a domain algebraic over Z_p, j of open image, and T finite free with jointly
> injective equivariant R-linear maps to finitely many finite free potentially crystalline
> S_i. Then every jump of T at γ is a jump of some S_i at γ.

**Lemma**

For any parameter of type $\forall\, \mathord{\text{\_}},\quad T \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}}$ $f$, assuming $\iota$ is a finite type and For any parameter $i$, $g$, $x$, $f\left(i, \rho\left(g, x\right)\right)$ equals $\tau\left(i, g, f\left(i, x\right)\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $x$, if (For any parameter $i$, $f\left(i, x\right)$ equals $0$), then $x$ equals $0$ (denoted by $\mathord{\text{hi}}$), if $\mathord{\text{jump}}\left(\rho, \gamma, u\right)$ does not equal $0$, then There exists parameter $i$ such that $\mathord{\text{jump}}\left(\tau\left(i\right), \gamma, u\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; f : \forall\, \mathord{\text{\_}},\quad T \mathbin{\text{→ₗ}_{R}} \mathord{\text{\_}},\; \mathord{\text{hf}} : \forall\, i, g, x,\quad f\left(i, \rho\left(g, x\right)\right) = \tau\left(i, g, f\left(i, x\right)\right),\; \mathord{\text{hi}} : \forall\, x,\quad \left(\forall\, i,\quad f\left(i, x\right) = 0\right) \Longrightarrow x = 0, \\
\mathord{\text{jump}}\left(\rho, \gamma, u\right) \ne 0\;\Longrightarrow \\
\exists\, i,\quad \mathord{\text{jump}}\left(\tau\left(i\right), \gamma, u\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma exists_jump_of_jointly_injective [Fintype ι] (f : ∀ _, T →ₗ[R] _) (hf : ∀ i g x, f i (ρ g x) =
  τ i g (f i x)) (hi : ∀ x, (∀ i, f i x = 0) → x = 0) : jump ρ γ u ≠ 0 → ∃ i, jump (τ i) γ u ≠ 0
```

## `linearIndependent_emb_coords`

> Let R ⊃ Z_p be an algebraic domain, S_i finite free over R, f_i: T' → S_i jointly injective
> Z_p-linear, (e_a) a finite Z_p-basis of T'. The vectors v_a = (γ(l-th coordinate of f_i
> e_a))_{i,γ,l}, γ: R → C_p over Z_p, are C_p-linearly independent.

This declaration is shown in the original Lean. Unsupported symbol :.

**Lean declaration (line 185)**

```lean
lemma linearIndependent_emb_coords (hi : ∀ x, (∀ i, f i x = 0) → x = 0) :
  LinearIndependent ℂ_[p] fun a (l : Σ i : ι ×
  (R →ₐ[ℤ_[p]] ℂ_[p]), Fin (finrank R (S i.1))) ↦ l.1.2 ((finBasis ..).coord l.2 (f _ (e a))) := by
  refine linearIndependent_iff'.2 (bot_unique (le_of_hodgeTate_stable le_top 0 _ _ ?_ ?_)) <;> intro
    a h g
  ext; simpa [smul_sum] using congr(g • $h ⟨(_, (MulSemiringAction.toAlgHom _ _ g⁻¹).comp _), _⟩)
  intro n _ _ t
  choose b e' using ((InfiniteGalois.mem_bot_iff_fixed _).2 <| t ·); cases funext e'
  let c a : ℤ_[p] := ⟨_, by simpa using n a⟩
  let γ : R →ₐ[ℤ_[p]] ℂ_[p] := IsAlgClosed.lift; algebraize [γ.1]
  simpa [c] using (congr($(linearIndependent_iff.1 e.linearIndependent c (hi _ fun _ ↦ (finBasis
    ..).forall_coord_eq_zero_iff.1 fun _ ↦ (faithfulSMul_tower_top ℤ_[p] ..).algebraMap_injective _
    _ (by simpa [smul_def'] using! congrFun g ⟨(_, _), _⟩ : γ _ = γ _)) ·).1))
```

## `asSemilinear`

> For Z_p-linear maps f_i: T' → S_i and a pair (i, γ), the map f_i regarded as semilinear
> along the structure map Z_p → R; it does not depend on γ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 201)**

```lean
def asSemilinear (i : ι × κ) : T' →ₛₗ[algebraMap ℤ_[p] R] S i.1 := ⟨f i.1, by simp⟩
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{RingHomCompTriple}}\left(\mathord{\text{algebraMap}}\,\ldots, \mathord{\text{toRingHom}}\left(\gamma\right), \mathord{\text{toRingHom}}\left(\mathord{\text{ofId}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)$.

$$
\mathord{\text{RingHomCompTriple}}\left(\mathord{\text{algebraMap}}\,\ldots, \mathord{\text{toRingHom}}\left(\gamma\right), \mathord{\text{toRingHom}}\left(\mathord{\text{ofId}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 203)**

```lean
instance : RingHomCompTriple (algebraMap ..) (toRingHom γ) (toRingHom (ofId ℤ_[p] _))
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(R \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right]\right)$.

$$
\mathord{\text{Fintype}}\left(R \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 207)**

```lean
instance : Fintype (R →ₐ[ℤ_[p]] ℂ_[p])
```

## `card_algHom_eq_finrank`

**Lemma**

$\mathord{\text{card}}\left(R \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right]\right)$ equals $\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], R\right)$.

$$
\mathord{\text{card}}\left(R \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{ℂ\_}}\left[p\right]\right) = \mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], R\right)
$$

**Lean declaration (line 209)**

```lean
@[simp] lemma card_algHom_eq_finrank : card (R →ₐ[ℤ_[p]] ℂ_[p]) = finrank ℤ_[p] R
```

## `IsPotCrys.sum_jump_eq_jump_overZp`

> For j of open image, R a domain finite free over Z_p, T finite free over R and potentially
> crystalline: jump multiplicities over Z_p are Σ_γ jump_γ(u), and weight-u maps f with f(ζt)
> = w f(t) span a C_p-space of dimension at most Σ_{γ(ζ)=w} jump_γ(u).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 218)**

```lean
lemma IsPotCrys.sum_jump_eq_jump_overZp (h : IsPotCrys ρ) : (∀ u, ∑ γ, jump ρ γ u =
  jump (overZp ρ) (ofId ..) u) ∧ ∀ ζ w u F, (∀ f ∈ F, f ∈ hodgeTateMaps (overZp ρ) (ofId ..) u ∧
  ∀ t, f (ζ • t) = w * f t) → finrank ℂ_[p] (span ℂ_[p] F) ≤ ∑ γ with γ ζ = w, jump ρ γ u := by
  let e := (finBasis ℤ_[p] R).smulTower (finBasis _ T); let := of_basis e
  choose _ k _ J b hb _ using h.exists_isHodgeTateFrame (finBasis ..); let B :=
    basisOfTopLeSpanOfCardEqFinrank _
    (top_le_span_pullback e (asSemilinear ![.id]) (linearIndependent_emb_coords (R :=
    R) ![_] e (by simp)) (b ·.2)) (by simp [(evalOnBasis e).finrank_eq])
  have M y :
    B y ∈ hodgeTateMaps (overZp ρ) _ (k y.1.2 y.2) := by simpa [B, asSemilinear] using! hb _ _
  use ?_, fun ζ w u _ H ↦ ((finrank_span_le_card (B '' {y | _ ∧ _})).trans' (finrank_mono (span_le.2
    fun f m ↦ B.mem_span_image.2 fun y hy ↦ ⟨by simpa [mul_comm w, by simpa using hy] using
    (B.ext_elem_iff.1 (ext fun t ↦ by simpa [B, asSemilinear, *] using congr($(B.sum_repr f) (ζ •
    t)) : ∑ z, B.1 f z • z.1.2 ζ • B z = w • f) y), B.mem_span_image.1 ((span_subset_span ..)
    (mem_span_same_weight M (H f m).1 (by simp))) hy⟩))).trans ?_ <;> simp [J _ _, B.injective,
    card_image_of_injective, ↓Multiset.count_map, ← filter_val, eq_comm, hasJumps_of_basis M _,
    card_filter, sum_prod_type, Fintype.sum_sigma, sum_filter, ite_and, -sum_boole]
```

## Lean context

```lean
noncomputable section

attribute [-simp] smul_assoc

variable {p : ℕ} [ThePrime p] {Γ ι B R T : Type _} [Group Γ] [Fintype ι] [OverGp Γ p] [CommRing B]
  [Algebra ℤ_[p] B] [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] [CommRing R]
  [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  (ρ : Representation R Γ T) (e : Module.Basis ι ℤ_[p] T)

variable {p : ℕ} {Γ R R' T T' : Type _} {c : Γ → T} [ThePrime p] [Group Γ] [CommRing R]
  [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup T] [Module R T] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T'] [OverGp Γ p] {ρ : Representation R Γ T} {σ : Representation R' Γ T'}

open LinearEquiv Filter Module Submodule LinearMap Finset Classical hodgeTateMaps Algebra
  RingHomClass Fintype Finite IsAlgebraic Matrix

section

attribute [local simp] _root_.zpow_add Finsupp.single_apply toMatrix_apply funext_iff

variable {p : ℕ} [ThePrime p] {Γ R T T' R' ι κ : Type _} [Group Γ] [CommRing R] [AddCommGroup T]
  [Module R T] [Algebra ℤ_[p] R] [AddCommGroup T'] [OverGp Γ p] {ρ ρ' : Representation R Γ T}
  [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R'] {σ : Representation R' Γ T'}
  {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

variable [Module.Finite R T]

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

omit [Module.Finite R T] [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] in

variable [IsDomain R] [Fintype κ] {S : ι → _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i,
  Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R
  (S i)] {τ : ∀ i, Representation R Γ (S i)} (h : ∀ i, IsPotCrys (τ i)) (e : Basis κ R' T')
  {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (toRingHom (δ i)) γ'] (f : ∀ i, T' →ₛₗ[φ] S
  i) (hf : ∀ i, ∀ᶠ g in nearOne Γ, ∀ x, f i (σ g x) = τ i g (f i x)) (hi : LinearIndependent
  ℂ_[p] fun a (l : Σ i, Fin (finrank R (S i))) ↦ δ l.1 ((finBasis ..).coord l.2 (f _ (e a))))

include hi in

omit [Algebra.IsAlgebraic ℤ_[p] R] [∀ i, Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S i)] in

include hi h hf in

include h in

omit [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] in

variable [Module ℤ_[p] T'] [FaithfulSMul ℤ_[p] R] (f : ∀ i, T' →ₗ[ℤ_[p]] S i) (e : Basis κ ℤ_[p] T')

variable [Module.Finite ℤ_[p] R]

attribute [-simp] toRingHom_ofId
```
