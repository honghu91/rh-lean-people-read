# Mathematical notes on `ModelAlongArc.lean`

Source file `src/Lib/Shimura/Uniformisation/ModelAlongArc.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Linear maps to the torsion module come from finite-adelic matrices. Objects modelled on
> theta tori: uniformisation, torsion points, Weil pairing, multiplier. Isogenies of modelled PEL
> abelian varieties correspond to rational matrices. Analytic families of period maps; theta
> coordinates vary holomorphically after scaling. Uniformisation of the generic fibre extends over a
> valuation ring by properness.

## `exists_matrix_torsionClass_eq`

**Lemma**

There exists parameter $h$ such that For any parameter $y$, $\mathord{\text{torsionClass}}\left(h \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{frameCoords}}, 1, y\right)\right)$ equals $\varphi\left(y\right)$.

$$
\exists\, h,\quad \forall\, y,\quad \mathord{\text{torsionClass}}\left(h \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{frameCoords}}, 1, y\right)\right) = \varphi\left(y\right)
$$

**Lean declaration (line 18)**

```lean
lemma exists_matrix_torsionClass_eq : ∃ h, ∀ y, torsionClass (h *ᵥ frameCoords 1 y) = φ y
```

## `ThetaObject.TorusModel`

> A model of y on (g, ℓ): a polarised period map and an O_E-linear uniformisation with the
> period lattice as kernel, giving theta coordinates and the level points; O_E → ℂ is Φ_{v₀}.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 37)**

```lean
structure ThetaObject.TorusModel where
  baseHom_eq c : algebraMap O ℂ (y.baseHom c) = Φ v₀ c.val
  uniformisation : Uniformisation y.groupScheme V
  (χ θ) hasThetaCoords :
    HasThetaCoords uniformisation.L (atGeneric uniformisation.expMap) y.lineBundle Y.B χ θ
  equivariant (c : 𝓞 E) w : uniformisation.expMap (Y.Q (cmEmbedding c.val • w)) =
    c • uniformisation.expMap (Y.Q w)
  level_eq l : y.levelPoints l = uniformisation.expMap (Y.torsionLift l)
  lattice_eq : uniformisation.L = Y.periodLattice
```

## `PeriodMap.exists_uniformisation_of_dense`

> Let A/ℂ be abelian of dimension d, embedded by N obeying the parallelogram law. A dense
> homomorphism V → A(ℂ) killing the lattice of Y, with the theta functions of Y as
> coordinates, is a uniformisation with exactly that kernel, and d = n[E⁺:ℚ].

**Lemma**

For any parameter $A$, $N$, parameter $d$, parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{A.hom}}\right)$ $h$, parameter of type $\mathord{\text{IsProjEmbedding}}\left(N, \mathord{\text{A.hom}}\right)$ $\mathord{\text{hN}}$, parameter of type $\mathord{\text{N.picClass.ParallelogramLaw}}$ $w$, parameter of type $V \mathbin{\text{→+}} \mathord{\text{ComplexPoint}}\left(A\right)$ $e$, parameter of type $\mathord{\text{IsSeparatingFamily}}\left(\mathord{\text{atGeneric}}\left(e\right)\right)$ $\mathord{\text{hd}}$, parameter of type $\forall\, z,\quad \mathord{\text{N.IsHomogCoords}}\left(e\left(z\right).\mathord{\text{left}}, \left(\mathord{\text{Y.thetaCoord}}\left(\mathord{\cdot}, z\right)\right)\right)$ $\mathord{\text{hl}}$, assuming an instance of $\mathord{\text{IsAbelianScheme}}\left(A\right)$ is available and For any parameter $l$, if $l$ belongs to $\mathord{\text{Y.periodLattice}}$, then $e\left(l\right)$ equals $0$ (denoted by $\mathord{\text{hL}}$), There exists parameter of type $\mathord{\text{Uniformisation}}\left(A, V\right)$ $u$ such that $\mathord{\text{HasThetaCoords}}\left(\mathord{\text{u.L}}, \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}\right), N, \mathord{\text{Y.B}}, \mathord{\text{Y.multiplier}}, \mathord{\text{flip}}\left(\mathord{\text{Y.thetaCoord}}\right)\right)$ holds and ($\mathord{\text{u.expMap}}$ equals $e$ and ($\mathord{\text{u.L}}$ equals $\mathord{\text{Y.periodLattice}}$ and $d$ equals $\mathord{\text{abelianDim}}\left(E, \mathord{\text{D.Index}}\right)$)).

$$
\begin{gathered}
\forall\, A, N,\; \left[\mathord{\text{IsAbelianScheme}}\left(A\right)\right],\; d,\; h : \mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{A.hom}}\right),\; \mathord{\text{hN}} : \mathord{\text{IsProjEmbedding}}\left(N, \mathord{\text{A.hom}}\right),\; w : \mathord{\text{N.picClass.ParallelogramLaw}},\; e : V \mathbin{\text{→+}} \mathord{\text{ComplexPoint}}\left(A\right),\; \mathord{\text{hd}} : \mathord{\text{IsSeparatingFamily}}\left(\mathord{\text{atGeneric}}\left(e\right)\right),\; \mathord{\text{hl}} : \forall\, z,\quad \mathord{\text{N.IsHomogCoords}}\left(e\left(z\right).\mathord{\text{left}}, \left(\mathord{\text{Y.thetaCoord}}\left(\mathord{\cdot}, z\right)\right)\right),\; \mathord{\text{hL}} : \forall\, l,\quad l \in \mathord{\text{Y.periodLattice}} \Longrightarrow e\left(l\right) = 0, \\
\exists\, u : \mathord{\text{Uniformisation}}\left(A, V\right),\quad \mathord{\text{HasThetaCoords}}\left(\mathord{\text{u.L}}, \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}\right), N, \mathord{\text{Y.B}}, \mathord{\text{Y.multiplier}}, \mathord{\text{flip}}\left(\mathord{\text{Y.thetaCoord}}\right)\right) \land \mathord{\text{u.expMap}} = e \land \mathord{\text{u.L}} = \mathord{\text{Y.periodLattice}} \land d = \mathord{\text{abelianDim}}\left(E, \mathord{\text{D.Index}}\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma PeriodMap.exists_uniformisation_of_dense {A N} [IsAbelianScheme A] d (h :
  SmoothOfRelativeDimension d A.hom) (hN : IsProjEmbedding N A.hom) (w :
  N.picClass.ParallelogramLaw) (e : V →+ ComplexPoint A) (hd : IsSeparatingFamily (atGeneric e))
  (hl : ∀ z, N.IsHomogCoords (e z).left (Y.thetaCoord · z)) (hL : ∀ l ∈ Y.periodLattice, e l = 0) :
  ∃ u : Uniformisation A V, HasThetaCoords u.L (atGeneric u.expMap) N Y.B Y.multiplier
  (flip Y.thetaCoord) ∧ u.expMap = e ∧ u.L = Y.periodLattice ∧ d = abelianDim E D.Index
```

## `π`

> The map π of a model m, from (E ⊗ ℝ)ⁿ to the sections of A over O: the period map Q followed
> by the uniformisation.

**Definition**

Given parameter $w$, define $\pi\left(w\right)$ as $\mathord{\text{m.uniformisation.expMap}}\left(\mathord{\text{Y.Q}}\left(w\right)\right)$.

$$
\pi\left(w\right) = \mathord{\text{m.uniformisation.expMap}}\left(\mathord{\text{Y.Q}}\left(w\right)\right)
$$

**Lean declaration (line 98)**

```lean
noncomputable def π w := m.uniformisation.expMap (Y.Q w)
```

## `exists_unit_on_roots_of_unity`

> Let O be a valuation ring with fraction field ℂ and φ : O → ℂ a ring homomorphism. For some
> unit ε of Ẑ, every value ψ_f(t) lies in O and φ sends it to ψ_f(εt).

**Lemma**

For any parameter of type $O \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, There exists parameter of type $\mathord{\text{Ô}}\left(\mathbb{Q}, \mathord{\text{ˣ}}\right)$ $\varepsilon$ such that For any parameter $t$, There exists parameter $c$ such that $\mathord{\text{algebraMap}}\left(O, \mathbb{C}, c\right)$ equals $\mathord{\text{ψf}}\left(E, t\right)$ and $\varphi\left(c\right)$ equals $\mathord{\text{ψf}}\left(E, t \cdot \mathord{\text{finAdeleIncl}}\left(\mathbb{Q}, E, \varepsilon\right)\right)$.

$$
\begin{gathered}
\forall\, \varphi : O \mathbin{\text{→+*}} \mathbb{C}, \\
\exists\, \varepsilon : \mathord{\text{Ô}}\left(\mathbb{Q}, \mathord{\text{ˣ}}\right),\quad \forall\, t,\quad \exists\, c,\quad \mathord{\text{algebraMap}}\left(O, \mathbb{C}, c\right) = \mathord{\text{ψf}}\left(E, t\right) \land \varphi\left(c\right) = \mathord{\text{ψf}}\left(E, t \cdot \mathord{\text{finAdeleIncl}}\left(\mathbb{Q}, E, \varepsilon\right)\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma exists_unit_on_roots_of_unity (φ : O →+* ℂ) : ∃ ε : (Ô ℚ)ˣ, ∀ t, ∃ c, algebraMap O ℂ c =
  ψf E t ∧ φ c = ψf E (t * finAdeleIncl ℚ E ε)
```

## `fullStructure`

> The full structure of a model: the class of g⁻¹a in (𝔸_f / Ô)ⁿ, for a in Eⁿ, is sent to the
> torsion section π(a).

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 123)**

```lean
noncomputable def fullStructure :
  y.FullStructure := have K := by simpa [← m.lattice_eq] using @Y.sub_mem_periodLattice_iff
  by refine ⟨⟨⟨(m.uniformisation.expMap <| Y.periodPoint <| ratLift g ·), ?_⟩, ?_⟩, fun _ ↦ ?_,
    m.level_eq, fun ι ↦ Y.isFrameFor.elim fun a F ↦ (exists_unit_on_roots_of_unity ι).imp' (a * ·)
    fun ε H k s t _ _ ↦ (H _).imp fun _ h ↦ ⟨by simpa [mul_right_comm]
    using h.2, fun _ _ ↦ (lift_commutator_iff_weil_pairing _ m.hasThetaCoords · · |>.2 (by
    simpa [*, mul_add, map_add_eq_mul, (ψf_unit_eq_one _).2, (D.mem_T _).1,
      Y.riemannForm_eq, -nsmul_eq_mul, ← frameTorsionClass_apply, show ∀ ξ a b,
      xiForm ξ (frameCoords g a) (k • b) = k * xiForm ξ s t + xiForm ξ (k • s) (b - t) +
    xiForm ξ (frameCoords g a - s) (k • b) by simp [star_trivial, xiForm, -nsmul_eq_mul]; grind,
      Circle.ext_iff] using (fourierChar_polarisationForm F (ratLift g (torsionClass s))
      (k • ratLift g (torsionClass t))).symm))⟩⟩ <;>
    simp [← equivariant, ← toRealVectors_smul, K, ← map_add, map_add (frameTorsionClass g)]
```

## `torsionPoint_frameTorsionClass`

> For a model m of y on (g, ℓ) and z in Eⁿ, the full level structure `m.fullStructure` sends the
> torsion class of g⁻¹z to the uniformised section at Q(Φ(z)), Q the period map, Φ the CM-type
> embedding.

**Lemma**

For any parameter $z$, $\mathord{\text{m.fullStructure.torsionPoint}}\left(\mathord{\text{frameTorsionClass}}\left(g, z\right)\right)$ equals $\mathord{\text{m.uniformisation.expMap}}\left(\mathord{\text{Y.periodPoint}}\left(z\right)\right)$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{m.fullStructure.torsionPoint}}\left(\mathord{\text{frameTorsionClass}}\left(g, z\right)\right) = \mathord{\text{m.uniformisation.expMap}}\left(\mathord{\text{Y.periodPoint}}\left(z\right)\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma torsionPoint_frameTorsionClass z : m.fullStructure.torsionPoint (frameTorsionClass g z) =
  m.uniformisation.expMap (Y.periodPoint
  z)
```

## `exists_isTranslationLift_of_dualLattice`

> In a model with lattice L, every b in the dual lattice L^∨ has |T|·b in L, and translation
> by the section of b has a lift to N that preserves the O-span of the coordinates.

**Lemma**

For any parameter $b$, if $b$ belongs to $\mathord{\text{Y.B.dualLattice}}\left(\left(L := \mathord{\text{m.uniformisation.L}}\right)\right)$, then $\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right) \cdot b$ belongs to $\mathord{\text{m.uniformisation.L}}$ and (There exists parameter $\Phi$ such that $\mathord{\text{IsTranslationLift}}\left(\mathord{\text{\_}}, \mathord{\text{m.uniformisation.expMap}}\left(b\right), \Phi\right)$ holds and $\mathord{\text{span}}\left(O, \mathord{\text{range}}\left(\mathord{\text{coordSection}}\left(\mathord{\text{y.isProjEmbedding.1}}\right)\right)\right)$ belongs to $\mathord{\text{Φ.invtSubmodule}}$).

$$
\begin{gathered}
\forall\, b, \\
b \in \mathord{\text{Y.B.dualLattice}}\left(\left(L := \mathord{\text{m.uniformisation.L}}\right)\right)\;\Longrightarrow \\
\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right) \cdot b \in \mathord{\text{m.uniformisation.L}} \land \left(\exists\, \Phi,\quad \mathord{\text{IsTranslationLift}}\left(\mathord{\text{\_}}, \mathord{\text{m.uniformisation.expMap}}\left(b\right), \Phi\right) \land \mathord{\text{span}}\left(O, \mathord{\text{range}}\left(\mathord{\text{coordSection}}\left(\mathord{\text{y.isProjEmbedding.1}}\right)\right)\right) \in \mathord{\text{Φ.invtSubmodule}}\right)
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma exists_isTranslationLift_of_dualLattice : ∀ b ∈ Y.B.dualLattice (L := m.uniformisation.L),
  Nat.card D.T • b ∈ m.uniformisation.L ∧ ∃ Φ, IsTranslationLift _ (m.uniformisation.expMap b) Φ ∧
  span O (range (coordSection y.isProjEmbedding.1)) ∈ Φ.invtSubmodule
```

## `multiplier_eq_canonicalMultiplier`

> On the lattice of a model the multiplier is χ(l) = exp(πi·e(βl, l)), where e is the Riemann
> form of B.

**Lemma**

For any parameter $l$, assuming $l$ belongs to $\mathord{\text{m.uniformisation.L}}$ (denoted by $h$), $\mathord{\text{m.χ}}\left(l\right)$ equals $\mathord{\text{canonicalMultiplier}}\left(\mathord{\text{Y.B}}, \mathord{\text{Y.intAction}}\left(\mathord{\text{D.β}}\right), l\right)$.

$$
\begin{gathered}
\forall\, l,\; h : l \in \mathord{\text{m.uniformisation.L}}, \\
\mathord{\text{m.χ}}\left(l\right) = \mathord{\text{canonicalMultiplier}}\left(\mathord{\text{Y.B}}, \mathord{\text{Y.intAction}}\left(\mathord{\text{D.β}}\right), l\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma multiplier_eq_canonicalMultiplier l (h : l ∈ m.uniformisation.L) : m.χ l =
  canonicalMultiplier Y.B (Y.intAction D.β) l
```

## `torsionPoint_comp`

> Let x, x' be modelled on frames g, g' by π, π'. If ψ: x → x' satisfies ψπ = π'z for z in
> GL_n(E), then on the torsion points given by the models ψ acts by the adelic matrix g'⁻¹zg.

**Lemma**

For any parameter $z$, $\psi$, parameter $y$, assuming For any parameter $w$, $\mathord{\text{m.π}}\left(w\right) \gg \psi$ equals $\mathord{\text{m'.π}}\left(\mathord{\text{realVecAction}}\left(\mathord{\text{z.1}}, w\right)\right)$ (denoted by $h$), $\mathord{\text{m.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(y\right)\right) \gg \psi$ equals $\mathord{\text{m'.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(\left(g'^{-1} \cdot \mathord{\text{toFinGL}}\left(z\right) \cdot g\right).1 \cdot \mathord{\text{ᵥ}}\left(y\right)\right)\right)$.

$$
\begin{gathered}
\forall\, z, \psi,\; h : \forall\, w,\quad \mathord{\text{m.π}}\left(w\right) \gg \psi = \mathord{\text{m'.π}}\left(\mathord{\text{realVecAction}}\left(\mathord{\text{z.1}}, w\right)\right),\; y, \\
\mathord{\text{m.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(y\right)\right) \gg \psi = \mathord{\text{m'.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(\left(g'^{-1} \cdot \mathord{\text{toFinGL}}\left(z\right) \cdot g\right).1 \cdot \mathord{\text{ᵥ}}\left(y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma torsionPoint_comp {z ψ} (h : ∀ w, m.π w ≫ ψ = m'.π (realVecAction z.1 w)) y :
  m.fullStructure.torsionPoint (torsionClass y) ≫ ψ = m'.fullStructure.torsionPoint (torsionClass
  ((g'⁻¹ * toFinGL z * g).1 *ᵥ y))
```

## `exists_matrix_of_hom`

> Let π, π' model x, x' on (g, ℓ), (g', ℓ') over an arc. An O_E-linear ψ: x → x' with ψ*[N'] =
> μ[N], μ ≠ 0, comes from z in GL_n(E): ψπ = π'z, zℓz⁻¹ = ℓ', z multiplying the Riemann form
> by μ.

**Lemma**

For any parameter $\psi$, natural number $\mu$, assuming an instance of $\mathord{\text{IsLinear}}\left(\psi\right)$ is available and $\mu$ does not equal $0$ (denoted by $\mathord{\text{hμ}}$) and $\mathord{\text{x'.lineBundle.picClass.pull}}\left(\mathord{\text{ψ.left}}\right)$ equals $\mu \cdot \mathord{\text{x.lineBundle.picClass}}$ (denoted by $H$), There exists parameter of type $\mathord{\text{GL}}\left(\mathord{\text{D.Index}}, E\right)$ $z$ such that (For any parameter $w$, $\mathord{\text{m.π}}\left(w\right) \gg \psi$ equals $\mathord{\text{m'.π}}\left(\mathord{\text{realVecAction}}\left(z, w\right)\right)$) and ((For any parameter $y$, $w$, $\mu \cdot \mathord{\text{polarisationForm}}\left(D, \mathord{\text{Y.β}}, y, w\right)$ equals $\mathord{\text{polarisationForm}}\left(D, \mathord{\text{z.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{Y'.β}} \cdot z, y, w\right)$) and $\mathord{\text{ratConj}}\left(z, \mathord{\text{ℓ}}\right)$ equals $\mathord{\text{ℓ'}}$).

$$
\begin{gathered}
\forall\, \psi,\; \left[\mathord{\text{hψ}} : \mathord{\text{IsLinear}}\left(\psi\right)\right],\; \mu\in \mathbb{N},\; \mathord{\text{hμ}} : \mu \ne 0,\; H : \mathord{\text{x'.lineBundle.picClass.pull}}\left(\mathord{\text{ψ.left}}\right) = \mu \cdot \mathord{\text{x.lineBundle.picClass}}, \\
\exists\, z : \mathord{\text{GL}}\left(\mathord{\text{D.Index}}, E\right),\quad \left(\forall\, w,\quad \mathord{\text{m.π}}\left(w\right) \gg \psi = \mathord{\text{m'.π}}\left(\mathord{\text{realVecAction}}\left(z, w\right)\right)\right) \land \left(\forall\, y, w,\quad \mu \cdot \mathord{\text{polarisationForm}}\left(D, \mathord{\text{Y.β}}, y, w\right) = \mathord{\text{polarisationForm}}\left(D, \mathord{\text{z.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{Y'.β}} \cdot z, y, w\right)\right) \land \mathord{\text{ratConj}}\left(z, \mathord{\text{ℓ}}\right) = \mathord{\text{ℓ'}}
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma exists_matrix_of_hom ψ [hψ : IsLinear ψ] {μ : ℕ} (hμ : μ ≠ 0) (H : x'.lineBundle.picClass.pull
    ψ.left = μ • x.lineBundle.picClass) : ∃ z : GL D.Index E,
  (∀ w, m.π w ≫ ψ = m'.π (realVecAction z w)) ∧ (∀ y w, μ * polarisationForm D
  Y.β y w = polarisationForm D (z.1ᴴ * Y'.β * z) y w) ∧ ratConj z ℓ = ℓ'
```

## `exists_isogeny`

> For models π, π' of x, x' on (g, ℓ), (g', ℓ'): if zℓz⁻¹ = ℓ' and k = g'⁻¹zg is integral, kᴴk
> ∈ μẐ^×, then an O_E-linear isogeny ψ has ψ*[N'] = μ[N], ψπ = π'z, acts by k on torsion;
> structure maps agree.

**Lemma**

For any parameter $k$, natural number $\mu$, parameter of type $\mathord{\text{IsScalarFrame}}\left(k^{-1}, \mu\right)$ $\mathord{\text{hμ}}$, assuming $g'^{-1} \cdot \mathord{\text{toFinGL}}\left(z\right) \cdot g$ equals $k$ (denoted by $\mathord{\text{hk}}$) and For any parameter $i$, $j$, $k\left(i, j\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{x'.baseHom}}$ equals $\mathord{\text{x.baseHom}}$ and (There exists parameter $\psi$ such that $\mathord{\text{IsIsogeny}}\left(\psi\right)$ holds and ($\mathord{\text{IsLinear}}\left(\psi\right)$ holds and ($\mathord{\text{x'.lineBundle.picClass.pull}}\left(\mathord{\text{ψ.left}}\right)$ equals $\mu \cdot \mathord{\text{x.lineBundle.picClass}}$ and ((For any parameter $y$, $\mathord{\text{m.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(y\right)\right) \gg \psi$ equals $\mathord{\text{m'.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(k \cdot \mathord{\text{ᵥ}}\left(y\right)\right)\right)$) and (For any parameter $w$, $\mathord{\text{m.π}}\left(w\right) \gg \psi$ equals $\mathord{\text{m'.π}}\left(\mathord{\text{realVecAction}}\left(z, w\right)\right)$))))).

$$
\begin{gathered}
\forall\, k,\; \mu\in \mathbb{N},\; \mathord{\text{hk}} : g'^{-1} \cdot \mathord{\text{toFinGL}}\left(z\right) \cdot g = k,\; \mathord{\text{hi}} : \forall\, i, j,\quad k\left(i, j\right) \in \mathord{\text{Ô}}\left(E\right),\; \mathord{\text{hμ}} : \mathord{\text{IsScalarFrame}}\left(k^{-1}, \mu\right), \\
\mathord{\text{x'.baseHom}} = \mathord{\text{x.baseHom}} \land \left(\exists\, \psi,\quad \mathord{\text{IsIsogeny}}\left(\psi\right) \land \mathord{\text{IsLinear}}\left(\psi\right) \land \mathord{\text{x'.lineBundle.picClass.pull}}\left(\mathord{\text{ψ.left}}\right) = \mu \cdot \mathord{\text{x.lineBundle.picClass}} \land \left(\forall\, y,\quad \mathord{\text{m.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(y\right)\right) \gg \psi = \mathord{\text{m'.fullStructure.torsionPoint}}\left(\mathord{\text{torsionClass}}\left(k \cdot \mathord{\text{ᵥ}}\left(y\right)\right)\right)\right) \land \left(\forall\, w,\quad \mathord{\text{m.π}}\left(w\right) \gg \psi = \mathord{\text{m'.π}}\left(\mathord{\text{realVecAction}}\left(z, w\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 217)**

```lean
lemma exists_isogeny {k} {μ : ℕ} (hk : g'⁻¹ * toFinGL z * g = k) (hi : ∀ i j, k i j ∈ Ô E) (hμ :
  IsScalarFrame k⁻¹ μ) : x'.baseHom = x.baseHom ∧ ∃ ψ, IsIsogeny ψ ∧ IsLinear ψ ∧
  x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass ∧
  (∀ y, m.fullStructure.torsionPoint (torsionClass y) ≫ ψ = m'.fullStructure.torsionPoint
  (torsionClass (k *ᵥ y))) ∧ ∀ w, m.π w ≫ ψ = m'.π (realVecAction z w)
```

## `AnalyticFamily`

> A family of theta tori with fixed frame g over a domain U in ℂ^(n−1): periods analytic, with
> differential injective modulo ℂ-linear maps; β and B(Q·, ·) constant; Re B positive
> definite.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 250)**

```lean
structure AnalyticFamily (D : PEL E) where
  U : TopologicalSpace.Opens (BallBase D.Index)
  isConnected : _root_.IsConnected U.1
  (frame) reflection : _ → _
  torus b : ThetaTorus D frame (reflection b) (BallFibre E D.Index)
  analyticAt : ∀ b₀ ∈ U, ∀ w, AnalyticAt ℂ (torus · |>.Q w) b₀
  eq_zero_of_linear : ∀ b ∈ U, ∀ v, let d y := fderiv ℂ (torus · |>.Q ((torus b).Q.symm y)) b v
    (∀ y, d (Complex.I • y) = Complex.I • d y) → v = 0
  form_const b' b : (torus b).β = (torus b').β ∧ ∀ w, (torus b).B ((torus b).Q w) =
    (torus b').B ((torus b').Q w)
  re_pos b : ∀ u ≠ 0, 0 < ((torus b).B u u).re
```

## `AnalyticFamily.exists_analytic_thetaCoord`

> For an analytic family f of theta tori and b₀ in its domain, some scalar function c(b),
> non-zero near b₀, makes each theta coordinate c(b)·θ_t(b, z) jointly analytic in (b, z) at
> every point (b₀, z).

**Lemma**

For any parameter of type $\mathord{\text{AnalyticFamily}}\left(D\right)$ $f$, parameter $\mathord{\text{b₀}}$, assuming $\mathord{\text{b₀}}$ belongs to $\mathord{\text{f.U}}$ (denoted by $\mathord{\text{h₀}}$), There exists parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $c$ such that $\left(\forall\, z, t,\quad \mathord{\text{AnalyticAt}}\left(\mathbb{C}, \left(p \mapsto \left(c\left(\mathord{\text{p.1}}\right) \cdot \left(\mathord{\text{f.torus}}\left(\mathord{\text{p.1}}\right).\mathord{\text{thetaCoord}}\left(\mathord{\cdot}, \mathord{\text{p.2}}\right)\right)\right)\left(t\right)\right), \left(\mathord{\text{b₀}}, z\right)\right)\right)$ holds and (For any parameter $\mathord{\text{ᶠ}}$, $b$, $\mathord{\text{in}}$, $\mathord{\text{nhds}}$, $\mathord{\text{b₀}}$, $\mathord{\text{IsUnit}}\left(c\left(b\right)\right)$ holds).

$$
\begin{gathered}
\forall\, f : \mathord{\text{AnalyticFamily}}\left(D\right),\; \mathord{\text{b₀}},\; \mathord{\text{h₀}} : \mathord{\text{b₀}} \in \mathord{\text{f.U}}, \\
\exists\, c : \mathord{\text{\_}} \to \mathbb{C},\quad \left(\forall\, z, t,\quad \mathord{\text{AnalyticAt}}\left(\mathbb{C}, \left(p \mapsto \left(c\left(\mathord{\text{p.1}}\right) \cdot \left(\mathord{\text{f.torus}}\left(\mathord{\text{p.1}}\right).\mathord{\text{thetaCoord}}\left(\mathord{\cdot}, \mathord{\text{p.2}}\right)\right)\right)\left(t\right)\right), \left(\mathord{\text{b₀}}, z\right)\right)\right) \land \left(\forall\, \mathord{\text{ᶠ}}, b, \mathord{\text{in}}, \mathord{\text{nhds}}, \mathord{\text{b₀}},\quad \mathord{\text{IsUnit}}\left(c\left(b\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 267)**

```lean
lemma AnalyticFamily.exists_analytic_thetaCoord (f : AnalyticFamily D) {b₀} (h₀ : b₀ ∈ f.U) : ∃ c :
  _ → ℂ, (∀ z t, AnalyticAt ℂ (fun p ↦ (c p.1 • ((f.torus p.1).thetaCoord · p.2)) t) (b₀, z)) ∧ ∀ᶠ
  b in nhds b₀, IsUnit (c b)
```

## `ThetaObject.TorusModel.exists_model_over_arc`

> Let y be an object over a valuation ring O with fraction field ℂ and x its generic fibre. A
> model of x on (g, ℓ) gives a model of y on (g, ℓ) whose sections π'(w) restrict to π(w) at
> the generic point.
> 
> Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre.

**Lemma**

For any parameter $E$, $V$, parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, parameter $g$, $\mathord{\text{ℓ}}$, $Z$, $\tau$, $O$, parameter of type $\mathord{\text{ThetaFamily}}\left(D, Z, \tau\right)$ $X$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right)$ $y$, $x$, parameter of type $\mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, V\right)$ $Y$, parameter of type $\mathord{\text{x.TorusModel}}\left(Y\right)$ $m$, parameter of type $\mathord{\text{x.IsPullbackAlong}}\left(\mathord{@}\mathord{\text{genericPt}}\left(O, \mathord{\text{\_}}, \mathord{\text{\_}}\right), y\right)$ $h$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and an instance of $\mathord{\text{FinComplexSpace}}\left(V\right)$ is available and $O$ is a commutative ring and an instance of $\mathord{\text{ValuativeArc}}\left(O\right)$ is available, There exists parameter of type $\mathord{\text{y.TorusModel}}\left(Y\right)$ $m'$ such that For any parameter $w$, $\mathord{\text{genericPt}} \gg \mathord{\text{m'.π}}\left(w\right).\mathord{\text{left}}$ equals $\mathord{\text{m.π}}\left(w\right).\mathord{\text{left}} \gg \mathord{\text{h.schemeMap.left}}$.

$$
\begin{gathered}
\forall\, E, V,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; \left[\mathord{\text{FinComplexSpace}}\left(V\right)\right],\; D : \mathord{\text{PEL}}\left(E\right),\; g, \mathord{\text{ℓ}}, Z, \tau, O,\; X : \mathord{\text{ThetaFamily}}\left(D, Z, \tau\right),\; \left[\mathord{\text{CommRing}}\left(O\right)\right],\; \left[\mathord{\text{ValuativeArc}}\left(O\right)\right],\; y, x : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right),\; Y : \mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, V\right),\; m : \mathord{\text{x.TorusModel}}\left(Y\right),\; h : \mathord{\text{x.IsPullbackAlong}}\left(\mathord{@}\mathord{\text{genericPt}}\left(O, \mathord{\text{\_}}, \mathord{\text{\_}}\right), y\right), \\
\exists\, m' : \mathord{\text{y.TorusModel}}\left(Y\right),\quad \forall\, w,\quad \mathord{\text{genericPt}} \gg \mathord{\text{m'.π}}\left(w\right).\mathord{\text{left}} = \mathord{\text{m.π}}\left(w\right).\mathord{\text{left}} \gg \mathord{\text{h.schemeMap.left}}
\end{gathered}
$$

**Lean declaration (line 295)**

```lean
lemma ThetaObject.TorusModel.exists_model_over_arc {E V} [Field E] [CMBase E] [FinComplexSpace V]
  {D : PEL E} {g ℓ Z τ O} {X : ThetaFamily D Z τ} [CommRing O] [ValuativeArc O] {y x : ThetaObject X
  _} {Y : PeriodMap D g ℓ V} (m : x.TorusModel Y) (h : x.IsPullbackAlong (@genericPt O _ _) y) :
  ∃ m' : y.TorusModel Y, ∀ w, genericPt ≫ (m'.π w).left = (m.π w).left ≫ h.schemeMap.left
```

## Lean context

```lean
open Set Matrix NumberField CategoryTheory Complex LinearMap Submodule LineBundle AlgebraicGeometry
  Polynomial AddChar IsIntegrallyClosed Category Function ValuativeArc

variable {E n} [Field E] [NumberField E] [Fintype n] (φ : (n → E) →ₗ[𝓞 E] AdelicTorsion E n)

variable {E : _} [Field E] [CMBase E] {D : PEL E} {Z τ} {X :
  ThetaFamily D Z τ} {O} [CommRing O] [ValuativeArc O] (y
  : ThetaObject X (Spec ⟨O⟩)) {g ℓ V} [FinComplexSpace V] (Y : PeriodMap D g ℓ V)

namespace ThetaObject.TorusModel

variable {y Y} (m : y.TorusModel Y)

variable {V : _} {V'} [FinComplexSpace V] [FinComplexSpace V'] {D : PEL E} {g : _} {g'} {ℓ :
  _} {ℓ'} {Z τ : _} {X : ThetaFamily D Z τ} {O : _} [CommRing O] [ValuativeArc O] {x x' :
  ThetaObject X (Spec ⟨O⟩)} {Y : PeriodMap D g ℓ V} {Y' : PeriodMap D g' ℓ' V'}
  (z : GL D.Index E) (hz : ratConj z ℓ = ℓ') (m : x.TorusModel Y) (m' : x'.TorusModel Y')

attribute [local simp] PeriodMap.intAction riemannForm_pullForm polarisationForm star_mulVec
  dotProduct_mulVec π ext_iff₂

include hz

end ThetaObject.TorusModel

attribute [local fun_prop] ContinuousLinearMap.analyticAt analyticAt_fst analyticAt_snd
```
