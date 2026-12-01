# Mathematical notes on `Lefschetz.lean`

Source file `src/Lib/General/Geometry/Lefschetz.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Transfer of eigensystems between inner forms of a unitary group differing at a real place
> (known result; see Lib.Shimura.Transfer.PELDataExistence).
> 
> This file: Reduced closures of points; free finite group actions are étale; Galois covers
> generically smooth. Lefschetz local terms of Hecke correspondences rewritten as a sum over marked
> pairs.

## `ReducedClosure`

> A reduced closed subscheme W of the product over S of the Z_j, with complex points over b
> lifting the tuples (F j a)_j and dense in W: their reduced closure.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 23)**

```lean
structure ReducedClosure where
  W : _
  incl : W ⟶ ∏ᶜ Z
  point _a : _ ⟶ W
  point_incl a : point a ≫ incl = lift (F · a)
  isClosedImmersion : IsClosedImmersion incl.left
  isSeparatingFamily : IsSeparatingFamily (point · |>.left)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsReduced}}\left(\mathord{\text{C.W.left}}\right)$.

$$
\mathord{\text{IsReduced}}\left(\mathord{\text{C.W.left}}\right)
$$

**Lean declaration (line 35)**

```lean
instance : IsReduced C.W.left
```

## `ReducedClosure.proj`

> The morphism from the closed subscheme W to the factor Z_j: the inclusion into the product
> followed by the j-th projection.

**Definition**

Given parameter $j$, define $\mathord{\text{ReducedClosure.proj}}\left(j\right)$ as $\mathord{\text{C.incl}} \gg \mathord{\text{Pi.π}}\left(Z, j\right)$.

$$
\mathord{\text{ReducedClosure.proj}}\left(j\right) = \mathord{\text{C.incl}} \gg \mathord{\text{Pi.π}}\left(Z, j\right)
$$

**Lean declaration (line 39)**

```lean
def ReducedClosure.proj j := C.incl ≫ Pi.π Z j
```

## `ReducedClosure.point_comp_proj`

**Lemma**

For any parameter $a$, $j$, $\mathord{\text{C.point}}\left(a\right) \gg \mathord{\text{C.proj}}\left(j\right)$ equals $F\left(j, a\right)$.

$$
\begin{gathered}
\forall\, a, j, \\
\mathord{\text{C.point}}\left(a\right) \gg \mathord{\text{C.proj}}\left(j\right) = F\left(j, a\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma ReducedClosure.point_comp_proj a j : C.point a ≫ C.proj j =
  F j a
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Nonempty}}\left(\mathord{\text{ReducedClosure}}\left(F\right)\right)$.

$$
\mathord{\text{Nonempty}}\left(\mathord{\text{ReducedClosure}}\left(F\right)\right)
$$

**Lean declaration (line 44)**

```lean
instance : Nonempty (ReducedClosure F)
```

## `ReducedClosure.hom_ext`

**Lemma**

For any parameter $T$, parameter of type $T \longrightarrow \mathord{\text{\_}}$ $f$, $g$, assuming For any parameter $j$, $f \gg \mathord{\text{C.proj}}\left(j\right)$ equals $g \gg \mathord{\text{C.proj}}\left(j\right)$ (denoted by $h$), $f$ equals $g$.

$$
\begin{gathered}
\forall\, T,\; f, g : T \longrightarrow \mathord{\text{\_}},\; h : \forall\, j,\quad f \gg \mathord{\text{C.proj}}\left(j\right) = g \gg \mathord{\text{C.proj}}\left(j\right), \\
f = g
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma ReducedClosure.hom_ext {T} {f g : T ⟶ _} (h : ∀ j, f ≫ C.proj j = g ≫ C.proj j) : f = g
```

## `ReducedClosure.exists_lift`

**Lemma**

For any parameter of type $A \to \mathord{\text{\_}}$ $\sigma$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \longrightarrow \mathord{\text{\_}}$ $f$, assuming For any parameter $a$, $j$, $\mathord{\text{C'.point}}\left(a\right) \gg f\left(j\right)$ equals $F\left(j, \sigma\left(a\right)\right)$ (denoted by $h$), There exists parameter $g$ such that (For any parameter $j$, $g \gg \mathord{\text{C.proj}}\left(j\right)$ equals $f\left(j\right)$) and (For any parameter $a$, $\mathord{\text{C'.point}}\left(a\right) \gg g$ equals $\mathord{\text{C.point}}\left(\sigma\left(a\right)\right)$).

$$
\begin{gathered}
\forall\, \sigma : A \to \mathord{\text{\_}},\; f : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \longrightarrow \mathord{\text{\_}},\; h : \forall\, a, j,\quad \mathord{\text{C'.point}}\left(a\right) \gg f\left(j\right) = F\left(j, \sigma\left(a\right)\right), \\
\exists\, g,\quad \left(\forall\, j,\quad g \gg \mathord{\text{C.proj}}\left(j\right) = f\left(j\right)\right) \land \left(\forall\, a,\quad \mathord{\text{C'.point}}\left(a\right) \gg g = \mathord{\text{C.point}}\left(\sigma\left(a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma ReducedClosure.exists_lift (σ : A → _) (f : ∀ _, _ ⟶ _) (h : ∀ a j, C'.point a ≫ f j =
  F j (σ a)) : ∃ g, (∀ j, g ≫ C.proj j = f j) ∧ ∀ a, C'.point a ≫ g = C.point (σ a)
```

## `etale_of_simply_transitive`

> Chase–Harrison–Rosenberg. Let B be a finite A-algebra containing A, and G a finite group
> acting on B with ring of invariants A and simply transitively on the A-algebra maps B → k,
> for every field k over A. Then B is étale over A.

**Lemma**

For any parameter $A$, $B$, $G$, parameter of type $\mathord{\text{Injective}}\left(\mathord{\text{algebraMap}}\left(A, B\right)\right)$ $I$, parameter of type $G \mathbin{\text{→*}} \left(B \mathbin{\text{→ₐ}_{A}} B\right)\left(\mathord{\text{ᵐᵒᵖ}}\right)$ $\sigma$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{CommRing}}.\{\text{0}\}\left(B\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(A, B\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(A, B\right)$ is available and $G$ is a group and an instance of $\mathord{\text{Finite}}\left(G\right)$ is available and For any parameter $k$, parameter of type $B \mathbin{\text{→ₐ}_{A}} k$ $x$, $y$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(k\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(A, k\right)$ is available, There is a unique parameter $g$ such that For any parameter $b$, $x\left(\sigma\left(g\right).\mathord{\text{unop}}\left(b\right)\right)$ equals $y\left(b\right)$ (denoted by $H$) and For any parameter $s$, if (For any parameter $g$, $\sigma\left(g\right).\mathord{\text{unop}}\left(s\right)$ equals $s$), then There exists parameter $a$ such that $\mathord{\text{algebraMap}}\left(A, B, a\right)$ equals $s$ (denoted by $V$), $\mathord{\text{Etale}}\left(A, B\right)$ holds.

$$
\begin{gathered}
\forall\, A, B, G,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{CommRing}}.\{\text{0}\}\left(B\right)\right],\; \left[\mathord{\text{Algebra}}\left(A, B\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(A, B\right)\right],\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{Finite}}\left(G\right)\right],\; I : \mathord{\text{Injective}}\left(\mathord{\text{algebraMap}}\left(A, B\right)\right),\; \sigma : G \mathbin{\text{→*}} \left(B \mathbin{\text{→ₐ}_{A}} B\right)\left(\mathord{\text{ᵐᵒᵖ}}\right),\; H : \forall\, k,\;\left[\mathord{\text{Field}}.\{\text{0}\}\left(k\right)\right],\;\left[\mathord{\text{Algebra}}\left(A, k\right)\right],\;x, y : B \mathbin{\text{→ₐ}_{A}} k,\quad \exists!\, g,\quad \forall\, b,\quad x\left(\sigma\left(g\right).\mathord{\text{unop}}\left(b\right)\right) = y\left(b\right),\; V : \forall\, s,\quad \left(\forall\, g,\quad \sigma\left(g\right).\mathord{\text{unop}}\left(s\right) = s\right) \Longrightarrow \left(\exists\, a,\quad \mathord{\text{algebraMap}}\left(A, B, a\right) = s\right), \\
\mathord{\text{Etale}}\left(A, B\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma etale_of_simply_transitive {A B G} [CommRing A] [CommRing.{0} B] [Algebra A B] [Module.Finite
  A B] [Group G] [Finite G] (I : Injective (algebraMap A B)) (σ : G →* (B →ₐ[A] B)ᵐᵒᵖ) (H :
  ∀ k [Field.{0} k] [Algebra A k] (x y : B →ₐ[A] k), ∃! g, ∀ b, x ((σ g).unop b) = y b)
  (V : ∀ s, (∀ g, (σ g).unop s = s) → ∃ a, algebraMap A B a = s) : Etale A B
```

## `isGaloisCovering_of_complex_points`

> Let R be a countable domain, with a map to ℂ, whose maps to fields of characteristic 0 are
> injective; W proper, Z separated over R; c: W → Z onto and Δ-invariant, Δ finite. If Δ is
> simply transitive on the non-empty fibres of c on complex points, then also on k-points for
> every field k of characteristic 0 (`IsGaloisCovering`).

**Lemma**

For any parameter of type $\forall\, k,\;\left[\mathord{\text{Field}}.\{\text{0}\}\left(k\right)\right],\;\left[\mathord{\text{CharZero}}\left(k\right)\right],\;f : R \mathbin{\text{→+*}} k,\quad \mathord{\text{Injective}}\left(f\right)$ $\mathord{\text{hR}}$, parameter of type $\mathord{\text{AlgebraicGeometry.Surjective}}\left(\mathord{\text{c.left}}\right)$ $\mathord{\text{hc}}$, assuming an instance of $\mathord{\text{Countable}}\left(R\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(R, \mathbb{C}\right)$ is available and For any parameter $g$, $s\left(g\right).\mathord{\text{asHom}} \gg c$ equals $c$ (denoted by $b$) and For any parameter of type $\mathord{\text{specOver}}\left(R, \mathbb{C}\right) \longrightarrow W$ $y$, $z$, if $y \gg c$ equals $z \gg c$, then There is a unique parameter $g$ such that $y \gg s\left(g\right).\mathord{\text{asHom}}$ equals $z$ (denoted by $o$), $\mathord{\text{IsGaloisCovering}}\left(c, s\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Countable}}\left(R\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, \mathbb{C}\right)\right],\; \mathord{\text{hR}} : \forall\, k,\;\left[\mathord{\text{Field}}.\{\text{0}\}\left(k\right)\right],\;\left[\mathord{\text{CharZero}}\left(k\right)\right],\;f : R \mathbin{\text{→+*}} k,\quad \mathord{\text{Injective}}\left(f\right),\; b : \forall\, g,\quad s\left(g\right).\mathord{\text{asHom}} \gg c = c,\; \mathord{\text{hc}} : \mathord{\text{AlgebraicGeometry.Surjective}}\left(\mathord{\text{c.left}}\right),\; o : \forall\, y, z : \mathord{\text{specOver}}\left(R, \mathbb{C}\right) \longrightarrow W,\quad y \gg c = z \gg c \Longrightarrow \left(\exists!\, g,\quad y \gg s\left(g\right).\mathord{\text{asHom}} = z\right), \\
\mathord{\text{IsGaloisCovering}}\left(c, s\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma isGaloisCovering_of_complex_points [Countable R] [Algebra R ℂ] (hR :
  ∀ k [Field.{0} k] [CharZero k] (f : R →+* k),
  Injective f) (b : ∀ g, (s g).asHom ≫ c = c) (hc : AlgebraicGeometry.Surjective c.left)
    (o : ∀ y z :
  specOver R ℂ ⟶ W, y ≫ c = z ≫ c → ∃! g, y ≫ (s g).asHom = z) : IsGaloisCovering c s
```

## `IsGaloisCovering.smoothOfRelativeDimension_baseChange`

> Let W → Z be a Galois cover (`IsGaloisCovering`) over a domain R, W proper and reduced, Z
> separated and smooth of relative dimension d. Then W ×_R k is smooth of relative dimension d
> for every field k ⊇ R of characteristic 0.

**Lemma**

For any parameter of type $\mathord{\text{IsGaloisCovering}}\left(c, s\right)$ $G$, parameter $d$, parameter $k$, assuming an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and an instance of $\mathord{\text{IsReduced}}\left(\mathord{\text{W.left}}\right)$ is available and an instance of $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{Z.hom}}\right)$ is available and $k$ is a field and an instance of $\mathord{\text{CharZero}}\left(k\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(R, k\right)$ is available and an instance of $\mathord{\text{FaithfulSMul}}\left(R, k\right)$ is available, $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{snd}}\left(\mathord{\text{W.hom}}, \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\left(R, k\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; G : \mathord{\text{IsGaloisCovering}}\left(c, s\right),\; d,\; \left[\mathord{\text{IsReduced}}\left(\mathord{\text{W.left}}\right)\right],\; \left[\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{Z.hom}}\right)\right],\; k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{CharZero}}\left(k\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, k\right)\right],\; \left[\mathord{\text{FaithfulSMul}}\left(R, k\right)\right], \\
\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{snd}}\left(\mathord{\text{W.hom}}, \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\left(R, k\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma IsGaloisCovering.smoothOfRelativeDimension_baseChange [IsDomain R]
    (G : IsGaloisCovering c s) d
  [IsReduced W.left] [SmoothOfRelativeDimension d Z.hom] k [Field k] [CharZero k] [Algebra R k]
  [FaithfulSMul R k] : SmoothOfRelativeDimension d (snd W.hom (specMap (algebraMap R k)))
```

## `IsNullHecke`

> If b is supported on regular elements, finitely many marked pairs contribute and, for all
> α ∈ O_E^ν, the b-weighted z^h-coefficients of the local terms `localTerm` at 2α sum to 0.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 174)**

```lean
def IsNullHecke ν h (b : heckeAlgebra n ℂ 𝔑) := IsRegularHecke b → ∀ α : Fin ν → _, (countTerm True
  b 1).support.Finite ∧ ∑ᶠ x, countTerm True b (localTerm (2 * α) · · |>.coeff h) x = 0
```

## `OccursInWeight`

> θ occurs in weight h: for every linear combination p of words with p(θ) = 1,
> `IsNullHecke` fails in weight h for some b·p(τ), b in the Hecke algebra.

This declaration is shown in the original Lean. Expected ), found ↿.

**Lean declaration (line 179)**

```lean
def OccursInWeight a ν (θ : SafePlace 𝔑 → ℕ → ℂ) h := ∀ s (c : List _ → ℂ), ∑ L ∈ s,
  c L * (L.map ↿θ).prod = 1 →
  ¬∀ b : heckeAlgebra (Fin a) .., IsNullHecke ν h (b * ∑ L ∈ s, c L • (L.map tauHecke).prod)
```

## `Model.isNullHecke_of_isNullFamily`

> Let 𝔑 be neat and b in the Hecke algebra, with function f on cosets. If on all deep levels i
> of the model the combinations ∑ f(q)[m_α ∘ u_{i,q}] satisfy `IsNullFamily` in weight h
> for all α, then `IsNullHecke` holds for b in weight h.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 190)**

```lean
lemma Model.isNullHecke_of_isNullFamily (hN : IsNeat n 𝔑) {b : heckeAlgebra _ ℂ 𝔑} {h}
  (hF : ∀ᶠ i in .atTop, ∀ α, IsNullFamily (X.leg i ⟦·.out⟧ ≫ X.m α) (heckeCosetFn b) X.d h) :
  IsNullHecke ν h b := fun hr α ↦ let f := heckeCosetFn b
  have o (c : f.support) := heckeAlgebra.mem_GUPlus_of_ne_zero (by aesop : f c.1.out ≠ 0)
  (hF.and (.all (X.eventually_translate ∅ <| o ·))).exists.elim fun i ⟨hF, ok⟩ ↦ by
  let B (z : GL n E) j := 1 - (2 * α j).val • z.1
  let L x z j := (frameLattice x).comap (realVecAction (B z j)).toAddMonoidHom
  let Q x z j := _ ⧸ (frameLattice x).addSubgroupOf (L x z j)
  have hd {x z} (h : f (γ z x) ≠ 0) j : frameLattice x ≤ L x z j ∧ (B z j).det ≠ 0 ∧
    Nat.card (Q x z j) = ∏ σ : E →+* ℂ, σ (B z j).det := ?_
  let Fx p (t : _ × _) := f (γ t.1 (x p)) ≠ 0 ∧ p.reflection = eigenReflection True t.1 t.2 ∧ ∀ j,
    p.P j ∈ L p.x t.1 j
  choose q hq using X.point_surjective i
  obtain ⟨hF, g⟩ := hF _ _, X.covering i
  extract_lets S at hF
  have ra c {p} z : (act p ⟨_, o c⟩ (2 * α)).IsLevelIso (levelGU _ 𝔑) z p ↔ γ z p.x = c.1 ∧ ratConj
    z p.reflection = p.reflection ∧ ∀ j, p.P j ∈ L p.x z j := by simp +zetaDelta [act,
                      sub_mem_comm_iff, Quotient.mk_eq_iff_out.trans QuotientGroup.leftRel_apply]
  have e c y := by simpa only [*, ← point_leg] using
    (X.point_eq_iff i _ (q y)).trans (exists_congr (ra c))
  choose! r hs un using fun s (h : s ∈ S) ↦ (((e ..).1 h.symm).elim fun z ⟨e, H⟩ ↦
    ((isReflection_eigenReflection (hr (e ▸ (f.3 _).1 s.1.2))).2 _ (ModuliPoint.isReflection _)
    H.1).elim fun μ U ↦ ⟨(z, μ), by grind, fun t a ↦ by grind
    [mul_inv_eq_one.1 (hN.2 (isSignedFrame _) (by simpa [← a.2, QuotientGroup.eq] using e)
    (by simpa [a.1.2] using H.1))]⟩ : ∃! t, Fx (q s.2.1) t ∧ γ t.1 (q s.2.1).x = s.1.1)
  let cl := Quotient.mk (MulAction.orbitRel (GL n E) (MarkedTriple (levelGU n 𝔑) n))
  have fix {p q z t} (hz : p.IsLevelIso _ z q) (h : Fx p t) : Fx q (z * t.1 * z⁻¹, t.2) :=
    have k := heckeAlgebra.heckeCosetFn_conj hz.mem_level ▸ by simpa using h.1
    ⟨k, by simp [← hz.reflection_eq, h.2], fun j ↦ (add_mem_cancel_left
      ((hd k _).1 (hz.sub_mem_lattice j))).1 (by simpa +zetaDelta [-sub_mulVec, mul_sub,
      sub_mul] using realVecAction_mem_frameLattice hz.mem_level.2.1.isIntMatrix (h.2.2 j))⟩
  have H {p q s t} (h : Fx p t) (hs : Fx q s) : cl (p.x, t) = cl (q.x, s) ↔ ∃ w,
    q.IsLevelIso (levelGU _ 𝔑) w {p with P j := realVecAction w (q.P j)} ∧ (w * s.1 * w⁻¹, s.2) =
    t := Quotient.eq.trans (exists_congr fun w ↦ Prod.ext_iff.trans (.symm (and_congr_left fun e ↦
    .trans (by simp [hs.2, h.2, ← e]) (QuotientGroup.eq.symm.trans comm))))
  have hc {p z δ} (e : X.point i p ≫ _ = z) := g.1 δ ▸ (reassoc_of% e) _
  have bij p {t} (h : Fx p t) : {s ∈ S | cl ((q s.2.1).x, r s) = cl (p.x, t)}.BijOn (·.2.1) (.range
    fun u : (∀ j, Q p.x t.1 j) × _ ↦
      X.point i {p with P j := (u.1 j).out} ≫ (X.deck i u.2).asHom) :=
    ⟨fun s ⟨m, a⟩ ↦ ((H h (hs s m).1).1 a.symm).elim fun w ⟨R, e⟩ ↦ let u j : Q .. := ⟦⟨_, (e ▸ fix
    R (hs s m).1).2.2 j⟩⟧; (g.3 ℂ _ _ congr($((hq _ ▸ (X.point_eq_iff i _ {p with P j :=
      (u j).out}).2 ⟨w, R.mem_level, R.reflection_eq, (eq_iff_sub_mem.1 <| u
      · |>.out_eq.symm :)⟩ :).symm).1)).exists.imp' (u, ·) fun _ _ ↦ by ext; tauto,
          fun ⟨c, ⟨y⟩⟩ a ⟨c', ⟨_⟩⟩ b E ↦ by
    cases E
    obtain ⟨w, R, e⟩ := (H (hs _ b.1).1 (hs _ a.1).1).1 (b.2.trans a.2.symm)
    cases hN.2 (isSignedFrame _) R.mem_level R.reflection_eq
    congr 1
    exact Subtype.ext ((hs _ a.1).2.symm.trans (.trans (by simp [← e]) (hs _ b.1).2)),
      fun y ⟨P, E⟩ ↦
    ((point_eq_iff ..).1 (hc (hq y ▸ E :))).elim fun w R ↦ have a := fix R ⟨h.1, by simp [h.2]⟩
    have m := ((e ⟨_, (f.3 _).2 a.1⟩ y).2 ⟨_, rfl, by simp [a.2], a.2.2⟩).symm
    ⟨⟨_, ⟨y⟩⟩, ⟨m,
      un ⟨_, ⟨y⟩⟩ m _ ⟨a, rfl⟩ ▸ (H a h).2 ⟨w, ⟨R.mem_level, R.reflection_eq, by simp⟩, rfl⟩⟩, rfl⟩⟩
  have hP {p t} (h : Fx p t) : (localTerm (2 * α) t.1.1.charpoly t.2).eval 1 = Nat.card (∀ j, Q p.x
    t.1 j) := by simp [hd h.1, B, lieRoots, apply_ite, RingHom.map_det, localTerm,
    (numberedRoots ..).injective]
  obtain ⟨fS, sum⟩ := hF _ (hs · · |>.elim fun h k ↦ ⟨hq _ ▸ X.tangent i _ _ _ _ _ (ok _).1 (hr h.1)
    h.2.1 ((ra ..).2 ⟨k, by simp [h.2]⟩), by simp [hP h, hd h.1]⟩)
  have sup {w} : (countTerm _ b w).support ⊆ _ := fun c hc ↦ ((ite_ne_right_iff.1 hc).imp_right
    left_ne_zero_of_mul).elim fun h₂ h₃ ↦
    ((bij ⟨_, _, 0, h₂, (isReflection_eigenReflection (hr h₃)).1 _⟩ ⟨h₃, by
    simp⟩).surjOn ⟨(0, 1), rfl⟩).imp fun _ ↦ (·.1.imp_right (·.trans (by simp; exact c.out_eq)))
  use (fS.image _).subset sup, Set.indicator_eq_self.2 sup ▸ (finsum_mem_def ..).symm.trans
    (finsum_image_eq_zero_of_fibers fS _ sum (hs · · |>.elim fun a k ↦ by
    rw [countTerm_mk, ite_eq_left (a.2.1 ▸ isSignedFrame _), k, card_congr (bij _ a).equiv,
      Nat.card_range_of_injective, card_prod, cast_mul, hP a, div_div]
    rintro ⟨u⟩ ⟨v⟩ e
    cases (((point_eq_iff ..).1 ((hc e).trans (hc rfl).symm)).elim fun w R ↦
      funext (Quotient.out_equiv_out
      |>.1 <| by simpa [leftRel_apply, neg_add_eq_sub, hN.2 (isSignedFrame _) R.mem_level
                   R.reflection_eq] using! R.sub_mem_lattice ·) : v = u)
    simpa using (g.3 ℂ _ _ congr($(hc e).1)).unique congr($e.1) rfl))
  let F := (realVecAction (B z j)).restrictScalars ℂ
  let G := 1 + -2 • ((realVecAction ((α j).1 • z.1)).restrictScalars ℤ).restrict fun _ ↦
    realVecAction_mem_frameLattice (by
    simpa using! mul_mem (coe_mem_Ô _) <| (heckeAlgebra.mem_GUPlus_of_ne_zero h).2 · ·)
  have hG y : F y.1 = G y := by simp +zetaDelta [mul_smul, map_ofNat]; rfl
  have hf := let c := Module.finBasis ..; show (F.restrictScalars ℝ).det = (G.toMatrix c c).det by
    simp [det_apply', hG, ← det_toMatrix (c.ofZLatticeBasis ℝ), toMatrix_apply].trans_ne (by
    rw [Int.cast_ne_zero, map_add, toMatrix_one, map_smul, det_one_add_smul]; omega)
  obtain ⟨le, dL⟩ := (hG ⟨·, ·⟩ ▸ (G _).2), show F.det = _ by erw [det_restrictScalars,
    det_toLin', ← cmEmbedding.map_det, det_pi (LinearMap.mul ℂ ℂ <| Φ · _)]
  exact ⟨le, (hf <| by simp [det_restrictScalars, dL, ·]), (relIndex_comap_lattice le
    (equivOfDetNeZero _ hf).injective).trans (by simp [dL, prod_embeddings_eq_prod_pairs])⟩
```

## Lean context

```lean
noncomputable section

open CategoryTheory AlgebraicGeometry Limits RingHom Over Set Scheme IsArtinianRing Pi pullback
  CommRingCat Ideal Quotient Algebra TensorProduct Function Finset Module Spec OverMorphism
  FormallyUnramified LocallyQuasiFinite IsOpenImmersion IsLocalization IsIntegralClosure Fint

variable {S} {b : Spec ⟨ℂ⟩ ⟶ S} {J A : Type} [Finite J] {Z : J → _} (F : ∀ j, A → (Over.mk b ⟶ Z j))

attribute [instance] ReducedClosure.isClosedImmersion

variable {F} (C : ReducedClosure F) {J' Z' F'} [Finite J'] {C' : @ReducedClosure S b J' A _ Z' F'}

variable {R : CommRingCat} {W Z : Over (Spec R)} [IsProper W.hom] [IsSeparated Z.hom]
  {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* End W}

attribute [local instance 10] Quotient.field rightAlgebra finitePresentation_of_projective
  IsFinite.of_isProper_of_locallyQuasiFinite finite_of_free

open NumberField Matrix Polynomial LinearMap Nat ModuliPoint QuotientAddGroup

variable {E} [Field E] [CMBase E] {d₀ n} [Fintype n] [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν} {R :
  _} (X : Model n d₀ 𝔑 ν R) [Nonempty n]

attribute [local simp] mul_assoc ratConj_eigenReflection isLevelIso_iff map_smul'
  Matrix.map_sub prod_ne_zero_iff
  eval_prod eval_multiset_prod charpoly_map det_one_sub_smul_eq_prod_roots Nat.card_pi
```
