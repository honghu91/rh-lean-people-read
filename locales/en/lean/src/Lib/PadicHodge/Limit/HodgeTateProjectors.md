# Mathematical notes on `HodgeTateProjectors.lean`

Source file `src/Lib/PadicHodge/Limit/HodgeTateProjectors.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Limits of crystalline representations with bounded weights are crystalline (known
> result; see Lib.PadicHodge.Limit.LocalLimit).
> 
> Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known result;
> see Lib.PadicHodge.BlochKato.BlochKato).
> 
> This file: Crystalline cocycles modulo p^m: continuity, kernel of reduction, stability under
> corestriction. Hodge–Tate projectors of crystalline lattices with bounded weights have rank-free
> bounded denominators.

## `pPowMultiples`

> For a natural number m, the Z_p-submodule p^m T of T, the image of multiplication by p^m.

**Abbreviation**

Given parameter $m$, define $\mathord{\text{pPowMultiples}}\left(m\right)$ as $\mathord{\text{lsmul}}\left(\mathord{\text{ℤ\_}}\left[p\right], T, p^{m}\right).\mathord{\text{range.toAddSubgroup}}$.

$$
\mathord{\text{pPowMultiples}}\left(m\right) = \mathord{\text{lsmul}}\left(\mathord{\text{ℤ\_}}\left[p\right], T, p^{m}\right).\mathord{\text{range.toAddSubgroup}}
$$

**Lean declaration (line 26)**

```lean
abbrev pPowMultiples m := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup
```

## `index_pPowMultiples`

> For a finite free Z_p-module T, the quotient T/p^mT has (p^m)^d elements, where d is the
> rank of T.

**Lemma**

For any parameter $m$, $\mathord{\text{pPowMultiples}}\left(T, m\right).\mathord{\text{index}}$ equals $\left(p^{m}\right)^{\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)}$.

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{pPowMultiples}}\left(T, m\right).\mathord{\text{index}} = \left(p^{m}\right)^{\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)}
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
@[simp] lemma index_pPowMultiples m : (pPowMultiples T m).index = (p ^ m) ^ finrank ℤ_[p] T
```

## `zmodPowToUnits`

> A chosen injective homomorphism from Z_p/p^m to the multiplicative group of Q̄_p, written
> additively.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 37)**

```lean
def zmodPowToUnits m : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) := (rootPowHom
  ..).1.comp (Ideal.Quotient.lift _ (toZModPow m) (by simp [← ker_toZModPow])).toAddMonoidHom
```

## `map_cyclotomicGp_smul`

**Lemma**

For any parameter of type $\mu \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\mathord{\text{PadicAlgCl}}\left(p\right)\right)$ $f$, parameter $n$, parameter $x$, $g$, assuming an instance of $\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mu\right)$ is available and For any parameter $x$, $p^{n} \cdot f\left(x\right)$ equals $0$ (denoted by $h$), $f\left(\mathord{\text{cyclotomicGp}}\left(g\right).1 \cdot x\right)$ equals $\mathord{\text{unitsRep}}\left(g, f\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mu\right)\right],\; f : \mu \mathbin{\text{→+}} \mathord{\text{DiscreteUnits}}\left(\mathord{\text{PadicAlgCl}}\left(p\right)\right),\; n,\; h : \forall\, x,\quad p^{n} \cdot f\left(x\right) = 0,\; x, g, \\
f\left(\mathord{\text{cyclotomicGp}}\left(g\right).1 \cdot x\right) = \mathord{\text{unitsRep}}\left(g, f\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma map_cyclotomicGp_smul [Module ℤ_[p] μ] (f : μ →+ DiscreteUnits (PadicAlgCl p)) {n} (h : ∀ x,
  p ^ n • f x = 0) x g : f ((cyclotomicGp g).1 • x) = unitsRep g (f x)
```

## `nsmul_zmodPowToUnits`

**Lemma**

For any parameter $x$, $p^{m} \cdot \mathord{\text{zmodPowToUnits}}\left(m, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, x, \\
p^{m} \cdot \mathord{\text{zmodPowToUnits}}\left(m, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma nsmul_zmodPowToUnits x :
  p ^ m • zmodPowToUnits m x = 0
```

## `crysCocycles.continuous_comp`

> Let j: Γ → G_p be an open embedding and T potentially crystalline, finite free over Z_p. For an
> additive map q from T to a group μ with any topology, values killed by p^m, and x in Z_f(T), the map
> q∘x is continuous.

**Lemma**

For any parameter of type $T \mathbin{\text{→+}} \mu$ $q$, parameter $x$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(\mu\right)$ is available and For any parameter $y$, $p^{m} \cdot q\left(y\right)$ equals $0$ (denoted by $k$) and $x$ belongs to $\mathord{\text{crysCocycles}}\left(\rho\right)$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{Continuous}}\left(q \circ x\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(\mu\right)\right],\; q : T \mathbin{\text{→+}} \mu,\; k : \forall\, y,\quad p^{m} \cdot q\left(y\right) = 0,\; x,\; \mathord{\text{hx}} : x \in \mathord{\text{crysCocycles}}\left(\rho\right), \\
\mathord{\text{Continuous}}\left(q \circ x\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma crysCocycles.continuous_comp [TopologicalSpace μ] (q : T →+ μ) (k : ∀ y, p ^ m • q y = 0)
    {x} (hx : x ∈ crysCocycles ρ) : Continuous (q ∘ x)
```

## `IsPotCrys.reducedCocycle`

> For T finite free over Z_p, potentially crystalline, j an open embedding, q: T → V
> equivariant with kernel p^m T: the additive map c ↦ q∘c from Z_f(T) to Z¹(V).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 63)**

```lean
abbrev IsPotCrys.reducedCocycle : crysCocycles ρ →+ Z1 V.ρ :=
  .codRestrict ((q.compLeft Γ).domRestrict _) _ fun ⟨_, u⟩ ↦ ⟨continuous_comp hj h q
  (by simpa [le, ← map_nsmul, ← cast_smul_eq_nsmul ℤ_[p]] using k.ge) u, by simp_all [apply_mul u]⟩
```

## `IsPotCrys.ker_reducedCocycle`

> Let T be finite free over Z_p and potentially crystalline, j an open embedding, q: T → V
> additive and equivariant with kernel p^m T. Then the map `IsPotCrys.reducedCocycle` induced by q on
> crystalline cocycles has kernel p^m Z_f(T).

**Lemma**

$\mathord{\text{h.reducedCocycle}}\left(\mathord{\text{hj}}, e, k\right).\mathord{\text{ker}}$ equals $\mathord{\text{pPowMultiples}}\left(\mathord{\text{\_}}, m\right)$.

$$
\mathord{\text{h.reducedCocycle}}\left(\mathord{\text{hj}}, e, k\right).\mathord{\text{ker}} = \mathord{\text{pPowMultiples}}\left(\mathord{\text{\_}}, m\right)
$$

**Lean declaration (line 70)**

```lean
lemma IsPotCrys.ker_reducedCocycle : (h.reducedCocycle hj e k).ker =
  pPowMultiples _ m
```

## `IsPotCrys.holdsCorestrictions`

> Let Γ be compact, j an open embedding, T finite free over Z_p and potentially crystalline,
> q: T → V onto, equivariant, with kernel p^m T, U ⊂ Γ open. Then q∘Z_f(T) contains the
> coboundaries and a corestriction of each cocycle in q∘Z_f(T|U).

**Lemma**

For any parameter of type $\mathord{\text{Surjective}}\left(q\right)$ $o$, parameter of type $\mathord{\text{OpenSubgroup}}\left(\Gamma\right)$ $U$, parameter of type $\mathord{\text{IsOpenEmbedding}}\left(\mathord{\text{toGp.comp}}\left(\mathord{\text{U.subtype}}\right)\right)$ $\mathord{\text{hU}}$, assuming an instance of $\mathord{\text{CompactSpace}}\left(\Gamma\right)$ is available, $\mathord{\text{V.HoldsCorestrictions}}\left(U, \left(\mathord{\text{reducedCocycle}}\left(\left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{\_}}, \left\langle \mathord{\text{hU.2}} \right\rangle \right\rangle\right), \mathord{\text{hU}}, \mathord{\text{h.comp}}\left(\mathord{\text{\_}}\right), \left(e\left(\mathord{\cdot}\right)\right), k\right)\right).\mathord{\text{range}}, \mathord{\text{h.reducedCocycle}}\left(\mathord{\text{hj}}, e, k\right).\mathord{\text{range}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CompactSpace}}\left(\Gamma\right)\right],\; o : \mathord{\text{Surjective}}\left(q\right),\; U : \mathord{\text{OpenSubgroup}}\left(\Gamma\right),\; \mathord{\text{hU}} : \mathord{\text{IsOpenEmbedding}}\left(\mathord{\text{toGp.comp}}\left(\mathord{\text{U.subtype}}\right)\right), \\
\mathord{\text{V.HoldsCorestrictions}}\left(U, \left(\mathord{\text{reducedCocycle}}\left(\left(\mathord{\text{𝒥}} := \left\langle \mathord{\text{\_}}, \left\langle \mathord{\text{hU.2}} \right\rangle \right\rangle\right), \mathord{\text{hU}}, \mathord{\text{h.comp}}\left(\mathord{\text{\_}}\right), \left(e\left(\mathord{\cdot}\right)\right), k\right)\right).\mathord{\text{range}}, \mathord{\text{h.reducedCocycle}}\left(\mathord{\text{hj}}, e, k\right).\mathord{\text{range}}\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma IsPotCrys.holdsCorestrictions [CompactSpace Γ] (o : Surjective q) {U : OpenSubgroup Γ} (hU :
    IsOpenEmbedding (toGp.comp U.subtype)) :
  V.HoldsCorestrictions U (reducedCocycle (𝒥 := ⟨_, ⟨hU.2⟩⟩) hU (h.comp _)
  (e ·) k).range (h.reducedCocycle hj e k).range
```

## `exists_uniform_trace_sum_eq_jump`

> Uniform reading of jumps, for j of open image. Some t in C_p, depending only on j, n, w,
> works for all crystalline lattices T with jumps in [0,n], bases ε and x in T: there are z_s,
> |z_s| ≤ 1, with t Σ z_s γ(tr u(ε_s)) the multiplicity of the jump w of r at γ, whenever r is
> potentially crystalline, u(gy) = r(g)u(y), u(x) = 1.

**Lemma**

For any parameter $p$, parameter $\Gamma$, parameter $n$, $w$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and $\Gamma$ is a group and an instance of $\mathord{\text{OverGp}}\left(\Gamma, p\right)$ is available, There exists parameter $t$ such that For any type $T$, $\iota$, parameter of type $\mathord{\text{Basis}}\left(\iota, \mathord{\text{ℤ\_}}\left[p\right], T\right)$ $\varepsilon$, parameter $\rho$, parameter $x$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(T\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)$ is available and $\iota$ is a finite type, if $\mathord{\text{IsCrystallineUpTo}}\left(\left(R := \mathord{\text{ℤ\_}}\left[p\right]\right), n, \rho\right)$ holds, then There exists parameter of type $\iota \to \mathord{\text{ℂ\_}}\left[p\right]$ $z$ such that (For any parameter $s$, $\left\lVert z\left(s\right) \right\rVert$ is less than or equal to $1$) and (For any parameter $\gamma$, parameter of type $\mathord{\text{PadicRep}}\left(\Gamma, p\right)$ $r$, parameter of type $T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}}$ $u$, if (For any parameter $g$, $y$, $u\left(\rho\left(g, y\right)\right)$ equals $\mathord{\text{r.rep}}\left(g\right).1 \cdot u\left(y\right)$) and $u\left(x\right)$ equals $1$ and $\mathord{\text{IsPotCrys}}\left(\mathord{\text{matrixRep}}\left(\mathord{\text{r.rep}}\right)\right)$ holds, then $t \cdot \left(\sum_{s} z\left(s\right) \cdot \gamma\left(u\left(\varepsilon\left(s\right)\right).\mathord{\text{trace}}\right)\right)$ equals $\mathord{\text{jump}}\left(\mathord{\text{matrixRep}}\left(\mathord{\text{r.rep}}\right), \gamma, w\right)$).

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; \Gamma,\; \left[\mathord{\text{Group}}\left(\Gamma\right)\right],\; \left[\mathord{\text{𝒥}} : \mathord{\text{OverGp}}\left(\Gamma, p\right)\right],\; n, w, \\
\exists\, t,\quad \forall\, T, \iota : \mathord{\text{Type}},\;\left[\mathord{\text{AddCommGroup}}\left(T\right)\right],\;\left[\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)\right],\;\left[\mathord{\text{Fintype}}\left(\iota\right)\right],\;\varepsilon : \mathord{\text{Basis}}\left(\iota, \mathord{\text{ℤ\_}}\left[p\right], T\right),\;\rho,\;x,\quad \mathord{\text{IsCrystallineUpTo}}\left(\left(R := \mathord{\text{ℤ\_}}\left[p\right]\right), n, \rho\right) \Longrightarrow \left(\exists\, z : \iota \to \mathord{\text{ℂ\_}}\left[p\right],\quad \left(\forall\, s,\quad \left\lVert z\left(s\right) \right\rVert \le 1\right) \land \left(\forall\, \gamma,\;r : \mathord{\text{PadicRep}}\left(\Gamma, p\right),\;u : T \mathbin{\text{→ₗ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}},\quad \left(\forall\, g, y,\quad u\left(\rho\left(g, y\right)\right) = \mathord{\text{r.rep}}\left(g\right).1 \cdot u\left(y\right)\right) \Longrightarrow u\left(x\right) = 1 \Longrightarrow \mathord{\text{IsPotCrys}}\left(\mathord{\text{matrixRep}}\left(\mathord{\text{r.rep}}\right)\right) \Longrightarrow t \cdot \left(\sum_{s} z\left(s\right) \cdot \gamma\left(u\left(\varepsilon\left(s\right)\right).\mathord{\text{trace}}\right)\right) = \mathord{\text{jump}}\left(\mathord{\text{matrixRep}}\left(\mathord{\text{r.rep}}\right), \gamma, w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma exists_uniform_trace_sum_eq_jump {p} [ThePrime p] Γ [Group Γ] [𝒥 : OverGp Γ p] n w : ∃ t,
  ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (ε : Basis ι ℤ_[p] T) {ρ} x,
  IsCrystallineUpTo (R := ℤ_[p]) n ρ → ∃ z : ι → ℂ_[p], (∀ s, ‖z s‖ ≤ 1) ∧ ∀ γ (r :
  PadicRep Γ p) (u : T →ₗ[ℤ_[p]] _), (∀ g y, u (ρ g y) = (r.rep g).1 * u y) → u x = 1 →
  IsPotCrys (matrixRep r.rep) → t * ∑ s, z s * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w
```

## Lean context

```lean
noncomputable section

section

open Module Nat crysCocycles PadicInt LinearMap LE DiscreteModule Function Classical AddSubgroup
  Fint Topology

variable {p} [ThePrime p] {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T]
  [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

variable (T) in

variable (h : IsPotCrys ρ) {S} [CommRing S] {V : DiscreteModule S Γ} {q : T →+ V} {m}

include hj h

variable (e : ∀ g x, q (ρ g x) = V.ρ g (q x)) (k : q.ker = pPowMultiples T m)

end

open Module Matrix IsScalarTower RingHom Function Algebra Submodule.Quotient BdRPlus algebraMap
```
