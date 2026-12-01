# Mathematical notes on `SemisimpleReps.lean`

Source file `src/Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a
> lattice (known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).
> 
> This file: Wedderburn tools, Brauer-Nesbitt, Clifford, representation from a trace, continuity from
> the trace.

## `PiMat`

> The product ∏_i M_{d_i}(k) of the matrix rings of sizes d_i over k, for a finite family of
> natural numbers d_i.

**Abbreviation**

Given parameter $k$, parameter of type $\mathord{\text{Fin}}\left(m\right) \to \mathbb{N}$ $d$, define $\mathord{\text{PiMat}}\left(k, d\right)$ as $\forall\, i,\quad \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(d\left(i\right)\right), \mathord{\text{Fin}}\left(d\left(i\right)\right), k\right)$.

$$
\mathord{\text{PiMat}}\left(k, d\right) = \forall\, i,\quad \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(d\left(i\right)\right), \mathord{\text{Fin}}\left(d\left(i\right)\right), k\right)
$$

**Lean declaration (line 20)**

```lean
abbrev PiMat k (d : Fin m → ℕ) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) k
```

## `blockDiagonalAlgHom`

> The R-algebra homomorphism from ∏_i M_{m_i}(R) to matrices indexed by the disjoint union of
> the m_i, sending a family of square matrices to the block diagonal matrix.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 24)**

```lean
@[simps!] noncomputable def blockDiagonalAlgHom {R o} {m : o → Type} [CommRing R] [DecidableEq o]
  [Fintype o] [∀ i, Fintype (m i)] : (∀ i, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i, m i) (Σ i,
  m i) R := .mk' (by use! blockDiagonal' <;> simp [Pi.mul_def]) (by simp)
```

## `piMatrixUnit`

> The element of the product of matrix algebras M_{d_i}(k) that is the matrix unit E_ab in
> factor i and zero elsewhere; a, b default to 0.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 30)**

```lean
noncomputable abbrev piMatrixUnit i (a b : Fin (d i) := 0) : PiMat k d := single i (single a b 1)
```

## `sum_piMatrixUnit`

**Lemma**

$\sum_{i} \sum_{a} \left(\mathord{\text{piMatrixUnit}}\left(i, a, a\right) : \mathord{\text{PiMat}}\left(k, d\right)\right)$ equals $1$.

$$
\sum_{i} \sum_{a} \left(\mathord{\text{piMatrixUnit}}\left(i, a, a\right) : \mathord{\text{PiMat}}\left(k, d\right)\right) = 1
$$

**Lean declaration (line 32)**

```lean
lemma sum_piMatrixUnit : ∑ i, ∑ a, (piMatrixUnit i a a : PiMat k d) = 1
```

## `trace_of_idempotent`

**Lemma**

For any parameter of type $\mathord{\text{IsIdempotentElem}}\left(p\right)$ $e$, $\mathord{\text{p.trace}}$ equals $\mathord{\text{p.rank}}$ and ($p$ equals $0$ if and only if $\mathord{\text{p.trace}}$ equals $0$).

$$
\begin{gathered}
\forall\, e : \mathord{\text{IsIdempotentElem}}\left(p\right), \\
\mathord{\text{p.trace}} = \mathord{\text{p.rank}} \land \left(p = 0 \iff \mathord{\text{p.trace}} = 0\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma trace_of_idempotent (e : IsIdempotentElem p) : p.trace = p.rank ∧ (p = 0 ↔ p.trace = 0)
```

## `isIdempotentElem_map_piMatrixUnit`

**Lemma**

For any parameter of type $\mathord{\text{PiMat}}\left(k, d\right) \mathbin{\text{→ₐ}_{k}} B$ $f$, parameter $i$, $\mathord{\text{IsIdempotentElem}}\left(f\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f : \mathord{\text{PiMat}}\left(k, d\right) \mathbin{\text{→ₐ}_{k}} B,\; i, \\
\mathord{\text{IsIdempotentElem}}\left(f\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma isIdempotentElem_map_piMatrixUnit (f : PiMat k d →ₐ[k] B) i :
  IsIdempotentElem (f (piMatrixUnit i))
```

## `IsTraceNondeg.of_span_piMat`

**Lemma**

For any parameter $s$, assuming $\mathord{\text{span}}\left(k, \mathord{\text{.range}}\left(s\right)\right)$ equals $\top$ (denoted by $u$) and For any parameter $g$, $f'\left(s\left(g\right)\right)$ equals $r\left(g\right)$ (denoted by $e$), $\mathord{\text{IsTraceNondeg}}\left(r\right)$ holds.

$$
\begin{gathered}
\forall\, s,\; u : \mathord{\text{span}}\left(k, \mathord{\text{.range}}\left(s\right)\right) = \top,\; e : \forall\, g,\quad f'\left(s\left(g\right)\right) = r\left(g\right), \\
\mathord{\text{IsTraceNondeg}}\left(r\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma IsTraceNondeg.of_span_piMat {s} (u : span k (.range s) = ⊤) (e : ∀ g, f' (s g) = r g) :
    IsTraceNondeg r
```

## `exists_rep_of_trace`

**Lemma**

For any parameter of type $G \mathbin{\text{→*}} \mathord{\text{PiMat}}\left(k, d\right)$ $s$, parameter of type $\mathord{\text{PiMat}}\left(k, d\right) \mathbin{\text{→ₗ}_{k}} k$ $\tau$, assuming $\mathord{\text{span}}\left(k, \mathord{\text{.range}}\left(s\right)\right)$ equals $\top$ (denoted by $u$) and For any parameter $x$, $y$, $\tau\left(x \cdot y\right)$ equals $\tau\left(y \cdot x\right)$ (denoted by $c$) and For any parameter $i$, There exists natural number $m$ such that $\tau\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right)$ equals $m$ (denoted by $h$) and $\tau\left(1\right)$ equals $\mathord{\text{card}}\left(n\right)$ (denoted by $e$), There exists parameter $r$ such that $\mathord{\text{IsTraceNondeg}}\left(\left(n := n\right), r\right)$ holds and (For any parameter $g$, $r\left(g\right).1.\mathord{\text{trace}}$ equals $\tau\left(s\left(g\right)\right)$).

$$
\begin{gathered}
\forall\, s : G \mathbin{\text{→*}} \mathord{\text{PiMat}}\left(k, d\right),\; u : \mathord{\text{span}}\left(k, \mathord{\text{.range}}\left(s\right)\right) = \top,\; \tau : \mathord{\text{PiMat}}\left(k, d\right) \mathbin{\text{→ₗ}_{k}} k,\; c : \forall\, x, y,\quad \tau\left(x \cdot y\right) = \tau\left(y \cdot x\right),\; h : \forall\, i,\quad \exists\, m\in \mathbb{N},\quad \tau\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right) = m,\; e : \tau\left(1\right) = \mathord{\text{card}}\left(n\right), \\
\exists\, r,\quad \mathord{\text{IsTraceNondeg}}\left(\left(n := n\right), r\right) \land \left(\forall\, g,\quad r\left(g\right).1.\mathord{\text{trace}} = \tau\left(s\left(g\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma exists_rep_of_trace {s : G →* PiMat k d} (u : span k (.range s) = ⊤) (τ : PiMat k d →ₗ[k] k)
  (c : ∀ x y, τ (x * y) = τ (y * x)) (h : ∀ i, ∃ m : ℕ, τ (piMatrixUnit i) = m) (e : τ 1 = card n) :
    ∃ r, IsTraceNondeg (n := n) r ∧ ∀ g, (r g).1.trace = τ (s g)
```

## `intertwiner`

> For algebra maps f, f' from the product of M_{d_i}(k) to matrix algebras and matrices U_i,
> the matrix Σ_i Σ_a f(E^i_{a0}) U_i f'(E^i_{0a}).

**Definition**

Given parameter of type $\mathord{\text{\_}} \to \mathord{\text{Matrix}}\left(N, n, k\right)$ $U$, define $\mathord{\text{intertwiner}}\left(U\right)$ as $\sum_{i} \sum_{a} f\left(\mathord{\text{piMatrixUnit}}\left(i, a\right)\right) \cdot U\left(i\right) \cdot f'\left(\mathord{\text{piMatrixUnit}}\left(i, 0, a\right)\right)$.

$$
\mathord{\text{intertwiner}}\left(U\right) = \sum_{i} \sum_{a} f\left(\mathord{\text{piMatrixUnit}}\left(i, a\right)\right) \cdot U\left(i\right) \cdot f'\left(\mathord{\text{piMatrixUnit}}\left(i, 0, a\right)\right)
$$

**Lean declaration (line 68)**

```lean
noncomputable def intertwiner (U : _ → Matrix N n k) := ∑ i, ∑ a,
  f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 a)
```

## `intertwiner_mul_piMatrixUnit`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 75)**

```lean
lemma intertwiner_mul_piMatrixUnit U i a
  b : let x := f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b)
  intertwiner f f' U * f' (piMatrixUnit i a b) = x ∧ f (piMatrixUnit i a b) * intertwiner f f' U =
    x := by simp_all [intertwiner,
  ← map_mul, ← (f _).mul_assoc (f _), eq_comm, sum_eq_single i, sum_eq_single a, sum_eq_single b]
```

## `mul_intertwiner`

**Lemma**

For any parameter $U$, $z$, $f\left(z\right) \cdot \mathord{\text{intertwiner}}\left(f, f', U\right)$ equals $\mathord{\text{intertwiner}}\left(f, f', U\right) \cdot f'\left(z\right)$.

$$
\begin{gathered}
\forall\, U, z, \\
f\left(z\right) \cdot \mathord{\text{intertwiner}}\left(f, f', U\right) = \mathord{\text{intertwiner}}\left(f, f', U\right) \cdot f'\left(z\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma mul_intertwiner U z : f z * intertwiner f f' U = intertwiner f f' U * f' z
```

## `exists_piMat_retract`

**Lemma**

assuming For any parameter $i$, $f'\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right).\mathord{\text{rank}}$ is less than or equal to $f\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right).\mathord{\text{rank}}$ (denoted by $h$), There exists parameter of type $\mathord{\text{Matrix}}\left(N, n, k\right)$ $P$, parameter of type $\mathord{\text{Matrix}}\left(n, N, k\right)$ $Q$ such that $Q \cdot P$ equals $1$ and (For any parameter $z$, $f\left(z\right) \cdot P$ equals $P \cdot f'\left(z\right)$).

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad f'\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right).\mathord{\text{rank}} \le f\left(\mathord{\text{piMatrixUnit}}\left(i\right)\right).\mathord{\text{rank}}, \\
\exists\, P : \mathord{\text{Matrix}}\left(N, n, k\right),\;Q : \mathord{\text{Matrix}}\left(n, N, k\right),\quad Q \cdot P = 1 \land \left(\forall\, z,\quad f\left(z\right) \cdot P = P \cdot f'\left(z\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma exists_piMat_retract (h : ∀ i, (f' (piMatrixUnit i)).rank ≤ (f (piMatrixUnit i)).rank) :
    ∃ (P : Matrix N n k) (Q : Matrix n N k), Q * P = 1 ∧ ∀ z, f z * P = P * f' z
```

## `HasSemiprimeSpan`

> The span of ρ(G) in B is semiprime: any x in it with x ρ(g) x = 0 for all g is zero.

**Definition of the proposition**

For any parameter $x$, if $x$ belongs to $\mathord{\text{span}}\left(k, \mathord{\text{.range}}\left(\rho\right)\right)$ and (For any parameter $g$, $x \cdot \rho\left(g\right) \cdot x$ equals $0$), then $x$ equals $0$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{span}}\left(k, \mathord{\text{.range}}\left(\rho\right)\right)\;\Longrightarrow \\
\left(\forall\, g,\quad x \cdot \rho\left(g\right) \cdot x = 0\right)\;\Longrightarrow \\
x = 0
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
def HasSemiprimeSpan := ∀ x ∈ span k (.range ρ), (∀ g, x * ρ g * x = 0) → x = 0
```

## `exists_wedderburn`

> Wedderburn–Clifford: k algebraically closed of characteristic 0, B finite-dimensional, f(H)
> normal, no nonzero x in span ρ(G) with xρ(G)x = 0. Then ρ∘f = F∘s with s(H) spanning a
> finite product of matrix algebras and F an injective algebra map into B.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 105)**

```lean
lemma exists_wedderburn (f : H →* G) (h : HasSemiprimeSpan k ρ) (hf :
  f.range.Normal := by exact ⟨by simp⟩) : ∃ b d,
  ∃ (_ : ∀ i : Fin b, NeZero (d i)) (s : H →* PiMat k d) (F : _ →ₐ[k] B), (∀ i, F (piMatrixUnit i) ≠
  0) ∧ span k (Set.range s) = ⊤ ∧ ∀ g, F (s g) = ρ (f g) := let A := adjoin k (Set.range (ρ.comp f))
  have u := MonoidHom.mclosure_range (ρ.comp f) ▸ adjoin_eq_span k _
  have := of_finite k A
  have c g : A ≤ A.comap (MulSemiringAction.toAlgHom k B (toConjAct (ρ.toHomUnits g))) :=
    adjoin_le fun _ ⟨y, _⟩ ↦ subset_adjoin ((hf.1 _ ⟨y, rfl⟩ g).imp (by aesop))
  have ⟨_, d, h, ⟨e⟩⟩ := (isSemisimpleRing_iff_jacobson.2
    ((eq_bot_or_exists_atom_le _).resolve_right fun ⟨_, a, l⟩ ↦ a.bot_lt.2 fun (x : A) m ↦
    x.ext (h _ (span_mono (by simp) (u.le x.2)) fun g ↦ by
    simpa [units_smul_def, mul_assoc, Subtype.ext_iff] using (a.2 _ (FG.of_finite.jacobson_smul_lt
      a.1)).le (smul_mem_smul (@Ring.le_comap_jacobson _ _ _ _ (.restrict _ _ _ (c g⁻¹)) ⟨(⟨⟨_, c g
      ·.2⟩, by aesop⟩)⟩ _ (l m)) m)))).exists_algEquiv_pi_matrix_of_isAlgClosed k
  have e : A ≃ₐ[k] PiMat k d := by convert! e
  ⟨_, _, h, .comp e ((ρ.comp f).codRestrict A (by bound)), A.val.comp e.symm, by
  erw [Set.range_comp e, span_image e.toLinearMap, (span_range_subtype_eq_top_iff ..).2 u.symm]
  simp [← ext_iff, Matrix.single]⟩
```

## `IsTraceNondeg.hasSemiprimeSpan`

> Let r: G → GL_n(k) have non-degenerate trace form on the span of r(G). Then any x in that span
> with x r(g) x = 0 for all g is zero.

**Lemma**

For any parameter of type $\mathord{\text{IsTraceNondeg}}\left(r\right)$ $h$, $\mathord{\text{HasSemiprimeSpan}}\left(k, \mathord{\text{coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(r\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsTraceNondeg}}\left(r\right), \\
\mathord{\text{HasSemiprimeSpan}}\left(k, \mathord{\text{coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(r\right)\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma IsTraceNondeg.hasSemiprimeSpan (h : IsTraceNondeg r) :
  HasSemiprimeSpan k ((coeHom _).comp r)
```

## `IsTraceNondeg.comp`

> Clifford's theorem: over an algebraically closed field of characteristic zero, if r: G →
> GL_n(k) is semisimple (trace form non-degenerate on its span) and f: H → G has normal image,
> then r ∘ f is semisimple in the same sense.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 134)**

```lean
lemma IsTraceNondeg.comp (h : IsTraceNondeg r) (f : H →* G) (hf :
  f.range.Normal := by simp <;> infer_instance) :
  IsTraceNondeg (r.comp f) := let ⟨_, _, _, _, F, h⟩ := exists_wedderburn _ f h.hasSemiprimeSpan hf
  h.2.elim (of_span_piMat F)
```

## `IsTraceNondeg.exists_conj_of_trace_eq`

> Let k be algebraically closed of characteristic 0, B finite-dimensional, r satisfy
> `IsTraceNondeg`, ρ: G → B satisfy `HasSemiprimeSpan`, and φ: B → M_n(k) be an algebra map. If tr
> r = tr φρ, then r(g)P = Pφ(ρ(g)) for some invertible P.
> 
> Known result: this is the Brauer–Nesbitt theorem.

**Lemma**

For any parameter of type $\mathord{\text{IsTraceNondeg}}\left(r\right)$ $h$, parameter of type $B \mathbin{\text{→ₐ}_{k}} \mathord{\text{\_}}$ $\varphi$, parameter of type $\mathord{\text{HasSemiprimeSpan}}\left(k, \rho\right)$ $j$, assuming For any parameter $g$, $r\left(g\right).1.\mathord{\text{trace}}$ equals $\varphi\left(\rho\left(g\right)\right).\mathord{\text{trace}}$ (denoted by $t$), There exists parameter of type $\mathord{\text{GL}}\left(n, k\right)$ $P$ such that For any parameter $g$, $r\left(g\right).1 \cdot P$ equals $P \cdot \varphi\left(\rho\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsTraceNondeg}}\left(r\right),\; \varphi : B \mathbin{\text{→ₐ}_{k}} \mathord{\text{\_}},\; j : \mathord{\text{HasSemiprimeSpan}}\left(k, \rho\right),\; t : \forall\, g,\quad r\left(g\right).1.\mathord{\text{trace}} = \varphi\left(\rho\left(g\right)\right).\mathord{\text{trace}}, \\
\exists\, P : \mathord{\text{GL}}\left(n, k\right),\quad \forall\, g,\quad r\left(g\right).1 \cdot P = P \cdot \varphi\left(\rho\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma IsTraceNondeg.exists_conj_of_trace_eq (h : IsTraceNondeg r) (φ : B →ₐ[k] _) (j :
  HasSemiprimeSpan k ρ) (t : ∀ g, (r g).1.trace = (φ (ρ g)).trace) : ∃ P : GL n k, ∀ g, (r g).1 *
  P = P * φ (ρ g)
```

## `IsTraceNondeg.continuous_of_trace`

> A representation r of a topological group into GL_n(k), k a field with a ring topology, with
> non-degenerate trace form on the span of its image, is continuous as soon as its trace is
> continuous.

**Lemma**

For any parameter of type $\mathord{\text{IsTraceNondeg}}\left(r\right)$ $h$, parameter of type $\mathord{\text{Continuous}}\left(\left(r\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right)\right)$ $\mathord{\text{hc}}$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(k\right)$ is available and an instance of $\mathord{\text{IsTopologicalRing}}\left(k\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{IsTopologicalGroup}}\left(G\right)$ is available, $\mathord{\text{Continuous}}\left(r\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(k\right)\right],\; \left[\mathord{\text{IsTopologicalRing}}\left(k\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{IsTopologicalGroup}}\left(G\right)\right],\; h : \mathord{\text{IsTraceNondeg}}\left(r\right),\; \mathord{\text{hc}} : \mathord{\text{Continuous}}\left(\left(r\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right)\right), \\
\mathord{\text{Continuous}}\left(r\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma IsTraceNondeg.continuous_of_trace [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace
  G] [IsTopologicalGroup G] (h : IsTraceNondeg r) (hc : Continuous (r · |>.1.trace)) :
  Continuous r
```

## Lean context

```lean
open Algebra ConjAct Fintype IsArtinianRing LinearMap Matrix Pi Submodule Units

attribute [local simp ←] single_mul_left

attribute [local simp] sum_sigma Matrix.mul_assoc Matrix.mul_sum Matrix.sum_mul

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [Fintype N] {m} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

variable {p : Matrix n n k} (f : PiMat k d →ₐ[k] Matrix N N k) (f' : PiMat k d →ₐ[k] Matrix n n k)
  [CharZero k] [IsAlgClosed k] [Ring B] [Group H] [Algebra k B] [Module.Finite k B] (ρ : G →* B)

attribute [local ext] ext_linearMap

omit [CharZero k] [IsAlgClosed k] [Module.Finite k B] in

omit [∀ i, NeZero (d i)] in

section

omit [CharZero k] [IsAlgClosed k]

end

variable (k) in

omit [CharZero k] [IsAlgClosed k] in

omit [CharZero k] [IsAlgClosed k] in
```
