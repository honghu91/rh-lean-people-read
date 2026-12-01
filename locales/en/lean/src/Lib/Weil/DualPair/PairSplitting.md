# Mathematical notes on `PairSplitting.lean`

Source file `src/Lib/Weil/DualPair/PairSplitting.lean`

Declarations identified: 55.
Declarations shown in the original Lean: 21.

See the Lean context at the end for file-level parameters and notation.

> Known result: Adelic Weil representation of a unitary group and the invariant theta functional.
> The form here treats CM fields with enough roots of unity, a splitting character and a self-dual
> rank-one lattice, and it uses no polarisation. Vectors are integrable coefficients against a vacuum,
> the vacuum coefficient fixes the splitting, and the sign of the finite cocycle comes from a
> congruence modulo 4. Source: A. Weil, Sur certains groupes d'opérateurs unitaires, Acta Math. 111
> (1964), n° 16-19 Thm 4, n° 41 Thm 6; S. Kudla, Splitting metaplectic covers of dual reductive pairs,
> Israel J. Math. 87 (1994) 361-401; H. Reiter, Metaplectic Groups and Segal Algebras, LNM 1382 (1989)
> (space of data, after H. Feichtinger, On a new Segal algebra, Monatsh. Math. 92 (1981)); E. Zelenov,
> p-adic Heisenberg group and Maslov index, Comm. Math. Phys. 155 (1993) 489-502, Prop. 4 (cocycle of
> three lattices); Robinson and Rawnsley, Mem. AMS 410 (1989) (real normalisation).
> 
> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: Rational points of the unitary group fix the theta functional, by doubling. Kronecker
> coordinates of rational maps on the Hom space; invertible Gram matrix. Dual pair acting on Hom(S,T):
> determinants, continuity, unitarity, automorphy of theta kernels. Mixed model for a dual pair: Levi
> and unipotent action, theta expansion.

## `Space.theta_omega_ratEmbed_of_mul_k`

**Lemma**

For any parameter of type $U\left(\mathord{\text{V.J}}\right)$ $\gamma$, parameter of type $\mathord{\text{V.Splitting}}\left(\mathord{\text{stdSpace}}\left(E, \mathord{\text{Empty}}\right), p\right)$ $D$, parameter of type $\mathord{\text{GL}}\left(p, E\right)$ $a$, parameter $f$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $\mathord{\text{γ.1.1}} \cdot \mathord{\text{D.k}}$ equals $\mathord{\text{D.k}} \cdot \mathord{\text{a.1}}$ (denoted by $h$), $\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(\mathord{\text{V.ratEmbed}}\left(\gamma\right), f\right)\right)$ equals $\mathord{\text{V.θ}}\left(f\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \gamma : U\left(\mathord{\text{V.J}}\right),\; D : \mathord{\text{V.Splitting}}\left(\mathord{\text{stdSpace}}\left(E, \mathord{\text{Empty}}\right), p\right),\; a : \mathord{\text{GL}}\left(p, E\right),\; h : \mathord{\text{γ.1.1}} \cdot \mathord{\text{D.k}} = \mathord{\text{D.k}} \cdot \mathord{\text{a.1}},\; f, \\
\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(\mathord{\text{V.ratEmbed}}\left(\gamma\right), f\right)\right) = \mathord{\text{V.θ}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma Space.theta_omega_ratEmbed_of_mul_k [WeilData E] (γ : U V.J) (D :
  V.Splitting (stdSpace E Empty) p) (a : GL p E)
  (h : γ.1.1 * D.k = D.k * a.1) f : V.θ (V.ω (V.ratEmbed γ) f) = V.θ f
```

## `Space.theta_omega_ratEmbed`

> The theta functional is invariant under rational points: θ(ω(γ)f) = θ(f) for every γ in the
> rational unitary group of V and every f in 𝒮(V).

**Lemma**

For any parameter of type $U\left(\mathord{\text{V.J}}\right)$ $\gamma$, parameter $f$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(\mathord{\text{V.ratEmbed}}\left(\gamma\right), f\right)\right)$ equals $\mathord{\text{V.θ}}\left(f\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \gamma : U\left(\mathord{\text{V.J}}\right),\; f, \\
\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(\mathord{\text{V.ratEmbed}}\left(\gamma\right), f\right)\right) = \mathord{\text{V.θ}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma Space.theta_omega_ratEmbed [WeilData E] (γ : U V.J) f
    : V.θ (V.ω (V.ratEmbed γ) f) = V.θ f
```

## `Space.hom_point_inv_mul_kronecker`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 69)**

```lean
lemma Space.hom_point_inv_mul_kronecker {m m'} (A : Matrix n' m' E) (B : Matrix m n₁ E) :
  (V'.hom T).x⁻¹.1 * (A ⊗ₖ Bᵀ).map toAdele =
  (T.x⁻¹.1 * A.map toAdele) ⊗ₖ (B.map toAdele * V'.x.1)ᵀ := by simp [hom, map_kronecker]
```

## `Space.instInvertibleMatrixJ`

**Typeclass instance**

provide an instance of $\mathord{\text{Invertible}}\left(\mathord{\text{V.J}}\right)$.

$$
\mathord{\text{Invertible}}\left(\mathord{\text{V.J}}\right)
$$

**Lean declaration (line 73)**

```lean
noncomputable instance Space.instInvertibleMatrixJ : Invertible V.J
```

## `vecToMat_matToVec`

**Lemma**

For any parameter $x$, $\mathord{@}\mathord{\text{vecToMat}}\left(m, m', R, \mathord{\text{matToVec}}\left(x\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{@}\mathord{\text{vecToMat}}\left(m, m', R, \mathord{\text{matToVec}}\left(x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
@[simp] lemma vecToMat_matToVec x : @vecToMat m m' R (matToVec x) = x
```

## `matToVec_vecToMat`

**Lemma**

For any parameter $y$, $\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, \mathord{\text{vecToMat}}\left(y\right)\right)$ equals $y$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, \mathord{\text{vecToMat}}\left(y\right)\right) = y
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
@[simp] lemma matToVec_vecToMat y : @matToVec m m' R (vecToMat y) = y
```

## `matToVec_add`

**Lemma**

For any parameter $x$, $y$, assuming an instance of $\mathord{\text{Add}}\left(R\right)$ is available, $\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, x + y\right)$ equals $\mathord{\text{matToVec}}\left(x\right) + \mathord{\text{matToVec}}\left(y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Add}}\left(R\right)\right],\; x, y, \\
\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, x + y\right) = \mathord{\text{matToVec}}\left(x\right) + \mathord{\text{matToVec}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
@[simp] lemma matToVec_add [Add R] x y : @matToVec m m' R (x + y) = matToVec x + matToVec y
```

## `matToVec_zero`

**Lemma**

assuming an instance of $\mathord{\text{Zero}}\left(R\right)$ is available, $\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, 0\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Zero}}\left(R\right)\right], \\
\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, 0\right) = 0
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
@[simp] lemma matToVec_zero [Zero R] : @matToVec m m' R 0 = 0
```

## `matToVec_smul`

**Lemma**

For any parameter $M$, parameter of type $M$ $c$, parameter $x$, assuming an instance of $\mathord{\text{SMul}}\left(M, R\right)$ is available, $\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, c \cdot x\right)$ equals $c \cdot \mathord{\text{matToVec}}\left(x\right)$.

$$
\begin{gathered}
\forall\, M,\; \left[\mathord{\text{SMul}}\left(M, R\right)\right],\; c : M,\; x, \\
\mathord{@}\mathord{\text{matToVec}}\left(m, m', R, c \cdot x\right) = c \cdot \mathord{\text{matToVec}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
@[simp] lemma matToVec_smul {M} [SMul M R] (c : M) x : @matToVec m m' R (c • x) = c • matToVec x
```

## `star_dot_matToVec`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 88)**

```lean
@[simp] lemma star_dot_matToVec [Semiring R] [StarRing R] [Fintype m] x y :
    star (@matToVec m n R x) ⬝ᵥ matToVec y = trace (xᴴ * y) := sum_prod_type_right _
```

## `kronecker_mulVec_eq_matToVec`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 91)**

```lean
@[local simp] lemma kronecker_mulVec_eq_matToVec {l l' R : Type*} [CommSemiring R] [Fintype m]
  [Fintype m'] (A : Matrix l' m' R) (B : Matrix m l R) x : A ⊗ₖ Bᵀ *ᵥ x = matToVec (A * vecToMat x *
  B) := by simpa [A.mul_assoc] using! kronecker_mulVec_vec Bᵀ (vecToMat x)ᵀ A
```

## `G.mat_onHom`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 100)**

```lean
@[simp] lemma G.mat_onHom : (onHom p).mat = p.2.mat ⊗ₖ p.1⁻¹.matᵀ := rfl
```

## `G.onHom_mulVec`

> The image of a pair (g, h) in the unitary group of Hom(S,T) acts on an adelic vector x, read
> as an n′ × n matrix, by x ↦ hxg⁻¹.

**Lemma**

For any parameter $x$, $\mathord{\text{onHom}}\left(p\right).\mathord{\text{mat}} \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\mathord{\text{matToVec}}\left(\mathord{\text{p.2.mat}} \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{p.1}}^{-1}.\mathord{\text{mat}}\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{onHom}}\left(p\right).\mathord{\text{mat}} \cdot \mathord{\text{ᵥ}}\left(x\right) = \mathord{\text{matToVec}}\left(\mathord{\text{p.2.mat}} \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{p.1}}^{-1}.\mathord{\text{mat}}\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma G.onHom_mulVec x : (onHom p).mat *ᵥ x = matToVec (p.2.mat * vecToMat x * p.1⁻¹.mat)
```

## `G.continuous_onHom`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{onHom}} : \mathord{\text{\_}} \to G\left(E, \mathord{\text{homSigns}}\left(\mathord{\text{s₁}}, s'\right)\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{onHom}} : \mathord{\text{\_}} \to G\left(E, \mathord{\text{homSigns}}\left(\mathord{\text{s₁}}, s'\right)\right)\right)\right)
$$

**Lean declaration (line 106)**

```lean
@[fun_prop] lemma G.continuous_onHom : Continuous (onHom : _ → G E (homSigns s₁ s'))
```

## `G.onHom_eq`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 109)**

```lean
lemma G.onHom_eq : onHom p =
    (fun w ↦ pairHom _ s₁ (p.1.1 w, p.2.1 w), U.kron (one_mul 1) (by simp) (p.1.2, p.2.2)) := rfl
```

## `G.onHom_snd`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 112)**

```lean
lemma G.onHom_snd : (onHom p).2.1.1 = p.2.2 ⊗ₖ p.1.2⁻¹.1.1ᵀ := rfl
```

## `G.coe_det`

**Lemma**

$\mathord{\text{g.det.1}}$ equals $\mathord{\text{g.mat.det}}$.

$$
\mathord{\text{g.det.1}} = \mathord{\text{g.mat.det}}
$$

**Lean declaration (line 114)**

```lean
@[simp] lemma G.coe_det : g.det.1 = g.mat.det
```

## `G.onHom_fin`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 116)**

```lean
lemma G.onHom_fin g h : let k : G E (homSigns s₁ s') := onHom ((1, g), 1, h); k = (1, k.2) := by
  simp [onHom_eq]; rfl
```

## `G.det_snd`

**Lemma**

$\mathord{\text{g.det.1.2}}$ equals $\mathord{\text{g.2.1.1.det}}$.

$$
\mathord{\text{g.det.1.2}} = \mathord{\text{g.2.1.1.det}}
$$

**Lean declaration (line 119)**

```lean
@[simp↓] lemma G.det_snd : g.det.1.2 = g.2.1.1.det
```

## `G.continuous_det`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{det}} : G\left(E, s'\right) \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{det}} : G\left(E, s'\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 121)**

```lean
@[fun_prop] lemma G.continuous_det :
    Continuous (det : G E s' → _)
```

## `G.det_onHom`

**Lemma**

$\mathord{\text{onHom}}\left(p\right).\mathord{\text{det}}$ equals $\mathord{\text{p.2.det}}^{\mathord{\text{card}}\left(\mathord{\text{n₁}}\right)} \cdot \left(\mathord{\text{p.1.det}}^{-1}\right)^{\mathord{\text{card}}\left(n'\right)}$.

$$
\mathord{\text{onHom}}\left(p\right).\mathord{\text{det}} = \mathord{\text{p.2.det}}^{\mathord{\text{card}}\left(\mathord{\text{n₁}}\right)} \cdot \left(\mathord{\text{p.1.det}}^{-1}\right)^{\mathord{\text{card}}\left(n'\right)}
$$

**Lean declaration (line 124)**

```lean
lemma G.det_onHom : (onHom p).det =
  p.2.det ^ card n₁ * p.1.det⁻¹ ^ card n'
```

## `det_fst`

**Lemma**

$\mathord{\text{g.det.1.1}}$ equals $w \mapsto \mathord{\text{g.1}}\left(w\right).1.1.\mathord{\text{det}}$.

$$
\mathord{\text{g.det.1.1}} = \left(w \mapsto \mathord{\text{g.1}}\left(w\right).1.1.\mathord{\text{det}}\right)
$$

**Lean declaration (line 127)**

```lean
@[simp↓] lemma det_fst : g.det.1.1 = fun w ↦ (g.1 w).1.1.det
```

## `det_atPlace`

**Lemma**

For any parameter $w$, $\mathord{\text{g.det.1.2}}\left(w\right)$ equals $\mathord{\text{g.2.atPlace}}\left(w\right).1.\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{g.det.1.2}}\left(w\right) = \mathord{\text{g.2.atPlace}}\left(w\right).1.\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
@[simp↓] lemma det_atPlace w : g.det.1.2 w = (g.2.atPlace w).1.det
```

## `Space.vecAtPoint_hom`

> For a rational n′ × n matrix x, the adelic vector attached to it in the space Hom(S,T) is
> the matrix x_T⁻¹ x x_S, with x_S, x_T the points of S and T.

**Lemma**

For any parameter $x$, $\mathord{\text{S.hom}}\left(T\right).\mathord{\text{vecAtPoint}}\left(\mathord{\text{matToVec}}\left(x\right)\right)$ equals $\mathord{\text{matToVec}}\left(\mathord{\text{T.ratMap}}\left(S, x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{S.hom}}\left(T\right).\mathord{\text{vecAtPoint}}\left(\mathord{\text{matToVec}}\left(x\right)\right) = \mathord{\text{matToVec}}\left(\mathord{\text{T.ratMap}}\left(S, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma Space.vecAtPoint_hom x : (S.hom T).vecAtPoint (matToVec x) = matToVec (T.ratMap S x)
```

## `G.onHom_mem_Gamma`

**Lemma**

For any parameter $h$, if $g$ belongs to $\mathord{\text{S.Γ}}$ and $h$ belongs to $\mathord{\text{T.Γ}}$, then $\mathord{\text{onHom}}\left(\left(g, h\right)\right)$ belongs to $\mathord{\text{S.hom}}\left(T\right).\Gamma$.

$$
\begin{gathered}
\forall\, h, \\
g \in \mathord{\text{S.Γ}}\;\Longrightarrow \\
h \in \mathord{\text{T.Γ}}\;\Longrightarrow \\
\mathord{\text{onHom}}\left(\left(g, h\right)\right) \in \mathord{\text{S.hom}}\left(T\right).\Gamma
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma G.onHom_mem_Gamma {h} : g ∈ S.Γ → h ∈ T.Γ → onHom (g, h) ∈ (S.hom T).Γ
```

## `pairChar_apply`

**Lemma**

$\mathord{\text{pairChar}}\left(a, b, p\right)$ equals $\mathord{\text{a.1}}\left(\mathord{\text{p.2.det}}\right) \cdot \left(\mathord{\text{b.1}}\left(\mathord{\text{p.1.det}}\right) : \mathbb{C}\right)^{-1}$.

$$
\mathord{\text{pairChar}}\left(a, b, p\right) = \mathord{\text{a.1}}\left(\mathord{\text{p.2.det}}\right) \cdot \left(\mathord{\text{b.1}}\left(\mathord{\text{p.1.det}}\right) : \mathbb{C}\right)^{-1}
$$

**Lean declaration (line 153)**

```lean
@[simp] lemma pairChar_apply : pairChar a b p = a.1 p.2.det * (b.1 p.1.det : ℂ)⁻¹
```

## `AutChar.apply_det_ratEmbed`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{a.1}}\left(\mathord{\text{S.ratEmbed}}\left(\gamma\right).\mathord{\text{det}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{a.1}}\left(\mathord{\text{S.ratEmbed}}\left(\gamma\right).\mathord{\text{det}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
@[simp] lemma AutChar.apply_det_ratEmbed γ :
    a.1 (S.ratEmbed γ).det = 1
```

## `pairWeil_apply`

**Lemma**

For any parameter $f$, $\mathord{\text{pairWeil}}\left(S, T, a, b, p, f\right)$ equals $\mathord{\text{pairChar}}\left(a, b, p\right) \cdot \omega\left(\mathord{\text{\_}}, \mathord{\text{onHom}}\left(p\right), f\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, p, f\right) = \mathord{\text{pairChar}}\left(a, b, p\right) \cdot \omega\left(\mathord{\text{\_}}, \mathord{\text{onHom}}\left(p\right), f\right)
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
@[local simp] lemma pairWeil_apply f : pairWeil S T a b p f = pairChar a b p • ω _ (onHom p) f
```

## `continuous_pairWeil`

**Lemma**

$\mathord{\text{Continuous}}\left(q \mapsto \mathord{\text{pairWeil}}\left(S, T, a, b, \mathord{\text{Prod.fst}}\left(q\right), \mathord{\text{q.2}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(q \mapsto \mathord{\text{pairWeil}}\left(S, T, a, b, \mathord{\text{Prod.fst}}\left(q\right), \mathord{\text{q.2}}\right)\right)
$$

**Lean declaration (line 165)**

```lean
@[fun_prop] lemma continuous_pairWeil : Continuous fun q ↦ pairWeil S T a b (Prod.fst q) q.2
```

## `dataInner_pairWeil`

**Lemma**

For any parameter $f$, $f'$, $\mathord{\text{dataInner}}\left(\mathord{\text{\_}}, \mathord{\text{pairWeil}}\left(S, T, a, b, p, f\right), \mathord{\text{pairWeil}}\left(S, T, a, b, p, f'\right)\right)$ equals $\mathord{\text{dataInner}}\left(\mathord{\text{\_}}, f, f'\right)$.

$$
\begin{gathered}
\forall\, f, f', \\
\mathord{\text{dataInner}}\left(\mathord{\text{\_}}, \mathord{\text{pairWeil}}\left(S, T, a, b, p, f\right), \mathord{\text{pairWeil}}\left(S, T, a, b, p, f'\right)\right) = \mathord{\text{dataInner}}\left(\mathord{\text{\_}}, f, f'\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
@[simp] lemma dataInner_pairWeil f f' : dataInner _ (pairWeil S T a b p f) (pairWeil S T a b p f') =
  dataInner _ f f'
```

## `pairWeil_of_mem_Gamma`

> For rational points g of U(S) and h of U(T), every f in 𝒮(Hom(S,T)) and every adelic matrix
> x satisfy (ω_{a,b}(g,h)f)~(x) = f̃(h⁻¹xg).

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 173)**

```lean
lemma pairWeil_of_mem_Gamma {h} :
    g ∈ S.Γ → h ∈ T.Γ → ∀ f x, pairWeil S T a b (g, h) f x = f (h⁻¹.mat ⊗ₖ g.matᵀ *ᵥ x) := by
  rintro ⟨u, ⟨⟩⟩ ⟨v, ⟨⟩⟩ f x
  rw [← θ_ϱ, ← theta_omega_ratEmbed, (onHom_mem_Gamma S T ⟨u⁻¹, rfl⟩ ⟨v⁻¹, rfl⟩).choose_spec]
  simp [ω_ϱ, rep_apply_apply, ← map_mul]
```

## `pairTheta_mul`

**Lemma**

For any parameter $f$, $p$, $q$, $\mathord{\text{pairTheta}}\left(S, T, a, b, f, p \cdot q\right)$ equals $\mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{pairWeil}}\left(S, T, a, b, q, f\right), p\right)$.

$$
\begin{gathered}
\forall\, f, p, q, \\
\mathord{\text{pairTheta}}\left(S, T, a, b, f, p \cdot q\right) = \mathord{\text{pairTheta}}\left(S, T, a, b, \mathord{\text{pairWeil}}\left(S, T, a, b, q, f\right), p\right)
\end{gathered}
$$

**Lean declaration (line 179)**

```lean
lemma pairTheta_mul f p q : pairTheta S T a b f (p * q) =
  pairTheta S T a b (pairWeil S T a b q f) p
```

## `continuous_pairTheta`

> For spaces S, T and characters a, b of [U(1)], the theta kernel θ^{S,T}_{a,b}(f)(g,h) is
> jointly continuous in the datum f in 𝒮(Hom(S,T)) and the adelic group elements g, h.

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 184)**

```lean
@[fun_prop] lemma continuous_pairTheta : Continuous ↿(pairTheta S T a b) := by fun_prop [pairTheta]
```

## `Space.dualFrame`

> For a space T with adelic frame x, the invertible adelic matrix (x⁻¹)* ε, with inverse ε x*,
> where ε is the standard form of its signs.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 193)**

```lean
noncomputable def Space.dualFrame : GL n (𝔸 E) := by
  use S.x⁻¹.1ᴴ * stdForm E s, stdForm E s * S.xᴴ <;> simp [conjTranspose_nonsing_inv]

seal CStarMatrix
```

## `Space.varrho_pairWeil`

**Lemma**

For any parameter of type $\mathord{\text{Space}}\left(E, \mathord{\text{n₀}}, \mathord{\text{s₀}}\right)$ $T$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $a$, $b$, parameter $q$, $x$, $f$, $\mathord{\text{ϱ}}\left(\mathord{\text{\_}}, x, \mathord{\text{pairWeil}}\left(V, T, a, b, q, f\right)\right)$ equals $\mathord{\text{pairWeil}}\left(V, T, a, b, q, \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(\mathord{\text{q.2}}^{-1}.\mathord{\text{mat}} \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{q.1.mat}}\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, T : \mathord{\text{Space}}\left(E, \mathord{\text{n₀}}, \mathord{\text{s₀}}\right),\; a, b : \mathord{\text{AutChar}}\left(E\right),\; q, x, f, \\
\mathord{\text{ϱ}}\left(\mathord{\text{\_}}, x, \mathord{\text{pairWeil}}\left(V, T, a, b, q, f\right)\right) = \mathord{\text{pairWeil}}\left(V, T, a, b, q, \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(\mathord{\text{q.2}}^{-1}.\mathord{\text{mat}} \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{q.1.mat}}\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 202)**

```lean
lemma Space.varrho_pairWeil (T : Space E n₀ s₀) (a b : AutChar E) q x f :
  ϱ _ x (pairWeil V T a b q f) = pairWeil V T a b q
  (ϱ _ (matToVec (q.2⁻¹.mat * vecToMat x * q.1.mat)) f)
```

## `homSource`

> From a splitting (k, l, ι) of V over V₀, the splitting of Hom(V,T) over Hom(V₀,T) with
> frames J_T⁻¹⊗(k*J)ᵀ, 1⊗(l*J)ᵀ, 1⊗(J₀⁻¹ι*J)ᵀ; the first spans the maps killing k^⊥.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 210)**

```lean
noncomputable def homSource
    : (V.hom T).Splitting (V₀.hom T) (n' × p) := by use T.J⁻¹ ⊗ₖ (D.kᴴ * V.J)ᵀ, 1 ⊗ₖ (D.lᴴ * V.J)ᵀ,
      1 ⊗ₖ (V₀.J⁻¹ * D.iᴴ * V.J)ᵀ <;> (try rw [← conjTranspose_inj]) <;> cases D <;> simp_all; ring
```

## `homTarget`

> From a splitting (k, l, ι) of V over V₀, the splitting of Hom(T,V) over Hom(T,V₀) with
> frames k⊗J_Tᵀ, l⊗1, ι⊗1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 216)**

```lean
noncomputable def homTarget : (T.hom V).Splitting (T.hom V₀) (p × n') := by
  use D.k ⊗ₖ T.Jᵀ, D.l ⊗ₖ 1, D.i ⊗ₖ 1 <;> simp [D.card_eq]; ring
```

## `symm_homSource_zeroTerm_eq_integral`

> On Hom(V,T), the zero term for the splitting with k and l exchanged is the integral over
> adelic x of the terms f[x] of the mixed model.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 221)**

```lean
lemma symm_homSource_zeroTerm_eq_integral f : (D.symm.homSource T).zeroTerm f = ∫ x, (D.homSource
  T).mixedTerm x f := by set D := D.homSource T; ext y; erw [D.symm.zeroTerm_congr, ← (_ ∘L
  _).integral_comp_comm, zeroTerm_apply, quotMean_tsum_eq_integral _ _ ((_ ∘L _).integrable_comp
  (integrable_mixedTerm ..)) (isContPeriodic_along_k ..) fun x ↦ (Equiv.ofInjective _
  (@toAdele E ..).injective.comp_left).hasSum_iff.1 (by simpa using! D.hasSum_theta_mixedTerm (ϱ _
  (D.iAdelic *ᵥ y + D.lAdelic *ᵥ x) _))] <;> simp [symm, homSource, D, integrable_mixedTerm]
```

## `zeroTerm_homSource_congr`

**Lemma**

For any parameter of type $\mathord{\text{V.Splitting}}\left(\mathord{\text{\_}}, q\right)$ $D'$, assuming $\mathord{\text{D'.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.k}}$ equals $0$ (denoted by $\mathord{\text{hk}}$) and $\mathord{\text{D'.i}}$ equals $\mathord{\text{D.i}}$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{D'.homSource}}\left(T\right).\mathord{\text{zeroTerm}}$ equals $\mathord{\text{D.homSource}}\left(T\right).\mathord{\text{zeroTerm}}$.

$$
\begin{gathered}
\forall\, D' : \mathord{\text{V.Splitting}}\left(\mathord{\text{\_}}, q\right),\; \mathord{\text{hk}} : \mathord{\text{D'.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.k}} = 0,\; \mathord{\text{hi}} : \mathord{\text{D'.i}} = \mathord{\text{D.i}}, \\
\mathord{\text{D'.homSource}}\left(T\right).\mathord{\text{zeroTerm}} = \mathord{\text{D.homSource}}\left(T\right).\mathord{\text{zeroTerm}}
\end{gathered}
$$

**Lean declaration (line 233)**

```lean
lemma zeroTerm_homSource_congr {D' : V.Splitting _ q} (hk : D'.kᴴ * V.J * D.k = 0) (hi : D'.i =
  D.i) :
  (D'.homSource T).zeroTerm = (D.homSource T).zeroTerm
```

## `zeroTerm_homSource_comp`

**Lemma**

For any parameter $f$, $\mathord{\text{D.comp}}\left(D'\right).\mathord{\text{homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right)$ equals $\mathord{\text{D'.homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(\mathord{\text{D.homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{D.comp}}\left(D'\right).\mathord{\text{homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right) = \mathord{\text{D'.homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(\mathord{\text{D.homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 237)**

```lean
lemma zeroTerm_homSource_comp f : ((D.comp D').homSource T).zeroTerm f = (D'.homSource T).zeroTerm
  ((D.homSource T).zeroTerm f)
```

## `homSource_kAdelic`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 245)**

```lean
lemma homSource_kAdelic : (D.homSource T).kAdelic = ↑T.dualFrame⁻¹ ⊗ₖ D.lCoordᵀ := by simp
```

## `homSource_lAdelic`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 247)**

```lean
lemma homSource_lAdelic : (D.homSource T).lAdelic = ↑T.x⁻¹ ⊗ₖ D.kCoordᵀ := by simp
```

## `homSource_iAdelic`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 249)**

```lean
lemma homSource_iAdelic : (D.homSource T).iAdelic = 1 ⊗ₖ D.iCoordᵀ := by simp
```

## `homTarget_kAdelic`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 251)**

```lean
lemma homTarget_kAdelic : (D.homTarget T).kAdelic = D.kAdelic ⊗ₖ T.dualFrameᵀ := by simp
```

## `homTarget_iAdelic`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 253)**

```lean
lemma homTarget_iAdelic : (D.homTarget T).iAdelic = D.iAdelic ⊗ₖ 1 := by simp
```

## `sourceTerm`

> For an adelic n′×p matrix x, the map f ↦ f[x]: the zero term, along maps killing k^⊥, of
> ϱ(x̃)f, where x̃ ∈ Hom(V,T) has x̃k = x and kills l, ι.

**Definition**

Given parameter $x$, define $\mathord{\text{sourceTerm}}\left(x\right)$ as $\mathord{\text{D.homSource}}\left(T\right).\mathord{\text{zeroTerm}} \circ L\left(\mathord{\text{ϱ}}, \mathord{\text{\_}}, \mathord{\text{matToVec}}\left(x \cdot \mathord{\text{D.kCoord}}\right)\right)$.

$$
\mathord{\text{sourceTerm}}\left(x\right) = \mathord{\text{D.homSource}}\left(T\right).\mathord{\text{zeroTerm}} \circ L\left(\mathord{\text{ϱ}}, \mathord{\text{\_}}, \mathord{\text{matToVec}}\left(x \cdot \mathord{\text{D.kCoord}}\right)\right)
$$

**Lean declaration (line 266)**

```lean
noncomputable def sourceTerm x := (D.homSource T).zeroTerm ∘L ϱ _ (matToVec (x * D.kCoord))
```

## `sourceTerm_eq_mixedTerm`

> For an adelic n′×p matrix x and x_T the point of T, the map `Space.Splitting.sourceTerm` at
> x_T⁻¹x equals the mixed model of the induced splitting `Space.Splitting.homSource` of Hom(V,T) at x,
> read as a vector indexed by pairs.

**Lemma**

For any parameter $x$, $\mathord{\text{D.sourceTerm}}\left(T, \mathord{\text{T.x}}^{-1}.1 \cdot x\right)$ equals $\mathord{\text{D.homSource}}\left(T\right).\mathord{\text{mixedTerm}}\left(\mathord{\text{matToVec}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{D.sourceTerm}}\left(T, \mathord{\text{T.x}}^{-1}.1 \cdot x\right) = \mathord{\text{D.homSource}}\left(T\right).\mathord{\text{mixedTerm}}\left(\mathord{\text{matToVec}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 274)**

```lean
lemma sourceTerm_eq_mixedTerm x : D.sourceTerm T (T.x⁻¹.1 * x) =
  (D.homSource T).mixedTerm (matToVec x)
```

## `hasSum_theta_sourceTerm`

> For split V and any datum f on Hom(V,T), θ(f) is the convergent sum of the θ(f[x]) over
> rational n'×p matrices x, read in the adelic coordinates of T, f[x] being the term of x in
> the mixed model.

**Lemma**

For any parameter $f$, $\mathord{\text{HasSum}}\left(x \mapsto \theta\left(\mathord{\text{\_}}, \mathord{\text{D.sourceTerm}}\left(T, \mathord{\text{T.x}}^{-1}.1 \cdot \mathord{\text{.map}}\left(x, \mathord{\text{toAdele}}\right), f\right)\right), \theta\left(\mathord{\text{\_}}, f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{HasSum}}\left(x \mapsto \theta\left(\mathord{\text{\_}}, \mathord{\text{D.sourceTerm}}\left(T, \mathord{\text{T.x}}^{-1}.1 \cdot \mathord{\text{.map}}\left(x, \mathord{\text{toAdele}}\right), f\right)\right), \theta\left(\mathord{\text{\_}}, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 280)**

```lean
lemma hasSum_theta_sourceTerm f :
  HasSum (fun x ↦ θ _ (D.sourceTerm T (T.x⁻¹.1 * .map x toAdele) f)) (θ _ f)
```

## `sourceTerm_varrho`

**Lemma**

For any parameter $x$, $y$, $f$, $\mathord{\text{D.sourceTerm}}\left(T, x, \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(y\right), f\right)\right)$ equals $\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(\frac{j}{2}\right) \cdot \left(\left(y \cdot \mathord{\text{D.lAdelic}}\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s'\right) \cdot \left(x + x + y \cdot \mathord{\text{D.kAdelic}}\right)\right).\mathord{\text{trace}}\right).1 \cdot \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(y \cdot \mathord{\text{D.iAdelic}}\right), \mathord{\text{D.sourceTerm}}\left(T, x + y \cdot \mathord{\text{D.kAdelic}}, f\right)\right)$.

$$
\begin{gathered}
\forall\, x, y, f, \\
\mathord{\text{D.sourceTerm}}\left(T, x, \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(y\right), f\right)\right) = \mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(\frac{j}{2}\right) \cdot \left(\left(y \cdot \mathord{\text{D.lAdelic}}\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s'\right) \cdot \left(x + x + y \cdot \mathord{\text{D.kAdelic}}\right)\right).\mathord{\text{trace}}\right).1 \cdot \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(y \cdot \mathord{\text{D.iAdelic}}\right), \mathord{\text{D.sourceTerm}}\left(T, x + y \cdot \mathord{\text{D.kAdelic}}, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 284)**

```lean
lemma sourceTerm_varrho x y f : D.sourceTerm T x (ϱ _ (matToVec y) f) =
  (stdAddChar E (toAdele (j / 2) * ((y * D.lAdelic)ᴴ * stdForm E
  s' * (x + x + y * D.kAdelic)).trace)).1 • ϱ _ (matToVec (y * D.iAdelic))
  (D.sourceTerm T (x + y * D.kAdelic) f)
```

## `chiAdelic_unitary`

**Lemma**

For any parameter of type $\mathord{\text{unitary}}\left(\mathord{\text{𝔸}}\left(E\right)\right)$ $u$, $\mathord{\text{chiAdelic}}\left(\mathord{\text{Unitary.toUnits}}\left(u\right)\right)$ equals $\mathord{\text{upsilonU1.1}}\left(u\right)$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{unitary}}\left(\mathord{\text{𝔸}}\left(E\right)\right), \\
\mathord{\text{chiAdelic}}\left(\mathord{\text{Unitary.toUnits}}\left(u\right)\right) = \mathord{\text{upsilonU1.1}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 290)**

```lean
@[simp↓] lemma chiAdelic_unitary (u : unitary (𝔸 E)) : chiAdelic (Unitary.toUnits u) =
  upsilonU1.1 u
```

## `det_eq_divStar_mul`

**Lemma**

$\mathord{\text{g.det}}$ equals $\mathord{\text{divStar}}\left(\mathord{\text{m.det}}\right) \cdot \mathord{\text{g₀.det}}$.

$$
\mathord{\text{g.det}} = \mathord{\text{divStar}}\left(\mathord{\text{m.det}}\right) \cdot \mathord{\text{g₀.det}}
$$

**Lean declaration (line 296)**

```lean
lemma det_eq_divStar_mul : g.det = divStar m.det * g₀.det
```

## `homSource_zeroTerm_pairWeil`

> Suppose gk = km, m ∈ GL_p(𝔸), and gι = ιg₀ + kc. On Hom(V,T), ev ω_{aυ^p,b}(g,h)f = χ_T(det
> m)⁻¹ |det m|^(n′/2) ω_{a,b}(g₀,h) ev f, with n′ the rank of T and χ_T(x) =
> b(x/x̄)υ(x)^(−n′).

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 304)**

```lean
lemma homSource_zeroTerm_pairWeil h f : (D.homSource T).zeroTerm (pairWeil V T (a * upsilonU1 ^ card
  p) b (g, h) f) = (((b.spaceChar (card n')).1 m.det).1⁻¹ * √(ideleAbs m.det) ^ card n') • pairWeil
  _ T a b (g₀, h) ((D.homSource T).zeroTerm
  f) := by simp [pairWeil, D.det_eq_divStar_mul _ _ _ hk hi, iCoord, lCoord, ↓map_mul, ↓map_pow,
  ← hi, mat_inv, -coord_mul_frame_mul, by simpa using congr($hkᴴ * stdForm E s),
  (D.homSource T).zeroTerm_omega (.onHom (g₀, h)) _ _ (Unitary.toUnits h.det ^
  _ * star m.det ^ _) (by rw [det_kronecker' _ mᴴᵀ, det_units_conj T.dualFrame]; aesop)]; field_simp
```

## `homTarget_zeroTerm_pairWeil`

> Suppose gk = km, m ∈ GL_p(𝔸), and gι = ιg₀ + kc. On Hom(T,V), ev ω_{a,bυ^p}(h,g)f = χ(det m)
> |det m|^(n′/2) ω_{a,b}(h,g₀) ev f, with n′ the rank of T and χ(x) = a(x/x̄)υ(x)^(−n′).

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 314)**

```lean
lemma homTarget_zeroTerm_pairWeil h f : (D.homTarget T).zeroTerm (pairWeil T V a (b * upsilonU1 ^
  card p) (h, g) f) = (((a.spaceChar (card n')).1 m.det).1 * √(ideleAbs m.det) ^ card n') • pairWeil
  T _ a b (h, g₀) ((D.homTarget T).zeroTerm f) := by simp [pairWeil, ↓map_mul, ↓map_pow,
  D.det_eq_divStar_mul _ _ _ hk hi, iCoord, -coord_mul_frame_mul, ← hi, *,
  (D.homTarget T).zeroTerm_omega (.onHom (h, g₀)) _ _ (m.det ^ _ * Unitary.toUnits h⁻¹.det ^ _) (by
  rw [det_kronecker' m, det_transpose, h⁻¹.mat.det_units_conj T.dualFrame]; rfl)]; field_simp
```

## `sourceTerm_levi`

> For the Levi element g with gk = km, gι = ιg₀: (ω_{aυ^p,b}(g,h)f)[x] = χ_T(det m)⁻¹ |det
> m|^(n′/2) ω_{a,b}(g₀,h) f[h⁻¹xm], with n′ the rank of T and χ_T(y) = b(y/ȳ)υ(y)^(−n′).

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 325)**

```lean
lemma sourceTerm_levi g₀ h x f :
  D.sourceTerm T x (pairWeil V T (a * upsilonU1 ^ card p) b (D.levi (m, g₀), h) f) =
  (((b.spaceChar (card n')).1 m.det).1⁻¹ * √(ideleAbs m.det) ^ card n') • pairWeil _ T a b (g₀, h)
  (D.sourceTerm T (h⁻¹.mat * x * m.1) f) := by simp [D.homSource_zeroTerm_pairWeil _ _ _ _ g₀ m]
```

## `sourceTerm_radicalElt`

> For the unipotent element u = `Space.Splitting.radicalElt` c z, z hermitian, (ω_{a,b}(u,1)f)[x]
> = ψ(½ tr(z x*ε′x)) ϱ(x c* ε₀) f[x], where ε′, ε₀ are the standard forms of T and V₀.

**Lemma**

For any parameter $c$, $z$, $x$, $f$, $\mathord{\text{D.sourceTerm}}\left(T, x, \mathord{\text{pairWeil}}\left(V, T, a, b, \left(\mathord{\text{D.radicalElt}}\left(c, z\right), 1\right), f\right)\right)$ equals $\mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(2^{-1}\right) \cdot \left(z \cdot \left(\mathord{\text{xᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s'\right) \cdot x\right)\right).\mathord{\text{trace}}\right).1 \cdot \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(x \cdot \mathord{\text{cᴴ}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)\right), \mathord{\text{D.sourceTerm}}\left(T, x, f\right)\right)$.

$$
\begin{gathered}
\forall\, c, z, x, f, \\
\mathord{\text{D.sourceTerm}}\left(T, x, \mathord{\text{pairWeil}}\left(V, T, a, b, \left(\mathord{\text{D.radicalElt}}\left(c, z\right), 1\right), f\right)\right) = \mathord{\text{stdAddChar}}\left(E, \mathord{\text{toAdele}}\left(2^{-1}\right) \cdot \left(z \cdot \left(\mathord{\text{xᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s'\right) \cdot x\right)\right).\mathord{\text{trace}}\right).1 \cdot \mathord{\text{ϱ}}\left(\mathord{\text{\_}}, \mathord{\text{matToVec}}\left(x \cdot \mathord{\text{cᴴ}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)\right), \mathord{\text{D.sourceTerm}}\left(T, x, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 332)**

```lean
lemma sourceTerm_radicalElt c z x f : D.sourceTerm T x (pairWeil V T a b (D.radicalElt c z, 1) f) =
  (stdAddChar E (toAdele (2⁻¹) * (z * (xᴴ * stdForm E s' * x)).trace)).1 • ϱ _
  (matToVec (x * cᴴ * stdForm E s₀)) (D.sourceTerm T x f)
```

## Lean context

```lean
open Fintype G Kronecker MatMul Matrix RingHom Space WeilData Splitting

section

variable {E : Type*} [Field E] [CMType E] {n p : Type _} [Fintype n] {s : n → ℤˣ} {V : Space E n s}
  [Fintype p] {n₁ n' : Type} [Fintype n₁] [Fintype n'] {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ}
  {V' : Space E n₁ s₁} (T : Space E n' s') {m m' R : Type*}

seal dotProduct in

variable (p : G E s₁ × G E s') (g : G E s')

section

variable {E : Type*} [Field E] {n₁ n' : Type} [Fintype n₁] [Fintype n'] {s₁ : n₁ → ℤˣ}
  {s' : n' → ℤˣ} [NumberField E] [NumberField.IsCMField E] (p : G E s₁ × G E s') (g : G E s')

end

end

attribute [local simp] kronecker_mulVec_eq_matToVec

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] {s : n → ℤˣ} {V : Space E n s}
  {n₁ n' : Type} [Fintype n₁] [Fintype n'] {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ} (T : Space E n' s')
  {m : Type*} (p : G E s₁ × G E s') (g : G E s') {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {g : G E s} (a b : AutChar E)
  (p : G E s × G E s₁)

variable (p : G E s × G E s') [WeilData E]

section

end

attribute [local simp] AutChar.baseChange_apply_coe_toFun AutChar.spaceChar Space.conjTranspose_J
  Space.hom_J Space.map_J Space.map_J_inv

variable {n₀ p : Type} [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s') {q : Type} [Fintype q]
  {V₁ : Space E n₁ s₁} (D' : V₀.Splitting V₁ q)

namespace Space.Splitting

section

attribute [local simp] homSource homTarget iAdelic iCoord kAdelic kCoord lAdelic lCoord hom ratMap
  dualFrame map_kronecker

section

omit [WeilData E]

end

end

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {n₀ p : Type}
  [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀}
  (D : V.Splitting V₀ p) (T : Space E n' s') (a b : AutChar E) (g : G E s) (g₀ : G E s₀)
  (m : GL p _) (hk : D.ActsOnFrame g m.1) (hi : D.iCoord * (g.mat * D.iAdelic) = mat (s := s₀) g₀)

attribute [local simp] homSource_iAdelic homSource_kAdelic homSource_lAdelic homTarget_iAdelic
  homTarget_kAdelic levi mixedTerm sourceTerm varrho_pairWeil υ_star mul_pow smul_smul chiAdelic

include hk hi

omit [WeilData E] in

omit hk hi
```
