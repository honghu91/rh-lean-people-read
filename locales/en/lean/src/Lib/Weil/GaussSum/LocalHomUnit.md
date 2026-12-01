# Mathematical notes on `LocalHomUnit.lean`

Source file `src/Lib/Weil/GaussSum/LocalHomUnit.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
> Lib.Weil.GaussSum.ShearInvariance).
> 
> This file: Finite Fourier inversion on matrices; Gauss sums of primitive determinant characters.
> GL_n transitive on unimodular vectors, index of stabiliser; iterated composition of maps. Iterated
> tensor products, pure tensors, multilinear extension of a composite of maps. Local ring
> homomorphisms reflect invertibility of matrices.

## `exists_primitive_residue_addChar`

> Let O be a subring of F, π: O → R a surjective ring homomorphism with kernel {x : gx ∈ O},
> and ψ an additive character of F with ψ(tO) = 1 exactly for t in O. Then π(x) ↦ ψ(gx) is a
> primitive additive character of R.

**Lemma**

For any parameter $R$, $F$, parameter of type $\mathord{\text{Subring}}\left(F\right)$ $O$, parameter of type $O \mathbin{\text{→+*}} R$ $\pi$, parameter $g$, parameter of type $\mathord{\text{AddChar}}\left(F, \mathbb{C}\right)$ $\psi$, assuming $R$ is a commutative ring and $F$ is a commutative ring and $\mathord{\text{Surjective}}\left(\pi\right)$ holds and (For any parameter $x$, $\pi\left(x\right)$ equals $0$ if and only if $g \cdot \mathord{\text{x.1}}$ belongs to $O$) (denoted by $h$) and For any parameter $t$, (For any parameter $s$, if $s$ belongs to $O$, then $\psi\left(t \cdot s\right)$ equals $1$) if and only if $t$ belongs to $O$ (denoted by $\mathord{\text{hψ}}$), There exists parameter of type $\mathord{\text{AddChar}}\left(R, \mathbb{C}\right)$ $\varphi$ such that $\mathord{\text{φ.IsPrimitive}}$ holds and (For any parameter $x$, $\varphi\left(\pi\left(x\right)\right)$ equals $\psi\left(g \cdot x\right)$).

$$
\begin{gathered}
\forall\, R, F,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{CommRing}}\left(F\right)\right],\; O : \mathord{\text{Subring}}\left(F\right),\; \pi : O \mathbin{\text{→+*}} R,\; g,\; \psi : \mathord{\text{AddChar}}\left(F, \mathbb{C}\right),\; h : \mathord{\text{Surjective}}\left(\pi\right) \land \left(\forall\, x,\quad \pi\left(x\right) = 0 \iff g \cdot \mathord{\text{x.1}} \in O\right),\; \mathord{\text{hψ}} : \forall\, t,\quad \left(\forall\, s,\quad s \in O \Longrightarrow \psi\left(t \cdot s\right) = 1\right) \iff t \in O, \\
\exists\, \varphi : \mathord{\text{AddChar}}\left(R, \mathbb{C}\right),\quad \mathord{\text{φ.IsPrimitive}} \land \left(\forall\, x,\quad \varphi\left(\pi\left(x\right)\right) = \psi\left(g \cdot x\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma exists_primitive_residue_addChar {R F} [CommRing R] [CommRing F] {O : Subring F} {π : O →+* R}
  {g} {ψ : AddChar F ℂ} (h : Surjective π ∧ ∀ x, π x = 0 ↔ g * x.1 ∈ O) (hψ : ∀ t, (∀ s ∈ O,
  ψ (t * s) = 1) ↔ t ∈ O) : ∃ φ : AddChar R ℂ, φ.IsPrimitive ∧ ∀ x, φ (π x) = ψ (g * x)
```

## `matrixFourier`

> The finite Fourier transform: for an additive character ψ of a finite ring R and D on n×m
> matrices, the function ρ ↦ ∑_v D(v) ψ(tr ρv) on m×n matrices.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(N, a, R\right) \to \mathbb{C}$ $f$, parameter of type $\mathord{\text{Matrix}}\left(a, N, R\right)$ $\rho$, define $\mathord{\text{matrixFourier}}\left(f, \rho\right)$ as $\sum_{v} f\left(v\right) \cdot \mathord{\text{ψ'}}\left(\left(\rho \cdot v\right).\mathord{\text{trace}}\right)$.

$$
\mathord{\text{matrixFourier}}\left(f, \rho\right) = \sum_{v} f\left(v\right) \cdot \mathord{\text{ψ'}}\left(\left(\rho \cdot v\right).\mathord{\text{trace}}\right)
$$

**Lean declaration (line 31)**

```lean
noncomputable def matrixFourier (f : Matrix N a R → ℂ) (ρ : Matrix a N R) := ∑ v,
  f v * ψ' (ρ * v).trace
```

## `IsPrimitiveMulChar`

> Primitivity of χ: for every a ≠ 0 in R, some unit of the form 1 + ca has χ(1 + ca) ≠ 1 (and
> ≠ 0).

**Definition of the proposition**

For any parameter of type $\mathord{\text{MulChar}}\left(R, \mathbb{C}\right)$ $\chi$, For any parameter $a$, if $a$ does not equal $0$, then There exists parameter $c$ such that $\chi\left(1 + c \cdot a\right)$ does not equal $0$ and $\chi\left(1 + c \cdot a\right)$ does not equal $1$.

$$
\begin{gathered}
\forall\, \chi : \mathord{\text{MulChar}}\left(R, \mathbb{C}\right), \\
\forall\, a, \\
a \ne 0\;\Longrightarrow \\
\exists\, c,\quad \chi\left(1 + c \cdot a\right) \ne 0 \land \chi\left(1 + c \cdot a\right) \ne 1
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
def IsPrimitiveMulChar (χ : MulChar R ℂ) := ∀ a ≠ 0, ∃ c, χ (1 + c * a) ≠ 0 ∧ χ (1 + c * a) ≠ 1
```

## `sum_addChar_dotProduct`

> Orthogonality of characters: for a primitive additive character ψ of a finite ring R and z ∈
> R^a, the sum of ψ (z ⬝ x) over x ∈ R^a is |R^a| if z = 0 and 0 otherwise.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 42)**

```lean
lemma sum_addChar_dotProduct (z : a → R) : ∑ x, ψ (z ⬝ᵥ x) =
  ite (z = 0) (Fintype.card (a → R)) 0 := by
  convert (Fintype.prod_sum (ψ <| z · * ·)).symm
  erw [← map_prod ψ.toMonoidHom]; rfl'
  simp [mul_comm, sum_mulShift, hψ, Fintype.prod_ite_zero, funext_iff]
```

## `sum_addChar_trace_mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(a, N, R\right)$ $\rho$, $\sum_{v : \mathord{\text{Matrix}}\left(N, a, R\right)} \psi\left(\left(\rho \cdot v\right).\mathord{\text{trace}}\right)$ equals $\mathord{\text{ite}}\left(\rho = 0, \mathord{\text{Fintype.card}}\left(\mathord{\text{Matrix}}\left(N, a, R\right)\right), 0\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Matrix}}\left(a, N, R\right), \\
\sum_{v : \mathord{\text{Matrix}}\left(N, a, R\right)} \psi\left(\left(\rho \cdot v\right).\mathord{\text{trace}}\right) = \mathord{\text{ite}}\left(\rho = 0, \mathord{\text{Fintype.card}}\left(\mathord{\text{Matrix}}\left(N, a, R\right)\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma sum_addChar_trace_mul (ρ : Matrix a N R) : ∑ v : Matrix N a R, ψ (ρ * v).trace = ite (ρ = 0)
  (Fintype.card
  (Matrix N a R)) 0
```

## `matrixFourier_matrixFourier`

> Fourier inversion for matrices over a finite commutative ring R with a primitive additive
> character ψ: applying the transform `matrixFourier` twice to f gives y ↦ f(−y) times the
> number of matrices.

**Lemma**

For any parameter $y$, $\mathord{\text{matrixFourier}}\left(\psi, \mathord{\text{matrixFourier}}\left(\psi, f\right), y\right)$ equals $f\left(-y\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Matrix}}\left(a, N, R\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{matrixFourier}}\left(\psi, \mathord{\text{matrixFourier}}\left(\psi, f\right), y\right) = f\left(-y\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Matrix}}\left(a, N, R\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma matrixFourier_matrixFourier y : matrixFourier ψ (matrixFourier ψ f) y =
  f (-y) * Fintype.card (Matrix a N R)
```

## `exists_sum_smul_addChar_trace_eq`

> For a primitive additive character ψ of a finite commutative ring R, every complex function
> f on N × a matrices over R is a linear combination of the characters y ↦ ψ(tr(yu)), u an a ×
> N matrix.

**Lemma**

There exists parameter of type $\mathord{\text{Matrix}}\left(a, N, R\right) \to \mathbb{C}$ $c$ such that $\sum_{u} c\left(u\right) \cdot \left(\psi \mathbin{<\!|} \mathord{\text{trace}} \mathbin{<\!|} \mathord{\cdot} \cdot u\right)$ equals $f$.

$$
\exists\, c : \mathord{\text{Matrix}}\left(a, N, R\right) \to \mathbb{C},\quad \sum_{u} c\left(u\right) \cdot \left(\psi \mathbin{<\!|} \mathord{\text{trace}} \mathbin{<\!|} \mathord{\cdot} \cdot u\right) = f
$$

**Lean declaration (line 64)**

```lean
lemma exists_sum_smul_addChar_trace_eq : ∃ c : Matrix a N R → ℂ, ∑ u, c u • (ψ <| trace <| · * u) =
  f
```

## `matrix_gauss_sum`

> Matrix Gauss sums over a finite ring: let ψ and χ be primitive, and S(gd) = χ(det g)S(d) on
> square matrices d for invertible g. Then Ŝ(y) = χ⁻¹(det y)Ŝ(1), and Ŝ(1) times the conjugate
> of ∑_v χ(det v)ψ(tr v) equals S(1)·#{matrices}.
> 
> Known result: Gauss sums of a character of the determinant over matrix rings.

**Lemma**

For any parameter of type $\mathord{\text{IsPrimitiveMulChar}}\left(\chi\right)$ $\mathord{\text{hχ}}$, parameter $S$, assuming For any parameter of type $\mathord{\text{GL}}\left(a, R\right)$ $g$, parameter $d$, $S\left(\mathord{\text{g.1}} \cdot d\right)$ equals $\chi\left(\mathord{\text{g.1.det}}\right) \cdot S\left(d\right)$ (denoted by $h$), (For any parameter $y$, $\mathord{\text{matrixFourier}}\left(\psi, S, y\right)$ equals $\chi^{-1}\left(\mathord{\text{y.det}}\right) \cdot \mathord{\text{matrixFourier}}\left(\psi, S, 1\right)$) and $\mathord{\text{star}}\left(\left(\mathord{\text{matrixFourier}}\left(\psi, \left(a := a\right), \left(\chi\left(\mathord{\cdot}.\mathord{\text{det}}\right)\right), 1\right)\right)\right) \cdot \mathord{\text{matrixFourier}}\left(\psi, S, 1\right)$ equals $S\left(1\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Matrix}}\left(a, a, R\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hχ}} : \mathord{\text{IsPrimitiveMulChar}}\left(\chi\right),\; S,\; h : \forall\, g : \mathord{\text{GL}}\left(a, R\right),\;d,\quad S\left(\mathord{\text{g.1}} \cdot d\right) = \chi\left(\mathord{\text{g.1.det}}\right) \cdot S\left(d\right), \\
\left(\forall\, y,\quad \mathord{\text{matrixFourier}}\left(\psi, S, y\right) = \chi^{-1}\left(\mathord{\text{y.det}}\right) \cdot \mathord{\text{matrixFourier}}\left(\psi, S, 1\right)\right) \land \mathord{\text{star}}\left(\left(\mathord{\text{matrixFourier}}\left(\psi, \left(a := a\right), \left(\chi\left(\mathord{\cdot}.\mathord{\text{det}}\right)\right), 1\right)\right)\right) \cdot \mathord{\text{matrixFourier}}\left(\psi, S, 1\right) = S\left(1\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{Matrix}}\left(a, a, R\right)\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma matrix_gauss_sum (hχ : IsPrimitiveMulChar χ) S (h : ∀ (g : GL a R) d, S (g.1 * d) =
  χ g.1.det * S d) : (∀ y, matrixFourier ψ S y = χ⁻¹ y.det * matrixFourier ψ S 1) ∧
  star (matrixFourier ψ (a := a) (χ ·.det) 1) * matrixFourier ψ S 1 = S 1 * Fintype.card (Matrix a a
  R)
```

## `compUpTo`

> For linear maps L_i : M_i → M_{i+1}, the composite L_{j−1} ∘ ⋯ ∘ L_0 : M_0 → M_j; the
> identity for j = 0.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 89)**

```lean
def compUpTo {M : ℕ → _} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (L : ∀ j, M j →ₗ[R] M (j + 1)) : ∀ j, M 0 →ₗ[R] M j | 0 => .id | j + 1 => L j ∘ₗ compUpTo L j
```

## `exists_GL_smul_single`

> Over a commutative ring, a vector with a unit entry is, for any i, the i-th column of an
> invertible matrix.

**Lemma**

For any parameter of type $n \to R$ $v$, parameter $i$, assuming There exists parameter $j$ such that $\mathord{\text{IsUnit}}\left(v\left(j\right)\right)$ holds (denoted by $h$), There exists parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $g$ such that $g \cdot \mathord{\text{Pi.single}}\left(i, 1\right)$ equals $v$.

$$
\begin{gathered}
\forall\, v : n \to R,\; h : \exists\, j,\quad \mathord{\text{IsUnit}}\left(v\left(j\right)\right),\; i, \\
\exists\, g : \mathord{\text{GL}}\left(n, R\right),\quad g \cdot \mathord{\text{Pi.single}}\left(i, 1\right) = v
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma exists_GL_smul_single {v : n → R} (h : ∃ j, IsUnit (v j)) i : ∃ g :
    GL n R, g • Pi.single i 1 = v
```

## `index_stabilizer_GL_vector`

> For a finite field F and a nonzero vector u in F^n, the stabiliser of u in GL_n(F) has index
> |F|^n − 1.

**Lemma**

For any parameter $F$, parameter of type $n \to F$ $u$, assuming $F$ is a field and an instance of $\mathord{\text{Finite}}\left(F\right)$ is available and $u$ does not equal $0$ (denoted by $h$), $\mathord{\text{stabilizer}}\left(\mathord{\text{GL}}\left(n, F\right), u\right).\mathord{\text{index}}$ equals $\mathord{\text{.card}}\left(F\right)^{\mathord{\text{Fintype.card}}\left(n\right)} - 1$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{Finite}}\left(F\right)\right],\; u : n \to F,\; h : u \ne 0, \\
\mathord{\text{stabilizer}}\left(\mathord{\text{GL}}\left(n, F\right), u\right).\mathord{\text{index}} = \mathord{\text{.card}}\left(F\right)^{\mathord{\text{Fintype.card}}\left(n\right)} - 1
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma index_stabilizer_GL_vector {F} [Field F] [Finite F] {u : n → F} (h : u ≠ 0) : (stabilizer (GL
  n F) u).index = .card F ^ Fintype.card n - 1
```

## `TensorChain`

> The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 115)**

```lean
def TensorChain : ℕ → ModuleCat ℂ | 0 => .of ℂ ℂ | j + 1 => .of ℂ (S j ⊗[ℂ] TensorChain j)
```

## `TensorChain.pure`

> For a family of vectors f i in S i, the pure tensor f (j−1) ⊗ ⋯ ⊗ f 0 in S (j−1) ⊗ ⋯ ⊗ S 0;
> it is 1 ∈ ℂ for j = 0.

**Definition**

Given parameter $j$, define $\mathord{\text{TensorChain.pure}}\left(j\right)$ as $\mathord{\text{compUpTo}}\left(\left(\left(M := \left(\mathord{\text{TensorChain}}\left(S, \mathord{\cdot}\right)\right)\right)\right), \left(\mathord{\text{TensorProduct.mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right) \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right), j, \left(1 : \mathbb{C}\right)\right)$.

$$
\mathord{\text{TensorChain.pure}}\left(j\right) = \mathord{\text{compUpTo}}\left(\left(\left(M := \left(\mathord{\text{TensorChain}}\left(S, \mathord{\cdot}\right)\right)\right)\right), \left(\mathord{\text{TensorProduct.mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}\right) \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right), j, \left(1 : \mathbb{C}\right)\right)
$$

**Lean declaration (line 119)**

```lean
def TensorChain.pure j :=
  compUpTo (M := (TensorChain S ·)) (TensorProduct.mk _ _ _ <| f ·) j (1 : ℂ)
```

## `TensorChain.liftInPairs`

> Two steps at once: the linear map S_{2i} ⊗ S_{2i+1} → Hom(M_{2i}, M_{2i+2}) sending s ⊗ s'
> to b_{2i+1}(s') ∘ b_{2i}(s).

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 124)**

```lean
def TensorChain.liftInPairs i : S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] M (2 * i) →ₗ[ℂ] M (2 *
  (i + 1)) := lift ((LinearMap.llcomp ..).compl₁₂ (b _) (b _)).flip
```

## `TensorChain.lift`

> For x in M_0, the linear map S_{j−1} ⊗ ⋯ ⊗ S_0 → M_j sending s_{j−1} ⊗ ⋯ ⊗ s_0 to
> b_{j−1}(s_{j−1}) ⋯ b_0(s_0) x; it is c ↦ cx for j = 0.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 129)**

```lean
def TensorChain.lift (x : M 0) : ∀ j, TensorChain S j →ₗ[ℂ] M j
  | 0 => .toSpanSingleton _ _ x | j + 1 => TensorProduct.lift ((b j).compl₂ (lift x j))
```

## `TensorChain.lift_pure`

> For bilinear maps b_i : S_i × M_i → M_{i+1}, f_i in S_i and x in M_0, the map `TensorChain.lift`
> b x j takes the pure tensor f_{j−1} ⊗ ⋯ ⊗ f_0 to (b_{j−1}(f_{j−1}) ∘ ⋯ ∘ b_0(f_0))(x).

**Lemma**

For any parameter $x$, $j$, $\mathord{\text{lift}}\left(b, x, j, \mathord{\text{pure}}\left(f, j\right)\right)$ equals $\mathord{\text{compUpTo}}\left(\left(b\left(\mathord{\cdot}, f\left(\mathord{\text{\_}}\right)\right)\right), j, x\right)$.

$$
\begin{gathered}
\forall\, x, j, \\
\mathord{\text{lift}}\left(b, x, j, \mathord{\text{pure}}\left(f, j\right)\right) = \mathord{\text{compUpTo}}\left(\left(b\left(\mathord{\cdot}, f\left(\mathord{\text{\_}}\right)\right)\right), j, x\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
@[simp] lemma TensorChain.lift_pure x j :
    lift b x j (pure f j) = compUpTo (b · (f _)) j x
```

## `TensorChain.map`

> For endomorphisms t i of S i, the endomorphism t (j−1) ⊗ ⋯ ⊗ t 0 of S (j−1) ⊗ ⋯ ⊗ S 0; the
> identity of ℂ for j = 0.

**Definition**

define $\mathord{\text{TensorChain.map}}$ as $\mathord{\text{lift}}\left(\left(\left(M := \left(\mathord{\text{TensorChain}}\left(S, \mathord{\cdot}\right)\right)\right)\right), \left(\mathord{\text{TensorProduct.mk}}\,\ldots \circ \mathord{\text{ₗ}}\left(t, \mathord{\cdot}\right)\right), \left(1 : \mathbb{C}\right)\right)$.

$$
\mathord{\text{TensorChain.map}} = \mathord{\text{lift}}\left(\left(\left(M := \left(\mathord{\text{TensorChain}}\left(S, \mathord{\cdot}\right)\right)\right)\right), \left(\mathord{\text{TensorProduct.mk}}\,\ldots \circ \mathord{\text{ₗ}}\left(t, \mathord{\cdot}\right)\right), \left(1 : \mathbb{C}\right)\right)
$$

**Lean declaration (line 139)**

```lean
def TensorChain.map := lift (M := (TensorChain S ·)) (TensorProduct.mk .. ∘ₗ t ·) (1 : ℂ)
```

## `TensorChain.map_pure`

**Lemma**

For any parameter $j$, $\mathord{\text{map}}\left(t, j, \mathord{\text{pure}}\left(f, j\right)\right)$ equals $\mathord{\text{pure}}\left(\left(t\left(\mathord{\cdot}, f\left(\mathord{\text{\_}}\right)\right)\right), j\right)$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{map}}\left(t, j, \mathord{\text{pure}}\left(f, j\right)\right) = \mathord{\text{pure}}\left(\left(t\left(\mathord{\cdot}, f\left(\mathord{\text{\_}}\right)\right)\right), j\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
@[simp] lemma TensorChain.map_pure j : map t j (pure f j) = pure (t · (f _)) j
```

## `TensorChain.pure_smul`

**Lemma**

For any parameter of type $\mathbb{N} \to \mathbb{C}$ $c$, parameter $m$, if (For any parameter $j$, if $j$ is less than $m$, then $g\left(j\right)$ equals $c\left(j\right) \cdot f\left(j\right)$), then $\mathord{\text{pure}}\left(g, m\right)$ equals $\mathord{\text{range}}\left(m\right).\mathord{\text{prod}}\left(c\right) \cdot \mathord{\text{pure}}\left(f, m\right)$.

$$
\begin{gathered}
\forall\, c : \mathbb{N} \to \mathbb{C},\; m, \\
\left(\forall\, j,\quad j < m \Longrightarrow g\left(j\right) = c\left(j\right) \cdot f\left(j\right)\right)\;\Longrightarrow \\
\mathord{\text{pure}}\left(g, m\right) = \mathord{\text{range}}\left(m\right).\mathord{\text{prod}}\left(c\right) \cdot \mathord{\text{pure}}\left(f, m\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma TensorChain.pure_smul (c : ℕ → ℂ) m : (∀ j < m, g j = c j • f j) → pure g m =
  (range m).prod c • pure f m
```

## `TensorChain.pure_congr`

**Lemma**

For any parameter $m$, if (For any parameter $j$, if $j$ is less than $m$, then $g\left(j\right)$ equals $h\left(j\right)$), then $\mathord{\text{pure}}\left(g, m\right)$ equals $\mathord{\text{pure}}\left(h, m\right)$.

$$
\begin{gathered}
\forall\, m, \\
\left(\forall\, j,\quad j < m \Longrightarrow g\left(j\right) = h\left(j\right)\right)\;\Longrightarrow \\
\mathord{\text{pure}}\left(g, m\right) = \mathord{\text{pure}}\left(h, m\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
@[congr] lemma TensorChain.pure_congr {m} : (∀ j < m, g j = h j) → pure g m = pure h m
```

## `TensorChain.liftInPairs_pure`

> The composite of the first p double steps (`TensorChain.liftInPairs`) at the pure tensors f_{2i}
> ⊗ f_{2i+1} agrees at every x with the composite of the first 2p single steps b_j(f_j).

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 152)**

```lean
lemma TensorChain.liftInPairs_pure p x : compUpTo (liftInPairs b · (f _ ⊗ₜ f _)) p x =
  compUpTo (b · (f _)) _ x := p.rec rfl fun _ ↦ congrArg (_ ∘ _)
```

## `isUnit_of_mapMatrix`

**Lemma**

For any parameter $R$, $n$, parameter $S$, parameter of type $R \mathbin{\text{→+*}} S$ $f$, parameter $M$, assuming $R$ is a commutative ring and $n$ is a finite type and $S$ is a commutative ring and an instance of $\mathord{\text{IsLocalHom}}\left(f\right)$ is available, if $\mathord{\text{IsUnit}}\left(\mathord{\text{f.mapMatrix}}\left(\left(m := n\right), M\right)\right)$ holds, then $\mathord{\text{IsUnit}}\left(M\right)$ holds.

$$
\begin{gathered}
\forall\, R, n,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; S,\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; f : R \mathbin{\text{→+*}} S,\; \left[\mathord{\text{IsLocalHom}}\left(f\right)\right],\; M, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{f.mapMatrix}}\left(\left(m := n\right), M\right)\right)\;\Longrightarrow \\
\mathord{\text{IsUnit}}\left(M\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma isUnit_of_mapMatrix {R n} [CommRing R] [Fintype n] {S} [CommRing S] (f : R →+* S)
    [IsLocalHom f] {M} : IsUnit (f.mapMatrix (m := n) M) → IsUnit M
```

## Lean context

```lean
open AddChar Finset Function Matrix MulAction TensorProduct

variable {R a N} [CommRing R] [Fintype R] [Fintype a] [Fintype N] {ψ : AddChar R ℂ} (ψ' : AddChar R
  ℂ) {χ : MulChar R ℂ} {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (f : Matrix N a R → ℂ) {n} [Fintype n]

include hψ

omit [Fintype R] hψ

variable {S : ℕ → Type} {M : ℕ → Type*} [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (b : ∀ j, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1))
  (t : ∀ j, S j →ₗ[ℂ] S j) (f : ∀ j, S j) {g h : ∀ j, S j}

variable (S) in
```
