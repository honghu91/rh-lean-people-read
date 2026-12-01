# Mathematical notes on `TwoLineTerms.lean`

Source file `src/Lib/Weil/DualPair/TwoLineTerms.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
> Lib.SiegelWeil.Tower.LargeSideConstantTerm).
> 
> This file: Rules for theta kernels with data mod m: twists, level action, sums, conjugation. Two
> mixed models along isotropic lines: Levi action and Poisson equality of sums.

## `Modulus.reductionK₀`

> Reduction modulo 𝔪, as a homomorphism from the stabiliser of Ô^n in the finite adelic
> unitary group to GL_n(O_E/𝔪).

**Definition**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, parameter of type $\mathord{\text{\_}}$ $n$, $n$ is a finite type, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, define $\mathord{\text{Modulus.reductionK₀}}\left(E, n, \mathord{\text{𝔪}}\right)$ as $\mathord{\text{Kf.map}}\left(n, \mathord{\text{𝔪.reduction}}\right)$.

$$
\mathord{\text{Modulus.reductionK₀}}\left(E, n, \mathord{\text{𝔪}}\right) = \mathord{\text{Kf.map}}\left(n, \mathord{\text{𝔪.reduction}}\right)
$$

**Lean declaration (line 24)**

```lean
def Modulus.reductionK₀ {E : Type} [Field E] [NumberField E] [IsCMField E] {n : _} [Fintype n]
    (𝔪 : Modulus E) := Kf.map n 𝔪.reduction
```

## `Modulus.factor_reductionK₀`

**Lemma**

For any parameter $\mathord{\text{𝔪}}$, $\mathord{\text{𝔫}}$, $h$, parameter of type $\mathord{\text{Kf}}\left(E, n\right)$ $k$, $\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔫}}, k\right).1.\mathord{\text{map}}\left(\mathord{\text{factor}}\left(h\right)\right)$ equals $\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔪}}, k\right).1$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔪}}, \mathord{\text{𝔫}}, h,\; k : \mathord{\text{Kf}}\left(E, n\right), \\
\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔫}}, k\right).1.\mathord{\text{map}}\left(\mathord{\text{factor}}\left(h\right)\right) = \mathord{\text{reductionK₀}}\left(\mathord{\text{𝔪}}, k\right).1
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma Modulus.factor_reductionK₀ {𝔪 𝔫 h} {k : Kf E n} :
    (reductionK₀ 𝔫 k).1.map (factor h) = (reductionK₀ 𝔪 k).1
```

## `modKernelI`

> The theta kernel θ^{S,T}_{a,b}[Ψ, P](g, (1, h)) for T = I_{n′} the sum of n′ norms and h a
> finite adelic point of its unitary group.

**Abbreviation**

Given parameter $\Psi$, $P$, $g$, $h$, define $\mathord{\text{modKernelI}}\left(\Psi, P, g, h\right)$ as $\mathord{\text{modKernel}}\left(S, \mathord{\text{stdSpace}}\left(E, n'\right), a, b, \mathord{\text{𝔪}}, \Psi, P, g, \left(1, h\right)\right)$.

$$
\mathord{\text{modKernelI}}\left(\Psi, P, g, h\right) = \mathord{\text{modKernel}}\left(S, \mathord{\text{stdSpace}}\left(E, n'\right), a, b, \mathord{\text{𝔪}}, \Psi, P, g, \left(1, h\right)\right)
$$

**Lean declaration (line 40)**

```lean
abbrev modKernelI Ψ P g h := modKernel S (stdSpace E n') a b 𝔪 Ψ P g (1, h)
```

## `vacuumDatum`

> The datum Ψ ⊗ vac on Hom(S,T), as an element of 𝒲_f: Ψ, a function on matrices modulo 𝔪,
> named at the places dividing 𝔪 and applied to the vacuum.

**Definition**

Given parameter $\Psi$, define $\mathord{\text{vacuumDatum}}\left(\Psi\right)$ as $\left(\left\langle \mathord{\text{S.hom}}\left(T\right).\mathord{\text{name}}\left(\mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi \circ \mathord{\text{vecToMat}}\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{name\_mem\_finitePart}}\,\ldots \right\rangle : \mathord{\text{finitePart}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{vacuumDatum}}\left(\Psi\right) = \left(\left\langle \mathord{\text{S.hom}}\left(T\right).\mathord{\text{name}}\left(\mathord{\text{𝔪.places}}, \mathord{\text{𝔪.liftFn}}\left(\Psi \circ \mathord{\text{vecToMat}}\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{name\_mem\_finitePart}}\,\ldots \right\rangle : \mathord{\text{finitePart}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 44)**

```lean
def vacuumDatum Ψ := (⟨(S.hom T).name 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMat)) (vacElem _),
  name_mem_finitePart ..⟩ : finitePart _)
```

## `renameRowsCols`

> For maps e, f of row and column indices, the ℂ-algebra map of polynomial rings sending the
> variable X_(i,r,c) to X_(i,e(r),f(c)).

**Abbreviation**

Given parameter $\iota$, $a$, $b$, $c$, $d$, parameter of type $a \to c$ $e$, parameter of type $b \to d$ $f$, define $\mathord{\text{renameRowsCols}}\left(\iota, a, b, c, d, e, f\right)$ as $\mathord{\text{rename}}\left(\left(R := \mathbb{C}\right), \mathord{\text{Prod.map}}\left(\mathord{@}\mathord{\text{id}}\left(\iota\right), \mathord{\text{Prod.map}}\left(e, f\right)\right)\right)$.

$$
\mathord{\text{renameRowsCols}}\left(\iota, a, b, c, d, e, f\right) = \mathord{\text{rename}}\left(\left(R := \mathbb{C}\right), \mathord{\text{Prod.map}}\left(\mathord{@}\mathord{\text{id}}\left(\iota\right), \mathord{\text{Prod.map}}\left(e, f\right)\right)\right)
$$

**Lean declaration (line 49)**

```lean
abbrev renameRowsCols {ι a b c d} (e : a → c) (f : b → d) :=
  rename (R := ℂ) (Prod.map (@id ι) (Prod.map e f))
```

## `modKernelBilin`

> The value θ^{S,T}_{a,b}[Ψ, P](g, h) of the theta kernel as a complex bilinear form in the
> function Ψ modulo 𝔪 and the polynomial P.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 54)**

```lean
def modKernelBilin g
  h := by apply LinearMap.mk₂ ℂ (modKernel S T a b 𝔪 · · g h) <;> simp [Pi.add_comp]
```

## `modKernelBilin_apply`

**Lemma**

For any parameter $g$, $h$, $\Psi$, $P$, $\mathord{\text{modKernelBilin}}\left(S, T, a, b, \mathord{\text{𝔪}}, g, h, \Psi, P\right)$ equals $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)$.

$$
\begin{gathered}
\forall\, g, h, \Psi, P, \\
\mathord{\text{modKernelBilin}}\left(S, T, a, b, \mathord{\text{𝔪}}, g, h, \Psi, P\right) = \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
@[simp] lemma modKernelBilin_apply g h Ψ P : modKernelBilin S T a b 𝔪 g h Ψ P =
  modKernel S T a b 𝔪 Ψ P g h
```

## `modKernel_twist`

> Twisting the characters: for characters μ, μ′ of [U(1)], θ_{aμ,bμ′}[Ψ,P](g,h) = μ(det h)
> μ′(det g)⁻¹ θ_{a,b}[Ψ,P](g,h), for all Ψ modulo 𝔪, polynomials P, and g, h.

**Lemma**

For any parameter $\mu$, $\mathord{\text{μ'}}$, $\Psi$, $P$, $g$, $h$, $\mathord{\text{modKernel}}\left(S, T, a \cdot \mu, b \cdot \mathord{\text{μ'}}, \mathord{\text{𝔪}}, \Psi, P, g, h\right)$ equals $\frac{\mathord{\text{μ.1}}\left(\mathord{\text{h.det}}\right)}{\mathord{\text{μ'.1}}\left(\mathord{\text{g.det}}\right)} \cdot \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)$.

$$
\begin{gathered}
\forall\, \mu, \mathord{\text{μ'}}, \Psi, P, g, h, \\
\mathord{\text{modKernel}}\left(S, T, a \cdot \mu, b \cdot \mathord{\text{μ'}}, \mathord{\text{𝔪}}, \Psi, P, g, h\right) = \frac{\mathord{\text{μ.1}}\left(\mathord{\text{h.det}}\right)}{\mathord{\text{μ'.1}}\left(\mathord{\text{g.det}}\right)} \cdot \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma modKernel_twist μ μ' Ψ P g h : modKernel S T (a * μ) (b * μ') 𝔪 Ψ P g h =
  μ.1 h.det / μ'.1 g.det * modKernel S T a b 𝔪 Ψ P g h
```

## `pairWeil_modDatum_Kf`

> For integral finite k in U(S) and k′ in U(T), ω_{a,b}(k, k′) sends the datum (Ψ mod 𝔪, v) to
> a(det k′) b(det k)⁻¹ times the datum (x ↦ Ψ(k′⁻¹xk), v), with k, k′ reduced modulo 𝔪.

**Lemma**

For any parameter $k$, $k'$, $\Psi$, $v$, $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, \mathord{\text{k.1}}\right), 1, \mathord{\text{k'.1}}\right), \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right)\right)$ equals $\left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s', \mathord{\text{k'.1}}\right)\right) \cdot \mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right)^{-1}\right).1 \cdot \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \left(\Psi \mathbin{<\!|} \mathord{\text{𝔪.reductionK₀}}\left(k'\right)^{-1}.1 \cdot \mathord{\cdot} \cdot \mathord{\text{𝔪.reductionK₀}}\left(k\right).1\right), v\right)$.

$$
\begin{gathered}
\forall\, k, k', \Psi, v, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(\left(1, \mathord{\text{k.1}}\right), 1, \mathord{\text{k'.1}}\right), \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right)\right) = \left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s', \mathord{\text{k'.1}}\right)\right) \cdot \mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right)^{-1}\right).1 \cdot \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \left(\Psi \mathbin{<\!|} \mathord{\text{𝔪.reductionK₀}}\left(k'\right)^{-1}.1 \cdot \mathord{\cdot} \cdot \mathord{\text{𝔪.reductionK₀}}\left(k\right).1\right), v\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma pairWeil_modDatum_Kf k k' Ψ v : pairWeil S T a b ((1, k.1), 1, k'.1) (modDatum S T 𝔪 Ψ v) =
  (a.1 (detFin s' k'.1) * (b.1 (detFin s k.1))⁻¹).1 • modDatum S T 𝔪 (Ψ <|
  (𝔪.reductionK₀ k')⁻¹.1 * · * (𝔪.reductionK₀ k).1) v
```

## `modKernel_mul_Kf_left`

**Lemma**

For any parameter $k$, $\Psi$, $P$, $g$, $h$, $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g \cdot \left(1, \mathord{\text{k.1}}\right), h\right)$ equals $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \left(\left(\mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right) : \mathbb{C}\right)^{-1} \cdot \left(\Psi \mathbin{<\!|} \mathord{\cdot} \cdot \mathord{\text{𝔪.reductionK₀}}\left(k\right).1\right)\right), P, g, h\right)$.

$$
\begin{gathered}
\forall\, k, \Psi, P, g, h, \\
\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g \cdot \left(1, \mathord{\text{k.1}}\right), h\right) = \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \left(\left(\mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right) : \mathbb{C}\right)^{-1} \cdot \left(\Psi \mathbin{<\!|} \mathord{\cdot} \cdot \mathord{\text{𝔪.reductionK₀}}\left(k\right).1\right)\right), P, g, h\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma modKernel_mul_Kf_left k Ψ P g h : modKernel S T a b 𝔪 Ψ P (g * (1, k.1)) h =
  modKernel S T a b 𝔪 ((b.1 (detFin s k.1) : ℂ)⁻¹ • (Ψ <| · * (𝔪.reductionK₀ k).1)) P g h
```

## `modKernel_mul_Kf_right`

**Lemma**

For any parameter $k$, $\Psi$, $P$, $g$, $x$, $h$, $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, \left(x, h \cdot \mathord{\text{k.1}}\right)\right)$ equals $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \left(\left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s', \mathord{\text{k.1}}\right)\right) : \mathbb{C}\right) \cdot \left(\Psi \mathbin{<\!|} \mathord{\text{𝔪.reductionK₀}}\left(k\right)^{-1}.1 \cdot \mathord{\cdot}\right)\right), P, g, \left(x, h\right)\right)$.

$$
\begin{gathered}
\forall\, k, \Psi, P, g, x, h, \\
\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, \left(x, h \cdot \mathord{\text{k.1}}\right)\right) = \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \left(\left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s', \mathord{\text{k.1}}\right)\right) : \mathbb{C}\right) \cdot \left(\Psi \mathbin{<\!|} \mathord{\text{𝔪.reductionK₀}}\left(k\right)^{-1}.1 \cdot \mathord{\cdot}\right)\right), P, g, \left(x, h\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma modKernel_mul_Kf_right k Ψ P g x h : modKernel S T a b 𝔪 Ψ P g (x, h * k.1) = modKernel S T a
  b 𝔪 ((a.1 (detFin s' k.1) : ℂ) • (Ψ <| (𝔪.reductionK₀ k)⁻¹.1 * ·)) P g (x, h)
```

## `modKernel_sum_right`

> Seesaw identity in the second space: the kernel of (S, T ⊕ V) for characters a, bb′, the
> product ΨΨ′ on the two row blocks and PP′, at (g, h ⊕ h′), is θ^{S,T}_{a,b}[Ψ,P](g,h) ·
> θ^{S,V}_{a,b′}[Ψ′,P′](g,h′).

**Lemma**

For any parameter $b'$, $\Psi$, $\mathord{\text{Ψ'}}$, $P$, $P'$, $g$, $h$, $h'$, $\mathord{\text{modKernel}}\left(S, \mathord{\text{T.sum}}\left(V\right), a, b \cdot b', \mathord{\text{𝔪}}, x \mapsto \Psi\left(\mathord{\text{x.toRows₁}}\right) \cdot \mathord{\text{Ψ'}}\left(\mathord{\text{x.toRows₂}}\right), \mathord{\text{renameRowsCols}}\left(\mathord{\text{.inl}}, \mathord{\text{id}}, P\right) \cdot \mathord{\text{renameRowsCols}}\left(\mathord{\text{.inr}}, \mathord{\text{id}}, P'\right), g, \mathord{\text{.sum}}\left(\left(h, h'\right)\right)\right)$ equals $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right) \cdot \mathord{\text{modKernel}}\left(S, V, a, b', \mathord{\text{𝔪}}, \mathord{\text{Ψ'}}, P', g, h'\right)$.

$$
\begin{gathered}
\forall\, b', \Psi, \mathord{\text{Ψ'}}, P, P', g, h, h', \\
\mathord{\text{modKernel}}\left(S, \mathord{\text{T.sum}}\left(V\right), a, b \cdot b', \mathord{\text{𝔪}}, x \mapsto \Psi\left(\mathord{\text{x.toRows₁}}\right) \cdot \mathord{\text{Ψ'}}\left(\mathord{\text{x.toRows₂}}\right), \mathord{\text{renameRowsCols}}\left(\mathord{\text{.inl}}, \mathord{\text{id}}, P\right) \cdot \mathord{\text{renameRowsCols}}\left(\mathord{\text{.inr}}, \mathord{\text{id}}, P'\right), g, \mathord{\text{.sum}}\left(\left(h, h'\right)\right)\right) = \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right) \cdot \mathord{\text{modKernel}}\left(S, V, a, b', \mathord{\text{𝔪}}, \mathord{\text{Ψ'}}, P', g, h'\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma modKernel_sum_right b' Ψ Ψ' P P' g h h' :
  modKernel S (T.sum V) a (b * b') 𝔪 (fun x ↦ Ψ x.toRows₁ * Ψ'
  x.toRows₂) (renameRowsCols .inl id P * renameRowsCols .inr id P') g (.sum (h, h')) = modKernel S T
  a b 𝔪 Ψ P g h * modKernel S V a b' 𝔪 Ψ' P' g h'
```

## `modKernel_sum_left`

> Seesaw identity in the first space: the kernel of (S ⊕ V, T) for characters aa′, b, the
> product ΨΨ′ on the two column blocks and PP′, at (g ⊕ g′, h), is θ^{S,T}_{a,b}[Ψ,P](g,h) ·
> θ^{V,T}_{a′,b}[Ψ′,P′](g′,h).

**Lemma**

For any parameter $a'$, $\Psi$, $\mathord{\text{Ψ'}}$, $P$, $P'$, $g$, $g'$, $h$, $\mathord{\text{modKernel}}\left(\mathord{\text{S.sum}}\left(V\right), T, a \cdot a', b, \mathord{\text{𝔪}}, x \mapsto \Psi\left(\mathord{\text{x.toCols₁}}\right) \cdot \mathord{\text{Ψ'}}\left(\mathord{\text{x.toCols₂}}\right), \mathord{\text{renameRowsCols}}\left(\mathord{\text{id}}, \mathord{\text{.inl}}, P\right) \cdot \mathord{\text{renameRowsCols}}\left(\mathord{\text{id}}, \mathord{\text{.inr}}, P'\right), \mathord{\text{.sum}}\left(\left(g, g'\right)\right), h\right)$ equals $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right) \cdot \mathord{\text{modKernel}}\left(V, T, a', b, \mathord{\text{𝔪}}, \mathord{\text{Ψ'}}, P', g', h\right)$.

$$
\begin{gathered}
\forall\, a', \Psi, \mathord{\text{Ψ'}}, P, P', g, g', h, \\
\mathord{\text{modKernel}}\left(\mathord{\text{S.sum}}\left(V\right), T, a \cdot a', b, \mathord{\text{𝔪}}, x \mapsto \Psi\left(\mathord{\text{x.toCols₁}}\right) \cdot \mathord{\text{Ψ'}}\left(\mathord{\text{x.toCols₂}}\right), \mathord{\text{renameRowsCols}}\left(\mathord{\text{id}}, \mathord{\text{.inl}}, P\right) \cdot \mathord{\text{renameRowsCols}}\left(\mathord{\text{id}}, \mathord{\text{.inr}}, P'\right), \mathord{\text{.sum}}\left(\left(g, g'\right)\right), h\right) = \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right) \cdot \mathord{\text{modKernel}}\left(V, T, a', b, \mathord{\text{𝔪}}, \mathord{\text{Ψ'}}, P', g', h\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma modKernel_sum_left a' Ψ Ψ' P P' g g' h : modKernel (S.sum V) T (a * a') b 𝔪 (fun x ↦ Ψ
  x.toCols₁ * Ψ' x.toCols₂) (renameRowsCols id .inl P * renameRowsCols id .inr P') (.sum (g, g')) h
  = modKernel S T a b 𝔪 Ψ P g h * modKernel V T a' b 𝔪 Ψ' P' g' h
```

## `Modulus.normNegOne`

> The unit of O_E/𝔪 that is the reduction of the chosen element of norm −1 of Ô.

**Definition**

define $\mathord{\text{Modulus.normNegOne}}$ as $\mathord{\text{Weil.normNegOne.map}}\left(\mathord{\text{𝔪.reduction.1}}\right)$.

$$
\mathord{\text{Modulus.normNegOne}} = \mathord{\text{Weil.normNegOne.map}}\left(\mathord{\text{𝔪.reduction.1}}\right)
$$

**Lean declaration (line 100)**

```lean
def Modulus.normNegOne := Weil.normNegOne.map 𝔪.reduction.1
```

## `exists_modKernel_neg_left`

> Negating S conjugates kernels: for some c of modulus one depending only on S and T,
> θ^{S⁻,T}_{a⁻¹υⁿ,b⁻¹υ^{n′}}[Ψ′, P̄](g,h) is c times the conjugate of θ^{S,T}_{a,b}[Ψ,P](g,h),
> where Ψ′(x) is the conjugate of Ψ(η⁻¹x), η = `Modulus.normNegOne`.

**Lemma**

There exists parameter $c$ such that $\left\lVert c \right\rVert$ equals $1$ and (For any parameter $a$, $b$, $\mathord{\text{𝔪}}$, $\Psi$, $P$, $g$, $h$, $\mathord{\text{conj}}\left(\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)\right)$ equals $c \cdot \mathord{\text{modKernel}}\left(\mathord{\text{S.neg}}, T, a^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n'\right)}, \mathord{\text{𝔪}}, \left(\mathord{\text{conj}} \mathbin{<\!|} \Psi \mathbin{<\!|} \mathord{\text{𝔪.normNegOne}}^{-1} \cdot \mathord{\cdot}\right), \mathord{\text{map}}\left(\mathord{\text{conj}}, P\right), \mathord{\text{.neg}}\left(g\right), h\right)$).

$$
\exists\, c,\quad \left\lVert c \right\rVert = 1 \land \left(\forall\, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h,\quad \mathord{\text{conj}}\left(\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)\right) = c \cdot \mathord{\text{modKernel}}\left(\mathord{\text{S.neg}}, T, a^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n'\right)}, \mathord{\text{𝔪}}, \left(\mathord{\text{conj}} \mathbin{<\!|} \Psi \mathbin{<\!|} \mathord{\text{𝔪.normNegOne}}^{-1} \cdot \mathord{\cdot}\right), \mathord{\text{map}}\left(\mathord{\text{conj}}, P\right), \mathord{\text{.neg}}\left(g\right), h\right)\right)
$$

**Lean declaration (line 105)**

```lean
lemma exists_modKernel_neg_left : ∃ c, ‖c‖ = 1 ∧ ∀ a b 𝔪 Ψ P g h, conj (modKernel S T a b 𝔪 Ψ P g
  h) = c * modKernel S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') 𝔪 (conj <| Ψ <|
  𝔪.normNegOne⁻¹ • ·) (map conj P) (.neg g) h
```

## `modDatum_factor`

> If the ideal 𝔪′ is contained in 𝔪, the datum modulo 𝔪′ given by the pullback of Ψ under
> reduction to O_E/𝔪 and by v equals the datum modulo 𝔪 given by Ψ and v.

**Lemma**

For any parameter $\mathord{\text{𝔪'}}$, parameter $h$, $\Psi$, $v$, $\mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪'}}, \left(\Psi \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{factor}}\left(h\right)\right)\right), v\right)$ equals $\mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔪'}},\; h, \Psi, v, \\
\mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪'}}, \left(\Psi \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{factor}}\left(h\right)\right)\right), v\right) = \mathord{\text{modDatum}}\left(S, T, \mathord{\text{𝔪}}, \Psi, v\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma modDatum_factor {𝔪'} h Ψ v : modDatum S T 𝔪' (Ψ <| ·.map (factor h)) v =
  modDatum S T 𝔪 Ψ v
```

## `modKernel_reindex`

> The theta kernel θ[Ψ, P](g, h) is unchanged when the coordinates of S and T are relabelled
> by sign-compatible bijections e, e′ and Ψ, P, g, h are relabelled accordingly.

**Lemma**

For any parameter $e$, $\mathord{\text{he}}$, $e'$, $\mathord{\text{he'}}$, $\Psi$, $P$, $g$, $h$, $\mathord{\text{modKernel}}\left(\mathord{\text{S.reindex}}\left(\left(t := \mathord{\text{s₁}}\right), e, \mathord{\text{he}}\right), \mathord{\text{T.reindex}}\left(\left(t := \mathord{\text{s₂}}\right), e', \mathord{\text{he'}}\right), a, b, \mathord{\text{𝔪}}, \left(\Psi \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{submatrix}}\left(e', e\right)\right), \mathord{\text{renameRowsCols}}\left(e', e, P\right), \mathord{\text{.reindex}}\left(e, \mathord{\text{he}}, g\right), \mathord{\text{.reindex}}\left(\mathord{\text{\_}}, \mathord{\text{he'}}, h\right)\right)$ equals $\mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)$.

$$
\begin{gathered}
\forall\, e, \mathord{\text{he}}, e', \mathord{\text{he'}}, \Psi, P, g, h, \\
\mathord{\text{modKernel}}\left(\mathord{\text{S.reindex}}\left(\left(t := \mathord{\text{s₁}}\right), e, \mathord{\text{he}}\right), \mathord{\text{T.reindex}}\left(\left(t := \mathord{\text{s₂}}\right), e', \mathord{\text{he'}}\right), a, b, \mathord{\text{𝔪}}, \left(\Psi \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{submatrix}}\left(e', e\right)\right), \mathord{\text{renameRowsCols}}\left(e', e, P\right), \mathord{\text{.reindex}}\left(e, \mathord{\text{he}}, g\right), \mathord{\text{.reindex}}\left(\mathord{\text{\_}}, \mathord{\text{he'}}, h\right)\right) = \mathord{\text{modKernel}}\left(S, T, a, b, \mathord{\text{𝔪}}, \Psi, P, g, h\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma modKernel_reindex e he e' he' Ψ P g h : modKernel (S.reindex (t := s₁) e he) (T.reindex (t :=
  s₂) e' he') a b 𝔪 (Ψ <| ·.submatrix e' e) (renameRowsCols e' e P) (.reindex e he g)
  (.reindex _ he' h) = modKernel S T a b 𝔪 Ψ P g h
```

## `modKernelI_block`

> Seesaw identity for I_n = I_{n₁} ⊕ I_{n₂} along a bijection ε: with Ψ, P read on the n₁ rows
> and Ψ′, P′ on the n₂ rows, θ^{T,I_n}_{a,bb′}[ΨΨ′, PP′](g, h₁ ⊕ h₂) =
> θ^{T,I_{n₁}}_{a,b}[Ψ,P](g,h₁) · θ^{T,I_{n₂}}_{a,b′}[Ψ′,P′](g,h₂) for finite adelic h₁, h₂.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 146)**

```lean
lemma modKernelI_block (ε : n₁ ⊕ n₂ ≃ n) b' Ψ Ψ' P P' g h h' : modKernelI T a (b * b') 𝔪 (fun x ↦ Ψ
    (x.submatrix (ε ∘ .inl) id) * Ψ' (x.submatrix (ε ∘ .inr) id)) (renameRowsCols (ε ∘ .inl) id P *
  renameRowsCols (ε ∘ .inr) id P') g (U.block ε (h, h')) = modKernelI T a b 𝔪 Ψ P g h * modKernelI T
  a b' 𝔪 Ψ' P' g h' := by erw [← theta_boxProd_target (e := ε), ← pairWeil_boxProd_target,
  boxProd_integrated, realBoxProd_polyVector, boxProd_name] <;> aesop (add simp (reindex_equiv ε))
```

## `lineTerm`

> For lines split off W' and V', the operator from data of Hom(W',V') to data of Hom(W,V):
> translate by a rank-one map scaled by a, then take both zero terms; β selects one of two
> models.

**Definition**

Given parameter of type $\mathord{\text{Bool}}$ $\beta$, parameter of type $\mathord{\text{𝔸}}\left(E\right)$ $a$, define $\mathord{\text{lineTerm}}\left(\beta, a\right)$ as $\mathord{\text{ite}}\left(\beta, \mathord{\text{X.homTarget}}\left(\mathord{\text{\_}}\right).\mathord{\text{zeroTerm}} \circ L\left(\mathord{\text{A.sourceTerm}}, \mathord{\text{\_}}, a \cdot \mathord{\text{X.kAdelic}}\right), \mathord{\text{A.homSource}}\left(\mathord{\text{\_}}\right).\mathord{\text{zeroTerm}} \circ L\left(\mathord{\text{X.homTarget}}\left(\mathord{\text{\_}}\right).\mathord{\text{zeroTerm}}\right) \circ L\left(\mathord{\text{ϱ}}, \mathord{\text{\_}}, \mathord{\text{matToVec}}\left(a \cdot \mathord{\text{X.lAdelic}} \cdot \mathord{\text{A.lCoord}}\right)\right)\right)$.

$$
\mathord{\text{lineTerm}}\left(\beta, a\right) = \mathord{\text{ite}}\left(\beta, \mathord{\text{X.homTarget}}\left(\mathord{\text{\_}}\right).\mathord{\text{zeroTerm}} \circ L\left(\mathord{\text{A.sourceTerm}}, \mathord{\text{\_}}, a \cdot \mathord{\text{X.kAdelic}}\right), \mathord{\text{A.homSource}}\left(\mathord{\text{\_}}\right).\mathord{\text{zeroTerm}} \circ L\left(\mathord{\text{X.homTarget}}\left(\mathord{\text{\_}}\right).\mathord{\text{zeroTerm}}\right) \circ L\left(\mathord{\text{ϱ}}, \mathord{\text{\_}}, \mathord{\text{matToVec}}\left(a \cdot \mathord{\text{X.lAdelic}} \cdot \mathord{\text{A.lCoord}}\right)\right)\right)
$$

**Lean declaration (line 165)**

```lean
def lineTerm (β : Bool) (a : 𝔸 E) :=
  ite β ((X.homTarget _).zeroTerm ∘L A.sourceTerm _ (a • X.kAdelic)) ((A.homSource _).zeroTerm ∘L
  (X.homTarget _).zeroTerm ∘L ϱ _ (matToVec (a • X.lAdelic * A.lCoord)))
```

## `lineTerm_pairWeil_levi`

> If u = 1 or rk V = rk W, the Levi elements (u, g), (c, h) pass through `lineTerm`:
> with x = cu, ξ becomes ξx for β true and ξx̄⁻¹ otherwise, up to `AutChar.spaceChar` a (rk W) at
> x⁻¹ and powers of |u|, |x|.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 174)**

```lean
lemma lineTerm_pairWeil_levi {u} (hu : u = 1 ∨ card r = card n) a β ξ g c h f : let x := c * u
  lineTerm A X β ξ (pairWeil _ _ (a * upsilonU1) (a * upsilonU1) (A.levi (.scalar _ u, g),
    lineLevi X (c, h)) f) = (√(ideleAbs u) ^ (2 * card r + 2) /
    ((a.spaceChar (card n)).1 x * √(ideleAbs x) ^ (card n + ite β 0 2)) :
    ℂ) • pairWeil W V a a (g, h) (lineTerm A X β (ξ * ite β ↑x (star ↑x⁻¹)) f) := by
  rcases @homTarget_zeroTerm_pairWeil (hk := X.levi_mul_kAdelic (.scalar _ c⁻¹) h),
    @homSource_zeroTerm_pairWeil (hk := A.levi_mul_kAdelic (.scalar _ u) g)
  revert β; simp_all [lineLevi, A.card_eq, X.card_eq, Pi.star_def, smul_smul, varrho_pairWeil,
    pow_mul', conjTranspose_coord, G.mat_inv, ← smul_eq_diagonal_mul, mul_pow,
    AutChar.spaceChar, -matToVec_smul, Splitting.levi, -Subtype.forall]
  cases hu <;> simp [*] <;> constructor <;> field_simp <;> ring
```

## `tsum_lineTerm`

> Poisson summation: the sums over ξ in E of θ of the terms `lineTerm` agree in both
> models. Each model is the mixed Schrödinger model of one splitting of Hom(W',V') over
> Hom(W,V) with explicit frames, adapted when A and X are.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 194)**

```lean
lemma tsum_lineTerm [hA : IsBaseAdapted A] [hX : IsBaseAdapted X] : ∀ β,
  (∀ f, ∑' ξ, θ _ (lineTerm A X true (toAdele ξ) f) = ∑' ξ, θ _ (lineTerm A X β (toAdele ξ) f)) ∧ ∃ᵉ
  (D) (u : GL ((Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × _) _), (∀ a, lineTerm A X β a = D.mixedTerm
  (u⁻¹.1ᴴ *ᵥ (0 ⊕ᵥ matToVec (scalar _ a)))) ∧ IsAdapted D 1 u ∧ D.frameAt 1 u = ((((X.lAdelic ⊗ₖ
  fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols (cond β (X.kAdelic ⊗ₖ
  A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E
  s')ᵀ A.lCoordᵀ).fromCols ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols (cond β
  (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols (X.iAdelic ⊗ₖ A.iCoordᵀ) := by
  refine' let k := A.kᴴ * W'.J; let l := A.lᴴ * W'.J; let m := W.J⁻¹ * A.iᴴ * W'.J
        let S := removePlanes ..; let T β := cond β S S.symm
          let D := Splitting.mk (fromCols (X.k ⊗ₖ (fromRows (W.J * m) k)ᵀ) ((X.i * V.J⁻¹) ⊗ₖ kᵀ))
            (fromCols (X.l ⊗ₖ (fromRows m l)ᵀ) (X.i ⊗ₖ lᵀ))
            (fromCols (fromCols (X.k ⊗ₖ lᵀ) (X.l ⊗ₖ kᵀ)) (X.i ⊗ₖ mᵀ)) ..
          have h β a : lineTerm A X β a =
            (T β).mixedTerm (matToVec (scalar _ a)) ∘L D.zeroTerm := ?a
          fun β ↦ ⟨fun f ↦ by simpa [↓h, diagonal_unique, ← (@Equiv.piUnique (_ × _) (.mk' _)
              _).symm.tsum_eq] using! (S.hasSum_theta_mixedTerm _).tsum_eq.trans ((T
            β).hasSum_theta_mixedTerm _).tsum_eq.symm,
          let f x := Prod.map (.inl ∘ x) (.inr ⊕ᵥ .inl ∘ x) ⊕ᵥ .map .inr (.inl ∘ x) ⊕ᵥ
            .map (.inl ∘ cond β (.swap ∘ x) x) (.inl ∘ cond β x (.swap ∘ x))
          ⟨D.comp (T β), blockGL (blockGL (kroneckerGL 1 (transposeGL (blockGL (star W.x, 1))),
            adaptedHomBasis _ V), 1), fun _ ↦ ?b, .of_eq_submatrix_mul (.mul (.of_stdForm (s' ·.2))
            (hX.1.kronecker hA.1)) (f .inl ⊕ᵥ f .inr ⊕ᵥ .map .inr .inr) (.of_stdForm
            (((s ⊕ᵥ 1) ·.2) ⊕ᵥ 1 ⊕ᵥ 1 ⊕ᵥ (1 ⊕ᵥ (t ·.1) ⊕ᵥ 1) ⊕ᵥ (s ·.2))) (.trans ?c ?e) ?f, ?c⟩⟩
  case e | f => revert β; simp [-kAdelic, -lAdelic, Injective, ← ext_iff,
    stdForm] <;> ac_nf <;> grind
  case' c => cases β <;> simp +zetaDelta [adaptedHomBasis, Splitting.frameAt, kroneckerGL,
    map_J_inv, -coe_units_inv, star, Space.ratMap]
  case' a | b => ext1; cases β <;> simp +zetaDelta [← zeroTerm_rho_iAdelic,
    ← zeroTerm_comp, -coe_units_inv, kronecker_mulVec_eq_matToVec,
    ← smul_eq_mul_diagonal, -fromRows_map] <;> congr 1 <;> apply zeroTerm_congr
  repeat simp [hom, hypSum, homSource, homTarget, conjTranspose_J, ← W'.J⁻¹.mul_assoc,
    ← Matrix.mul_assoc _ (i _), -Matrix.mul_assoc] <;> simp [entrywise, A.card_eq,
    X.card_eq] <;> ring
```

## Lean context

```lean
noncomputable section

open NumberField Matrix MvPolynomial ComplexConjugate WeilData Space Weil Std Modulus Fintype
  Function Pi Ideal.Quotient

variable {E : Type} [Field E] [CMType E] {n} {n' n₁ n₂ : Type} [Fintype n]
  [Fintype n'] [Fintype n₁] [Fintype n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

omit [WeilData E] in

attribute [local simp↓] liftFn_apply disjoint_places_star pairTheta modKernel modDatum smul_comp
  pairSign Equiv.prodSumDistrib

attribute [-simp] θ_apply

seal Space.boxProd realBoxProd

variable {S T a b 𝔪}

open Kronecker Splitting MatMul

attribute [-simp] map_inv₀ inv_mul_cancel₀ Unitary.mul_star_self_of_mem Algebra.smul_mul_assoc
  map_zero

variable {E : _} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [Fintype n']
  [Fintype r] [Fintype r'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit)
  (X : V'.Splitting V Unit)

attribute [local simp] pow_add lineTerm sourceTerm removePlanes

attribute [local simp] kAdelic lAdelic iAdelic kCoord lCoord iCoord Space.map_J Splitting.symm
  hom_point_inv_mul_kronecker Splitting.comp mixedTerm conjTranspose_nonsing_inv

attribute [local simp ←] map_inv
```
