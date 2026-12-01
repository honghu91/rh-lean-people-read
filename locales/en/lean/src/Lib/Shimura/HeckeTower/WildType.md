# Mathematical notes on `WildType.lean`

Source file `src/Lib/Shimura/HeckeTower/WildType.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Hecke algebra of a pair and its action by correspondences on the base of a tower.
> Here only a semigroup acts, and only far enough up the tower. The algebra is a subalgebra of the
> group ring, and the cohomology theory is any linear functor for which the base is the invariants of
> each cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971,
> ch. 3 and 7–8.
> 
> Part of: Density of algebraic vectors, congruences to supercuspidal types; limits of eigensystems
> (known result; see Lib.GaloisRep.WeightCongruence.WeightCongruence).
> 
> This file: Local GL_n at split places, spherical Hecke elements, commuting operators on base
> cohomology. Existence of a wild supercuspidal-type character; principal level inside an open
> subgroup.

## `entryConj`

> The endomorphism of the unitary group {g : gᴴg = 1} of n × n matrices over R that applies the
> involution of R to each entry.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 30)**

```lean
def entryConj {R} [CommRing R] [StarRing R] :=
  (invTransposeGL.toMonoidHom.comp (U 1).subtype).codRestrict (U (1 :
  Matrix n n R)) fun g ↦ mul_eq_one_comm.1 (by simpa [-coe_units_inv] using! congr($(g⁻¹.2)ᵀ))
```

## `conjAtSplit_unitary`

**Lemma**

$\mathord{\text{conjAtSplit}}\left(w, g\right).1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{conjAtSplit}}\left(w, g\right)$ equals $1$.

$$
\mathord{\text{conjAtSplit}}\left(w, g\right).1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{conjAtSplit}}\left(w, g\right) = 1
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma conjAtSplit_unitary :
  (conjAtSplit w g).1ᴴ * conjAtSplit w g = 1
```

## `conjAtSplit_mem_GU`

**Lemma**

$\mathord{\text{conjAtSplit}}\left(w, g\right)$ belongs to $\mathord{\text{GU}}\left(E, n\right)$.

$$
\mathord{\text{conjAtSplit}}\left(w, g\right) \in \mathord{\text{GU}}\left(E, n\right)
$$

**Lean declaration (line 37)**

```lean
@[simp] lemma conjAtSplit_mem_GU : conjAtSplit w g ∈ GU E n
```

## `evalAt_conjAtSplit`

**Lemma**

$\mathord{\text{.map}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{\_}}\right), \mathord{\text{conjAtSplit}}\left(w, g\right)\right)$ equals $\mathord{\text{invTransposeGL}}\left(g\right)$.

$$
\mathord{\text{.map}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{\_}}\right), \mathord{\text{conjAtSplit}}\left(w, g\right)\right) = \mathord{\text{invTransposeGL}}\left(g\right)
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma evalAt_conjAtSplit : .map (evalAt _) (conjAtSplit w g) =
  invTransposeGL g
```

## `evalAt_conjAtSplit_of_ne`

**Lemma**

For any parameter $u$, if $u$ does not equal $\mathord{\text{w.1}}$ and $\mathord{\text{star}}\left(u\right)$ does not equal $w$, then $\mathord{\text{conjAtSplit}}\left(w, g\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, u, \\
u \ne \mathord{\text{w.1}}\;\Longrightarrow \\
\mathord{\text{star}}\left(u\right) \ne w\;\Longrightarrow \\
\mathord{\text{conjAtSplit}}\left(w, g\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma evalAt_conjAtSplit_of_ne {u} : u ≠ w.1 → star u ≠ w → (conjAtSplit w g).map (evalAt u) = 1
```

## `dualComponent_conjAtSplit`

**Lemma**

$\mathord{\text{dualComponent}}\left(w, \mathord{\text{conjAtSplit}}\left(w, g\right)\right)$ equals $g$.

$$
\mathord{\text{dualComponent}}\left(w, \mathord{\text{conjAtSplit}}\left(w, g\right)\right) = g
$$

**Lean declaration (line 47)**

```lean
@[simp] lemma dualComponent_conjAtSplit : dualComponent w (conjAtSplit w g) =
  g
```

## `conj_conjAtSplit`

**Lemma**

For any parameter $g$, if $g$ belongs to $\mathord{\text{GU}}\left(E, n\right)$, then For any parameter $m$, $g \cdot \mathord{\text{conjAtSplit}}\left(w, m\right) \cdot g^{-1}$ equals $\mathord{\text{conjAtSplit}}\left(w, \mathord{\text{dualComponent}}\left(w, g\right) \cdot m \cdot \mathord{\text{dualComponent}}\left(w, g\right)^{-1}\right)$.

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{GU}}\left(E, n\right)\;\Longrightarrow \\
\forall\, m, \\
g \cdot \mathord{\text{conjAtSplit}}\left(w, m\right) \cdot g^{-1} = \mathord{\text{conjAtSplit}}\left(w, \mathord{\text{dualComponent}}\left(w, g\right) \cdot m \cdot \mathord{\text{dualComponent}}\left(w, g\right)^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma conj_conjAtSplit {g} : g ∈ GU E n → ∀ m, g * conjAtSplit w m * g⁻¹ =
  conjAtSplit w (dualComponent w g * m * (dualComponent w g)⁻¹)
```

## `commute_conjAtSplit`

> A unitary similitude g (an element of `GU`) whose component at the split place w
> is 1 commutes with the image under `conjAtSplit` of every m in GL_n(E_w).

**Lemma**

For any parameter $g$, parameter $m$, assuming $g$ belongs to $\mathord{\text{GU}}\left(E, n\right) \sqcap \mathord{\text{dualComponent}}\left(w\right).\mathord{\text{ker}}$ (denoted by $h$), $\mathord{\text{Commute}}\left(g, \mathord{\text{conjAtSplit}}\left(w, m\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g,\; h : g \in \mathord{\text{GU}}\left(E, n\right) \sqcap \mathord{\text{dualComponent}}\left(w\right).\mathord{\text{ker}},\; m, \\
\mathord{\text{Commute}}\left(g, \mathord{\text{conjAtSplit}}\left(w, m\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma commute_conjAtSplit {g} (h : g ∈ GU E n ⊓ (dualComponent w).ker) m :
  Commute g (conjAtSplit w m)
```

## `conjAtSplit_mem_intGL_iff`

**Lemma**

For any parameter $g$, $\mathord{\text{conjAtSplit}}\left(w, g\right)$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right)$ if and only if $g$ belongs to $\mathord{\text{Kw}}\,\ldots$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{conjAtSplit}}\left(w, g\right) \in \mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right) \iff g \in \mathord{\text{Kw}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma conjAtSplit_mem_intGL_iff {g} : conjAtSplit w g ∈ intGL n (Ô E) ↔
  g ∈ Kw ..
```

## `mem_levelGU_of_local`

> A similitude g in GL_n(Ô) lies in the principal level K(𝔑) if at each place v dividing 𝔑 it has
> the same v-component as some element of K(𝔑).

**Lemma**

For any parameter $g$, assuming $g$ belongs to $\mathord{\text{GU}}\,\ldots$ (denoted by $a$) and $g$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right)$ (denoted by $b$) and For any parameter $u$, if $\mathord{\text{𝔑}}$ belongs to $\mathord{\text{u.1}}$, then There exists parameter $\kappa$ such that $\kappa$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ and $\mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $\mathord{\text{κ.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ (denoted by $H$), $g$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$.

$$
\begin{gathered}
\forall\, g,\; a : g \in \mathord{\text{GU}}\,\ldots,\; b : g \in \mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right),\; H : \forall\, u,\quad \mathord{\text{𝔑}} \in \mathord{\text{u.1}} \Longrightarrow \left(\exists\, \kappa,\quad \kappa \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right) \land \mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = \mathord{\text{κ.map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)\right), \\
g \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma mem_levelGU_of_local {g} (a : g ∈ GU ..) (b : g ∈ intGL n (Ô E)) (H : ∀ u, 𝔑 ∈ u.1 →
  ∃ κ ∈ levelGU n 𝔑, g.map (evalAt u) = κ.map (evalAt u)) : g ∈ levelGU n 𝔑
```

## `isOpen_comap_conjAtSplit`

**Lemma**

assuming $\mathord{\text{𝔑}}$ does not equal $0$ (denoted by $\mathord{\text{h₀}}$), $\mathord{\text{IsOpen}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right).\mathord{\text{comap}}\left(\mathord{\text{conjAtSplit}}\left(w\right)\right).\mathord{\text{carrier}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{h₀}} : \mathord{\text{𝔑}} \ne 0, \\
\mathord{\text{IsOpen}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right).\mathord{\text{comap}}\left(\mathord{\text{conjAtSplit}}\left(w\right)\right).\mathord{\text{carrier}}\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma isOpen_comap_conjAtSplit (h₀ : 𝔑 ≠ 0) : IsOpen ((levelGU n 𝔑).comap (conjAtSplit
  w)).carrier
```

## `conjAtSplit_dualComponent`

> Let w be split, 𝔑 ∉ w̄, κ ∈ K(𝔑). Then c', the unitary element equal to κ at w and 1 away
> from w, w̄, lies in K(𝔑), and c'⁻¹κ commutes with the whole image of `conjAtSplit` at w.

**Lemma**

For any parameter $\kappa$, assuming $\mathord{\text{𝔑}}$ does not belong to $\mathord{\text{star}}\left(\mathord{\text{w.1}}\right).1$ (denoted by $h'$) and $\kappa$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ (denoted by $\mathord{\text{hκ}}$), $\mathord{\text{conjAtSplit}}\left(w, \mathord{\text{dualComponent}}\left(w, \kappa\right)\right)$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$ and (For any parameter $m$, $\mathord{\text{Commute}}\left(\mathord{\text{conjAtSplit}}\left(w, \mathord{\text{dualComponent}}\left(w, \kappa\right)\right)^{-1} \cdot \kappa, \mathord{\text{conjAtSplit}}\left(w, m\right)\right)$ holds).

$$
\begin{gathered}
\forall\, h' : \mathord{\text{𝔑}} \notin \mathord{\text{star}}\left(\mathord{\text{w.1}}\right).1,\; \kappa,\; \mathord{\text{hκ}} : \kappa \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \\
\mathord{\text{conjAtSplit}}\left(w, \mathord{\text{dualComponent}}\left(w, \kappa\right)\right) \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right) \land \left(\forall\, m,\quad \mathord{\text{Commute}}\left(\mathord{\text{conjAtSplit}}\left(w, \mathord{\text{dualComponent}}\left(w, \kappa\right)\right)^{-1} \cdot \kappa, \mathord{\text{conjAtSplit}}\left(w, m\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma conjAtSplit_dualComponent (h' : 𝔑 ∉ (star w.1).1) {κ} (hκ : κ ∈ levelGU n 𝔑) : conjAtSplit w
  (dualComponent w κ) ∈ levelGU n 𝔑 ∧ ∀ m, Commute ((conjAtSplit w (dualComponent w κ))⁻¹ * κ)
  (conjAtSplit w m)
```

## `mem_heckeAlgebra`

**Lemma**

For any parameter $D$, $b$, assuming $\mathord{\text{𝔑}}$ does not belong to $\mathord{\text{star}}\left(\mathord{\text{w.1}}\right).1$ (denoted by $h'$) and $b$ belongs to $\mathord{\text{spanOn}}\left(k, D\right)$ (denoted by $\mathord{\text{hb}}$) and For any parameter $g$, if $g$ belongs to $D$, then $g$ belongs to $\mathord{\text{GUPlus}}\left(E, n\right)$ and (For any parameter $d$, if (For any parameter $m$, $\mathord{\text{Commute}}\left(d, \mathord{\text{conjAtSplit}}\left(w, m\right)\right)$ holds), then $\mathord{\text{Commute}}\left(d, g\right)$ holds) (denoted by $\mathord{\text{hr}}$) and $b$ belongs to $\mathord{\text{fixedToEigen}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \mathord{\text{conjAtSplit}}\left(w\right)\right)$ (denoted by $h$), $b$ belongs to $\mathord{\text{heckeAlgebra}}\left(n, k, \mathord{\text{𝔑}}\right)$.

$$
\begin{gathered}
\forall\, h' : \mathord{\text{𝔑}} \notin \mathord{\text{star}}\left(\mathord{\text{w.1}}\right).1,\; D, b,\; \mathord{\text{hb}} : b \in \mathord{\text{spanOn}}\left(k, D\right),\; \mathord{\text{hr}} : \forall\, g,\quad g \in D \Longrightarrow g \in \mathord{\text{GUPlus}}\left(E, n\right) \land \left(\forall\, d,\quad \left(\forall\, m,\quad \mathord{\text{Commute}}\left(d, \mathord{\text{conjAtSplit}}\left(w, m\right)\right)\right) \Longrightarrow \mathord{\text{Commute}}\left(d, g\right)\right),\; h : b \in \mathord{\text{fixedToEigen}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right), \mathord{\text{conjAtSplit}}\left(w\right)\right), \\
b \in \mathord{\text{heckeAlgebra}}\left(n, k, \mathord{\text{𝔑}}\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma mem_heckeAlgebra (h' : 𝔑 ∉ (star w.1).1) {D b} (hb : b ∈ spanOn k D) (hr : ∀ g ∈ D,
  g ∈ GUPlus E n ∧ ∀ d, (∀ m, Commute d (conjAtSplit w m)) → Commute d g) (h : b ∈ fixedToEigen
  (levelGU n 𝔑) (conjAtSplit w)) : b ∈ heckeAlgebra n k 𝔑
```

## `commute_scalar_GL`

**Lemma**

For any parameter $z$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $g$, $\mathord{\text{Commute}}\left(g, \mathord{\text{.scalar}}\left(n, z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, z,\; g : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right), \\
\mathord{\text{Commute}}\left(g, \mathord{\text{.scalar}}\left(n, z\right)\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma commute_scalar_GL z (g : GL n (𝔸f E)) : Commute g (.scalar n z)
```

## `centralScalar_mem_GU`

> Let K₀ be quadratic, x a finite idele of K₀, z the scalar matrix of the conjugate of x. Then
> z is a unitary similitude, and a frame for c·1 if the rational c equals the module of the
> norm of x to ℚ.

**Lemma**

For any parameter $x$, $\mathord{\text{centralScalar}}\left(x\right)$ belongs to $\mathord{\text{GU}}\left(E, n\right)$ and (For any rational number $c$, if $c$ equals $\mathord{\text{finIdeleAbs}}\left(\mathord{\text{x.map}}\left(\mathord{\text{adeleNorm}}\left(\mathbb{Q}, \mathord{\text{\_}}\right)\right)\right)$, then $\mathord{\text{IsScalarFrame}}\left(\left(\mathord{\text{centralScalar}}\left(x\right) : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)\right), c\right)$ holds).

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{centralScalar}}\left(x\right) \in \mathord{\text{GU}}\left(E, n\right) \land \left(\forall\, c\in \mathbb{Q},\quad c = \mathord{\text{finIdeleAbs}}\left(\mathord{\text{x.map}}\left(\mathord{\text{adeleNorm}}\left(\mathbb{Q}, \mathord{\text{\_}}\right)\right)\right) \Longrightarrow \mathord{\text{IsScalarFrame}}\left(\left(\mathord{\text{centralScalar}}\left(x\right) : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)\right), c\right)\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma centralScalar_mem_GU x : centralScalar x ∈ GU E n ∧ ∀ c : ℚ, c = finIdeleAbs
  (x.map (adeleNorm ℚ _)) → IsScalarFrame (centralScalar x : GL n (𝔸f E)) c
```

## `tau_mem_spanOn`

**Lemma**

For any parameter $j$, $\mathord{\text{heckeSum}}\left(n, k, w, j\right)$ belongs to $\mathord{\text{spanOn}}\left(k, \mathord{\text{range}}\left(\mathord{\text{heckeIsogeny}}\left(w\right)\right)\right)$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{heckeSum}}\left(n, k, w, j\right) \in \mathord{\text{spanOn}}\left(k, \mathord{\text{range}}\left(\mathord{\text{heckeIsogeny}}\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma tau_mem_spanOn {j} : heckeSum n k w j ∈ spanOn k (range (heckeIsogeny w))
```

## `evalAt_centralScalar_of_ne`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, $u$, parameter $x$, assuming $\mathord{\text{u.below}}\left(\mathord{\text{\_}}\right)$ does not equal $\mathord{\text{star}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right)$ (denoted by $h$), $\mathord{\text{centralScalar}}\left(\left(n := n\right), \mathord{\text{locIdele}}\left(w, x\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(\mathord{\text{\_}}, E\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, w, u : \mathord{\text{FinPlace}}\left(E\right),\; h : \mathord{\text{u.below}}\left(\mathord{\text{\_}}\right) \ne \mathord{\text{star}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right),\; x, \\
\mathord{\text{centralScalar}}\left(\left(n := n\right), \mathord{\text{locIdele}}\left(w, x\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(\mathord{\text{\_}}, E\right)\right)\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(u\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma evalAt_centralScalar_of_ne {w u : FinPlace E} (h : u.below _ ≠ star (w.below (QuadField d₀)))
  x : (centralScalar (n := n) ((locIdele w x).map (adeleNorm _ E))).map (evalAt u) = 1
```

## `heckeIsogeny_mem_GUPlus`

> At a split place w, the element `heckeIsogeny` attached to w and any subspace U is a similitude
> with integral inverse.

**Lemma**

For any parameter $w$, $U$, $\mathord{\text{heckeIsogeny}}\left(w, U\right)$ belongs to $\mathord{\text{GUPlus}}\left(E, n\right)$.

$$
\begin{gathered}
\forall\, w, U, \\
\mathord{\text{heckeIsogeny}}\left(w, U\right) \in \mathord{\text{GUPlus}}\left(E, n\right)
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma heckeIsogeny_mem_GUPlus w U : heckeIsogeny w U ∈ GUPlus E n
```

## `SafePlace.mem_levelSpace_conjAtSplit`

**Lemma**

$x$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{conjAtSplit}}\left(\mathord{\text{s.1}}\right)\right), \mathord{\text{Kw}}\left(n, \mathord{\text{\_}}\right)\right)$.

$$
x \in \mathord{\text{levelSpace}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{conjAtSplit}}\left(\mathord{\text{s.1}}\right)\right), \mathord{\text{Kw}}\left(n, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 132)**

```lean
lemma SafePlace.mem_levelSpace_conjAtSplit : x ∈ levelSpace (π.comp (conjAtSplit s.1)) (Kw n _)
```

## `asAlgebraHom_tau`

**Lemma**

$\mathord{\text{π.asAlgebraHom}}\left(\mathord{\text{heckeSum}}\left(n, k, \mathord{\text{s.1}}, \mathord{\text{s.2}}\right), x\right)$ equals $\pi\left(\mathord{\text{centralScalar}}\left(\left(\mathord{\text{unifNorm}}\left(\mathord{\text{s.1.1}}\right)^{\mathord{\text{s.2}}}\right)^{-1}\right), \mathord{\text{heckeGL}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{conjAtSplit}}\left(\mathord{\text{s.1}}\right)\right), \mathord{\text{s.2}}, x\right)\right)$.

$$
\mathord{\text{π.asAlgebraHom}}\left(\mathord{\text{heckeSum}}\left(n, k, \mathord{\text{s.1}}, \mathord{\text{s.2}}\right), x\right) = \pi\left(\mathord{\text{centralScalar}}\left(\left(\mathord{\text{unifNorm}}\left(\mathord{\text{s.1.1}}\right)^{\mathord{\text{s.2}}}\right)^{-1}\right), \mathord{\text{heckeGL}}\left(\mathord{\text{π.comp}}\left(\mathord{\text{conjAtSplit}}\left(\mathord{\text{s.1}}\right)\right), \mathord{\text{s.2}}, x\right)\right)
$$

**Lean declaration (line 136)**

```lean
lemma asAlgebraHom_tau : π.asAlgebraHom (heckeSum n k s.1 s.2) x =
  π (centralScalar (unifNorm s.1.1 ^ s.2)⁻¹) (heckeGL (π.comp (conjAtSplit s.1)) s.2
  x)
```

## `tauHecke`

> For a safe split place w and j in ℕ, the element τ_{w,j} as a member of the Hecke algebra of
> level K(𝔑) over k.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 143)**

```lean
def tauHecke : heckeAlgebra n k 𝔑 := ⟨_, mem_heckeAlgebra (s.1.2.2.2 _ (below_star _))
  tau_mem_spanOn (by simp [heckeIsogeny_mem_GUPlus]; simp_all [heckeIsogeny, commute_scalar_GL])
  fun _ _ _ π _ h ↦ (asAlgebraHom_tau s h).symm.subst (map_mem_levelSpace_of_commute
  ((isBiInvariant_basicDoubleCoset _).heckeFun_mem (SafePlace.mem_levelSpace_conjAtSplit s h) ⟨_,
  conjAtSplit_mem_intGL_iff.1 ·.2.2.1⟩) (by simp [commute_scalar_GL]))⟩
```

## `asAlgebraHom_tauHecke_comm`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 149)**

```lean
lemma asAlgebraHom_tauHecke_comm : let T s := π.asAlgebraHom (tauHecke s).1; T s (T s' x) =
    T s' (T s x) := by
  intro; repeat erw [asAlgebraHom_tau _ ((tauHecke _).2.2 h), asAlgebraHom_tau _ h,
    ← map_heckeFun (π _)]
  refine congr($((commute_scalar_GL ..).map π) $(heckeSplit_comm (π :=
    .comp _ (.domRestrict ..)) s.1.1.2 s'.1.1.2 _ _ ?_ ?_)) <;> exact (mem_sphericalAt_iff
    (by grind)).2 (SafePlace.mem_levelSpace_conjAtSplit _ h)
  all_goals first | exact fun _ ↦ congr($((commute_scalar_GL ..).map π) _).symm | simp
```

## `Model.exists_commuting_tau_ops`

> Suppose each π* = F(u_{i,1}) is injective with image containing the Δ_i-invariants, and
> level I(w) contains all g_D at w. Then commuting t_{w,j} on F(Z), Z the base of the model,
> satisfy π*t_{w,j} = ∑_{dim
> D = j} u_{g_D}* on I(w), and ∑ (b·p(τ))_g Ψ(u_g*) = ∑ b_g Ψ(u_g* p(t)) on deep levels (p a
> word, Ψ additive, b supported on `GUPlus`).
> 
> Known result: Hecke algebra of a pair and its action by correspondences on the base of a tower.

This declaration is shown in the original Lean. Expected ), found ⟦.

**Lean declaration (line 169)**

```lean
lemma Model.exists_commuting_tau_ops {E : Type} [Field E] [CMBase E]
    {𝔑 : NumberField.RingOfIntegers E} [HasQuadSubfield d₀ E] {ν R} {T : Model n _ 𝔑 ν R} {F :
  _ ⥤ ModuleCat.{2} k} (hi : ∀ i, Function.Injective (F.map (T.leg i ⟦1⟧).op)) (hd : ∀ i y,
  (∀ δ, F.map (T.deck i δ).asHom.op y = y) → y ∈ (F.map (T.leg i ⟦1⟧).op).hom.range)
    {I : SafePlace 𝔑 →
  _} (p : ∀ w U, heckeIsogeny w U ∈ T.s (I w)) : let u i q := (F.map (T.leg i q).op).hom
  ∃ t : _ → End k _, (∀ s s', Commute (t s) (t s')) ∧ (∀ w j, u (I w) ⟦1⟧ ∘ₗ t (w, j) =
    cosetSum (u _) (heckeSum n k w j)) ∧ ∀ k' [CommRing k'] (L : List _), ∀ b ∈ spanOn k' (GUPlus E
    n), ∀ᶠ i in .atTop, ∀ {N} [AddCommGroup.{2} N] [Module k' N] (Ψ : _ →+ N), cosetSum (Ψ <|
    u i ·) (b * (L.map tauHecke).prod.1) = cosetSum (Ψ <| u i · ∘ₗ (L.map t).prod) b := by
  intro u
  refine .imp (fun t ht ↦ (fun K ↦ ⟨fun s s' ↦ have A L := K.2 k L _ (OneMemClass.one_mem
      (heckeAlgebra _ _ 𝔑)).1; ((A [s, s']).and (A [s', s])).exists.elim fun i ⟨a, b⟩ ↦ (cancel_left
      (hi i)).1 (by simpa [asAlgebraHom_tauHecke_comm s, ↓single_one_mem_levelSpace, by
                      simpa using b (.id _)] using (a (.id _)).symm), K⟩) ⟨ht, fun k _ L ↦ L.rec (by
    simp [End.one_eq_id]) fun s L ih b ↦ closure_induction (by simp) (fun _ _ _ _ ↦ (·.mp <| ·.mono
    (by clear * -; simp_all))) fun | _, _, ⟨g, H, rfl⟩ => (ih _ (spanOn.mul (Submodule.subset_span
    (by tauto)) (tauHecke s).2.1 (by bound))).mp ((T.eventually_translate (I s.1) H).mono
    fun i ⟨_, f, H⟩ h _ _ _ _ ↦ ?_)⟩) ⟨Prod.rec _, fun w j ↦ codRestrictOfInjective_comp _ _ (hi _)
    fun x ↦ hd _ _ (T.deck_comp_leg _ · |>.elim fun κ
    h ↦ by simpa [tauHecke, ← F.map_comp_apply, ← op_comp, *, u] using congr(($((tauHecke (w,
    j)).2.2 single_one_mem_levelSpace κ)).coeff.linearCombination k (u _) x))⟩
  simp [tauHecke] at h ⊢; rw [h, ← map_sum]; congr with _
  simpa [← F.map_comp_apply, ← op_comp, H, p, T.one_mem,
    u] using congr(F.map f.op ($(ht ..) _)).symm
```

## `exists_isCuspidalType`

> For N ≥ 1 and a finite place w, some character of 1 + ϖM_N(O_w) is nontrivial on every
> unipotent radical (`IsCuspidalType`) and trivial on 1 + ϖ²M_N(O_w).

**Lemma**

For any parameter $N$, assuming $N$ is nonzero, There exists parameter $\theta$ such that $\mathord{\text{IsCuspidalType}}\left(\mathord{\text{localCongruence}}\left(\mathord{\text{Fin}}\left(N\right), w, 0\right), \theta\right)$ holds and (For any parameter $k$, if $\mathord{\text{k.1}}$ belongs to $\mathord{\text{localCongruence}}\left(\mathord{\text{\_}}, w, 1\right)$, then $\theta\left(k\right)$ equals $1$).

$$
\begin{gathered}
\forall\, N,\; \left[N\ne 0\right], \\
\exists\, \theta,\quad \mathord{\text{IsCuspidalType}}\left(\mathord{\text{localCongruence}}\left(\mathord{\text{Fin}}\left(N\right), w, 0\right), \theta\right) \land \left(\forall\, k,\quad \mathord{\text{k.1}} \in \mathord{\text{localCongruence}}\left(\mathord{\text{\_}}, w, 1\right) \Longrightarrow \theta\left(k\right) = 1\right)
\end{gathered}
$$

**Lean declaration (line 207)**

```lean
lemma exists_isCuspidalType N [NeZero N] : ∃ θ, IsCuspidalType (localCongruence (Fin N) w 0) θ ∧
    ∀ k, k.1 ∈ localCongruence _ w 1 → θ k = 1
```

## `exists_levelGU_conj_le`

> Let the open H contain the integral points trivial at S, each w in S having w or w̄ in B.
> Then some multiple 𝔑 of N in O_E lies exactly in the primes of B and those containing N, and
> u ∈ H whenever ū has principal level 𝔑.

**Lemma**

For any parameter $H$, parameter of type $\mathord{\text{H.IsOpen}}$ $\mathord{\text{hH}}$, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $S$, $B$, parameter $N$, assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available and $\mathord{\text{Kf}}\left(E, n\right) \sqcap \mathord{\text{trivialOn}}\left(n, S\right)$ is less than or equal to $H$ (denoted by $\mathord{\text{hS}}$) and For any parameter $w$, if $w$ belongs to $S$, then $w$ belongs to $B$ or $\mathord{\text{star}}\left(w\right)$ belongs to $B$ (denoted by $\mathord{\text{hB}}$), There exists parameter $\mathord{\text{𝔑}}$ such that $N$ divides $\mathord{\text{𝔑}}$ and ((For any parameter $w$, $\mathord{\text{𝔑}}$ belongs to $\mathord{\text{w.1}}$ if and only if ($N$ belongs to $\mathord{\text{w.1}}$ or $w$ belongs to $B$)) and (For any parameter $u$, if $\mathord{\text{invTransposeGL}}\left(\mathord{\text{u.1}}\right)$ belongs to $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$, then $u$ belongs to $H$)).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right],\; H,\; \mathord{\text{hH}} : \mathord{\text{H.IsOpen}},\; S, B : \mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right),\; \mathord{\text{hS}} : \mathord{\text{Kf}}\left(E, n\right) \sqcap \mathord{\text{trivialOn}}\left(n, S\right) \le H,\; \mathord{\text{hB}} : \forall\, w,\quad w \in S \Longrightarrow w \in B \lor \mathord{\text{star}}\left(w\right) \in B,\; N, \\
\exists\, \mathord{\text{𝔑}},\quad N \mid \mathord{\text{𝔑}} \land \left(\forall\, w,\quad \mathord{\text{𝔑}} \in \mathord{\text{w.1}} \iff N \in \mathord{\text{w.1}} \lor w \in B\right) \land \left(\forall\, u,\quad \mathord{\text{invTransposeGL}}\left(\mathord{\text{u.1}}\right) \in \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right) \Longrightarrow u \in H\right)
\end{gathered}
$$

**Lean declaration (line 243)**

```lean
lemma exists_levelGU_conj_le [IsCMField E] {H} (hH : H.IsOpen) {S B : Finset (FinPlace E)} (hS :
    Kf E n ⊓ trivialOn n S ≤ H) (hB : ∀ w ∈ S, w ∈ B ∨ star w ∈ B) N : ∃ 𝔑, N ∣ 𝔑 ∧
    (∀ w, 𝔑 ∈ w.1 ↔ N ∈ w.1 ∨ w ∈ B) ∧ ∀ u, invTransposeGL u.1 ∈ levelGU n 𝔑 → u ∈ H
```

## Lean context

```lean
noncomputable section

open NumberField Matrix CategoryTheory Set Module WithZero Valued IsLocalRing Gf FiniteField
  IsDedekindDomain.HeightOneSpectrum QuotientAddGroup QZ Polynomial Ideal Fintype IsPrime

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type} [Fintype n]
  {𝔑 : NumberField.RingOfIntegers E} {d₀ : ℕ} [HasQuadSubfield d₀ E] {k W : Type} [CommRing.{0} k]
  [AddCommGroup.{0} W] [Module k W] {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E}
  (g : GL n (LocField w.1)) (s s' : SafePlace 𝔑 × ℕ) {x : W} (h : x ∈ levelSpace π (levelGU n 𝔑))

attribute [local simp] heckeSum cosetFn spanOn starRingEnd_apply Model.cosetSum mem_intGL

omit [IsCMField E] in

include h

omit h

open LinearMap Submodule

end

attribute [-instance] instCoeTCOfCoe

variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

attribute [local simp] Matrix.single_apply
  expUnit_eq_one_iff adicCompletionIntegers.isUnit_iff_valued_eq_one
  Subgroup.ofDiv exists_eq_mul_iff_v_le Matrix.transvection funext_iff
```
