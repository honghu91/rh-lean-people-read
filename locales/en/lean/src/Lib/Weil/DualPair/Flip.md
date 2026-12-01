# Mathematical notes on `Flip.lean`

Source file `src/Lib/Weil/DualPair/Flip.lean`

Declarations identified: 8.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: Adjoint map exchanges the two groups of a dual pair, up to a phase.

## `flipIdele`

> For a sign t and a unit c of Ô, the idele with component t at every infinite place and
> finite part cα/ᾱ.

**Definition**

Given parameter of type $\mathord{\text{Ô}}\left(E, \mathord{\text{ˣ}}\right)$ $c$, parameter of type $\mathord{\text{ℤˣ}}$ $t$, define $\mathord{\text{flipIdele}}\left(c, t\right)$ as $\mathord{\text{MulEquiv.prodUnits.symm}}\left(\left(\mathord{\text{t.map}}\left(\mathord{\text{castRingHom}}\left(\mathord{\text{\_}}\right).1\right), \mathord{\text{c.map}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{subtype}}\right) \cdot \alpha \cdot \mathord{\text{star}}\left(\alpha^{-1}\right)\right)\right)$ with values of type $\mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{flipIdele}}\left(c, t\right) = \mathord{\text{MulEquiv.prodUnits.symm}}\left(\left(\mathord{\text{t.map}}\left(\mathord{\text{castRingHom}}\left(\mathord{\text{\_}}\right).1\right), \mathord{\text{c.map}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{subtype}}\right) \cdot \alpha \cdot \mathord{\text{star}}\left(\alpha^{-1}\right)\right)\right)
$$

**Lean declaration (line 18)**

```lean
@[simps! -isSimp val] noncomputable def flipIdele (c : (Ô E)ˣ) (t : ℤˣ) :
    (𝔸 E)ˣ := MulEquiv.prodUnits.symm (t.map (castRingHom _).1, c.map (Ô E).subtype * α * star α⁻¹)
```

## `flipCoords`

> For a unit c of Ô with c̄c = −1 and signs t′ = −t, the change of coordinates x ↦ (1, cα/ᾱ)
> ε_s x* ε_t from signs t′_i s_j to signs s_j t_i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
noncomputable def flipCoords : Std E (.id ℂ) (homSigns t s) (homSigns s t') := by
  use starCoordEquiv (.prodComm ..) (flipIdele c ∘ homSigns t s),
    starCoordEquiv (.prodCongr 1 (.prodComm ..)) (.map (castRingHom ℂ) <| homSigns t s ·.2),
    starCoordEquiv (.prodComm ..) fun _ ↦ c.map (Ô E).subtype
  any_goals intro; erw [Submodule.smul_mem_iff' _ c]
  repeat simp_all [adelicSum, val_scaleIdele_fst, val_scaleIdele_snd, realHeis, signMatrix,
    intVectors, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc, ← cast_mul,
    mul_comm, ← psi₀_star, stdLattice, dotProduct] <;> grind [star_mul', star_one, α.mul_inv,
    star_star, star_mem_Ô]
```

## `flipCoords_apply`

> Let c be a unit of Ô with c̄c = −1 and t' = −t. The change of coordinates `flipCoords` sends
> an adelic matrix x to u·ε_s x* ε_t, with ε_s, ε_t the standard forms and u the idele (1,
> cα/ᾱ), 1 at infinity.

**Lemma**

For any parameter $x$, $\mathord{\text{flipCoords}}\left(\left(s := s\right), \mathord{\text{hc}}, \mathord{\text{ht}}\right).\varphi\left(x\right)$ equals $\mathord{\text{matToVec}}\left(\mathord{\text{flipIdele}}\left(c, 1\right).1 \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{vecToMat}}\left(x, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, t\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{flipCoords}}\left(\left(s := s\right), \mathord{\text{hc}}, \mathord{\text{ht}}\right).\varphi\left(x\right) = \mathord{\text{matToVec}}\left(\mathord{\text{flipIdele}}\left(c, 1\right).1 \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{vecToMat}}\left(x, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, t\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma flipCoords_apply x : (flipCoords (s := s) hc ht).φ x = matToVec ((flipIdele c 1).1 • (stdForm
  E s * (vecToMat x)ᴴ * stdForm E t))
```

## `flipCoords_map_omega`

> Let c ∈ Ô^× have c̄c = −1, V′ have signs opposite to V, and φ be the adjoint `flipCoords`.
> Then (ω(g,h)f)^φ = υ(det g)^{rk W} υ(det h)^{−rk V} ω(h,g)f^φ, for the Weil representations
> of Hom(V,W) and Hom(W,V′).

**Lemma**

For any parameter $V'$, parameter $g$, $h$, $f$, $\mathord{\text{flipCoords}}\left(\mathord{\text{hc}}, \mathord{\text{rfl}}\right).\mathord{\text{map}}\left(\mathord{\text{V.hom}}\left(W\right).\omega\left(\mathord{\text{onHom}}\left(\left(g, h\right)\right), f\right)\right)$ equals $\mathord{\text{pairChar}}\left(\mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(a\right)}, \left(h, g\right)\right) \cdot \mathord{\text{W.hom}}\left(V'\right).\omega\left(\mathord{\text{onHom}}\left(\left(h, \mathord{\text{.neg}}\left(g\right)\right)\right), \mathord{\text{flipCoords}}\left(\mathord{\text{hc}}, \mathord{\text{rfl}}\right).\mathord{\text{map}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, V',\; g, h, f, \\
\mathord{\text{flipCoords}}\left(\mathord{\text{hc}}, \mathord{\text{rfl}}\right).\mathord{\text{map}}\left(\mathord{\text{V.hom}}\left(W\right).\omega\left(\mathord{\text{onHom}}\left(\left(g, h\right)\right), f\right)\right) = \mathord{\text{pairChar}}\left(\mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(a\right)}, \left(h, g\right)\right) \cdot \mathord{\text{W.hom}}\left(V'\right).\omega\left(\mathord{\text{onHom}}\left(\left(h, \mathord{\text{.neg}}\left(g\right)\right)\right), \mathord{\text{flipCoords}}\left(\mathord{\text{hc}}, \mathord{\text{rfl}}\right).\mathord{\text{map}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma flipCoords_map_omega {V'} g h f : (flipCoords hc rfl).map ((V.hom W).ω (onHom (g, h)) f) =
  pairChar (upsilonU1 ^ card n)
  (upsilonU1 ^ card a) (h, g) • (W.hom V').ω (onHom (h, .neg g)) ((flipCoords hc rfl).map f)
```

## `flipSpace`

> The opposite space of V = (J, x): matrix −J, opposite signs, point x scaled by the idele (1,
> c̄ᾱ/α), c the fixed finite idele with c̄c = −1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 60)**

```lean
@[simps -isSimp] noncomputable def flipSpace : Space E _ (-t) := ⟨-V.J, .scalar _
  (star (flipIdele Weil.normNegOne 1)) * V.x, by simp [Matrix.map_neg, V.gram_point, stdForm,
            ← smul_eq_diagonal_mul, ← diagonal_smul]; grind [star_normNegOne_mul_self, star_mul,
  star_one, α.mul_inv]⟩
```

## `exists_pairTheta_flip`

> Let V' have signs opposite to V and x_{V'} l = (1, conj(cα/ᾱ))·x_V. For each b some z of
> modulus one has θ^{W,V'}_{b⁻¹υ^{rk W}, a'⁻¹υ^{rk V}}(f^φ)(h, lg) = z θ^{V,W}_{a',b}(f)(g,h)
> for all a', f, g, h, φ being `flipCoords`.

**Lemma**

For any parameter $V'$, parameter of type $G\left(E, t'\right)$ $l$, parameter $b$, assuming $\mathord{\text{V'.x.1}} \cdot \mathord{\text{l.mat}}$ equals $\mathord{\text{star}}\left(\mathord{\text{flipIdele}}\left(c, 1\right).1\right) \cdot \mathord{\text{V.x}}$ (denoted by $\mathord{\text{hl}}$), There exists parameter $z$ such that $\left\lVert z \right\rVert$ equals $1$ and (For any parameter $a'$, $f$, $g$, $h$, $g'$, if $\mathord{\text{g'.mat}}$ equals $\mathord{\text{l.mat}} \cdot \mathord{\text{g.mat}}$, then $\mathord{\text{pairTheta}}\left(W, V', b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, a'^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(a\right)}, \mathord{\text{flipCoords}}\left(\mathord{\text{hc}}, \mathord{\text{ht}}\right).\mathord{\text{map}}\left(f\right), \left(h, g'\right)\right)$ equals $z \cdot \mathord{\text{pairTheta}}\left(V, W, a', b, f, \left(g, h\right)\right)$).

$$
\begin{gathered}
\forall\, V',\; l : G\left(E, t'\right),\; \mathord{\text{hl}} : \mathord{\text{V'.x.1}} \cdot \mathord{\text{l.mat}} = \mathord{\text{star}}\left(\mathord{\text{flipIdele}}\left(c, 1\right).1\right) \cdot \mathord{\text{V.x}},\; b, \\
\exists\, z,\quad \left\lVert z \right\rVert = 1 \land \left(\forall\, a', f, g, h, g',\quad \mathord{\text{g'.mat}} = \mathord{\text{l.mat}} \cdot \mathord{\text{g.mat}} \Longrightarrow \mathord{\text{pairTheta}}\left(W, V', b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, a'^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(a\right)}, \mathord{\text{flipCoords}}\left(\mathord{\text{hc}}, \mathord{\text{ht}}\right).\mathord{\text{map}}\left(f\right), \left(h, g'\right)\right) = z \cdot \mathord{\text{pairTheta}}\left(V, W, a', b, f, \left(g, h\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma exists_pairTheta_flip V' (l : G E t') (hl : V'.x.1 * l.mat = star (flipIdele c 1).1 • V.x) b :
  ∃ z, ‖z‖ = 1 ∧ ∀ a' f g h g', g'.mat = l.mat * g.mat → pairTheta W V' (b⁻¹ * upsilonU1 ^ card n)
  (a'⁻¹ * upsilonU1 ^ card a) ((flipCoords hc ht).map f) (h, g') =
  z * pairTheta V W a' b f (g, h)
```

## `flipPoly`

> The ℂ-algebra map on polynomials sending the variable X_(τ,i,j) to −s_i t_j X_(τ,j,i):
> transposition with signs.

**Definition**

Given parameter $t$, $s$, define $\mathord{\text{flipPoly}}\left(t, s\right)$ as $\mathord{\text{bind₁}}\left(p : \mathord{\text{InfinitePlace}}\left(E\right) \times n \times a \mapsto \left(\mathord{\text{homSigns}}\left(-t, s, \mathord{\text{p.2}}\right) : \mathbb{C}\right) \cdot X\left(\left(R := \mathbb{C}\right), \left(\mathord{\text{p.1}}, \mathord{\text{p.2.swap}}\right)\right)\right)$.

$$
\mathord{\text{flipPoly}}\left(t, s\right) = \mathord{\text{bind₁}}\left(p : \mathord{\text{InfinitePlace}}\left(E\right) \times n \times a \mapsto \left(\mathord{\text{homSigns}}\left(-t, s, \mathord{\text{p.2}}\right) : \mathbb{C}\right) \cdot X\left(\left(R := \mathbb{C}\right), \left(\mathord{\text{p.1}}, \mathord{\text{p.2.swap}}\right)\right)\right)
$$

**Lean declaration (line 83)**

```lean
noncomputable def flipPoly t s := bind₁ fun p :
    InfinitePlace E × n × a ↦ (homSigns (-t) s p.2 : ℂ) • X (R := ℂ) (p.1, p.2.swap)
```

## `realMap_flipCoords_polyVector`

**Lemma**

For any parameter $P$, $\mathord{\text{flipCoords}}\left(\left(s := s\right), \mathord{\text{hc}}, \mathord{\text{ht}}\right).\mathord{\text{realMap}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right)$ equals $\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{flipPoly}}\left(t', s, P\right)\right)$.

$$
\begin{gathered}
\forall\, P, \\
\mathord{\text{flipCoords}}\left(\left(s := s\right), \mathord{\text{hc}}, \mathord{\text{ht}}\right).\mathord{\text{realMap}}\left(\mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right)\right) = \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, \mathord{\text{flipPoly}}\left(t', s, P\right)\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma realMap_flipCoords_polyVector P : (flipCoords (s := s) hc ht).realMap (polyVector _ P) =
  polyVector _ (flipPoly t' s P)
```

## Lean context

```lean
open Matrix Fintype G Int stdLattice MvPolynomial NumberField Sgn Std WeilData

attribute [-simp] matToVec_smul

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a : Type}
  [Fintype n] [Fintype a] {s t t'} {c : (Ô E)ˣ} (hc : star c.1.1 * c = -1) (ht : t' = -t)
  (V : Space E a t) (W : Space E n s)

attribute [local simp] sum_prod_type Matrix.mul_assoc Prod.ext_iff starCoordEquiv _root_.funext_iff
  pairSign realVac val_flipIdele pairWeil
```
