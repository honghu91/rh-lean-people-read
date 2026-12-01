# Mathematical notes on `LevelBridge.lean`

Source file `src/New/Filling/LevelBridge.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> This file: Dictionary between rational, finite adelic and real coordinates of the filling record.
> Form, level unit, additive character and level group of the record in local terms.

## `map_splitGram_latMiddle`

**Lemma**

$\mathord{\text{S.latMiddle}}\left(R\right).\mathord{\text{splitGram.map}}\left(f\right)$ equals $\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}}$.

$$
\mathord{\text{S.latMiddle}}\left(R\right).\mathord{\text{splitGram.map}}\left(f\right) = \mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}}
$$

**Lean declaration (line 29)**

```lean
lemma map_splitGram_latMiddle : (S.latMiddle R).splitGram.map f =
  (S.latMiddle _).splitGram
```

## `_root_.Membership.mem.map_mem_unitriangularOn`

**Lemma**

For any parameter $r$, $h$, parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{\_}}\right)\right)$ $H$, parameter $\gamma$, if $\gamma$ belongs to $\mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right).\mathord{\text{subgroupOf}}\left(H\right)$, then $\mathord{\text{.map}}\left(f, \mathord{\text{γ.1}}\right)$ belongs to $\mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right)$.

$$
\begin{gathered}
\forall\, r, h,\; H : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{\_}}\right)\right),\; \gamma, \\
\gamma \in \mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right).\mathord{\text{subgroupOf}}\left(H\right)\;\Longrightarrow \\
\mathord{\text{.map}}\left(f, \mathord{\text{γ.1}}\right) \in \mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma _root_.Membership.mem.map_mem_unitriangularOn {r h} {H : Subgroup (GL 𝔰.BesselIndex _)} {γ} :
    γ ∈ (agreeWithOneOn r _ h).subgroupOf H → .map f γ.1 ∈ agreeWithOneOn r _ h
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{S.ratMiddle}}\left(E\right)\right)$.

$$
\mathord{\text{IsHermUnit}}\left(\mathord{\text{S.ratMiddle}}\left(E\right)\right)
$$

**Lean declaration (line 35)**

```lean
instance : IsHermUnit (S.ratMiddle E)
```

## `toLatBasis_mem_besselU`

**Lemma**

$\mathord{\text{S.toLatBasis}}\left(x\right)$ belongs to $\mathord{\text{besselU}}$ if and only if $x$ belongs to $\mathord{\text{besselU}}$.

$$
\mathord{\text{S.toLatBasis}}\left(x\right) \in \mathord{\text{besselU}} \iff x \in \mathord{\text{besselU}}
$$

**Lean declaration (line 39)**

```lean
lemma toLatBasis_mem_besselU : S.toLatBasis x ∈ besselU ↔ x ∈ besselU
```

## `ratToFin_mem_besselU`

**Lemma**

$\mathord{\text{S.ratToFin}}\left(\gamma\right)$ belongs to $\mathord{\text{besselU}}$ if and only if $\gamma$ belongs to $\mathord{\text{besselU}}$.

$$
\mathord{\text{S.ratToFin}}\left(\gamma\right) \in \mathord{\text{besselU}} \iff \gamma \in \mathord{\text{besselU}}
$$

**Lean declaration (line 43)**

```lean
@[simp] lemma ratToFin_mem_besselU : S.ratToFin γ ∈ besselU ↔ γ ∈ besselU
```

## `inclHFin_mem_besselH`

**Lemma**

For any parameter $k$, $\mathord{\text{S.inclHFin}}\left(k\right)$ belongs to $\mathord{\text{besselH}}$.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{S.inclHFin}}\left(k\right) \in \mathord{\text{besselH}}
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma inclHFin_mem_besselH k : S.inclHFin k ∈ besselH
```

## `range_inclHFin`

**Lemma**

$\mathord{\text{S.inclHFin.range}}$ equals $\mathord{\text{besselH}}$.

$$
\mathord{\text{S.inclHFin.range}} = \mathord{\text{besselH}}
$$

**Lean declaration (line 48)**

```lean
lemma range_inclHFin : S.inclHFin.range = besselH
```

## `ratToFin_toBesselH`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{S.ratToFin}}\left(\mathord{\text{toBesselH}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \gamma\right)\right)$ equals $\mathord{\text{S.inclHFin}}\left(\mathord{\text{stdEmbFin}}\left(\gamma\right)\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{S.ratToFin}}\left(\mathord{\text{toBesselH}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \gamma\right)\right) = \mathord{\text{S.inclHFin}}\left(\mathord{\text{stdEmbFin}}\left(\gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma ratToFin_toBesselH γ : S.ratToFin (toBesselH _ _ γ) =
  S.inclHFin (stdEmbFin γ)
```

## `classBasis`

> For a class c with representative h_c, the finite adelic matrix h_c·`Filling.latBasis`, whose
> columns form a basis of the lattice h_cΛ₀ in rational coordinates.

**Definition**

Given parameter of type $\mathord{\text{S.Classes}}$ $c$, define $\mathord{\text{classBasis}}\left(c\right)$ as $\mathord{\text{toBesselH}}\left(\mathord{\text{\_}}, \uparrow \mathord{\text{S.N}}, \mathord{\text{c.out}}\right).1 \cdot \mathord{\text{S.latBasis}}$.

$$
\mathord{\text{classBasis}}\left(c\right) = \mathord{\text{toBesselH}}\left(\mathord{\text{\_}}, \uparrow \mathord{\text{S.N}}, \mathord{\text{c.out}}\right).1 \cdot \mathord{\text{S.latBasis}}
$$

**Lean declaration (line 57)**

```lean
def classBasis (c : S.Classes) := (toBesselH _ ↑S.N c.out).1 * S.latBasis
```

## `coe_termPosition`

**Lemma**

For any parameter $c$, $c'$, $\gamma$, $\mathord{\text{S.termPosition}}\left(c, c', \gamma\right).1$ equals $\mathord{\text{classBasis}}\left(c\right)^{-1} \cdot \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right), \gamma\right) \cdot \mathord{\text{classBasis}}\left(c'\right)$.

$$
\begin{gathered}
\forall\, c, c', \gamma, \\
\mathord{\text{S.termPosition}}\left(c, c', \gamma\right).1 = \mathord{\text{classBasis}}\left(c\right)^{-1} \cdot \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right), \gamma\right) \cdot \mathord{\text{classBasis}}\left(c'\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma coe_termPosition c c' γ : (S.termPosition c c' γ).1 =
  (classBasis c)⁻¹ * .map (algebraMap E _) γ * classBasis c'
```

## `_root_.Membership.mem.termPosition_mem_besselU`

**Lemma**

For any parameter $c$, if $\gamma$ belongs to $\mathord{\text{besselU}}$, then $\mathord{\text{S.termPosition}}\left(c, c, \gamma\right)$ belongs to $\mathord{\text{besselU}}$.

$$
\begin{gathered}
\forall\, c, \\
\gamma \in \mathord{\text{besselU}}\;\Longrightarrow \\
\mathord{\text{S.termPosition}}\left(c, c, \gamma\right) \in \mathord{\text{besselU}}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma _root_.Membership.mem.termPosition_mem_besselU c : γ ∈ besselU → S.termPosition c c γ ∈
  besselU
```

## `termsOver.mul`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 66)**

```lean
lemma termsOver.mul : γ ∈ S.termsOver c s c' → δ ∈ S.termsOver c' t c'' →
  γ * δ ∈ S.termsOver c (s * t) c'' | ⟨k, _⟩ => .imp' (k * ·) (by aesop)
```

## `termsOver.inv`

**Lemma**

if $\gamma$ belongs to $\mathord{\text{S.termsOver}}\left(c, s, c'\right)$, then $\gamma^{-1}$ belongs to $\mathord{\text{S.termsOver}}\left(c', s^{-1}, c\right)$.

$$
\begin{gathered}
\gamma \in \mathord{\text{S.termsOver}}\left(c, s, c'\right)\;\Longrightarrow \\
\gamma^{-1} \in \mathord{\text{S.termsOver}}\left(c', s^{-1}, c\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma termsOver.inv : γ ∈ S.termsOver c s c' → γ⁻¹ ∈ S.termsOver c' s⁻¹ c
```

## `simpleRootSum_adelicToFin`

**Lemma**

$\mathord{\text{simpleRootSum}}\left(\mathord{\text{S.adelicToFin}}\left(u\right)\right)$ equals $\mathord{\text{simpleRootSum}}\left(u\right).2$.

$$
\mathord{\text{simpleRootSum}}\left(\mathord{\text{S.adelicToFin}}\left(u\right)\right) = \mathord{\text{simpleRootSum}}\left(u\right).2
$$

**Lean declaration (line 71)**

```lean
@[local simp] lemma simpleRootSum_adelicToFin : simpleRootSum (S.adelicToFin u) =
  (simpleRootSum u).2
```

## `simpleRootSum_ratToAdelic`

**Lemma**

$\mathord{\text{simpleRootSum}}\left(\mathord{\text{S.ratToAdelic}}\left(u\right)\right)$ equals $\mathord{\text{simpleRootSum}}\left(u\right)$.

$$
\mathord{\text{simpleRootSum}}\left(\mathord{\text{S.ratToAdelic}}\left(u\right)\right) = \mathord{\text{simpleRootSum}}\left(u\right)
$$

**Lean declaration (line 77)**

```lean
@[simp] lemma simpleRootSum_ratToAdelic : simpleRootSum (S.ratToAdelic u) = simpleRootSum u
```

## `norm_selfDualChar`

**Lemma**

$\left\lVert \mathord{\text{S.selfDualChar}}\left(x\right) \right\rVert$ equals $1$.

$$
\left\lVert \mathord{\text{S.selfDualChar}}\left(x\right) \right\rVert = 1
$$

**Lean declaration (line 80)**

```lean
@[simp] lemma norm_selfDualChar : ‖S.selfDualChar x‖ = 1
```

## `_root_.Membership.mem.ratToInf_mem_unitriangularOn`

**Lemma**

For any parameter $r$, $h$, parameter $v$, assuming $\gamma$ belongs to $\mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)$ (denoted by $k$), $\mathord{\text{S.ratToInf}}\left(\gamma, v\right)$ belongs to $\mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)$.

$$
\begin{gathered}
\forall\, r, h,\; k : \gamma \in \mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right),\; v, \\
\mathord{\text{S.ratToInf}}\left(\gamma, v\right) \in \mathord{\text{agreeWithOneOn}}\left(r, \mathord{\text{\_}}, h\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma _root_.Membership.mem.ratToInf_mem_unitriangularOn {r h} (k : γ ∈ (agreeWithOneOn r _
  h).subgroupOf _) v : S.ratToInf γ v ∈ (agreeWithOneOn r _ h).subgroupOf _
```

## `besselFn_adelicToInf_mul`

> For adelic x in the unipotent group 𝖴, left translation by the archimedean part of x
> multiplies W(y) by ψ(−σ(x)/gϖ) divided by the finite character `Filling.unipotentChar` of the finite
> part of x; σ is `simpleRootSum`.

**Lemma**

For any parameter $y$, assuming an instance of $\mathord{\text{Side}}$ is available and $x$ belongs to $\mathord{\text{besselU}}$ (denoted by $h$), $\mathord{\text{S.besselFn}}\left(\mathord{\text{S.adelicToInf}}\left(x\right) \cdot y\right)$ equals $\frac{\mathord{\text{stdAddChar}}\left(E, \uparrow \left(-\left(\mathord{\text{S.g}} \cdot \mathord{\text{S.ϖ}} : E\right)^{-1}\right) \cdot \mathord{\text{simpleRootSum}}\left(x\right)\right)}{\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.adelicToFin}}\left(x\right)\right)} \cdot \mathord{\text{S.besselFn}}\left(y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Side}}\right],\; h : x \in \mathord{\text{besselU}},\; y, \\
\mathord{\text{S.besselFn}}\left(\mathord{\text{S.adelicToInf}}\left(x\right) \cdot y\right) = \frac{\mathord{\text{stdAddChar}}\left(E, \uparrow \left(-\left(\mathord{\text{S.g}} \cdot \mathord{\text{S.ϖ}} : E\right)^{-1}\right) \cdot \mathord{\text{simpleRootSum}}\left(x\right)\right)}{\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.adelicToFin}}\left(x\right)\right)} \cdot \mathord{\text{S.besselFn}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma besselFn_adelicToInf_mul [Side] (h : x ∈ besselU) y : S.besselFn (S.adelicToInf x * y) =
    (stdAddChar E (↑(-(S.g * S.ϖ : E)⁻¹) * simpleRootSum x) / S.unipotentChar (S.adelicToFin x)) •
  S.besselFn y
```

## `besselFn_ratToInf_mul`

**Lemma**

For any parameter $y$, assuming an instance of $\mathord{\text{Side}}$ is available and $\gamma$ belongs to $\mathord{\text{besselU}}$ (denoted by $h$), $\mathord{\text{S.besselFn}}\left(\mathord{\text{S.ratToInf}}\left(\gamma\right) \cdot y\right)$ equals $\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(\gamma\right)\right)^{-1} \cdot \mathord{\text{S.besselFn}}\left(y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Side}}\right],\; h : \gamma \in \mathord{\text{besselU}},\; y, \\
\mathord{\text{S.besselFn}}\left(\mathord{\text{S.ratToInf}}\left(\gamma\right) \cdot y\right) = \mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(\gamma\right)\right)^{-1} \cdot \mathord{\text{S.besselFn}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma besselFn_ratToInf_mul [Side] (h : γ ∈ besselU) y : S.besselFn (S.ratToInf γ * y) =
  (S.unipotentChar (S.ratToFin γ))⁻¹ • S.besselFn y
```

## `isUnimodular_latMiddle`

**Lemma**

For any parameter $R$, assuming an instance of $\mathord{\text{StarRing}}\left(F\right)$ is available, $\mathord{\text{IsUnimodular}}\left(R, \mathord{\text{S.latMiddle}}\left(F\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StarRing}}\left(F\right)\right],\; R, \\
\mathord{\text{IsUnimodular}}\left(R, \mathord{\text{S.latMiddle}}\left(F\right)\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma isUnimodular_latMiddle [StarRing F] {R} :
  IsUnimodular R (S.latMiddle F)
```

## `Instance 2`

**Typeclass instance**

Given an instance of $\mathord{\text{StarRing}}\left(F\right)$ is available, provide an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{S.latMiddle}}\left(F\right)\right)$.

$$
\mathord{\text{IsHermUnit}}\left(\mathord{\text{S.latMiddle}}\left(F\right)\right)
$$

**Lean declaration (line 111)**

```lean
instance [StarRing F] : IsHermUnit (S.latMiddle F)
```

## `transpose_splitGram`

**Lemma**

$\mathord{\text{S.latMiddle}}\left(F\right).\mathord{\text{splitGramᵀ}}$ equals $\mathord{\text{S.latMiddle}}\left(F\right).\mathord{\text{splitGram}}$.

$$
\mathord{\text{S.latMiddle}}\left(F\right).\mathord{\text{splitGramᵀ}} = \mathord{\text{S.latMiddle}}\left(F\right).\mathord{\text{splitGram}}
$$

**Lean declaration (line 114)**

```lean
lemma transpose_splitGram : (S.latMiddle F).splitGramᵀ = (S.latMiddle F).splitGram
```

## `idOrInvAdjoint`

> The automorphism s ↦ J⁻¹s⁻ᵀJ of the general linear group over F if b is true, else the
> identity; J is the Gram matrix in the lattice basis.

**Definition**

Given parameter $b$, define $\mathord{\text{idOrInvAdjoint}}\left(b\right)$ as $\mathord{\text{cond}}\left(b, \mathord{\text{MulAut.conj}}\left(\mathord{\text{isUnit}}\left(\left(J := \mathord{\text{S.latMiddle}}\left(F\right).\mathord{\text{splitGram}}\right)\right).\mathord{\text{unit}}^{-1}\right) \cdot \mathord{\text{invTransposeGL}}, 1\right)$.

$$
\mathord{\text{idOrInvAdjoint}}\left(b\right) = \mathord{\text{cond}}\left(b, \mathord{\text{MulAut.conj}}\left(\mathord{\text{isUnit}}\left(\left(J := \mathord{\text{S.latMiddle}}\left(F\right).\mathord{\text{splitGram}}\right)\right).\mathord{\text{unit}}^{-1}\right) \cdot \mathord{\text{invTransposeGL}}, 1\right)
$$

**Lean declaration (line 119)**

```lean
def idOrInvAdjoint b :=
  cond b (MulAut.conj (isUnit (J := (S.latMiddle F).splitGram)).unit⁻¹ * invTransposeGL) 1
```

## `reduceAboveG`

> For a chosen place w above q₀ or q₁ and a Boolean, the ring homomorphism from the integral
> finite adeles to the residue field at w: reduction modulo w, preceded by conjugation if the
> Boolean is true.

**Definition**

Given parameter of type $\left(\Sigma\left(i\right), \mathord{\text{S.chosenPlaces}}\left(i\right)\right) \times \mathord{\text{\_}}$ $x$, define $\mathord{\text{reduceAboveG}}\left(x\right)$ as $\mathord{\text{reduceAt}}\left(\mathord{\text{x.1.2.1}}\right).\mathord{\text{comp}}\left(\mathord{\text{cond}}\left(\mathord{\text{x.2}}, \mathord{\text{starRingAut}}, 1\right).\mathord{\text{toRingHom}}\right)$.

$$
\mathord{\text{reduceAboveG}}\left(x\right) = \mathord{\text{reduceAt}}\left(\mathord{\text{x.1.2.1}}\right).\mathord{\text{comp}}\left(\mathord{\text{cond}}\left(\mathord{\text{x.2}}, \mathord{\text{starRingAut}}, 1\right).\mathord{\text{toRingHom}}\right)
$$

**Lean declaration (line 125)**

```lean
def reduceAboveG (x : (Σ i, S.chosenPlaces i) × _) :=
  (reduceAt x.1.2.1).comp (cond x.2 starRingAut 1).toRingHom
```

## `intGL_map_reduceAboveG`

> For k in K with reduction s at a chosen place w: the entrywise conjugate of k reduces modulo
> w to J⁻¹s⁻ᵀJ (case b true); for b false both sides are s.

**Lemma**

For any parameter of type $\mathord{\text{S.latStabilizer}}$ $k$, parameter $i$, $w$, $b$, $\mathord{\text{intGL.map}}\left(\mathord{\text{S.reduceAboveG}}\left(\left(\left\langle i, w \right\rangle, b\right)\right), \left\langle k, \mathord{\text{k.2}} \right\rangle\right)$ equals $\mathord{\text{S.idOrInvAdjoint}}\left(b, \mathord{\text{S.reduction}}\left(k, i, w\right)\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{S.latStabilizer}},\; i, w, b, \\
\mathord{\text{intGL.map}}\left(\mathord{\text{S.reduceAboveG}}\left(\left(\left\langle i, w \right\rangle, b\right)\right), \left\langle k, \mathord{\text{k.2}} \right\rangle\right) = \mathord{\text{S.idOrInvAdjoint}}\left(b, \mathord{\text{S.reduction}}\left(k, i, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma intGL_map_reduceAboveG (k : S.latStabilizer) i w b : intGL.map (S.reduceAboveG (⟨i, w⟩, b))
  ⟨k, k.2⟩ = S.idOrInvAdjoint b (S.reduction k i w)
```

## `gIdele_val`

**Lemma**

$\mathord{\text{S.gIdele.1}}$ equals $\mathord{\text{S.g}}$.

$$
\mathord{\text{S.gIdele.1}} = \mathord{\text{S.g}}
$$

**Lean declaration (line 138)**

```lean
lemma gIdele_val : S.gIdele.1 = S.g
```

## `gIdele_mem`

**Lemma**

$\uparrow \mathord{\text{S.gIdele}}$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\uparrow \mathord{\text{S.gIdele}} \in \mathord{\text{Ô}}\left(E\right)
$$

**Lean declaration (line 140)**

```lean
lemma gIdele_mem : ↑S.gIdele ∈ Ô E
```

## `forall_selfDualChar_mul_eq_one_iff`

**Lemma**

For any parameter $a$, (For any parameter of type $\mathord{\text{Ô}}\left(E\right)$ $r$, $\mathord{\text{S.selfDualChar}}\left(r \cdot a\right)$ equals $1$) if and only if $a$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\begin{gathered}
\forall\, a, \\
\left(\forall\, r : \mathord{\text{Ô}}\left(E\right),\quad \mathord{\text{S.selfDualChar}}\left(r \cdot a\right) = 1\right) \iff a \in \mathord{\text{Ô}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma forall_selfDualChar_mul_eq_one_iff a : (∀ r : Ô E, S.selfDualChar (r * a) = 1) ↔ a ∈ Ô E
```

## `selfDualChar_eq_one_of_mem`

**Lemma**

For any parameter $x$, if $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\mathord{\text{S.selfDualChar}}\left(x\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{Ô}}\left(E\right)\;\Longrightarrow \\
\mathord{\text{S.selfDualChar}}\left(x\right) = 1
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma selfDualChar_eq_one_of_mem : ∀ x ∈ Ô E,
  S.selfDualChar x = 1
```

## `inv_gIdele_smul_mem_iff`

**Lemma**

For any parameter $r$, $\mathord{\text{S.gIdele}}^{-1} \cdot \mathord{\text{r.1}}$ belongs to $\mathord{\text{Ô}}\left(E\right)$ if and only if (For any parameter $x$, $\mathord{\text{S.reduceAboveG}}\left(x, r\right)$ equals $0$).

$$
\begin{gathered}
\forall\, r, \\
\mathord{\text{S.gIdele}}^{-1} \cdot \mathord{\text{r.1}} \in \mathord{\text{Ô}}\left(E\right) \iff \left(\forall\, x,\quad \mathord{\text{S.reduceAboveG}}\left(x, r\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma inv_gIdele_smul_mem_iff r : S.gIdele⁻¹ • r.1 ∈ Ô E ↔ ∀ x, S.reduceAboveG x
  r = 0
```

## `principalLevel_eq_unitaryLevel`

**Lemma**

$\mathord{\text{S.principalLevel}}$ equals $\mathord{\text{unitaryLevel}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{S.gIdele}}, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{S.principalLevel}} = \mathord{\text{unitaryLevel}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{S.gIdele}}, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 154)**

```lean
lemma principalLevel_eq_unitaryLevel : S.principalLevel = unitaryLevel (Ô E) S.gIdele _
```

## Lean context

```lean
noncomputable section

namespace Filling

open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit

section

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')

attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff

attribute [-simp] Sum.forall

attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level

variable {c s c' t c'' x} {γ δ : S.G E} (u)

end

variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]

attribute [local instance 0] starRingOfComm
```
