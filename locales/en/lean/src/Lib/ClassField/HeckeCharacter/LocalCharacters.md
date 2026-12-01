# Mathematical notes on `LocalCharacters.lean`

Source file `src/Lib/ClassField/HeckeCharacter/LocalCharacters.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Global characters of the determinant read through local components at chosen places.

## `upsilonU1_det_of_mem_Kf`

**Lemma**

assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, if $k$ belongs to $\mathord{\text{Kf}}\,\ldots$, then $\mathord{\text{upsilonU1.1}}\left(\mathord{\text{detFin}}\left(s, k\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right], \\
k \in \mathord{\text{Kf}}\,\ldots\;\Longrightarrow \\
\mathord{\text{upsilonU1.1}}\left(\mathord{\text{detFin}}\left(s, k\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
@[simp] lemma upsilonU1_det_of_mem_Kf [WeilData E] : k ∈ Kf .. → upsilonU1.1 (detFin s k) = 1
```

## `spaceChar_rankTwist`

**Lemma**

For any parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $\nu$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, if $2$ divides $\mathord{\text{card}}\left(n\right)$, then $\mathord{\text{rankTwist}}\left(\nu, n\right).\mathord{\text{spaceChar}}\left(\mathord{\text{card}}\left(n\right)\right)$ equals $\mathord{\text{ν.baseChange}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \nu : \mathord{\text{AutChar}}\left(E\right), \\
2 \mid \mathord{\text{card}}\left(n\right)\;\Longrightarrow \\
\mathord{\text{rankTwist}}\left(\nu, n\right).\mathord{\text{spaceChar}}\left(\mathord{\text{card}}\left(n\right)\right) = \mathord{\text{ν.baseChange}}
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma spaceChar_rankTwist [WeilData E]
    {ν : AutChar E} : 2 ∣ card n → (rankTwist ν n).spaceChar (card n) =
  ν.baseChange
```

## `atPlaces_of_mem_trivialOn`

**Lemma**

if $k$ belongs to $\mathord{\text{Gf.trivialOn}}\left(n, P\right)$, then $\mathord{\text{atPlaces}}\left(P, k\right)$ equals $1$.

$$
\begin{gathered}
k \in \mathord{\text{Gf.trivialOn}}\left(n, P\right)\;\Longrightarrow \\
\mathord{\text{atPlaces}}\left(P, k\right) = 1
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma atPlaces_of_mem_trivialOn : k ∈ Gf.trivialOn n P → atPlaces P k = 1
```

## `localChar_det`

> For finite adelic unitary g, `localChar` P ξ k at the determinant of the P-components
> of g equals ξ(d)|d|^{k/2}, d the idele that is det g at P and 1 elsewhere.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 25)**

```lean
@[simp] lemma localChar_det ξ k (g : Gf E n) :
    localChar P ξ k (atPlaces P g).1.det = ξ.1 (detOn P g.1) * √(ideleAbs (detOn P g.1)) ^ k := by
  erw [detOn_eq_prod, ← prod_attach, MulChar.ofUnitHom_coe _ (atPlaces P g).det,
    ← Circle.coeHom_apply]
  simp [g.1.map_det, atPlaces, atPlace, Real.sqrt_prod, ideleAbs_locFullIdele, prod_zpow]
  tauto
```

## `SplitTameChar.exists_atPlaces_eq`

**Lemma**

For any parameter $g$, There exists parameter $k$ such that $k$ belongs to $\mathord{\text{supportedOn}}\left(n, \mathord{\text{𝔠.S}}\right)$ and $\mathord{\text{atPlaces}}\left(\mathord{\text{𝔠.S}}, k\right)$ equals $g$.

$$
\begin{gathered}
\forall\, g, \\
\exists\, k,\quad k \in \mathord{\text{supportedOn}}\left(n, \mathord{\text{𝔠.S}}\right) \land \mathord{\text{atPlaces}}\left(\mathord{\text{𝔠.S}}, k\right) = g
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma SplitTameChar.exists_atPlaces_eq g : ∃ k ∈ supportedOn n 𝔠.S, atPlaces 𝔠.S k = g
```

## `SplitTameChar.nu_det_of_mem_Kf`

**Lemma**

assuming $k$ belongs to $\mathord{\text{Kf}}\,\ldots$ (denoted by $h$), $\mathord{\text{𝔠.ν.1}}\left(\mathord{\text{detFin}}\left(s, k\right)\right)$ equals $\mathord{\text{𝔠.χ}}\left(\mathord{\text{atPlaces}}\left(\mathord{\text{\_}}, k\right).1.\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, h : k \in \mathord{\text{Kf}}\,\ldots, \\
\mathord{\text{𝔠.ν.1}}\left(\mathord{\text{detFin}}\left(s, k\right)\right) = \mathord{\text{𝔠.χ}}\left(\mathord{\text{atPlaces}}\left(\mathord{\text{\_}}, k\right).1.\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma SplitTameChar.nu_det_of_mem_Kf (h : k ∈ Kf ..) : 𝔠.ν.1 (detFin s k) =
  𝔠.χ (atPlaces _ k).1.det
```

## Lean context

```lean
open Matrix Fintype WeilData Gf Finset

variable {E} [Field E] [CMType E] {n} [Fintype n] {s} {P : Finset _} {μ}
  (𝔠 : SplitTameChar E μ) {k : Gf E n}
```
