# Mathematical notes on `CongruenceLevel.lean`

Source file `src/Lib/Adelic/Unitary/CongruenceLevel.lean`

Declarations identified: 74.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> Known result: congruence subgroups and level structures of adelic groups. Here levels are taken
> in the unitary group of the identity form. They are preimages of subgroups of the reductions at
> finitely many split places, or principal levels of a global modulus. Source: V. Platonov, A.
> Rapinchuk, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.
> 
> Known result: the Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
> factorisation. Row operations write every element as unitriangular times monomial times an element
> of the pro-p Iwahori group, and that group factors into upper and lower parts. Only existence is
> proved, with no double cosets of the Iwahori group and no uniqueness. Source: Iwahori–Matsumoto,
> Publ. IHES 25 (1965); Casselman, Introduction to admissible representations of p-adic groups: GL_n
> (notes), §13.
> 
> Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
> (known result; see Lib.LocalGL.Tadic.ChainLemma).
> 
> This file: Reduction maps, principal levels, levels cut out by reductions at split places; index.
> Parahoric and pro-p Iwahori groups, dominant cone, exponents, multiplicativity of U-operators.
> Principal congruence subgroups: neighbourhood basis, index bound, quotients of profinite
> integers.

## `GL_map_surjective`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $f$, assuming an instance of $\mathord{\text{IsLocalHom}}\left(f\right)$ is available, if $\mathord{\text{Surjective}}\left(f\right)$ holds, then $\mathord{\text{Surjective}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\left(n := n\right), f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f : R \mathbin{\text{→+*}} S,\; \left[\mathord{\text{IsLocalHom}}\left(f\right)\right], \\
\mathord{\text{Surjective}}\left(f\right)\;\Longrightarrow \\
\mathord{\text{Surjective}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\left(n := n\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma GL_map_surjective (f : R →+* S) [IsLocalHom f] : Surjective f →
    Surjective (GeneralLinearGroup.map (n := n) f)
```

## `reduceGL`

> The reduction homomorphism from GL_n(O_w) to GL_n of the residue field at w.

**Definition**

define $\mathord{\text{reduceGL}}$ as $\mathord{\text{intGL.map}}\left(\left(n := n\right), \left(O := \mathord{\text{v.integer}}\right), \left(S := \mathord{\text{ResField}}\left(w\right)\right), \mathord{\text{residue}}\left(\mathord{\text{LocInt}}\left(w\right)\right)\right)$.

$$
\mathord{\text{reduceGL}} = \mathord{\text{intGL.map}}\left(\left(n := n\right), \left(O := \mathord{\text{v.integer}}\right), \left(S := \mathord{\text{ResField}}\left(w\right)\right), \mathord{\text{residue}}\left(\mathord{\text{LocInt}}\left(w\right)\right)\right)
$$

**Lean declaration (line 39)**

```lean
def reduceGL := intGL.map (n := n) (O := v.integer) (S := ResField w) (residue (LocInt w))
```

## `reduceGL_surjective`

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{reduceGL}}\left(\left(n := n\right), \left(w := w\right)\right)\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{reduceGL}}\left(\left(n := n\right), \left(w := w\right)\right)\right)
$$

**Lean declaration (line 41)**

```lean
lemma reduceGL_surjective : Surjective (reduceGL (n := n) (w := w))
```

## `isUnit_algebraMap_finAdele`

**Lemma**

assuming $a$ does not equal $0$ (denoted by $h$), $\mathord{\text{IsUnit}}\left(\left(a : \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : a \ne 0, \\
\mathord{\text{IsUnit}}\left(\left(a : \mathord{\text{𝔸f}}\left(E\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma isUnit_algebraMap_finAdele (h : a ≠ 0) : IsUnit (a : 𝔸f E)
```

## `mem_span_iff_valuation_le`

> For an integer a of E, a finite adele y lies in aÔ if and only if y lies in Ô and |y|_u ≤
> |a|_u at every finite place u dividing a.

This declaration is shown in the original Lean. Unsupported symbol ∙.

**Lean declaration (line 49)**

```lean
lemma mem_span_iff_valuation_le {y} : y ∈ Ô E ∙ ↑a ↔ y ∈ Ô E ∧ ∀ u, a ∈ u.1 → v (y u) ≤
  u.intValuation a := by
  simp [↓exists_eq_mul_iff_v_le, mem_Ô, ← forall_and]; peel with u
  erw [v_algebraMap_eq_intValuation a]; grind [u.intValuation_le_one a, u.intValuation_eq_one_iff]
```

## `Kf.map_apply`

**Lemma**

For any parameter $g$, $i$, $j$, $\mathord{\text{map}}\left(n, f, g, i, j\right)$ equals $f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_Kf.1}}\left(\mathord{\text{g.2}}, i, j\right) \right\rangle\right)$.

$$
\begin{gathered}
\forall\, g, i, j, \\
\mathord{\text{map}}\left(n, f, g, i, j\right) = f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_Kf.1}}\left(\mathord{\text{g.2}}, i, j\right) \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
@[simp] lemma Kf.map_apply g i j : map n f g i j = f ⟨_, mem_Kf.1 g.2 i j⟩
```

## `Kf.map_eq_one`

**Lemma**

For any parameter $g$, $\mathord{\text{map}}\left(n, f, g\right)$ equals $1$ if and only if (For any parameter $i$, $j$, $f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_Kf.1}}\left(\mathord{\text{g.2}}, i, j\right) \right\rangle - \left\langle \mathord{\text{\_}}, \mathord{\text{mem\_Kf.1}}\left(\mathord{\text{one\_mem}}\left(\mathord{\text{\_}}\right), i, j\right) \right\rangle\right)$ equals $0$).

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{map}}\left(n, f, g\right) = 1 \iff \left(\forall\, i, j,\quad f\left(\left\langle \mathord{\text{\_}}, \mathord{\text{mem\_Kf.1}}\left(\mathord{\text{g.2}}, i, j\right) \right\rangle - \left\langle \mathord{\text{\_}}, \mathord{\text{mem\_Kf.1}}\left(\mathord{\text{one\_mem}}\left(\mathord{\text{\_}}\right), i, j\right) \right\rangle\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma Kf.map_eq_one {g} : map n f g = 1 ↔
    ∀ i j, f (⟨_, mem_Kf.1 g.2 i j⟩ - ⟨_, mem_Kf.1 (one_mem _) i j⟩) = 0
```

## `principalLevel`

> The principal level K(a): the subgroup of g in K₀ = `Kf` with all entries of g − 1 in
> aÔ, for an integer a of E.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 63)**

```lean
def principalLevel : Subgroup (Gf E n) := .copy ((congruenceGL (Ô E ∙ _) id).subgroupOf _) {g ∈
  Kf .. | ∀ i j, ∃ y ∈ _, (g.1.1 - 1) i j = algebraMap _ _ a * y} (by aesop (add simp congruenceGL))
```

## `map_eq_one_of_principalLevel`

**Lemma**

assuming $f\left(a\right)$ equals $0$ (denoted by $e$), $\mathord{\text{map}}\left(n, f, \left\langle \mathord{\text{\_}}, \mathord{\text{hk.1}} \right\rangle\right)$ equals $1$.

$$
\begin{gathered}
\forall\, e : f\left(a\right) = 0, \\
\mathord{\text{map}}\left(n, f, \left\langle \mathord{\text{\_}}, \mathord{\text{hk.1}} \right\rangle\right) = 1
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma map_eq_one_of_principalLevel (e : f a = 0) : map n f ⟨_, hk.1⟩ = 1
```

## `isOpen_congruenceGL_span`

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 72)**

```lean
lemma isOpen_congruenceGL_span (h : a ≠ 0) : (congruenceGL (Ô E ∙ ↑a) (@id n)).IsOpen
  := isOpen_congruenceGL isOpen_Ô
  (Eq.subst (by aesop) ((isUnit_algebraMap_finAdele h).isOpenMap_smul _ isOpen_Ô))
```

## `isOpen_principalLevel`

**Lemma**

assuming $a$ does not equal $0$ (denoted by $h$), $\mathord{\text{principalLevel}}\left(n, a\right).\mathord{\text{IsOpen}}$ holds.

$$
\begin{gathered}
\forall\, h : a \ne 0, \\
\mathord{\text{principalLevel}}\left(n, a\right).\mathord{\text{IsOpen}}
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma isOpen_principalLevel (h : a ≠ 0) : (principalLevel n a).IsOpen
```

## `principalLevel_le_Kf`

**Lemma**

$\mathord{\text{principalLevel}}\left(n, a\right)$ is less than or equal to $\mathord{\text{Kf}}\,\ldots$.

$$
\mathord{\text{principalLevel}}\left(n, a\right) \le \mathord{\text{Kf}}\,\ldots
$$

**Lean declaration (line 79)**

```lean
lemma principalLevel_le_Kf : principalLevel n a ≤ Kf ..
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{Fact}}\left(a \ne 0\right)$ is available, provide an instance of $\mathord{\text{IsLevel}}\left(\mathord{\text{principalLevel}}\left(n, a\right)\right)$.

$$
\mathord{\text{IsLevel}}\left(\mathord{\text{principalLevel}}\left(n, a\right)\right)
$$

**Lean declaration (line 81)**

```lean
instance [Fact (a ≠ 0)] : IsLevel (principalLevel n a)
```

## `principalLevel_le_of_dvd`

**Lemma**

if $a$ divides $b$, then $\mathord{\text{principalLevel}}\left(n, b\right)$ is less than or equal to $\mathord{\text{principalLevel}}\left(n, a\right)$.

$$
\begin{gathered}
a \mid b\;\Longrightarrow \\
\mathord{\text{principalLevel}}\left(n, b\right) \le \mathord{\text{principalLevel}}\left(n, a\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma principalLevel_le_of_dvd : a ∣ b → principalLevel n b ≤ principalLevel n a
```

## `exists_principalLevel_subset`

> Known result: Congruence subgroups and level structures of adelic groups.

**Lemma**

For any parameter $s$, assuming $s$ belongs to $\mathord{\text{nhds}}\left(1\right)$ (denoted by $h$), There exists parameter $M$ such that $M$ does not equal $0$ and $\mathord{\text{SetLike.coe}}\left(\mathord{\text{principalLevel}}\left(n, \left(\mathord{\text{Nat.cast}}\left(M\right) : \mathord{\text{𝓞}}\left(E\right)\right)\right)\right)$ is contained in $s$.

$$
\begin{gathered}
\forall\, s,\; h : s \in \mathord{\text{nhds}}\left(1\right), \\
\exists\, M,\quad M \ne 0 \land \mathord{\text{SetLike.coe}}\left(\mathord{\text{principalLevel}}\left(n, \left(\mathord{\text{Nat.cast}}\left(M\right) : \mathord{\text{𝓞}}\left(E\right)\right)\right)\right) \subseteq s
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma exists_principalLevel_subset {s} (h : s ∈ nhds 1) : ∃ M ≠ 0,
  SetLike.coe (principalLevel n (Nat.cast M : 𝓞 E)) ⊆ s
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{NonarchimedeanGroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)$.

$$
\mathord{\text{NonarchimedeanGroup}}\left(\mathord{\text{Gf}}\left(E, n\right)\right)
$$

**Lean declaration (line 94)**

```lean
instance : NonarchimedeanGroup (Gf E n)
```

## `Kf.reduceAt_eq_of_atPlace`

**Lemma**

For any parameter $t$, assuming $\mathord{\text{k.1.atPlace}}\left(w\right)$ equals $\mathord{\text{.map}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{subtype}}, t\right)$ (denoted by $h$), $\mathord{\text{reduceAt}}\left(w, k\right)$ equals $\mathord{\text{.map}}\left(\mathord{\text{residue}}\left(\mathord{\text{\_}}\right), t\right)$.

$$
\begin{gathered}
\forall\, t,\; h : \mathord{\text{k.1.atPlace}}\left(w\right) = \mathord{\text{.map}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{subtype}}, t\right), \\
\mathord{\text{reduceAt}}\left(w, k\right) = \mathord{\text{.map}}\left(\mathord{\text{residue}}\left(\mathord{\text{\_}}\right), t\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma Kf.reduceAt_eq_of_atPlace {t} (h : k.1.atPlace w = .map (LocInt w).subtype t) : reduceAt w k =
  .map (residue _) t
```

## `Kf.reduceAt_eq_one_of_atPlace`

**Lemma**

if $\mathord{\text{k.1.atPlace}}\left(w\right)$ equals $1$, then $\mathord{\text{reduceAt}}\left(w, k\right)$ equals $1$.

$$
\begin{gathered}
\mathord{\text{k.1.atPlace}}\left(w\right) = 1\;\Longrightarrow \\
\mathord{\text{reduceAt}}\left(w, k\right) = 1
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma Kf.reduceAt_eq_one_of_atPlace : k.1.atPlace w = 1 →
  reduceAt w k = 1
```

## `IsConjApart`

> The family w of finite places of the CM field E is injective and no w j is the conjugate of
> any w i; in particular no w i is its own conjugate.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 107)**

```lean
class IsConjApart where
  injective : Injective w
  star_ne i j : star (w i) ≠ w j
```

## `Kf.reduceFamily`

> The homomorphism from K₀ to ∏_i GL_n(k_{w_i}) given by reduction modulo each place of the
> family w_i.

**Definition**

define $\mathord{\text{Kf.reduceFamily}}$ as $\mathord{\text{.pi}}\left(\left(\mathord{\text{reduceAt}} \mathbin{<\!|} w\left(\mathord{\cdot}\right)\right)\right)$ with values of type $\mathord{\text{Kf}}\left(E, n\right) \mathbin{\text{→*}} \left(\forall\, i,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(w\left(i\right)\right)\right)\right)$.

$$
\mathord{\text{Kf.reduceFamily}} = \mathord{\text{.pi}}\left(\left(\mathord{\text{reduceAt}} \mathbin{<\!|} w\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 113)**

```lean
def Kf.reduceFamily : Kf E n →* ∀ i, GL n (ResField (w i)) := .pi (reduceAt <| w ·)
```

## `levelOf`

> The subgroup of G_f of elements of K₀ whose reductions modulo the places w_i form an element
> of the subgroup H of ∏_i GL_n(k_{w_i}).

**Definition**

define $\mathord{\text{levelOf}}$ as $\mathord{\text{H.comap}}\left(\mathord{\text{reduceFamily}}\left(w\right)\right).\mathord{\text{map}}\left(\mathord{\text{Kf}}\,\ldots.\mathord{\text{subtype}}\right)$.

$$
\mathord{\text{levelOf}} = \mathord{\text{H.comap}}\left(\mathord{\text{reduceFamily}}\left(w\right)\right).\mathord{\text{map}}\left(\mathord{\text{Kf}}\,\ldots.\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 117)**

```lean
def levelOf := (H.comap (reduceFamily w)).map (Kf ..).subtype
```

## `levelOf_le_Kf`

**Lemma**

$\mathord{\text{levelOf}}\left(w, H\right)$ is less than or equal to $\mathord{\text{Kf}}\,\ldots$.

$$
\mathord{\text{levelOf}}\left(w, H\right) \le \mathord{\text{Kf}}\,\ldots
$$

**Lean declaration (line 121)**

```lean
lemma levelOf_le_Kf : levelOf w H ≤ Kf ..
```

## `mem_levelOf`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{levelOf}}\left(w, H\right)$ if and only if (There exists parameter $h$ such that $\mathord{\text{reduceFamily}}\left(w, \left\langle g, h \right\rangle\right)$ belongs to $H$).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{levelOf}}\left(w, H\right) \iff \left(\exists\, h,\quad \mathord{\text{reduceFamily}}\left(w, \left\langle g, h \right\rangle\right) \in H\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma mem_levelOf {g} : g ∈ levelOf w H ↔ ∃ h, reduceFamily w ⟨g, h⟩ ∈ H
```

## `levelOf.reduction`

> The homomorphism from the level `levelOf` w H to H given by reduction modulo the places w_i.

**Definition**

define $\mathord{\text{levelOf.reduction}}$ as $\mathord{\text{reduceFamily}}\left(w\right).\mathord{\text{comp}}\left(\mathord{\text{inclusion}}\left(\mathord{\text{levelOf\_le\_Kf}}\right)\right).\mathord{\text{codRestrict}}\left(\mathord{\text{\_}}, \left(\mathord{\text{mem\_levelOf.1}}\left(\mathord{\cdot}.2\right) \mathbin{|\!>} \mathord{\text{.2}}\right)\right)$ with values of type $\mathord{\text{levelOf}}\left(w, H\right) \mathbin{\text{→*}} H$.

$$
\mathord{\text{levelOf.reduction}} = \mathord{\text{reduceFamily}}\left(w\right).\mathord{\text{comp}}\left(\mathord{\text{inclusion}}\left(\mathord{\text{levelOf\_le\_Kf}}\right)\right).\mathord{\text{codRestrict}}\left(\mathord{\text{\_}}, \left(\mathord{\text{mem\_levelOf.1}}\left(\mathord{\cdot}.2\right) \mathbin{|\!>} \mathord{\text{.2}}\right)\right)
$$

**Lean declaration (line 127)**

```lean
def levelOf.reduction : levelOf w H →* H :=
  ((reduceFamily w).comp (inclusion levelOf_le_Kf)).codRestrict _ (mem_levelOf.1 ·.2 |>.2)
```

## `inf_trivialOn_le_levelOf`

**Lemma**

$\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{trivialOn}}\left(n, \mathord{\text{.range}}\left(w\right)\right)$ is less than or equal to $\mathord{\text{levelOf}}\left(w, H\right)$.

$$
\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{trivialOn}}\left(n, \mathord{\text{.range}}\left(w\right)\right) \le \mathord{\text{levelOf}}\left(w, H\right)
$$

**Lean declaration (line 130)**

```lean
lemma inf_trivialOn_le_levelOf : Kf .. ⊓ trivialOn n (.range w) ≤ levelOf w H
```

## `principalLevel_le_levelOf`

**Lemma**

assuming For any parameter $i$, $a$ belongs to $w\left(i\right).1$ (denoted by $h$), $\mathord{\text{principalLevel}}\left(n, a\right)$ is less than or equal to $\mathord{\text{levelOf}}\left(w, H\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad a \in w\left(i\right).1, \\
\mathord{\text{principalLevel}}\left(n, a\right) \le \mathord{\text{levelOf}}\left(w, H\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma principalLevel_le_levelOf (h : ∀ i, a ∈ (w i).1) : principalLevel n a ≤ levelOf w H
```

## `isOpen_levelOf`

**Lemma**

$\mathord{\text{levelOf}}\left(w, H\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{levelOf}}\left(w, H\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 138)**

```lean
lemma isOpen_levelOf : (levelOf w H).IsOpen
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLevel}}\left(\mathord{\text{levelOf}}\left(w, H\right)\right)$.

$$
\mathord{\text{IsLevel}}\left(\mathord{\text{levelOf}}\left(w, H\right)\right)
$$

**Lean declaration (line 142)**

```lean
instance : IsLevel (levelOf w H)
```

## `relIndex_ne_zero_of_isLevel`

**Lemma**

For any parameter $K$, assuming an instance of $\mathord{\text{IsLevel}}\left(K\right)$ is available, $\mathord{\text{K.relIndex}}\left(\mathord{\text{Kf}}\left(E, n\right)\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, K,\; \left[h : \mathord{\text{IsLevel}}\left(K\right)\right], \\
\mathord{\text{K.relIndex}}\left(\mathord{\text{Kf}}\left(E, n\right)\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
@[simp] lemma relIndex_ne_zero_of_isLevel K [h : IsLevel K] : K.relIndex (Kf E n) ≠ 0
```

## `reduceFamily_atSplit`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 150)**

```lean
lemma reduceFamily_atSplit i (k : Kw n _) : reduceFamily w ⟨atSplit (h.2 i i) k, by simp⟩ =
    Pi.mulSingle i (reduceGL k) := eq_update_iff.2 ⟨reduceAt_eq_of_atPlace (atPlace_atSplit ..),
  fun _ e ↦ reduceAt_eq_one_of_atPlace (atPlace_atSplit_of_ne _ _ (h.1.ne e) (h.2 _ _))⟩
```

## `exists_reduceFamily_eq`

**Lemma**

For any parameter $s$, There exists parameter $k$ such that $\mathord{\text{k.1}}$ belongs to $\mathord{\text{supportedOn}}\left(n, \mathord{\text{.range}}\left(w\right)\right)$ and $\mathord{\text{reduceFamily}}\left(w, k\right)$ equals $s$.

$$
\begin{gathered}
\forall\, s, \\
\exists\, k,\quad \mathord{\text{k.1}} \in \mathord{\text{supportedOn}}\left(n, \mathord{\text{.range}}\left(w\right)\right) \land \mathord{\text{reduceFamily}}\left(w, k\right) = s
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma exists_reduceFamily_eq s : ∃ k, k.1 ∈ supportedOn n (.range w) ∧ reduceFamily w k = s
```

## `relIndex_levelOf`

> Known result: Congruence subgroups and level structures of adelic groups.

**Lemma**

$\mathord{\text{levelOf}}\left(w, H\right).\mathord{\text{relIndex}}\left(\mathord{\text{Kf}}\,\ldots\right)$ equals $\mathord{\text{H.index}}$.

$$
\mathord{\text{levelOf}}\left(w, H\right).\mathord{\text{relIndex}}\left(\mathord{\text{Kf}}\,\ldots\right) = \mathord{\text{H.index}}
$$

**Lean declaration (line 159)**

```lean
lemma relIndex_levelOf : (levelOf w H).relIndex (Kf ..) = H.index
```

## `permGL`

> The homomorphism sending a permutation σ to the permutation matrix in GL_n(R) that maps e_i
> to e_{σ(i)}.

**Abbreviation**

define $\mathord{\text{permGL}}$ as $\mathord{\text{permMatrixHom.toHomUnits}}$ with values of type $\mathord{\text{Perm}}\left(n\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, R\right)$.

$$
\mathord{\text{permGL}} = \mathord{\text{permMatrixHom.toHomUnits}}
$$

**Lean declaration (line 174)**

```lean
abbrev permGL : Perm n →* GL n R := permMatrixHom.toHomUnits
```

## `permGL_mem_intGL`

**Lemma**

For any parameter $\sigma$, parameter of type $\mathord{\text{Subring}}\left(R\right)$ $O$, $\mathord{\text{permGL}}\left(\sigma\right)$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$.

$$
\begin{gathered}
\forall\, \sigma,\; O : \mathord{\text{Subring}}\left(R\right), \\
\mathord{\text{permGL}}\left(\sigma\right) \in \mathord{\text{intGL}}\left(n, O\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma permGL_mem_intGL σ {O : Subring R} : permGL σ ∈ intGL n O
```

## `diagGL_mul_permGL`

**Lemma**

For any parameter of type $n \to \mathord{\text{Rˣ}}$ $t$, parameter $\sigma$, $\mathord{\text{diagGL}}\left(t\right) \cdot \mathord{\text{permGL}}\left(\sigma\right)$ equals $\mathord{\text{permGL}}\left(\sigma\right) \cdot \mathord{\text{diagGL}}\left(t \circ \sigma\right)$.

$$
\begin{gathered}
\forall\, t : n \to \mathord{\text{Rˣ}},\; \sigma, \\
\mathord{\text{diagGL}}\left(t\right) \cdot \mathord{\text{permGL}}\left(\sigma\right) = \mathord{\text{permGL}}\left(\sigma\right) \cdot \mathord{\text{diagGL}}\left(t \circ \sigma\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma diagGL_mul_permGL (t : n → Rˣ) σ : diagGL t * permGL σ = permGL σ * diagGL (t ∘ σ)
```

## `permGL_mul_transvectionGL`

**Lemma**

For any parameter of type $R$ $a$, $\mathord{\text{permGL}}\left(\sigma\right) \cdot \mathord{\text{transvectionGL}}\left(h, a\right)$ equals $\mathord{\text{transvectionGL}}\left(\mathord{\text{σ.injective.ne}}\left(h\right), a\right) \cdot \mathord{\text{permGL}}\left(\sigma\right)$.

$$
\begin{gathered}
\forall\, a : R, \\
\mathord{\text{permGL}}\left(\sigma\right) \cdot \mathord{\text{transvectionGL}}\left(h, a\right) = \mathord{\text{transvectionGL}}\left(\mathord{\text{σ.injective.ne}}\left(h\right), a\right) \cdot \mathord{\text{permGL}}\left(\sigma\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma permGL_mul_transvectionGL (a : R) : permGL σ * transvectionGL h a =
  transvectionGL (σ.injective.ne h) a * permGL σ
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLocalRing}}\left(\mathord{\text{𝒪}}\left[F\right]\right)$.

$$
\mathord{\text{IsLocalRing}}\left(\mathord{\text{𝒪}}\left[F\right]\right)
$$

**Lean declaration (line 190)**

```lean
instance : IsLocalRing 𝒪[F]
```

## `residue_eq_zero_iff_lt`

**Lemma**

For any parameter $a$, $\mathord{\text{residue}}\left(\mathord{\text{𝒪}}\left[F\right], a\right)$ equals $0$ if and only if $v\left(\mathord{\text{a.1}}\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{residue}}\left(\mathord{\text{𝒪}}\left[F\right], a\right) = 0 \iff v\left(\mathord{\text{a.1}}\right) < 1
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
@[simp high] lemma residue_eq_zero_iff_lt {a} :
    residue 𝒪[F] a = 0 ↔ v a.1 < 1
```

## `residue_eq_one_iff_lt`

**Lemma**

For any parameter $a$, $\mathord{\text{residue}}\left(\mathord{\text{𝒪}}\left[F\right], a\right)$ equals $1$ if and only if $v\left(\mathord{\text{a.1}} - 1\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{residue}}\left(\mathord{\text{𝒪}}\left[F\right], a\right) = 1 \iff v\left(\mathord{\text{a.1}} - 1\right) < 1
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
@[local simp] lemma residue_eq_one_iff_lt {a} : residue 𝒪[F] a = 1 ↔ v (a.1 - 1) < 1
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{𝓀}}\left[F\right]\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{𝓀}}\left[F\right]\right)
$$

**Lean declaration (line 202)**

```lean
instance : Finite 𝓀[F]
```

## `residuePreimage`

> The open subgroup of the g in GL_n(𝒪) satisfying P, where on GL_n(𝒪) the property P means
> that the reduction modulo 𝔭 lies in the subgroup H.

This declaration is shown in the original Lean. Expected ,, found {.

**Lean declaration (line 206)**

```lean
def residuePreimage (H : Subgroup _) (e : ∀ k, intGL.map (residue 𝒪[F]) k ∈ H ↔ P k.1) :
    OpenSubgroup (GL n F) := ⟨((H.comap (intGL.map (residue _))).map (Subgroup.subtype _)).copy {g ∈
  intGL .. | P g} (by aesop), (congruenceGL (v.ltSubmodule 1) id).isOpen_mono (fun g ⟨a, _⟩ ↦ ⟨a, by
  rw [← e ⟨g, a⟩, intGL.map_eq_one.2]; simp; simpa⟩)
  (isOpen_congruenceGL (isOpen_integer F) (by simpa using! isOpen_ball F 1))⟩
```

## `blockParahoric`

> For a level function b on the indices, the parahoric subgroup of the g in GL_N(𝒪) with g_ij
> ∈ 𝔭 whenever b(j) < b(i).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 214)**

```lean
def blockParahoric {N} (b : ℕ → ℕ) := (residuePreimage (fun g : GL (Fin N) F ↦ ∀ i j,
  b j.1 < b i.1 → v (g i j) < 1) (parabolic (b ·)) (by simp [parabolic])).1
```

## `dominantTorus`

> The monoid of dominant elements of the torus: families t of units of F with |t_i| ≤ |t_j|
> for i ≤ j.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 222)**

```lean
def dominantTorus : Submonoid (n → Fˣ) :=
  ⟨⟨{t | Monotone (v <| t · |>.1)}, by simpa using .mul'⟩, by tauto⟩
```

## `isCompact_residuePreimage`

**Lemma**

For any parameter $H$, $e$, $\mathord{\text{IsCompact}}\left(\mathord{\text{residuePreimage}}\left(P, H, e\right).\mathord{\text{carrier}}\right)$ holds.

$$
\begin{gathered}
\forall\, H, e, \\
\mathord{\text{IsCompact}}\left(\mathord{\text{residuePreimage}}\left(P, H, e\right).\mathord{\text{carrier}}\right)
\end{gathered}
$$

**Lean declaration (line 226)**

```lean
lemma isCompact_residuePreimage {H e} : IsCompact (residuePreimage P H e).carrier
```

## `Instance 6`

**Typeclass instance**

Given parameter $N$, $b$, provide an instance of $\mathord{\text{CompactSpace}}\left(\mathord{@}\mathord{\text{blockParahoric}}\left(F, \mathord{\text{\_}}, \mathord{\text{\_}}, N, b\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(\mathord{@}\mathord{\text{blockParahoric}}\left(F, \mathord{\text{\_}}, \mathord{\text{\_}}, N, b\right)\right)
$$

**Lean declaration (line 230)**

```lean
instance {N b} : CompactSpace (@blockParahoric F _ _ N b)
```

## `proIwahori`

> The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular with ones on the
> diagonal modulo the maximal ideal.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 234)**

```lean
def proIwahori := (residuePreimage (fun g : GL n F ↦ (∀ i j, j < i → v (g i j) < 1) ∧ ∀ i,
  v (g i i - 1) < 1) (unitriangular id _) (by simp [apply_ite]; grind)).1
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(\left(\mathord{\text{proIwahori}} : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right)\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(\left(\mathord{\text{proIwahori}} : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right)\right)\right)
$$

**Lean declaration (line 237)**

```lean
instance : CompactSpace (proIwahori : Subgroup (GL n F))
```

## `isOpen_proIwahori`

**Lemma**

$\left(\mathord{\text{proIwahori}} : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right)\right).\mathord{\text{IsOpen}}$ holds.

$$
\left(\mathord{\text{proIwahori}} : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right)\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 240)**

```lean
lemma isOpen_proIwahori : (proIwahori : Subgroup (GL n F)).IsOpen
```

## `IsExponent`

> An exponent: a linear form l invariant under the pro-p Iwahori subgroup I₁, with l(ρ(diag
> t)x) = ξ(t) l(x) for t dominant and x fixed by I₁.

**Definition of the proposition**

For any parameter of type $\rho \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $l$, For any parameter $t$, if $t$ belongs to $\mathord{\text{dominantTorus}}$, then For any parameter $x$, $l\left(\rho\left(\mathord{\text{diagGL}}\left(t\right), \mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, x\right)\right)\right)$ equals $\xi\left(t\right) \cdot l\left(x\right)$.

$$
\begin{gathered}
\forall\, l : \rho \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}, \\
\forall\, t, \\
t \in \mathord{\text{dominantTorus}}\;\Longrightarrow \\
\forall\, x, \\
l\left(\rho\left(\mathord{\text{diagGL}}\left(t\right), \mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, x\right)\right)\right) = \xi\left(t\right) \cdot l\left(x\right)
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
abbrev IsExponent (l : ρ →ₗ[ℂ] ℂ) := ∀ ⦃t⦄, t ∈ dominantTorus → ∀ x,
  l (ρ (diagGL t) (compactMean ρ.ρ proIwahori x)) = ξ t * l x
```

## `IsIwahoriEigen`

> x is a nonzero vector fixed by the pro-p Iwahori subgroup I₁ with U_t x = ξ(t) x for all
> dominant t, U_t of level I₁.

**Definition of the proposition**

For any parameter $x$, $x$ does not equal $0$ and ($x$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right)$ and (For any parameter $t$, if $t$ belongs to $\mathord{\text{dominantTorus}}$, then $\mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t\right), x\right)\right)$ equals $\xi\left(t\right).1 \cdot x$)).

$$
\begin{gathered}
\forall\, x, \\
x \ne 0 \land x \in \mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right) \land \left(\forall\, t,\quad t \in \mathord{\text{dominantTorus}} \Longrightarrow \mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t\right), x\right)\right) = \xi\left(t\right).1 \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 249)**

```lean
def IsIwahoriEigen x := x ≠ 0 ∧ x ∈ levelSpace ρ.ρ proIwahori ∧ ∀ t ∈ dominantTorus,
  compactMean ρ.ρ proIwahori (ρ (diagGL t) x) = (ξ t).1 • x
```

## `normAbsChar`

> The normalised absolute value on F^×, as a character with complex values: x ↦ q^{−ord x}, q
> the order of the residue field.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 254)**

```lean
def normAbsChar : Fˣ →* ℂˣ := .mk' (fun x ↦ .mk0 (Nat.card 𝓀[F]) NeZero.out ^ (v x.1).log)
    (by simp [_root_.zpow_add])
```

## `torusChar`

> The bijection sending a family (θ_i), 0 ≤ i < N, of characters of F^× to the character t ↦ ∏
> θ_i(t_i)|t_i|^{N−1−i} of the diagonal torus.

**Definition**

Given parameter $N$, define $\mathord{\text{torusChar}}\left(N\right)$ as $\mathord{\text{Equiv.mulRight}}\left(i : \mathord{\text{Fin}}\left(N\right) \mapsto \mathord{\text{normAbsChar}}\left(\left(F := F\right)\right)^{\mathord{\text{i.rev.1}}}\right).\mathord{\text{trans}}\left(\mathord{\text{Pi.monoidHomMulEquiv}}\,\ldots.\mathord{\text{symm.1}}\right)$.

$$
\mathord{\text{torusChar}}\left(N\right) = \mathord{\text{Equiv.mulRight}}\left(i : \mathord{\text{Fin}}\left(N\right) \mapsto \mathord{\text{normAbsChar}}\left(\left(F := F\right)\right)^{\mathord{\text{i.rev.1}}}\right).\mathord{\text{trans}}\left(\mathord{\text{Pi.monoidHomMulEquiv}}\,\ldots.\mathord{\text{symm.1}}\right)
$$

**Lean declaration (line 259)**

```lean
def torusChar {N} := (Equiv.mulRight fun i : Fin N ↦ normAbsChar (F := F) ^ i.rev.1).trans
    (Pi.monoidHomMulEquiv ..).symm.1
```

## `torusChar_mulSingle`

**Lemma**

For any parameter $N$, $\theta$, parameter of type $\mathord{\text{Fin}}\left(N\right)$ $i$, parameter of type $\mathord{\text{Fˣ}}$ $x$, $\mathord{\text{torusChar}}\left(\theta, \mathord{\text{Pi.mulSingle}}\left(i, x\right)\right)$ equals $\theta\left(i, x\right) \cdot \mathord{\text{normAbsChar}}\left(x\right)^{\mathord{\text{i.rev.1}}}$.

$$
\begin{gathered}
\forall\, N, \theta,\; i : \mathord{\text{Fin}}\left(N\right),\; x : \mathord{\text{Fˣ}}, \\
\mathord{\text{torusChar}}\left(\theta, \mathord{\text{Pi.mulSingle}}\left(i, x\right)\right) = \theta\left(i, x\right) \cdot \mathord{\text{normAbsChar}}\left(x\right)^{\mathord{\text{i.rev.1}}}
\end{gathered}
$$

**Lean declaration (line 262)**

```lean
@[simp] lemma torusChar_mulSingle {N θ} (i : Fin N) (x : Fˣ) : torusChar θ (Pi.mulSingle i x) =
  θ i x * normAbsChar x ^
  i.rev.1
```

## `exists_proIwahori_coe_eq`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, F\right)$ $M$, assuming For any parameter $i$, $j$, $v\left(M\left(i, j\right)\right)$ is less than or equal to $1$ (denoted by $a$) and (For any parameter $i$, $j$, if $j$ is less than $i$, then $v\left(M\left(i, j\right)\right)$ is less than $1$) and (For any parameter $i$, $v\left(M\left(i, i\right) - 1\right)$ is less than $1$) (denoted by $h$), There exists parameter $g$ such that $g$ belongs to $\mathord{\text{proIwahori}}$ and $\mathord{\text{g.1}}$ equals $M$.

$$
\begin{gathered}
\forall\, M : \mathord{\text{Matrix}}\left(n, n, F\right),\; a : \forall\, i, j,\quad v\left(M\left(i, j\right)\right) \le 1,\; h : \left(\forall\, i, j,\quad j < i \Longrightarrow v\left(M\left(i, j\right)\right) < 1\right) \land \left(\forall\, i,\quad v\left(M\left(i, i\right) - 1\right) < 1\right), \\
\exists\, g,\quad g \in \mathord{\text{proIwahori}} \land \mathord{\text{g.1}} = M
\end{gathered}
$$

**Lean declaration (line 267)**

```lean
lemma exists_proIwahori_coe_eq (M : Matrix n n F) (a : ∀ i j, v (M i j) ≤ 1) (h :
  (∀ i j, j < i → v (M i j) < 1) ∧ ∀ i, v (M i i - 1) < 1) : ∃ g ∈ proIwahori, g.1 = M
```

## `mem_proIwahori`

**Lemma**

$g$ belongs to $\mathord{\text{proIwahori}}$ if and only if ((For any parameter $i$, $j$, $v\left(g\left(i, j\right)\right)$ is less than or equal to $1$) and ((For any parameter $i$, For any parameter $j$, if $j$ is less than $i$, then $v\left(g\left(i, j\right)\right)$ is less than $1$) and (For any parameter $i$, $v\left(g\left(i, i\right) - 1\right)$ is less than $1$))).

$$
g \in \mathord{\text{proIwahori}} \iff \left(\forall\, i, j,\quad v\left(g\left(i, j\right)\right) \le 1\right) \land \left(\forall\, i,\quad \forall\, j,\quad j < i \Longrightarrow v\left(g\left(i, j\right)\right) < 1\right) \land \left(\forall\, i,\quad v\left(g\left(i, i\right) - 1\right) < 1\right)
$$

**Lean declaration (line 273)**

```lean
@[local simp] lemma mem_proIwahori : g ∈ proIwahori ↔ (∀ i j, v (g i j) ≤ 1) ∧ (∀ i, ∀ j < i,
  v (g i j) < 1) ∧ ∀ i, v (g i i - 1) < 1
```

## `mem_proIwahori_iff_of_unitriangular`

**Lemma**

assuming $g$ belongs to $\mathord{\text{unitriangular}}\left(\mathord{\text{id}}, \mathord{\text{\_}}\right)$ (denoted by $u$), $g$ belongs to $\mathord{\text{proIwahori}}$ if and only if (For any parameter $i$, $j$, if $i$ is less than $j$, then $v\left(g\left(i, j\right)\right)$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, u : g \in \mathord{\text{unitriangular}}\left(\mathord{\text{id}}, \mathord{\text{\_}}\right), \\
g \in \mathord{\text{proIwahori}} \iff \left(\forall\, i, j,\quad i < j \Longrightarrow v\left(g\left(i, j\right)\right) \le 1\right)
\end{gathered}
$$

**Lean declaration (line 281)**

```lean
lemma mem_proIwahori_iff_of_unitriangular (u : g ∈ unitriangular id _) :
    g ∈ proIwahori ↔ ∀ i j, i < j → v (g i j) ≤ 1
```

## `transvectionGL_mem_proIwahori`

**Lemma**

For any parameter of type $F$ $a$, assuming $v\left(a\right)$ is less than $1$ or ($v\left(a\right)$ is less than or equal to $1$ and $i$ is less than $j$) (denoted by $H$), $\mathord{\text{transvectionGL}}\left(h, a\right)$ belongs to $\mathord{\text{proIwahori}}$.

$$
\begin{gathered}
\forall\, a : F,\; H : v\left(a\right) < 1 \lor v\left(a\right) \le 1 \land i < j, \\
\mathord{\text{transvectionGL}}\left(h, a\right) \in \mathord{\text{proIwahori}}
\end{gathered}
$$

**Lean declaration (line 284)**

```lean
lemma transvectionGL_mem_proIwahori {a : F} (H : v a < 1 ∨ v a ≤ 1 ∧ i < j) :
  transvectionGL h a ∈ proIwahori
```

## `diagGL_mem_intGL`

**Lemma**

assuming For any parameter $i$, $v\left(t\left(i\right).1\right)$ equals $1$ (denoted by $h$), $\mathord{\text{diagGL}}\left(t\right)$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{𝒪}}\left[F\right]\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad v\left(t\left(i\right).1\right) = 1, \\
\mathord{\text{diagGL}}\left(t\right) \in \mathord{\text{intGL}}\left(n, \mathord{\text{𝒪}}\left[F\right]\right)
\end{gathered}
$$

**Lean declaration (line 288)**

```lean
lemma diagGL_mem_intGL (h : ∀ i, v (t i).1 = 1) : diagGL t ∈ intGL n 𝒪[F]
```

## `v_diag_eq_one_of_mem_proIwahori`

**Lemma**

For any parameter $j$, assuming $g$ belongs to $\mathord{\text{proIwahori}}$ (denoted by $h$), $v\left(g\left(j, j\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : g \in \mathord{\text{proIwahori}},\; j, \\
v\left(g\left(j, j\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 290)**

```lean
lemma v_diag_eq_one_of_mem_proIwahori (h : g ∈ proIwahori) j :
  v (g j j) = 1
```

## `exists_iwasawa_bruhat`

> Iwasawa and Bruhat decompositions at once: every g in GL_n(F) is u·t·σ·k with u upper
> unitriangular over F, t diagonal, σ a permutation matrix and k in the pro-p Iwahori
> subgroup.
> 
> Known result: Iwasawa–Bruhat decomposition of GL_n over a local field; Iwahori factorisation.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, F\right)$ $g$, There exists parameter $u$ such that $u$ belongs to $\mathord{\text{unitriangular}}\left(\mathord{\text{id}}, F\right)$ and ((There exists parameter $t$, $\sigma$ such that $\left(\mathord{\text{diagGL}}\left(t\right) \cdot \mathord{\text{permGL}}\left(\sigma\right)\right)^{-1} \cdot \left(u^{-1} \cdot g\right)$ belongs to $\mathord{\text{proIwahori}}$) and (if $g$ belongs to $\mathord{\text{proIwahori}}$, then $u$ belongs to $\mathord{\text{proIwahori}}$ and (For any parameter $i$, $j$, if $i$ is less than $j$, then $\left(u^{-1} \cdot g\right)\left(i, j\right)$ equals $0$))).

$$
\begin{gathered}
\forall\, g : \mathord{\text{GL}}\left(n, F\right), \\
\exists\, u,\quad u \in \mathord{\text{unitriangular}}\left(\mathord{\text{id}}, F\right) \land \left(\exists\, t, \sigma,\quad \left(\mathord{\text{diagGL}}\left(t\right) \cdot \mathord{\text{permGL}}\left(\sigma\right)\right)^{-1} \cdot \left(u^{-1} \cdot g\right) \in \mathord{\text{proIwahori}}\right) \land \left(g \in \mathord{\text{proIwahori}} \Longrightarrow u \in \mathord{\text{proIwahori}} \land \left(\forall\, i, j,\quad i < j \Longrightarrow \left(u^{-1} \cdot g\right)\left(i, j\right) = 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 298)**

```lean
lemma exists_iwasawa_bruhat (g : GL n F) : ∃ u ∈ unitriangular id F,
  (∃ t σ, (diagGL t * permGL σ)⁻¹ * (u⁻¹ * g) ∈ proIwahori) ∧
  (g ∈ proIwahori → u ∈ proIwahori ∧ ∀ i j, i < j → (u⁻¹ * g) i j = 0)
```

## `diagGL_conj_mem_proIwahori`

**Lemma**

For any parameter of type $\mathord{\text{g.1.BlockTriangular}}\left(\left(v \mathbin{<\!|} t\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)$ $h$, assuming $g$ belongs to $\mathord{\text{proIwahori}}$ (denoted by $k$), $\mathord{\text{diagGL}}\left(t\right) \cdot g \cdot \mathord{\text{diagGL}}\left(t\right)^{-1}$ belongs to $\mathord{\text{proIwahori}}$.

$$
\begin{gathered}
\forall\, k : g \in \mathord{\text{proIwahori}},\; h : \mathord{\text{g.1.BlockTriangular}}\left(\left(v \mathbin{<\!|} t\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right), \\
\mathord{\text{diagGL}}\left(t\right) \cdot g \cdot \mathord{\text{diagGL}}\left(t\right)^{-1} \in \mathord{\text{proIwahori}}
\end{gathered}
$$

**Lean declaration (line 315)**

```lean
lemma diagGL_conj_mem_proIwahori (k : g ∈ proIwahori) (h : g.1.BlockTriangular (v <| t · |>.1)) :
  diagGL t * g * (diagGL t)⁻¹ ∈
  proIwahori
```

## `exists_unipotent_conj_mem_proIwahori`

**Lemma**

assuming $t$ belongs to $\mathord{\text{dominantTorus}}$ (denoted by $\mathord{\text{ht}}$) and $g$ belongs to $\mathord{\text{proIwahori}}$ (denoted by $h$), There exists parameter $u$ such that $u$ belongs to $\mathord{\text{unitriangular}}\left(\mathord{\text{id}}, F\right) \sqcap \mathord{\text{proIwahori}}$ and $\mathord{\text{diagGL}}\left(t\right)^{-1} \cdot \left(u^{-1} \cdot g\right) \cdot \mathord{\text{diagGL}}\left(t\right)$ belongs to $\mathord{\text{proIwahori}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{ht}} : t \in \mathord{\text{dominantTorus}},\; h : g \in \mathord{\text{proIwahori}}, \\
\exists\, u,\quad u \in \mathord{\text{unitriangular}}\left(\mathord{\text{id}}, F\right) \sqcap \mathord{\text{proIwahori}} \land \mathord{\text{diagGL}}\left(t\right)^{-1} \cdot \left(u^{-1} \cdot g\right) \cdot \mathord{\text{diagGL}}\left(t\right) \in \mathord{\text{proIwahori}}
\end{gathered}
$$

**Lean declaration (line 320)**

```lean
lemma exists_unipotent_conj_mem_proIwahori (ht : t ∈ dominantTorus) (h : g ∈ proIwahori) :
    ∃ u ∈ unitriangular id F ⊓ proIwahori, (diagGL t)⁻¹ * (u⁻¹ * g) * diagGL t ∈ proIwahori
```

## `conj_unitriangular_mem_proIwahori`

**Lemma**

assuming $t$ belongs to $\mathord{\text{dominantTorus}}$ (denoted by $\mathord{\text{ht}}$) and $g$ belongs to $\mathord{\text{unitriangular}}\left(\mathord{\text{id}}, F\right) \sqcap \mathord{\text{proIwahori}}$ (denoted by $\mathord{\text{hu}}$), $\mathord{\text{diagGL}}\left(t\right) \cdot g \cdot \mathord{\text{diagGL}}\left(t\right)^{-1}$ belongs to $\mathord{\text{proIwahori}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{ht}} : t \in \mathord{\text{dominantTorus}},\; \mathord{\text{hu}} : g \in \mathord{\text{unitriangular}}\left(\mathord{\text{id}}, F\right) \sqcap \mathord{\text{proIwahori}}, \\
\mathord{\text{diagGL}}\left(t\right) \cdot g \cdot \mathord{\text{diagGL}}\left(t\right)^{-1} \in \mathord{\text{proIwahori}}
\end{gathered}
$$

**Lean declaration (line 325)**

```lean
lemma conj_unitriangular_mem_proIwahori (ht : t ∈ dominantTorus) (hu :
  g ∈ unitriangular id F ⊓ proIwahori) : diagGL t * g * (diagGL t)⁻¹ ∈ proIwahori
```

## `iwahori_operator_mul`

> For a smooth representation of GL_n(F), dominant t, t' and x fixed by the pro-p Iwahori
> subgroup I₁, the operators U_t = (mean over I₁)∘ρ(diag t) satisfy U_t U_{t'} x = U_{tt'} x.

**Lemma**

For any parameter of type $\mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(n, F\right)\right)$ $\rho$, parameter of type $n \to \mathord{\text{\_}}$ $t$, $t'$, parameter $x$, assuming an instance of $\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)$ is available and $t$ belongs to $\mathord{\text{dominantTorus}}$ (denoted by $\mathord{\text{ht}}$) and $t'$ belongs to $\mathord{\text{dominantTorus}}$ (denoted by $\mathord{\text{ht'}}$) and $x$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right)$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t\right), \mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t'\right), x\right)\right)\right)\right)$ equals $\mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t \cdot t'\right), x\right)\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(n, F\right)\right),\; \left[\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)\right],\; t, t' : n \to \mathord{\text{\_}},\; x,\; \mathord{\text{ht}} : t \in \mathord{\text{dominantTorus}},\; \mathord{\text{ht'}} : t' \in \mathord{\text{dominantTorus}},\; \mathord{\text{hx}} : x \in \mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right), \\
\mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t\right), \mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t'\right), x\right)\right)\right)\right) = \mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t \cdot t'\right), x\right)\right)
\end{gathered}
$$

**Lean declaration (line 333)**

```lean
@[local simp] lemma iwahori_operator_mul {ρ : Rep ℂ (GL n F)} [IsSmoothRep ρ.ρ] {t t' : n → _} {x}
    (ht : t ∈ dominantTorus) (ht' : t' ∈ dominantTorus) (hx : x ∈ levelSpace ρ.ρ proIwahori) :
  compactMean ρ.ρ proIwahori (ρ (diagGL t) (compactMean ρ.ρ proIwahori (ρ (diagGL t') x))) =
  compactMean ρ.ρ proIwahori (ρ (diagGL (t * t')) x)
```

## `iwahoriHeckeHom`

> The monoid homomorphism t ↦ U_t from dominant torus elements to endomorphisms of the vectors
> fixed by the pro-p Iwahori subgroup.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 342)**

```lean
def iwahoriHeckeHom : @dominantTorus n F _ _ _ →* Module.End ℂ (levelSpace ρ.ρ proIwahori) :=
    ⟨⟨fun t ↦ (compactMean .. * ρ (diagGL t)).restrict fun _ _ ↦
  compactMean_mem_levelSpace _, by aesop⟩, by aesop⟩
```

## `char_eventually_eq_one`

> A continuous character χ : G → S¹ of a nonarchimedean topological group G is trivial on a
> neighbourhood of 1.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 358)**

```lean
lemma char_eventually_eq_one {G} [Group G] [TopologicalSpace G] [N : NonarchimedeanGroup G] (χ :
  G →* Circle) (h : Continuous χ) : ∀ᶠ k in nhds 1, χ k = 1 := (N.2 _ (h.tendsto' _ _ χ.map_one
  (hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) ⟨⟩))).rec fun K a ↦ .mono K.mem_nhds_one
  fun _ b ↦ eq_one_of_forall_pow_mem_centeredArc_pi_div_two (by grind [a <| pow_mem b ·])
```

## `card_GL_le`

**Lemma**

For any parameter $R$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{Finite}}\left(R\right)$ is available, $\mathord{\text{Nat.card}}\left(\mathord{\text{GL}}\left(n, R\right)\right)$ is less than or equal to $\mathord{\text{.card}}\left(R\right)^{\mathord{\text{Fintype.card}}\left(n\right)^{2}}$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{Finite}}\left(R\right)\right], \\
\mathord{\text{Nat.card}}\left(\mathord{\text{GL}}\left(n, R\right)\right) \le \mathord{\text{.card}}\left(R\right)^{\mathord{\text{Fintype.card}}\left(n\right)^{2}}
\end{gathered}
$$

**Lean declaration (line 363)**

```lean
lemma card_GL_le R [CommRing R] [Finite R] : Nat.card (GL n R) ≤ .card R ^ Fintype.card n ^ 2
```

## `dvd_iff_reduceAt_eq_zero`

**Lemma**

For any parameter $y$, assuming For any parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $v$, if $a$ belongs to $\mathord{\text{v.1}}$, then $\mathord{\text{v.intValuation}}\left(a\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$ (denoted by $H$), $\uparrow a$ divides $y$ if and only if (For any parameter $w$, if $a$ belongs to $\mathord{\text{w.1}}$, then $\mathord{\text{\_root\_.reduceAt}}\left(w, y\right)$ equals $0$).

$$
\begin{gathered}
\forall\, H : \forall\, v : \mathord{\text{FinPlace}}\left(E\right),\quad a \in \mathord{\text{v.1}} \Longrightarrow \mathord{\text{v.intValuation}}\left(a\right) = \mathord{\text{.exp}}\left(-1\right),\; y, \\
\uparrow a \mid y \iff \left(\forall\, w,\quad a \in \mathord{\text{w.1}} \Longrightarrow \mathord{\text{\_root\_.reduceAt}}\left(w, y\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 366)**

```lean
lemma dvd_iff_reduceAt_eq_zero (H : ∀ {v : FinPlace E}, a ∈ v.1 → v.intValuation a = .exp (-1)) y :
    ↑a ∣ y ↔ ∀ w, a ∈ w.1 → _root_.reduceAt w y = 0
```

## `mem_prod_finPlace_iff`

**Lemma**

For any parameter of type $\mathord{\text{w.Injective}}$ $\mathord{\text{hw}}$, parameter $x$, $x$ belongs to $\prod_{i} w\left(i\right).1$ if and only if (For any parameter $i$, $x$ belongs to $w\left(i\right).1$).

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \mathord{\text{w.Injective}},\; x, \\
x \in \prod_{i} w\left(i\right).1 \iff \left(\forall\, i,\quad x \in w\left(i\right).1\right)
\end{gathered}
$$

**Lean declaration (line 371)**

```lean
lemma mem_prod_finPlace_iff (hw : w.Injective) {x} : x ∈ ∏ i, (w i).1 ↔ ∀ i, x ∈ (w i).1
```

## `dvd_iff_Ô`

**Lemma**

$\left(a : \mathord{\text{Ô}}\left(E\right)\right)$ divides $b$ if and only if $a$ divides $b$.

$$
\left(a : \mathord{\text{Ô}}\left(E\right)\right) \mid b \iff a \mid b
$$

**Lean declaration (line 376)**

```lean
lemma dvd_iff_Ô : (a : Ô E) ∣ b ↔ a ∣ b
```

## `bijective_quot_Ô`

> If an ideal I of Ô contracts to the ideal J of 𝓞_E and J contains a nonzero element a, then
> 𝓞_E/J → Ô/I is bijective.

**Lemma**

For any parameter $I$, $J$, assuming $\mathord{\text{Ideal.comap}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right)\right), I\right)$ equals $J$ (denoted by $k$) and $a$ belongs to $J$ (denoted by $\mathord{\text{ha}}$), $\Uparrow \mathord{\text{quotientMap}}\left(I, \mathord{\text{\_}}, \mathord{\text{k.ge}}\right).\mathord{\text{Bijective}}$ holds.

$$
\begin{gathered}
\forall\, I, J,\; k : \mathord{\text{Ideal.comap}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right)\right), I\right) = J,\; \mathord{\text{ha}} : a \in J, \\
\Uparrow \mathord{\text{quotientMap}}\left(I, \mathord{\text{\_}}, \mathord{\text{k.ge}}\right).\mathord{\text{Bijective}}
\end{gathered}
$$

**Lean declaration (line 381)**

```lean
lemma bijective_quot_Ô {I J} (k : Ideal.comap (algebraMap _ (Ô E)) I = J) (ha : a ∈ J) :
    (⇑(quotientMap I _ k.ge)).Bijective
```

## `map_under_Ô`

> An ideal I of Ô that contains a nonzero element a of 𝓞_E is generated by its contraction to
> 𝓞_E.

**Lemma**

For any parameter $I$, assuming $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right), a\right)$ belongs to $I$ (denoted by $\mathord{\text{hI}}$), $\mathord{\text{under}}\left(\mathord{\text{𝓞}}\left(E\right), I\right).\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)$ equals $I$.

$$
\begin{gathered}
\forall\, I,\; \mathord{\text{hI}} : \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right), a\right) \in I, \\
\mathord{\text{under}}\left(\mathord{\text{𝓞}}\left(E\right), I\right).\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\,\ldots\right) = I
\end{gathered}
$$

**Lean declaration (line 387)**

```lean
lemma map_under_Ô {I} (hI : algebraMap _ (Ô E) a ∈ I) : (under (𝓞 E) I).map (algebraMap ..) = I
```

## `card_Ohat_quot_span`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 391)**

```lean
lemma card_Ohat_quot_span : .card (_ ⧸ span {(a : Ô E)}) = (span {a}).absNorm :=
  (card_eq_of_bijective _ (bijective_quot_Ô h (ext (by simp_all [↓dvd_iff_Ô])) (by simp))).symm
```

## `relIndex_principalLevel_le`

> For a nonzero integer a of the CM field E, the index of the principal level K(a) in K₀
> (`Subgroup.relIndex`, 0 if infinite) is at most N(a)^(n²), with N(a) the absolute norm of
> (a) and n the rank.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 397)**

```lean
lemma relIndex_principalLevel_le [IsCMField E] : (principalLevel n a).relIndex (Kf ..) ≤
  absNorm (span {a}) ^ Fintype.card
  n ^ 2 := have := finite_of_card_ne_zero ((card_Ohat_quot_span h).trans_ne (by simpa))
  by grw [← card_Ohat_quot_span h, ← card_GL_le, ← (map n (mk _)).range.card_le_card_group,
       ← index_ker]
     exact index_antitone fun _ ↦ by simpa [↓eq_zero_iff_dvd] using! id
```

## Lean context

```lean
noncomputable section

section

open Function Matrix NumberField IsLocalRing Subgroup Kf Gf Ideal Valued algebraMap

variable {n ι R S E : Type*} [Fintype n] [CommRing R] [CommRing S] [Field E] [NumberField E]
  {w : FinPlace E} {a b : 𝓞 E}

variable [IsCMField E] (n a) {f : Ô E →+* S}

variable {n a k} (hk : k ∈ principalLevel n a) {k : Kf E n}

omit [IsCMField E] in

variable (w : ι → FinPlace E) (H : Subgroup (∀ i, GL n (ResField (w i))))

variable {w H}

variable (w H) in

variable [Finite ι]

variable [h : IsConjApart w]

omit [Finite ι] in

end

section

open Finset Equiv IsLocalRing Matrix Valued WithZero

attribute [-simp] _root_.map_add _root_.map_sub

variable {n R : Type*} [Fintype n] [CommRing R]

attribute [local simp] Perm.inv_def BlockTriangular diagonal_apply Matrix.single transvection
  PEquiv.mul_toMatrix_toPEquiv PEquiv.toMatrix_mul_apply Units.val_inj mem_intGL_iff_det zero_lt_iff

attribute [simp] Representation.inv_apply_eq_iff

variable (σ : Perm n) {i j : n} (h : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

attribute [local grind .] Valuation.zero_iff mul_lt_of_lt_of_le_one one_pos zero_le zero_lt_iff

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

variable {P : GL n F → Prop} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) {t : n →
  Fˣ}

omit [LinearOrder n] in

omit [CompactSpace 𝒪[F]] in

omit [CompactSpace 𝒪[F]] in

omit [CompactSpace 𝒪[F]] in

section

omit [CompactSpace 𝒪[F]]

omit [LinearOrder n] in

end

end

attribute [-simp] IsUnit.dvd

open Nat Circle NumberField Ideal Quotient RingOfIntegers Subgroup Kf algebraMap

variable {E} [Field E] [NumberField E] {n} [Fintype n] {a b : 𝓞 E} (h : a ≠ 0) {ι} [Fintype ι]
  {w : ι → FinPlace E}

attribute [local simp] Subtype.ext_iff map_eq_one mem_span_singleton dvd_def principalLevel

include h
```
