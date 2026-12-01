# Mathematical notes on `Landherr.lean`

Source file `src/Lib/Adelic/Landherr/Landherr.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> Known result: Landherr's Hasse principle for hermitian forms, and weak approximation for unitary
> groups. The form here covers only adelically unimodular spaces of equal signature over a CM field
> containing the roots of unity of order 5040. It is proved from Hasse's norm theorem instead of
> Hasse-Minkowski, and approximation uses a Cayley transform with a norm-one scalar. Source: W.
> Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
> Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
> 47 (1969), §5.5.

## `exists_norm_eq_norm_one_add_mul`

> For every adele σ (as a 1×1 matrix) there is an adele a with the
> same norm as b = 1 + σa: āa = b̄b.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{Unit}}, \mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right)$ $\sigma$, There exists parameter $a$, $b$ such that $1 + \sigma \cdot a$ equals $b$ and $\mathord{\text{aᴴ}} \cdot a$ equals $\mathord{\text{bᴴ}} \cdot b$.

$$
\begin{gathered}
\forall\, \sigma : \mathord{\text{Matrix}}\left(\mathord{\text{Unit}}, \mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right), \\
\exists\, a, b,\quad 1 + \sigma \cdot a = b \land \mathord{\text{aᴴ}} \cdot a = \mathord{\text{bᴴ}} \cdot b
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma exists_norm_eq_norm_one_add_mul (σ : Matrix Unit Unit (𝔸 E)) : ∃ a b, 1 + σ * a = b ∧ aᴴ * a =
  bᴴ * b
```

## `exists_form_eq_one`

> Hasse principle for representing 1: over a stably unramified CM field E (`StablyUnram`), if a
> hermitian matrix J over E has an adelic vector z with zᴴJz = 1, it has a vector v over E
> with vᴴJv = 1.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, E\right)$ $K$, parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right)$ $z$, assuming $\mathord{\text{Kᴴ}}$ equals $K$ (denoted by $j$) and $\mathord{\text{zᴴ}} \cdot \mathord{\text{K.map}}\left(\mathord{\text{toAdele}}\right) \cdot z$ equals $1$ (denoted by $k$), There exists parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{Unit}}, E\right)$ $w$ such that $\mathord{\text{wᴴ}} \cdot K \cdot w$ equals $1$.

$$
\begin{gathered}
\forall\, K : \mathord{\text{Matrix}}\left(n, n, E\right),\; j : \mathord{\text{Kᴴ}} = K,\; z : \mathord{\text{Matrix}}\left(n, \mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right),\; k : \mathord{\text{zᴴ}} \cdot \mathord{\text{K.map}}\left(\mathord{\text{toAdele}}\right) \cdot z = 1, \\
\exists\, w : \mathord{\text{Matrix}}\left(n, \mathord{\text{Unit}}, E\right),\quad \mathord{\text{wᴴ}} \cdot K \cdot w = 1
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma exists_form_eq_one (K : Matrix n n E) (j : Kᴴ = K) (z : Matrix n Unit (𝔸 E))
    (k : zᴴ * K.map toAdele * z = 1) : ∃ w : Matrix n Unit E, wᴴ * K * w = 1
```

## `exists_rat_frame_of_adelic`

> Let E be stably unramified (`StablyUnram`), J hermitian over E, s signs, t a set of indices, D
> = ∑_{i∈t} s_i E_ii. If XᴴJX = D for a square adelic matrix X, then AᴴJA = D for a square
> matrix A over E.

**Lemma**

For any parameter $t$, For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathord{\text{\_}}\right)$ $J$, $X$, if ($\mathord{\text{Jᴴ}}$ equals $J$ and $\mathord{\text{Xᴴ}} \cdot \mathord{\text{J.map}}\left(\mathord{\text{toAdele}}\right) \cdot X$ equals $\sum_{i \in t} \mathord{\text{.single}}\left(i, i, \left(s\left(i\right) : \mathord{\text{𝔸}}\left(E\right)\right)\right)$), then There exists parameter $A$ such that $\mathord{\text{Aᴴ}} \cdot J \cdot A$ equals $\sum_{i \in t} \mathord{\text{.single}}\left(i, i, s\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, t, \\
\forall\, J, X : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{\_}}\right), \\
\mathord{\text{Jᴴ}} = J \land \mathord{\text{Xᴴ}} \cdot \mathord{\text{J.map}}\left(\mathord{\text{toAdele}}\right) \cdot X = \sum_{i \in t} \mathord{\text{.single}}\left(i, i, \left(s\left(i\right) : \mathord{\text{𝔸}}\left(E\right)\right)\right)\;\Longrightarrow \\
\exists\, A,\quad \mathord{\text{Aᴴ}} \cdot J \cdot A = \sum_{i \in t} \mathord{\text{.single}}\left(i, i, s\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma exists_rat_frame_of_adelic t : ∀ ⦃J X : Matrix n n _⦄, Jᴴ = J ∧ Xᴴ * J.map toAdele * X =
  ∑ i ∈ t, .single i i (s i : 𝔸 E) → ∃ A, Aᴴ * J * A = ∑ i ∈ t, .single i i (s i)
```

## `Space.landherr`

> Landherr's theorem: over stably unramified E (`StablyUnram`), two spaces V, W with the same
> signs have isometric hermitian matrices: aᴴ J_V a = J_W for some a in GL_n(E).
> 
> Known result: Landherr's Hasse principle for hermitian forms; weak approximation for unitary
> groups.

**Lemma**

There exists parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $a$ such that $\mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{V.J}} \cdot a$ equals $\mathord{\text{W.J}}$.

$$
\exists\, a : \mathord{\text{GL}}\left(n, E\right),\quad \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{V.J}} \cdot a = \mathord{\text{W.J}}
$$

**Lean declaration (line 82)**

```lean
lemma Space.landherr : ∃ a : GL n E, a.1ᴴ * V.J * a = W.J
```

## `Space.exists_eq_move`

> Landherr's theorem for spaces with a point: over stably unramified E (`StablyUnram`), any two
> spaces V, W with the same signs differ by a rational change of coordinates a and moving the
> point by some g in G.

**Lemma**

There exists parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $a$, parameter of type $G\left(E, s\right)$ $g$ such that $\mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{V.J}} \cdot a$ equals $\mathord{\text{W.J}}$ (denoted by $h$) and $\mathord{\text{W.x}}$ equals $\mathord{\text{a.map}}\left(\mathord{\text{toAdele}}\right)^{-1} \cdot \mathord{\text{V.x}} \cdot \mathord{\text{g.toUnitary}}$ and (For any parameter $\gamma$, $\mathord{\text{V.ratEmbed}}\left(\mathord{\text{U.conj}}\left(a, h, \gamma\right)\right)$ equals $g \cdot \mathord{\text{W.ratEmbed}}\left(\gamma\right) \cdot g^{-1}$).

$$
\exists\, a : \mathord{\text{GL}}\left(n, E\right),\;g : G\left(E, s\right),\;h : \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{V.J}} \cdot a = \mathord{\text{W.J}},\quad \mathord{\text{W.x}} = \mathord{\text{a.map}}\left(\mathord{\text{toAdele}}\right)^{-1} \cdot \mathord{\text{V.x}} \cdot \mathord{\text{g.toUnitary}} \land \left(\forall\, \gamma,\quad \mathord{\text{V.ratEmbed}}\left(\mathord{\text{U.conj}}\left(a, h, \gamma\right)\right) = g \cdot \mathord{\text{W.ratEmbed}}\left(\gamma\right) \cdot g^{-1}\right)
$$

**Lean declaration (line 91)**

```lean
lemma Space.exists_eq_move : ∃ (a : GL n E) (g : G E s) (h : a.1ᴴ * V.J * a = W.J), W.x =
  (a.map toAdele)⁻¹ * V.x * g.toUnitary ∧ ∀ γ, V.ratEmbed (U.conj a h γ) = g * W.ratEmbed γ * g⁻¹
```

## Lean context

```lean
open NumberField Matrix Complex Set Function MatMul

variable {E n s} [Field.{0} E] [CMType E] [Fintype n] [StablyUnram E] (V W : Space E n s)

attribute [local simp] map_smul' smul_smul sum_single_eq_diagonal Pi.isUnit_iff Matrix.map_sub
  Subtype.ext_iff funext_iff QuadraticAlgebra.norm_def

omit [StablyUnram E] in

attribute [local simp ←] Int.cast_mul
```
