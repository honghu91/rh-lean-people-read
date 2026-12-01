# Mathematical notes on `ZeroTerm.lean`

Source file `src/Lib/Weil/MixedModel/ZeroTerm.lean`

Declarations identified: 82.
Declarations shown in the original Lean: 18.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Splittings along isotropic subspaces, Levi and unipotent radical of the parabolic,
> adapted points. Heisenberg law in split coordinates; real vacuum becomes the Gaussian of the mixed
> model. Finite vacuum and Schwartz-Bruhat data in the mixed model: partial Fourier transform. Zero
> term and mixed Schrödinger model; theta expansion; vacuum is Gaussian times lattice indicator.

## `G.mat_preserves_stdForm`

**Lemma**

$\mathord{\text{g.matᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{g.mat}}$ equals $\mathord{\text{stdForm}}\left(E, s\right)$.

$$
\mathord{\text{g.matᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{g.mat}} = \mathord{\text{stdForm}}\left(E, s\right)
$$

**Lean declaration (line 32)**

```lean
lemma G.mat_preserves_stdForm : g.matᴴ * stdForm E s * g.mat = stdForm E s
```

## `stdForm_mul_stdForm_mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, \mathord{\text{n₁}}, \mathord{\text{𝔸}}\left(E\right)\right)$ $a$, $\mathord{\text{stdForm}}\left(E, s\right) \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot a\right)$ equals $a$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{Matrix}}\left(n, \mathord{\text{n₁}}, \mathord{\text{𝔸}}\left(E\right)\right), \\
\mathord{\text{stdForm}}\left(E, s\right) \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot a\right) = a
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
@[simp] lemma stdForm_mul_stdForm_mul (a : Matrix n n₁ (𝔸 E)) : stdForm E s * (stdForm E s * a) =
  a
```

## `G.mat_inv`

**Lemma**

$g^{-1}.\mathord{\text{mat}}$ equals $\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{g.matᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)$.

$$
g^{-1}.\mathord{\text{mat}} = \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{g.matᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)
$$

**Lean declaration (line 38)**

```lean
lemma G.mat_inv : g⁻¹.mat = stdForm E s * g.matᴴ * stdForm E s
```

## `Space.ratMap_mulVec_vecAtPoint`

**Lemma**

For any parameter $i$, $y$, $\mathord{\text{V.ratMap}}\left(\mathord{\text{V₁}}, i\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{V₁.vecAtPoint}}, y\right)$ equals $\mathord{\text{V.vecAtPoint}}\left(i \cdot \mathord{\text{ᵥ}}\left(y\right)\right)$.

$$
\begin{gathered}
\forall\, i, y, \\
\mathord{\text{V.ratMap}}\left(\mathord{\text{V₁}}, i\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{V₁.vecAtPoint}}, y\right) = \mathord{\text{V.vecAtPoint}}\left(i \cdot \mathord{\text{ᵥ}}\left(y\right)\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma Space.ratMap_mulVec_vecAtPoint i y : V.ratMap V₁ i *ᵥ V₁.vecAtPoint y =
  V.vecAtPoint (i *ᵥ y)
```

## `Space.gram_at_point_eq_map`

**Lemma**

For any parameter $a$, $b$, parameter of type $\mathord{\text{Matrix}}\left(n, a, E\right)$ $A$, parameter of type $\mathord{\text{Matrix}}\left(n, b, E\right)$ $B$, $\left(\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{A.map}}\left(\mathord{\text{toAdele}}\right)\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \left(\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{B.map}}\left(\mathord{\text{toAdele}}\right)\right)$ equals $\left(\mathord{\text{Aᴴ}} \cdot \mathord{\text{V.J}} \cdot B\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\begin{gathered}
\forall\, a, b,\; A : \mathord{\text{Matrix}}\left(n, a, E\right),\; B : \mathord{\text{Matrix}}\left(n, b, E\right), \\
\left(\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{A.map}}\left(\mathord{\text{toAdele}}\right)\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \left(\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{B.map}}\left(\mathord{\text{toAdele}}\right)\right) = \left(\mathord{\text{Aᴴ}} \cdot \mathord{\text{V.J}} \cdot B\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma Space.gram_at_point_eq_map {a b} (A : Matrix n a E) (B : Matrix n b E) :
  (V.x⁻¹.1 * A.map toAdele)ᴴ *
  stdForm E s * (V.x⁻¹.1 * B.map toAdele) = (Aᴴ * V.J * B).map toAdele
```

## `Space.Splitting`

> A decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with l*Jk = 1, an
> isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 58)**

```lean
structure Space.Splitting p [Fintype p] where
  (k l : Matrix n p E) i : Matrix n _ E
  gram_kk : kᴴ * V.J * k = 0
  gram_ll : lᴴ * V.J * l = 0
  gram_lk : lᴴ * V.J * k = 1
  gram_ii : iᴴ * V.J * i = V₀.J
  gram_ik : iᴴ * V.J * k = 0
  gram_il : iᴴ * V.J * l = 0
  protected card_eq : card n = card n₀ + 2 * card p
```

## `hypSum`

> The orthogonal sum of hyperbolic space of rank 2p and V₀.

**Definition**

define $\mathord{\text{hypSum}}$ as $\mathord{\text{hypSpace}}\left(E, p\right).\mathord{\text{sum}}\left(\mathord{\text{V₀}}\right)$.

$$
\mathord{\text{hypSum}} = \mathord{\text{hypSpace}}\left(E, p\right).\mathord{\text{sum}}\left(\mathord{\text{V₀}}\right)
$$

**Lean declaration (line 70)**

```lean
def hypSum := (hypSpace E p).sum V₀
```

## `splittingOfGram`

> The splitting of V whose l, k, i are the three column blocks of a matrix M, when M*JM is the
> Gram matrix of hyperbolic space plus V₀ and ranks agree.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 77)**

```lean
def splittingOfGram (M : Matrix n _ E) (h : Mᴴ * V.J * M = (hypSum p V₀).J)
    (c : card n = card n₀ + 2 * card p) : V.Splitting V₀ p := by
  use M.toCols₁.toCols₂, M.toCols₁.toCols₁, M.toCols₂ <;> ext <;> apply congrFun₂ h
```

## `kAdelic`

> For a splitting of V, the adelic n×p matrix x⁻¹k, x the adelic frame of V: the isotropic
> frame k in standard coordinates.

**Definition**

define $\mathord{\text{kAdelic}}$ as $\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{D.k.map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\mathord{\text{kAdelic}} = \mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{D.k.map}}\left(\mathord{\text{toAdele}}\right)
$$

**Lean declaration (line 85)**

```lean
def kAdelic := V.x⁻¹.1 * D.k.map toAdele
```

## `lAdelic`

> For a splitting of V, the adelic n×p matrix x⁻¹l, x the adelic frame of V: the isotropic
> frame l in standard coordinates.

**Definition**

define $\mathord{\text{lAdelic}}$ as $\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{D.l.map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\mathord{\text{lAdelic}} = \mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{D.l.map}}\left(\mathord{\text{toAdele}}\right)
$$

**Lean declaration (line 89)**

```lean
def lAdelic := V.x⁻¹.1 * D.l.map toAdele
```

## `iAdelic`

> For a splitting of V over V₀, the adelic matrix ι = x⁻¹ i x₀, with x, x₀ the adelic frames:
> the embedding i in standard coordinates.

**Definition**

define $\mathord{\text{iAdelic}}$ as $\mathord{\text{V.ratMap}}\left(\mathord{\text{V₀}}, \mathord{\text{D.i}}\right)$.

$$
\mathord{\text{iAdelic}} = \mathord{\text{V.ratMap}}\left(\mathord{\text{V₀}}, \mathord{\text{D.i}}\right)
$$

**Lean declaration (line 93)**

```lean
def iAdelic := V.ratMap V₀ D.i
```

## `gram_kl`

**Lemma**

$\mathord{\text{D.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.l}}$ equals $1$.

$$
\mathord{\text{D.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.l}} = 1
$$

**Lean declaration (line 99)**

```lean
lemma gram_kl : D.kᴴ * V.J * D.l = 1
```

## `gram_ki`

**Lemma**

$\mathord{\text{D.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.i}}$ equals $0$.

$$
\mathord{\text{D.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.i}} = 0
$$

**Lean declaration (line 101)**

```lean
lemma gram_ki : D.kᴴ * V.J * D.i = 0
```

## `symm`

> The splitting of V obtained from a given one by exchanging the two isotropic frames k and l
> and keeping the embedding i.

**Definition**

define $\mathord{\text{symm}}$ as $\mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{D.gram\_ll}}, \mathord{\text{D.gram\_kk}}, \mathord{\text{D.gram\_kl}}, \mathord{\text{D.gram\_ii}}, \mathord{\text{D.gram\_il}}, \mathord{\text{D.gram\_ik}}, \mathord{\text{D.card\_eq}}\right)$.

$$
\mathord{\text{symm}} = \mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{D.gram\_ll}}, \mathord{\text{D.gram\_kk}}, \mathord{\text{D.gram\_kl}}, \mathord{\text{D.gram\_ii}}, \mathord{\text{D.gram\_il}}, \mathord{\text{D.gram\_ik}}, \mathord{\text{D.card\_eq}}\right)
$$

**Lean declaration (line 105)**

```lean
def symm := mk _ _ _ D.gram_ll D.gram_kk D.gram_kl D.gram_ii D.gram_il D.gram_ik D.card_eq
```

## `gram_li`

**Lemma**

$\mathord{\text{D.lᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.i}}$ equals $0$.

$$
\mathord{\text{D.lᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D.i}} = 0
$$

**Lean declaration (line 107)**

```lean
lemma gram_li : D.lᴴ * V.J * D.i = 0
```

## `kCoord`

> For a splitting, the adelic p×n matrix l*ε (l the adelic frame, ε the standard form), which
> sends la + ιw + kb to b.

**Definition**

define $\mathord{\text{kCoord}}$ as $\mathord{\text{D.lAdelicᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)$.

$$
\mathord{\text{kCoord}} = \mathord{\text{D.lAdelicᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)
$$

**Lean declaration (line 115)**

```lean
def kCoord := D.lAdelicᴴ * stdForm E s
```

## `iCoord`

> For a splitting, the adjoint ε₀ ι* ε of the adelic embedding ι for the standard forms, which
> sends la + ιw + kb to w.

**Definition**

define $\mathord{\text{iCoord}}$ as $\mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right) \cdot \mathord{\text{D.iAdelicᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)$.

$$
\mathord{\text{iCoord}} = \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right) \cdot \mathord{\text{D.iAdelicᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)
$$

**Lean declaration (line 119)**

```lean
def iCoord := stdForm E s₀ * D.iAdelicᴴ * stdForm E s
```

## `lCoord`

> For a splitting, the adelic p×n matrix k*ε (k the adelic frame, ε the standard form), which
> sends la + ιw + kb to a.

**Definition**

define $\mathord{\text{lCoord}}$ as $\mathord{\text{D.kAdelicᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)$.

$$
\mathord{\text{lCoord}} = \mathord{\text{D.kAdelicᴴ}} \cdot \mathord{\text{stdForm}}\left(E, s\right)
$$

**Lean declaration (line 123)**

```lean
def lCoord := D.kAdelicᴴ * stdForm E s
```

## `coord_mul_frame`

> For a splitting, the three coordinate matrices along k, l and V₀ are dual to the adelic
> frames k, l, ι: each times its own frame is the identity, and times either other frame is
> zero.

**Lemma**

($\mathord{\text{D.kCoord}} \cdot \mathord{\text{D.kAdelic}}$ equals $1$ and ($\mathord{\text{D.kCoord}} \cdot \mathord{\text{D.lAdelic}}$ equals $0$ and $\mathord{\text{D.kCoord}} \cdot \mathord{\text{D.iAdelic}}$ equals $0$)) and (($\mathord{\text{D.lCoord}} \cdot \mathord{\text{D.kAdelic}}$ equals $0$ and ($\mathord{\text{D.lCoord}} \cdot \mathord{\text{D.lAdelic}}$ equals $1$ and $\mathord{\text{D.lCoord}} \cdot \mathord{\text{D.iAdelic}}$ equals $0$)) and ($\mathord{\text{D.iCoord}} \cdot \mathord{\text{D.kAdelic}}$ equals $0$ and ($\mathord{\text{D.iCoord}} \cdot \mathord{\text{D.lAdelic}}$ equals $0$ and $\mathord{\text{D.iCoord}} \cdot \mathord{\text{D.iAdelic}}$ equals $1$))).

$$
\left(\mathord{\text{D.kCoord}} \cdot \mathord{\text{D.kAdelic}} = 1 \land \mathord{\text{D.kCoord}} \cdot \mathord{\text{D.lAdelic}} = 0 \land \mathord{\text{D.kCoord}} \cdot \mathord{\text{D.iAdelic}} = 0\right) \land \left(\mathord{\text{D.lCoord}} \cdot \mathord{\text{D.kAdelic}} = 0 \land \mathord{\text{D.lCoord}} \cdot \mathord{\text{D.lAdelic}} = 1 \land \mathord{\text{D.lCoord}} \cdot \mathord{\text{D.iAdelic}} = 0\right) \land \mathord{\text{D.iCoord}} \cdot \mathord{\text{D.kAdelic}} = 0 \land \mathord{\text{D.iCoord}} \cdot \mathord{\text{D.lAdelic}} = 0 \land \mathord{\text{D.iCoord}} \cdot \mathord{\text{D.iAdelic}} = 1
$$

**Lean declaration (line 129)**

```lean
@[simp] lemma coord_mul_frame : (D.kCoord * D.kAdelic = 1 ∧ D.kCoord * D.lAdelic = 0 ∧ D.kCoord *
  D.iAdelic = 0) ∧ (D.lCoord * D.kAdelic = 0 ∧ D.lCoord * D.lAdelic = 1 ∧ D.lCoord * D.iAdelic =
  0) ∧ D.iCoord * D.kAdelic = 0 ∧ D.iCoord * D.lAdelic = 0 ∧ D.iCoord * D.iAdelic = 1
```

## `conjTranspose_coord`

**Lemma**

$\mathord{\text{D.kCoordᴴ}}$ equals $\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.lAdelic}}$ and ($\mathord{\text{D.lCoordᴴ}}$ equals $\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.kAdelic}}$ and $\mathord{\text{D.iCoordᴴ}}$ equals $\mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.iAdelic}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)$).

$$
\mathord{\text{D.kCoordᴴ}} = \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.lAdelic}} \land \mathord{\text{D.lCoordᴴ}} = \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.kAdelic}} \land \mathord{\text{D.iCoordᴴ}} = \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.iAdelic}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)
$$

**Lean declaration (line 136)**

```lean
@[local simp] lemma conjTranspose_coord : D.kCoordᴴ = stdForm E s * D.lAdelic ∧
    D.lCoordᴴ = stdForm E s * D.kAdelic ∧ D.iCoordᴴ =
  stdForm E s * D.iAdelic * stdForm E s₀
```

## `coord_mul_frame_mul`

> For any matrix X, each coordinate matrix (along k, l, V₀) recovers X from its own frame
> times X and kills the other frames times X. Also k*εX, l*εX, ι*εX are the l-coordinate, the
> k-coordinate, and ε₀ times the V₀-coordinate of X.

**Lemma**

For any parameter $m$, (For any parameter of type $\mathord{\text{Matrix}}\left(p, m, \mathord{\text{𝔸}}\left(E\right)\right)$ $X$, $\mathord{\text{D.kCoord}} \cdot \left(\mathord{\text{D.kAdelic}} \cdot X\right)$ equals $X$ and ($\mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{D.kAdelic}} \cdot X\right)$ equals $0$ and ($\mathord{\text{D.lCoord}} \cdot \left(\mathord{\text{D.kAdelic}} \cdot X\right)$ equals $0$ and ($\mathord{\text{D.kCoord}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot X\right)$ equals $0$ and ($\mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot X\right)$ equals $0$ and $\mathord{\text{D.lCoord}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot X\right)$ equals $X$))))) and ((For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{n₀}}, m, \mathord{\text{𝔸}}\left(E\right)\right)$ $X$, $\mathord{\text{D.kCoord}} \cdot \left(\mathord{\text{D.iAdelic}} \cdot X\right)$ equals $0$ and ($\mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{D.iAdelic}} \cdot X\right)$ equals $X$ and $\mathord{\text{D.lCoord}} \cdot \left(\mathord{\text{D.iAdelic}} \cdot X\right)$ equals $0$)) and (For any parameter of type $\mathord{\text{Matrix}}\left(n, m, \mathord{\text{𝔸}}\left(E\right)\right)$ $X$, $\mathord{\text{D.kAdelicᴴ}} \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot X\right)$ equals $\mathord{\text{D.lCoord}} \cdot X$ and ($\mathord{\text{D.lAdelicᴴ}} \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot X\right)$ equals $\mathord{\text{D.kCoord}} \cdot X$ and $\mathord{\text{D.iAdelicᴴ}} \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot X\right)$ equals $\mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right) \cdot \left(\mathord{\text{D.iCoord}} \cdot X\right)$))).

$$
\begin{gathered}
\forall\, m, \\
\left(\forall\, X : \mathord{\text{Matrix}}\left(p, m, \mathord{\text{𝔸}}\left(E\right)\right),\quad \mathord{\text{D.kCoord}} \cdot \left(\mathord{\text{D.kAdelic}} \cdot X\right) = X \land \mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{D.kAdelic}} \cdot X\right) = 0 \land \mathord{\text{D.lCoord}} \cdot \left(\mathord{\text{D.kAdelic}} \cdot X\right) = 0 \land \mathord{\text{D.kCoord}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot X\right) = 0 \land \mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot X\right) = 0 \land \mathord{\text{D.lCoord}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot X\right) = X\right) \land \left(\forall\, X : \mathord{\text{Matrix}}\left(\mathord{\text{n₀}}, m, \mathord{\text{𝔸}}\left(E\right)\right),\quad \mathord{\text{D.kCoord}} \cdot \left(\mathord{\text{D.iAdelic}} \cdot X\right) = 0 \land \mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{D.iAdelic}} \cdot X\right) = X \land \mathord{\text{D.lCoord}} \cdot \left(\mathord{\text{D.iAdelic}} \cdot X\right) = 0\right) \land \left(\forall\, X : \mathord{\text{Matrix}}\left(n, m, \mathord{\text{𝔸}}\left(E\right)\right),\quad \mathord{\text{D.kAdelicᴴ}} \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot X\right) = \mathord{\text{D.lCoord}} \cdot X \land \mathord{\text{D.lAdelicᴴ}} \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot X\right) = \mathord{\text{D.kCoord}} \cdot X \land \mathord{\text{D.iAdelicᴴ}} \cdot \left(\mathord{\text{stdForm}}\left(E, s\right) \cdot X\right) = \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right) \cdot \left(\mathord{\text{D.iCoord}} \cdot X\right)\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
@[simp] lemma coord_mul_frame_mul {m} : (∀ X : Matrix p m (𝔸 E), D.kCoord * (D.kAdelic * X) = X ∧
  D.iCoord * (D.kAdelic * X) = 0 ∧ D.lCoord * (D.kAdelic * X) = 0 ∧ D.kCoord * (D.lAdelic * X) = 0 ∧
  D.iCoord * (D.lAdelic * X) = 0 ∧ D.lCoord * (D.lAdelic * X) = X) ∧ (∀ X : Matrix n₀ m (𝔸 E),
  D.kCoord * (D.iAdelic * X) = 0 ∧ D.iCoord * (D.iAdelic * X) = X ∧ D.lCoord *
  (D.iAdelic * X) = 0) ∧ ∀ X : Matrix n m (𝔸 E), D.kAdelicᴴ * (stdForm E s * X) = D.lCoord * X ∧
  D.lAdelicᴴ * (stdForm E s * X) = D.kCoord * X ∧ D.iAdelicᴴ * (stdForm E s * X) = stdForm E s₀ *
  (D.iCoord * X)
```

## `sum_frame_mul_coord_eq_one`

**Lemma**

$\mathord{\text{D.kAdelic}} \cdot \mathord{\text{D.kCoord}} + \mathord{\text{D.iAdelic}} \cdot \mathord{\text{D.iCoord}} + \mathord{\text{D.lAdelic}} \cdot \mathord{\text{D.lCoord}}$ equals $1$.

$$
\mathord{\text{D.kAdelic}} \cdot \mathord{\text{D.kCoord}} + \mathord{\text{D.iAdelic}} \cdot \mathord{\text{D.iCoord}} + \mathord{\text{D.lAdelic}} \cdot \mathord{\text{D.lCoord}} = 1
$$

**Lean declaration (line 155)**

```lean
lemma sum_frame_mul_coord_eq_one : D.kAdelic * D.kCoord + D.iAdelic * D.iCoord + D.lAdelic *
  D.lCoord = 1
```

## `ActsOnFrame`

> g preserves the span of the isotropic frame k of D and acts on the frame by the matrix c:
> gk = kc in adelic coordinates.

**Definition of the proposition**

For any parameter of type $G\left(E, s\right)$ $g$, parameter of type $\mathord{\text{Matrix}}\left(p, p, \mathord{\text{𝔸}}\left(E\right)\right)$ $c$, $\mathord{\text{g.mat}} \cdot \mathord{\text{D.kAdelic}}$ equals $\mathord{\text{D.kAdelic}} \cdot c$.

$$
\begin{gathered}
\forall\, g : G\left(E, s\right),\; c : \mathord{\text{Matrix}}\left(p, p, \mathord{\text{𝔸}}\left(E\right)\right), \\
\mathord{\text{g.mat}} \cdot \mathord{\text{D.kAdelic}} = \mathord{\text{D.kAdelic}} \cdot c
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
@[simp] abbrev ActsOnFrame (g : G E s) (c : Matrix p p (𝔸 E)) := g.mat * D.kAdelic = D.kAdelic * c
```

## `lCoord_mul_mat`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(p, \mathord{\text{\_}}\right)$ $a$, parameter of type $\mathord{\text{D.ActsOnFrame}}\left(g, \mathord{\text{a.1}}\right)$ $\mathord{\text{hk}}$, $\mathord{\text{D.lCoord}} \cdot \mathord{\text{g.mat}}$ equals $a^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{D.lCoord}}$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{GL}}\left(p, \mathord{\text{\_}}\right),\; \mathord{\text{hk}} : \mathord{\text{D.ActsOnFrame}}\left(g, \mathord{\text{a.1}}\right), \\
\mathord{\text{D.lCoord}} \cdot \mathord{\text{g.mat}} = a^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{D.lCoord}}
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma lCoord_mul_mat {a : GL p _} (hk : D.ActsOnFrame g a.1) : D.lCoord * g.mat =
  a⁻¹.1ᴴ * D.lCoord
```

## `ActsOnFrame.isUnit`

**Lemma**

For any parameter of type $\mathord{\text{D.ActsOnFrame}}\left(g, a\right)$ $\mathord{\text{hk}}$, $\mathord{\text{IsUnit}}\left(a\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : \mathord{\text{D.ActsOnFrame}}\left(g, a\right), \\
\mathord{\text{IsUnit}}\left(a\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma ActsOnFrame.isUnit (hk : D.ActsOnFrame g a) : IsUnit a
```

## `levi`

> The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element with k ↦ km, ι ↦ ιg₀,
> l ↦ l m*⁻¹.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 173)**

```lean
@[local simp] def levi : GL p (𝔸 E) × G E s₀ →* G E s := .mk' (fun x ↦
  ofMat (D.kAdelic * x.1.1 * D.kCoord + D.iAdelic * x.2.mat * D.iCoord + D.lAdelic * x.1⁻¹.1ᴴ *
  D.lCoord) (by simp [← Matrix.mul_assoc]; simp [↓mat_preserves_stdForm,
  eq_sub_of_add_eq' D.sum_frame_mul_coord_eq_one])) fun _ _ ↦ ext_mat (by simp)
```

## `levi_mul_lAdelic`

**Lemma**

For any parameter $a$, $g$, $\mathord{\text{D.levi}}\left(\left(a, g\right)\right).\mathord{\text{mat}} \cdot \mathord{\text{D.lAdelic}}$ equals $\mathord{\text{D.lAdelic}} \cdot a^{-1}.1\left(\mathord{\text{ᴴ}}\right)$.

$$
\begin{gathered}
\forall\, a, g, \\
\mathord{\text{D.levi}}\left(\left(a, g\right)\right).\mathord{\text{mat}} \cdot \mathord{\text{D.lAdelic}} = \mathord{\text{D.lAdelic}} \cdot a^{-1}.1\left(\mathord{\text{ᴴ}}\right)
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma levi_mul_lAdelic a g : (D.levi (a, g)).mat * D.lAdelic = D.lAdelic * a⁻¹.1ᴴ
```

## `levi_mul_iAdelic`

**Lemma**

For any parameter $a$, $g$, $\mathord{\text{D.levi}}\left(\left(a, g\right)\right).\mathord{\text{mat}} \cdot \mathord{\text{D.iAdelic}}$ equals $\mathord{\text{D.iAdelic}} \cdot \mathord{\text{g.mat}}$.

$$
\begin{gathered}
\forall\, a, g, \\
\mathord{\text{D.levi}}\left(\left(a, g\right)\right).\mathord{\text{mat}} \cdot \mathord{\text{D.iAdelic}} = \mathord{\text{D.iAdelic}} \cdot \mathord{\text{g.mat}}
\end{gathered}
$$

**Lean declaration (line 184)**

```lean
lemma levi_mul_iAdelic a g : (D.levi (a, g)).mat * D.iAdelic = D.iAdelic * g.mat
```

## `levi_mul_kAdelic`

> The Levi element of a splitting attached to a in GL_p(𝔸) and g in the group of V₀ sends the
> adelic isotropic frame k to ka.

**Lemma**

For any parameter $a$, $g$, $\mathord{\text{D.ActsOnFrame}}\left(\mathord{\text{D.levi}}\left(\left(a, g\right)\right), \mathord{\text{a.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, a, g, \\
\mathord{\text{D.ActsOnFrame}}\left(\mathord{\text{D.levi}}\left(\left(a, g\right)\right), \mathord{\text{a.1}}\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma levi_mul_kAdelic a g : D.ActsOnFrame (D.levi (a, g)) a.1
```

## `comp`

> From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the splitting of V over V₁
> with frames (k, ik'), (l, il') and embedding ii'.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 194)**

```lean
def comp [Fintype q] (D' : V₀.Splitting V₁ q) : V.Splitting V₁ (p ⊕ q) := by
  use D.k.fromCols (D.i * D'.k), D.l.fromCols (D.i * D'.l), D.i * D'.i <;>
  simp +arith [D.card_eq, D'.card_eq, ← Matrix.mul_assoc] <;> simp
```

## `gram_eq_hypSum`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 198)**

```lean
lemma gram_eq_hypSum : let M := (D.l.fromCols D.k).fromCols D.i; Mᴴ * V.J * M =
    (hypSum p V₀).J := by aesop
```

## `radicalElt`

> For adelic c (n₀×p) and hermitian b (p×p), the element of G with k ↦ k, ι ↦ ι + kc*ε₀, l ↦ l
> − ιc − k(ȷ⁻¹b + ½c*ε₀c).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 203)**

```lean
@[local simp] def radicalElt : G E s :=
  ofMat (1 - D.iAdelic * c * D.lCoord + D.kAdelic * (cᴴ * stdForm E s₀) * D.iCoord - D.kAdelic *
  toAdele (2⁻¹ : E) • (toAdele (j⁻¹ : E) • (b + bᴴ) + cᴴ * stdForm E s₀ * c) * D.lCoord) (by
  simp [↓coord_mul_frame_mul, iCoord, lCoord]; match_scalars <;> grind)
```

## `continuous_radicalElt`

**Lemma**

$\mathord{\text{Continuous}}\left(q : \mathord{\text{\_}} \times \mathord{\text{\_}} \mapsto \mathord{\text{D.radicalElt}}\left(\mathord{\text{q.1}}, \mathord{\text{q.2}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(q : \mathord{\text{\_}} \times \mathord{\text{\_}} \mapsto \mathord{\text{D.radicalElt}}\left(\mathord{\text{q.1}}, \mathord{\text{q.2}}\right)\right)
$$

**Lean declaration (line 208)**

```lean
@[fun_prop] lemma continuous_radicalElt : Continuous fun q : _ × _ ↦ D.radicalElt q.1 q.2
```

## `radicalElt_mul_kAdelic`

> The radical element n(c, b) of a splitting, for c an adelic n₀×p matrix and b a hermitian
> adelic p×p matrix, fixes the adelic isotropic frame k.

**Lemma**

$\mathord{\text{D.ActsOnFrame}}\left(\mathord{\text{D.radicalElt}}\left(c, b\right), 1\right)$ holds.

$$
\mathord{\text{D.ActsOnFrame}}\left(\mathord{\text{D.radicalElt}}\left(c, b\right), 1\right)
$$

**Lean declaration (line 213)**

```lean
lemma radicalElt_mul_kAdelic : D.ActsOnFrame (D.radicalElt c b) 1
```

## `radicalElt_mul_iAdelic`

> The radical element n(c, b) of a splitting sends the adelic embedding ι of V₀ to ι + k c*
> ε₀, where ε₀ is the standard form for the signs of V₀.

**Lemma**

$\mathord{\text{D.radicalElt}}\left(c, b\right).\mathord{\text{mat}} \cdot \mathord{\text{D.iAdelic}}$ equals $\mathord{\text{D.iAdelic}} + \mathord{\text{D.kAdelic}} \cdot \left(\mathord{\text{cᴴ}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)\right)$.

$$
\mathord{\text{D.radicalElt}}\left(c, b\right).\mathord{\text{mat}} \cdot \mathord{\text{D.iAdelic}} = \mathord{\text{D.iAdelic}} + \mathord{\text{D.kAdelic}} \cdot \left(\mathord{\text{cᴴ}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)\right)
$$

**Lean declaration (line 217)**

```lean
lemma radicalElt_mul_iAdelic : (D.radicalElt c b).mat * D.iAdelic =
  D.iAdelic + D.kAdelic * (cᴴ * stdForm E s₀)
```

## `radicalElt_mul`

**Lemma**

For any parameter $c'$, $b'$, $\mathord{\text{D.radicalElt}}\left(c, b\right) \cdot \mathord{\text{D.radicalElt}}\left(c', b'\right)$ equals $\mathord{\text{D.radicalElt}}\left(c + c', b + \mathord{\text{toAdele}}\left(\left(j : E\right)\right) \cdot \mathord{\text{cᴴ}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right) \cdot c' + b'\right)$.

$$
\begin{gathered}
\forall\, c', b', \\
\mathord{\text{D.radicalElt}}\left(c, b\right) \cdot \mathord{\text{D.radicalElt}}\left(c', b'\right) = \mathord{\text{D.radicalElt}}\left(c + c', b + \mathord{\text{toAdele}}\left(\left(j : E\right)\right) \cdot \mathord{\text{cᴴ}} \cdot \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right) \cdot c' + b'\right)
\end{gathered}
$$

**Lean declaration (line 220)**

```lean
@[local simp↓] lemma radicalElt_mul c' b' : D.radicalElt c b * D.radicalElt c' b' =
  D.radicalElt (c + c') (b + toAdele (j : E) • cᴴ *
  stdForm E s₀ * c' + b')
```

## `radicalElt_inv`

**Lemma**

$\mathord{\text{D.radicalElt}}\left(c, b\right)^{-1}$ equals $\mathord{\text{D.radicalElt}}\left(-c, -b\right)$.

$$
\mathord{\text{D.radicalElt}}\left(c, b\right)^{-1} = \mathord{\text{D.radicalElt}}\left(-c, -b\right)
$$

**Lean declaration (line 224)**

```lean
lemma radicalElt_inv : (D.radicalElt c b)⁻¹ = D.radicalElt (-c) (-b)
```

## `levi_conj_radicalElt`

**Lemma**

For any parameter $a$, $g$, $\mathord{\text{D.levi}}\left(\left(a, g\right)\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b\right)$ equals $\mathord{\text{D.radicalElt}}\left(\mathord{\text{g.mat}} \cdot c \cdot \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right), \mathord{\text{a.1}} \cdot b \cdot \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right)\right) \cdot \mathord{\text{D.levi}}\left(\left(a, g\right)\right)$.

$$
\begin{gathered}
\forall\, a, g, \\
\mathord{\text{D.levi}}\left(\left(a, g\right)\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b\right) = \mathord{\text{D.radicalElt}}\left(\mathord{\text{g.mat}} \cdot c \cdot \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right), \mathord{\text{a.1}} \cdot b \cdot \mathord{\text{a.1}}\left(\mathord{\text{ᴴ}}\right)\right) \cdot \mathord{\text{D.levi}}\left(\left(a, g\right)\right)
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
lemma levi_conj_radicalElt a g : D.levi (a, g) * D.radicalElt c b = D.radicalElt (g.mat * c * a.1ᴴ)
  (a.1 * b * a.1ᴴ) * D.levi (a, g)
```

## `exists_levi_mul_radicalElt_eq`

**Lemma**

There exists parameter $a$, $b'$ such that $\mathord{\text{D.levi}}\left(\left(a, 1\right)\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b'\right)$ equals $\mathord{\text{D.radicalElt}}\left(c, b'\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b\right) \cdot \mathord{\text{D.levi}}\left(\left(a, 1\right)\right)$.

$$
\exists\, a, b',\quad \mathord{\text{D.levi}}\left(\left(a, 1\right)\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b'\right) = \mathord{\text{D.radicalElt}}\left(c, b'\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b\right) \cdot \mathord{\text{D.levi}}\left(\left(a, 1\right)\right)
$$

**Lean declaration (line 230)**

```lean
lemma exists_levi_mul_radicalElt_eq : ∃ a b', D.levi (a, 1) * D.radicalElt c b' =
  D.radicalElt c b' * D.radicalElt c b * D.levi (a, 1)
```

## `radicalElt_zero_mul`

**Lemma**

For any parameter $b'$, $\mathord{\text{D.radicalElt}}\left(0, b\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b'\right)$ equals $\mathord{\text{D.radicalElt}}\left(c, b + b'\right)$.

$$
\begin{gathered}
\forall\, b', \\
\mathord{\text{D.radicalElt}}\left(0, b\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b'\right) = \mathord{\text{D.radicalElt}}\left(c, b + b'\right)
\end{gathered}
$$

**Lean declaration (line 235)**

```lean
lemma radicalElt_zero_mul b' : D.radicalElt 0 b * D.radicalElt c b' =
  D.radicalElt c (b + b')
```

## `exists_eq_radicalElt_mul_levi`

> If g in G satisfies gk = ka for some adelic p×p matrix a, then g is a unipotent element
> `Space.Splitting.radicalElt` times an element of the Levi subgroup `Space.Splitting.levi`.

**Lemma**

For any parameter of type $\mathord{\text{D.ActsOnFrame}}\left(g, a\right)$ $\mathord{\text{hk}}$, There exists parameter $c$, $b$, $t$, $\mathord{\text{g₀}}$ such that $g$ equals $\mathord{\text{D.radicalElt}}\left(c, b\right) \cdot \mathord{\text{D.levi}}\left(\left(t, \mathord{\text{g₀}}\right)\right)$ and ($\mathord{\text{t.1}}$ equals $a$ and $\mathord{\text{g₀.mat}}$ equals $\mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{g.mat}} \cdot \mathord{\text{D.iAdelic}}\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : \mathord{\text{D.ActsOnFrame}}\left(g, a\right), \\
\exists\, c, b, t, \mathord{\text{g₀}},\quad g = \mathord{\text{D.radicalElt}}\left(c, b\right) \cdot \mathord{\text{D.levi}}\left(\left(t, \mathord{\text{g₀}}\right)\right) \land \mathord{\text{t.1}} = a \land \mathord{\text{g₀.mat}} = \mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{g.mat}} \cdot \mathord{\text{D.iAdelic}}\right)
\end{gathered}
$$

**Lean declaration (line 240)**

```lean
lemma exists_eq_radicalElt_mul_levi (hk : D.ActsOnFrame g a) : ∃ c b t g₀,
    g = D.radicalElt c b * D.levi (t, g₀) ∧ t.1 = a ∧ g₀.mat = D.iCoord * (g.mat * D.iAdelic)
```

## `IsMixedLaw`

> The law of a mixed Schrödinger model for maps T(x): 𝒮(V) → 𝒮(V₀), x in 𝔸^p: T(x)ϱ(la + ιw +
> kb) = ψ(½ȷ b*(2x + a)) ϱ(w) T(x + a).

**Definition of the proposition**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(\mathord{\text{V₀}}\right)$ $T$, For any parameter $x$, $y$, $f$, $T\left(x, \mathord{\text{V.ϱ}}\left(y, f\right)\right)$ equals $\mathord{\text{adelicHeis}}\left(E, 1\right).\beta\left(x + \left(x + \mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right)\right), \mathord{\text{D.kCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right)\right) \cdot \mathord{\text{V₀.ϱ}}\left(\mathord{\text{D.iCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), T\left(x + \mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, T : \mathord{\text{\_}} \to \mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(\mathord{\text{V₀}}\right), \\
\forall\, x, y, f, \\
T\left(x, \mathord{\text{V.ϱ}}\left(y, f\right)\right) = \mathord{\text{adelicHeis}}\left(E, 1\right).\beta\left(x + \left(x + \mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right)\right), \mathord{\text{D.kCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right)\right) \cdot \mathord{\text{V₀.ϱ}}\left(\mathord{\text{D.iCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), T\left(x + \mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 253)**

```lean
abbrev IsMixedLaw (T : _ → 𝒮 V →L[ℂ] 𝒮 V₀) := ∀ x y f, T x (V.ϱ y f) = (adelicHeis E 1).β
  (x + (x + D.lCoord *ᵥ y)) (D.kCoord *ᵥ y) • V₀.ϱ (D.iCoord *ᵥ y) (T (x + D.lCoord *ᵥ y) f)
```

## `frameAt`

> For g in G and t in GL_p(𝔸), the adelic matrix g⁻¹(l t*⁻¹, kt, ι) with three column blocks.

**Definition**

define $\mathord{\text{frameAt}}$ as $g^{-1}.\mathord{\text{mat}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot t^{-1}.1\left(\mathord{\text{ᴴ}}\right)\right).\mathord{\text{fromCols}}\left(\mathord{\text{D.kAdelic}} \cdot \mathord{\text{t.1}}\right).\mathord{\text{fromCols}}\left(\mathord{\text{D.iAdelic}}\right)$.

$$
\mathord{\text{frameAt}} = g^{-1}.\mathord{\text{mat}} \cdot \left(\mathord{\text{D.lAdelic}} \cdot t^{-1}.1\left(\mathord{\text{ᴴ}}\right)\right).\mathord{\text{fromCols}}\left(\mathord{\text{D.kAdelic}} \cdot \mathord{\text{t.1}}\right).\mathord{\text{fromCols}}\left(\mathord{\text{D.iAdelic}}\right)
$$

**Lean declaration (line 259)**

```lean
def frameAt := g⁻¹.mat * ((D.lAdelic * t⁻¹.1ᴴ).fromCols (D.kAdelic * t.1)).fromCols D.iAdelic
```

## `gram_frameAt`

**Lemma**

$\mathord{\text{D.frameAt}}\left(g, t, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.frameAt}}\left(g, t\right)$ equals $\mathord{\text{fromBlocks}}\left(\mathord{\text{fromBlocks}}\left(0, 1, 1, 0\right), 0, 0, \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)\right)$.

$$
\mathord{\text{D.frameAt}}\left(g, t, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{stdForm}}\left(E, s\right) \cdot \mathord{\text{D.frameAt}}\left(g, t\right) = \mathord{\text{fromBlocks}}\left(\mathord{\text{fromBlocks}}\left(0, 1, 1, 0\right), 0, 0, \mathord{\text{stdForm}}\left(E, \mathord{\text{s₀}}\right)\right)
$$

**Lean declaration (line 262)**

```lean
lemma gram_frameAt : (D.frameAt g t)ᴴ * stdForm E s * D.frameAt g t =
  fromBlocks (fromBlocks 0 1 1 0) 0 0 (stdForm E s₀)
```

## `IsAdapted`

> g in G is adapted to t in GL_p(𝔸): the matrix g⁻¹(l t*⁻¹, kt, ι) has orthonormal columns at
> every infinite place and integral finite entries.

**Definition**

define $\mathord{\text{IsAdapted}}$ as $\mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{D.frameAt}}\left(g, t\right)\right)$.

$$
\mathord{\text{IsAdapted}} = \mathord{\text{IsOrthoIntegral}}\left(\mathord{\text{D.frameAt}}\left(g, t\right)\right)
$$

**Lean declaration (line 267)**

```lean
def IsAdapted := IsOrthoIntegral (D.frameAt g t)
```

## `exists_isAdapted_and_frame_eq`

> For a splitting of V with adelic frames l, k, ι and t in GL_p(𝔸), some g in G adapted to t
> equals (l t*⁻¹, kt, ι)(x ⊕ 1) after a sign-matching reordering of its columns, x the point
> of `hypSpace`.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 272)**

```lean
lemma exists_isAdapted_and_frame_eq : ∃ g, D.IsAdapted g t ∧ ∃ e : _ ≃ n, s ∘ e = hypSigns p ⊕ᵥ s₀ ∧
  D.frameAt 1 t * fromBlocks (o := n₀) (hypSpace E p).x.1 0 0 1 = g.mat.submatrix id e :=
  let m := D.frameAt 1 t * (hypSpace E p).x.1.fromBlocks (o := n₀) 0 0 1
  have h : mᴴ * stdForm E s * m = stdForm E (hypSigns p ⊕ᵥ s₀) := by
    simp [m, ↓gram_mul, ↓gram_frameAt, ← stdForm_sum, ← (hypSpace ..).3]
  have e := equivOfCardEq (by simp +arith [D.card_eq])
  let M := m.map (evalInf Classical.ofNonempty)
  have H : Mᴴ * signMatrix s * M = signMatrix (hypSigns p ⊕ᵥ s₀) := by
    simpa [stdForm] using! congr(($h).map
             (evalInf Classical.ofNonempty))
  (sylvester_law_of_inertia (s := s) (t := (hypSigns p ⊕ᵥ s₀) ∘ e) (h := M.submatrix id e)
    (Matrix.ext fun i j ↦ (congrFun₂ H (e i) (e j)).trans (by
    simp [signMatrix, diagonal]))).elim fun τ _ ↦ let f := e.symm.trans τ
    let g := ofMat (m.reindex 1 f) (congr(($h).reindex f f).trans (by simp [stdForm]; grind))
    have h := by aesop
    ⟨g, .of_eq_submatrix_mul .one f (isOrthoIntegral_hypSpace.2.block_diag .one)
      (g.toUnitary.1.inv_mul ▸ .trans (by simp [frameAt]) congr(g⁻¹.mat * $(h.2) * _)), f, h⟩
```

## `levi_mem_Γ`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 293)**

```lean
lemma levi_mem_Γ a {g₀} : g₀ ∈ V₀.Γ → D.levi (.map toAdele a, g₀) ∈ V.Γ
  | ⟨_, h⟩ => h ▸ by simp [-coe_units_inv, mat_ratEmbed, ← map_inv, ← Matrix.mul_assoc]
                     simp [↓ ← map_J_inv, ← Matrix.map_mul, ← map_add, ← V.gram_point]
```

## `radicalElt_mem_Gamma`

> The unipotent element `Space.Splitting.radicalElt` with parameters x₀⁻¹c and b, for c a matrix
> over E, x₀ the adelic frame of V₀ and b a rational hermitian matrix, lies in the rational group Γ
> of V.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 301)**

```lean
lemma radicalElt_mem_Gamma (c : Matrix n₀ p E) {b} : b ∈ ratMatrices E p p →
  D.radicalElt (V₀.x⁻¹.1 * c.map toAdele) b ∈ V.Γ
  | ⟨_, h⟩ => by simp [← h, ↓ ← map_J]
                 simp [← Matrix.map_mul, ← map_add, ← map_sub, ← map_mul, coe_units_inv,
                   ← Matrix.map_one toAdele, ← V₀.gram_point]
```

## `kAdelic_mulVec_mem_ratVectors`

**Lemma**

For any parameter $b$, if $b$ belongs to $\mathord{\text{\_root\_.ratVectors}}\left(E, p\right)$, then $\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(b\right)$ belongs to $\mathord{\text{V.ratVectors}}$.

$$
\begin{gathered}
\forall\, b, \\
b \in \mathord{\text{\_root\_.ratVectors}}\left(E, p\right)\;\Longrightarrow \\
\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(b\right) \in \mathord{\text{V.ratVectors}}
\end{gathered}
$$

**Lean declaration (line 308)**

```lean
lemma kAdelic_mulVec_mem_ratVectors {b} : b ∈ _root_.ratVectors E p →
  D.kAdelic *ᵥ b ∈ V.ratVectors
```

## `realMatrix`

> The archimedean part of an adelic matrix A as one complex matrix, block diagonal over the
> infinite places, whose block at τ is the τ-component of A.

**Definition**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, type $n$, $p$, parameter of type $\mathord{\text{Matrix}}\left(n, p, \mathord{\text{𝔸}}\left(E\right)\right)$ $A$, define $\mathord{\text{realMatrix}}\left(E, n, p, A\right)$ as $\left(\mathord{\text{blockDiagonal}}\left(\left(\mathord{\text{A.map}} \mathbin{<\!|} \mathord{\text{evalInf}}\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{swap}}, \mathord{\text{swap}}\right)$.

$$
\mathord{\text{realMatrix}}\left(E, n, p, A\right) = \left(\mathord{\text{blockDiagonal}}\left(\left(\mathord{\text{A.map}} \mathbin{<\!|} \mathord{\text{evalInf}}\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{swap}}, \mathord{\text{swap}}\right)
$$

**Lean declaration (line 328)**

```lean
def realMatrix {E : Type _} [Field E] [NumberField E] {n p : Type _} (A : Matrix n p (𝔸 E)) :=
  (blockDiagonal (A.map <| evalInf ·)).submatrix swap swap
```

## `realVec_realCoordSum`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 331)**

```lean
lemma realVec_realCoordSum x : realVec ((realCoordSum (realSigns_comp_split (E :=
  E) (@signs_comp_refl _ (s ⊕ᵥ s₀)))).equiv x) = realVec x.1 ⊕ᵥ realVec x.2 := by bound
```

## `realVec_realMatrix_mulVec`

**Lemma**

For any parameter $y$, $\mathord{\text{realVec}}\left(\mathord{\text{realMatrix}}\left(A\right) \cdot \mathord{\text{ᵥ}}\left(y\right)\right)$ equals $A \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{realVec}}, y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{realVec}}\left(\mathord{\text{realMatrix}}\left(A\right) \cdot \mathord{\text{ᵥ}}\left(y\right)\right) = A \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{realVec}}, y\right)
\end{gathered}
$$

**Lean declaration (line 338)**

```lean
lemma realVec_realMatrix_mulVec y : realVec (realMatrix A *ᵥ y) = A *ᵥ realVec y
```

## `realMatrix_orthonormal`

**Lemma**

For any parameter of type $\mathord{\text{IsOrthoIntegral}}\left(A\right)$ $h$, $\mathord{\text{realMatrix}}\left(A, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{realMatrix}}\left(A\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsOrthoIntegral}}\left(A\right), \\
\mathord{\text{realMatrix}}\left(A, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{realMatrix}}\left(A\right) = 1
\end{gathered}
$$

**Lean declaration (line 342)**

```lean
lemma realMatrix_orthonormal (h : IsOrthoIntegral A) : (realMatrix A)ᴴ * realMatrix A = 1
```

## `beta_eq_coords`

> For a splitting of V over V₀, write y = la + ιw + kb and y' = la' + ιw' + kb'. Then β(y,y')
> = ψ(½ȷ(a'*b + b'*a)) β₀(w,w'), with β₀ the bicharacter for the signs of V₀.

**Lemma**

For any parameter $y$, $y'$, $\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(y, y'\right)$ equals $\mathord{\text{adelicHeis}}\left(E, 1\right).\beta\left(\mathord{\text{D.kCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y'\right)\right) \cdot \mathord{\text{adelicHeis}}\left(E, 1\right).\beta\left(\mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{D.kCoord}} \cdot \mathord{\text{ᵥ}}\left(y'\right)\right) \cdot \mathord{\text{adelicHeis}}\left(E, \mathord{\text{s₀}}\right).\beta\left(\mathord{\text{D.iCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{D.iCoord}} \cdot \mathord{\text{ᵥ}}\left(y'\right)\right)$.

$$
\begin{gathered}
\forall\, y, y', \\
\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(y, y'\right) = \mathord{\text{adelicHeis}}\left(E, 1\right).\beta\left(\mathord{\text{D.kCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y'\right)\right) \cdot \mathord{\text{adelicHeis}}\left(E, 1\right).\beta\left(\mathord{\text{D.lCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{D.kCoord}} \cdot \mathord{\text{ᵥ}}\left(y'\right)\right) \cdot \mathord{\text{adelicHeis}}\left(E, \mathord{\text{s₀}}\right).\beta\left(\mathord{\text{D.iCoord}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{D.iCoord}} \cdot \mathord{\text{ᵥ}}\left(y'\right)\right)
\end{gathered}
$$

**Lean declaration (line 347)**

```lean
lemma beta_eq_coords y y' : (adelicHeis E s).β y y' =
  (adelicHeis E 1).β (D.kCoord *ᵥ y) (D.lCoord *ᵥ y') * (adelicHeis E 1).β (D.lCoord *ᵥ y)
  (D.kCoord *ᵥ y') * (adelicHeis E s₀).β (D.iCoord *ᵥ y) (D.iCoord *ᵥ y')
```

## `isMixedLaw_comp_rho`

**Lemma**

assuming For any parameter $b$, $f$, $L\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(b\right), f\right)\right)$ equals $L\left(f\right)$ (denoted by $\mathord{\text{hk}}$) and For any parameter $w$, $f$, $L\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(w\right), f\right)\right)$ equals $\mathord{\text{V₀.ϱ}}\left(w, L\left(f\right)\right)$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{D.IsMixedLaw}}\left(x \mapsto L \circ L\left(\mathord{\text{V.ϱ}}, \mathord{\text{D.lAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : \forall\, b, f,\quad L\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(b\right), f\right)\right) = L\left(f\right),\; \mathord{\text{hi}} : \forall\, w, f,\quad L\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(w\right), f\right)\right) = \mathord{\text{V₀.ϱ}}\left(w, L\left(f\right)\right), \\
\mathord{\text{D.IsMixedLaw}}\left(x \mapsto L \circ L\left(\mathord{\text{V.ϱ}}, \mathord{\text{D.lAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 353)**

```lean
lemma isMixedLaw_comp_rho (hk : ∀ b f, L (V.ϱ (D.kAdelic *ᵥ b) f) = L f) (hi : ∀ w f,
  L (V.ϱ (D.iAdelic *ᵥ w) f) =
  V₀.ϱ w (L f)) : D.IsMixedLaw fun x ↦ L ∘L V.ϱ (D.lAdelic *ᵥ x)
```

## `IsAdapted.omega_projReal_of_isMixedLaw`

> Let g be adapted to t, T obey `Space.Splitting.IsMixedLaw`, and u = ω(g)P^∞f, P^∞ the real
> vacuum projection. For a real vector x = `realVec` a with Fock coordinates a, T(t*⁻¹x)u =
> exp(−|a|²)·P^∞T(0)u.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 364)**

```lean
lemma IsAdapted.omega_projReal_of_isMixedLaw a f : T (t.1⁻¹ᴴ *ᵥ realVec a) (V.ω g (V.projReal f)) =
    exp (-(star a ⬝ᵥ a)) • V₀.projReal (T 0 (V.ω g (V.projReal f))) := by
  have r := realMatrix_orthonormal _ h
  have o y : realVac (realMatrix (D.frameAt g t) *ᵥ y) =
    realVac y := by simp [realVac, star_mulVec_dotProduct, r]
  have k := (measurePreserving_equiv (realHeis 1) (realHeis 1) (φ :=
    {toLin'OfInv r (by simp +arith [D.card_eq, r, mul_eq_one_comm_of_card_eq]) with}) o).comp
    (realCoordSum (realSigns_comp_split (@signs_comp_refl _ (1 ⊕ᵥ s₀)))).measurePreserving_equiv
  have γ y := And.intro ((integral_add_right_eq_self _ y).trans (integral_gauss (A := scalar _ 2⁻¹)
    (by simp [IsAccretive, add_pos]) (y + y))) ((adelicSum E (n := p) 1).2 (y, 0) ⟨·, 0⟩)
  simp [realHeis, signMatrix, adelicHeis] at γ
  let N x := T (t.1⁻¹ᴴ *ᵥ realVec x) ∘L V.ω g
  have i x (M : _ →L[ℂ] 𝒮 V₀) : M (N x (V.projReal f)) = (-star x ⬝ᵥ x).exp • ∫ a,
    (realVac a ^ 2 * 2 ^ .card (InfinitePlace E × p)) • M (V₀.projReal (N a f)) ∂realMeasure _ := by
    erw [← integral_add_left_eq_self _ x, ← integral_smul, map_integrated_eq_integral _ (M ∘L _),
      ← (k.fubini ?i).2, ← ((realCoordSum (realSigns_comp_split (@signs_comp_refl _
      (hypSigns p)))).measurePreserving_equiv.fubini (k.fubini ?i).1.integral_prod_left).2]
    congr! with a; simp [o, toLin'OfInv, OrthogonalSum.vac_equiv]; simp [*, N,
      realVec_realMatrix_mulVec, frameAt, ← g.mat.mul_assoc, adelicHeis,
      ← G.mat_mul, star_mulVec_dotProduct, ← conjTranspose_mul, mul_add]
    simp_rw [smul_comm (_ * realVac _), mul_smul, integral_smul, projReal, integrated,
      map_integrated_eq_integral, smul_smul, integral_smul_const]
    convert congr((_ * (_ * $((γ (x + x + a)).1))) • _) <;>
      simp [realVac, sq, ← exp_add, ← integral_const_mul]; clear * -; grind
    exact vacVector.2.1.smul_bdd _ (by fun_prop) (by grw [(M ∘L _).le_opNorm]; aesop)
  erw [i a 1]; simpa [realVac, N] using (i 0 V₀.projReal).symm

seal adelicHeis in
```

## `IsAdapted.exists_real_zeroTerm`

> If g is adapted to t and T obeys `Space.Splitting.IsMixedLaw`, some bounded linear L between the
> Fock spaces of V and V₀ has T(0)ω(g)(v ⊗ f) = Lv ⊗ T(0)ω(g)P^∞f for all v, f, P^∞ the real
> vacuum projection.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}}$ $L$ such that For any parameter $v$, $f$, $T\left(0, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.integrated}}\left(v, f\right)\right)\right)$ equals $\mathord{\text{V₀.integrated}}\left(L\left(v\right), T\left(0, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projReal}}\left(f\right)\right)\right)\right)$.

$$
\exists\, L : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}},\quad \forall\, v, f,\quad T\left(0, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.integrated}}\left(v, f\right)\right)\right) = \mathord{\text{V₀.integrated}}\left(L\left(v\right), T\left(0, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projReal}}\left(f\right)\right)\right)\right)
$$

**Lean declaration (line 395)**

```lean
lemma IsAdapted.exists_real_zeroTerm : ∃ L : _ →L[ℂ] _, ∀ v f,
    T 0 (V.ω g (V.integrated v f)) = V₀.integrated (L v) (T 0 (V.ω g (V.projReal f)))
```

## `finFrameVector`

> The finite adelic vector g⁻¹(l t*⁻¹a + ιw + ktb), formed with the finite parts of the
> matrices g⁻¹l t*⁻¹, g⁻¹ι and g⁻¹kt.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 421)**

```lean
def finFrameVector := (D.frameAt g t).map snd *ᵥ (a ⊕ᵥ b ⊕ᵥ w)
```

## `sliceDatum`

> The function Ψ_x(y) = ∫ ψ_f(ȷαᾱ x*b_S) Ψ(g⁻¹(l t*⁻¹x + ιy + ktb)) db, over finite adelic b
> integral off S, b_S its S-part, Ô^p of mass one.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 425)**

```lean
def sliceDatum x y := ∫ b in integralBox p Sᶜ,
  psi₀ E (star x ⬝ᵥ idem S • b) * Ψ (D.finFrameVector g t x y b) ∂latticeMeasure ..
```

## `smul_finFrameVector`

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(E\right)$ $c$, $c \cdot \mathord{\text{D.finFrameVector}}\left(g, t, a, w, b\right)$ equals $\mathord{\text{D.finFrameVector}}\left(g, t, c \cdot a, c \cdot w, c \cdot b\right)$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{𝔸f}}\left(E\right), \\
c \cdot \mathord{\text{D.finFrameVector}}\left(g, t, a, w, b\right) = \mathord{\text{D.finFrameVector}}\left(g, t, c \cdot a, c \cdot w, c \cdot b\right)
\end{gathered}
$$

**Lean declaration (line 437)**

```lean
@[local simp] lemma smul_finFrameVector (c : 𝔸f E) : c • D.finFrameVector g t a w b =
  D.finFrameVector g t (c • a) (c • w) (c • b)
```

## `adjoint_mulVec_finFrameVector`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 441)**

```lean
lemma adjoint_mulVec_finFrameVector : ((D.frameAt g t).map snd)ᴴ *ᵥ D.finFrameVector g t a w b = b
  ⊕ᵥ a ⊕ᵥ w := by simpa [finFrameVector, stdForm, fromBlocks_mulVec, ↓Matrix.map_mul, -frameAt]
  using! congr(.map $(D.gram_frameAt ..) (snd _ _) *ᵥ _)
```

## `exists_eq_finFrameVector`

**Lemma**

For any parameter $y$, There exists parameter $a$, $w$, $b$ such that $y$ equals $\mathord{\text{D.finFrameVector}}\left(g, t, a, w, b\right)$.

$$
\begin{gathered}
\forall\, y, \\
\exists\, a, w, b,\quad y = \mathord{\text{D.finFrameVector}}\left(g, t, a, w, b\right)
\end{gathered}
$$

**Lean declaration (line 446)**

```lean
lemma exists_eq_finFrameVector y : ∃ a w b, y =
  D.finFrameVector g t a w b
```

## `star_dot_finFrameVector`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 452)**

```lean
@[local simp] lemma star_dot_finFrameVector a' w' b' :
  star (D.finFrameVector g t a w b) ⬝ᵥ D.finFrameVector g t a' w' b' = star a ⬝ᵥ b' + star b ⬝ᵥ a' +
  star w ⬝ᵥ w' := by erw [star_mulVec_dotProduct, adjoint_mulVec_finFrameVector]; simp [dotProduct]
```

## `IsAdapted.finFrameVector_mem_integralBox`

**Lemma**

For any parameter $S$, $\mathord{\text{D.finFrameVector}}\left(g, t, a, w, b\right)$ belongs to $\mathord{\text{integralBox}}\left(n, S\right)$ if and only if ($a$ belongs to $\mathord{\text{integralBox}}\left(p, S\right)$ and ($w$ belongs to $\mathord{\text{integralBox}}\left(\mathord{\text{\_}}, S\right)$ and $b$ belongs to $\mathord{\text{integralBox}}\left(p, S\right)$)).

$$
\begin{gathered}
\forall\, S, \\
\mathord{\text{D.finFrameVector}}\left(g, t, a, w, b\right) \in \mathord{\text{integralBox}}\left(n, S\right) \iff a \in \mathord{\text{integralBox}}\left(p, S\right) \land w \in \mathord{\text{integralBox}}\left(\mathord{\text{\_}}, S\right) \land b \in \mathord{\text{integralBox}}\left(p, S\right)
\end{gathered}
$$

**Lean declaration (line 461)**

```lean
lemma IsAdapted.finFrameVector_mem_integralBox S : D.finFrameVector g t a w b ∈ integralBox n S ↔
  a ∈ integralBox p S ∧ w ∈ integralBox _ S ∧ b ∈ integralBox p S
```

## `IsMixedLaw.apply_omega_rho_finFrameVector`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 470)**

```lean
lemma IsMixedLaw.apply_omega_rho_finFrameVector :
  T (t.1⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.ϱ (finVec (D.finFrameVector g t a w b)) f)) = psi₀ E
  (half * star b ⬝ᵥ (x + (x + a))) • V₀.ϱ (finVec w) (T (t.1⁻¹ᴴ *ᵥ finVec (x + a)) (V.ω g f)) := by
  rw [finFrameVector, ← mulVec_finVec, ω_ϱ, hT]
  simp [dotProduct_mulVec, ↓mulVec_mulVec, adelicHeis]
  congr! <;> simp [finVec, stdAddChar, psi₀_apply, half, dotProduct]; grind
```

## `IsAdapted.omega_projOn_of_isMixedLaw`

> Let g be adapted to t, T obey `Space.Splitting.IsMixedLaw`, x be finite adelic, x′ its part off
> S ∪ S̄, u = ω(g)P^S f. Then T(t*⁻¹αx)u is P^S T(t*⁻¹αx′)u if x is integral on S ∪ S̄, else 0.

**Lemma**

$T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)\right)$ equals $\mathord{\text{boxIndicator}}\left(p, \mathord{\text{S.conjClosure}}, x\right) \cdot \mathord{\text{V₀.projOn}}\left(S, T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, \mathord{\text{idem}}\left(\mathord{\text{S.conjClosureᶜ}}\right) \cdot x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)\right)\right)$.

$$
T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)\right) = \mathord{\text{boxIndicator}}\left(p, \mathord{\text{S.conjClosure}}, x\right) \cdot \mathord{\text{V₀.projOn}}\left(S, T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, \mathord{\text{idem}}\left(\mathord{\text{S.conjClosureᶜ}}\right) \cdot x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)\right)\right)
$$

**Lean declaration (line 479)**

```lean
lemma IsAdapted.omega_projOn_of_isMixedLaw : T (t.1⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S f)) =
  boxIndicator p S.conjClosure x •
  V₀.projOn S (T (t.1⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • x)) (V.ω g (V.projOn S f)))
```

## `IsAdapted.exists_omega_vacElem_of_isMixedLaw`

**Lemma**

There exists complex number $c$ such that For any parameter $x$, $T\left(x, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)\right)$ equals $\left(c \cdot \left\lVert \mathord{\text{vacuumFn}}\left(\mathord{\text{t.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(x\right)\right) \right\rVert^{2}\right) \cdot \mathord{\text{V₀.vacElem}}$.

$$
\exists\, c\in \mathbb{C},\quad \forall\, x,\quad T\left(x, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)\right) = \left(c \cdot \left\lVert \mathord{\text{vacuumFn}}\left(\mathord{\text{t.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(x\right)\right) \right\rVert^{2}\right) \cdot \mathord{\text{V₀.vacElem}}
$$

**Lean declaration (line 491)**

```lean
lemma IsAdapted.exists_omega_vacElem_of_isMixedLaw : ∃ c : ℂ, ∀ x, T x (V.ω g V.vacElem) =
  (c * ‖vacuumFn (t.1ᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem
```

## `IsAdapted.omega_name_of_isMixedLaw`

> For S disjoint from S̄, Ψ Schwartz–Bruhat above S, g adapted to t, T obeying
> `Space.Splitting.IsMixedLaw`, x finite adelic: T(t*⁻¹αx)ω(g)(Ψ⊗f) = Ψ_x ⊗ T(t*⁻¹αx′)ω(g)P^S f, with
> Ψ_x = `Space.Splitting.sliceDatum` and x′ the part of x off S ∪ S̄.

**Lemma**

For any parameter of type $\mathord{\text{S.IsConjDisjoint}}$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{IsSchwartzBruhat}}\left(S, \Psi\right)$ $\mathord{\text{hΨ}}$, $T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.name}}\left(S, \Psi, f\right)\right)\right)$ equals $\mathord{\text{V₀.name}}\left(S, \mathord{\text{D.sliceDatum}}\left(S, g, t, \Psi, x\right), T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, \mathord{\text{idem}}\left(\mathord{\text{S.conjClosureᶜ}}\right) \cdot x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{S.IsConjDisjoint}},\; \mathord{\text{hΨ}} : \mathord{\text{IsSchwartzBruhat}}\left(S, \Psi\right), \\
T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.name}}\left(S, \Psi, f\right)\right)\right) = \mathord{\text{V₀.name}}\left(S, \mathord{\text{D.sliceDatum}}\left(S, g, t, \Psi, x\right), T\left(\mathord{\text{t.1}}^{-1}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{finVec}}, \mathord{\text{idem}}\left(\mathord{\text{S.conjClosureᶜ}}\right) \cdot x\right), \mathord{\text{V.ω}}\left(g, \mathord{\text{V.projOn}}\left(S, f\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 504)**

```lean
lemma IsAdapted.omega_name_of_isMixedLaw (hS : S.IsConjDisjoint) (hΨ : IsSchwartzBruhat S Ψ) :
  T (t.1⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.name S Ψ f)) = V₀.name S (D.sliceDatum S g t Ψ x)
  (T (t.1⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • x)) (V.ω g (V.projOn S f)))
```

## `isContPeriodic_along_k`

**Lemma**

For any parameter $y$, $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{\_root\_.ratVectors}}\,\ldots, \left(f \mathbin{<\!|} \mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) + \mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{IsContPeriodic}}\left(\mathord{\text{\_root\_.ratVectors}}\,\ldots, \left(f \mathbin{<\!|} \mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) + \mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 531)**

```lean
lemma isContPeriodic_along_k y : IsContPeriodic (_root_.ratVectors ..) (f <| D.iAdelic *ᵥ y +
  D.kAdelic *ᵥ ·)
```

## `exists_zeroTerm`

**Lemma**

There exists parameter of type $\mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(\mathord{\text{V₀}}\right)$ $L$ such that For any parameter $f$, $y$, $L\left(f, y\right)$ equals $\mathord{\text{quotMean}}\left(\mathord{\text{\_root\_.ratVectors}}\,\ldots, \left(f \mathbin{<\!|} \mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) + \mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\exists\, L : \mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(\mathord{\text{V₀}}\right),\quad \forall\, f, y,\quad L\left(f, y\right) = \mathord{\text{quotMean}}\left(\mathord{\text{\_root\_.ratVectors}}\,\ldots, \left(f \mathbin{<\!|} \mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) + \mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 535)**

```lean
lemma exists_zeroTerm : ∃ L : 𝒮 V →L[ℂ] 𝒮 V₀,
    ∀ f y, L f y = quotMean (_root_.ratVectors ..) (f <| D.iAdelic *ᵥ y + D.kAdelic *ᵥ ·)
```

## `zeroTerm`

> The zero term along k: the bounded map 𝒮(V) → 𝒮(V₀) with (ev f)(y) the mean of f(ιy + kb)
> over b in 𝔸^p modulo E^p.

**Definition**

define $\mathord{\text{zeroTerm}}$ as $\mathord{\text{D.exists\_zeroTerm.choose}}$.

$$
\mathord{\text{zeroTerm}} = \mathord{\text{D.exists\_zeroTerm.choose}}
$$

**Lean declaration (line 556)**

```lean
def zeroTerm := D.exists_zeroTerm.choose
```

## `zeroTerm_apply`

> For a splitting of V and f in 𝒮(V), the value of (ev f)~ at y is the mean of f̃(ιy + kb)
> over b in 𝔸^p modulo E^p.

**Lemma**

For any parameter $y$, $\mathord{\text{D.zeroTerm}}\left(f, y\right)$ equals $\mathord{\text{quotMean}}\left(\mathord{\text{\_root\_.ratVectors}}\,\ldots, \left(f \mathbin{<\!|} \mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) + \mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{D.zeroTerm}}\left(f, y\right) = \mathord{\text{quotMean}}\left(\mathord{\text{\_root\_.ratVectors}}\,\ldots, \left(f \mathbin{<\!|} \mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) + \mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 560)**

```lean
lemma zeroTerm_apply y : D.zeroTerm f y =
  quotMean (_root_.ratVectors ..) (f <| D.iAdelic *ᵥ y + D.kAdelic *ᵥ ·)
```

## `zeroTerm_rho_kAdelic`

**Lemma**

$\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right), f\right)\right)$ equals $\mathord{\text{D.zeroTerm}}\left(f\right)$.

$$
\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right), f\right)\right) = \mathord{\text{D.zeroTerm}}\left(f\right)
$$

**Lean declaration (line 563)**

```lean
lemma zeroTerm_rho_kAdelic : D.zeroTerm (V.ϱ (D.kAdelic *ᵥ x) f) = D.zeroTerm f
```

## `zeroTerm_rho_iAdelic`

**Lemma**

$\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right), f\right)\right)$ equals $\mathord{\text{V₀.ϱ}}\left(x, \mathord{\text{D.zeroTerm}}\left(f\right)\right)$.

$$
\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ϱ}}\left(\mathord{\text{D.iAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right), f\right)\right) = \mathord{\text{V₀.ϱ}}\left(x, \mathord{\text{D.zeroTerm}}\left(f\right)\right)
$$

**Lean declaration (line 567)**

```lean
lemma zeroTerm_rho_iAdelic : D.zeroTerm (V.ϱ (D.iAdelic *ᵥ x) f) = V₀.ϱ x (D.zeroTerm f)
```

## `mixedTerm`

> The mixed model: for x in 𝔸^p, the bounded map f ↦ f[x] = ev(ϱ(lx)f) from 𝒮(V) to 𝒮(V₀).

**Definition**

define $\mathord{\text{mixedTerm}}$ as $\mathord{\text{D.zeroTerm}} \circ L\left(\mathord{\text{V.ϱ}}, \mathord{\text{D.lAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right)\right)$.

$$
\mathord{\text{mixedTerm}} = \mathord{\text{D.zeroTerm}} \circ L\left(\mathord{\text{V.ϱ}}, \mathord{\text{D.lAdelic}} \cdot \mathord{\text{ᵥ}}\left(x\right)\right)
$$

**Lean declaration (line 571)**

```lean
def mixedTerm := D.zeroTerm ∘L V.ϱ (D.lAdelic *ᵥ x)
```

## `mixedTerm_zero`

**Lemma**

$\mathord{\text{D.mixedTerm}}\left(0\right)$ equals $\mathord{\text{D.zeroTerm}}$.

$$
\mathord{\text{D.mixedTerm}}\left(0\right) = \mathord{\text{D.zeroTerm}}
$$

**Lean declaration (line 573)**

```lean
lemma mixedTerm_zero : D.mixedTerm 0 = D.zeroTerm
```

## `isMixedLaw_mixedTerm`

> Heisenberg action in the mixed model: (ϱ(la + ιw + kb)f)[x] = ψ(½ȷ b*(2x + a)) ϱ(w) f[x +
> a], for x, a, b in 𝔸^p, w an adelic vector of V₀ and f in 𝒮(V).

**Lemma**

$\mathord{\text{D.IsMixedLaw}}\left(\mathord{\text{D.mixedTerm}}\right)$ holds.

$$
\mathord{\text{D.IsMixedLaw}}\left(\mathord{\text{D.mixedTerm}}\right)
$$

**Lean declaration (line 577)**

```lean
@[simp] lemma isMixedLaw_mixedTerm : D.IsMixedLaw D.mixedTerm
```

## `exists_tsum_mixedTerm_le`

> There are a compact set B in 𝔸^p and a constant M with ∑_ξ ‖f[φ(ξ)]‖ ≤ #φ⁻¹(B)·M·‖f‖ for
> every additive homomorphism φ into 𝔸^p and every f in 𝒮(V), where f[x] is the mixed model
> along the splitting D.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 583)**

```lean
lemma exists_tsum_mixedTerm_le : ∃ B, IsCompact B ∧ ∃ M : NNReal,
  ∀ {ι} [AddGroup ι] (φ : ι →+ _) f, ∑' ξ, ‖D.mixedTerm (φ ξ) f‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖f‖ₑ :=
  ((D.exists_isAdapted_and_frame_eq 1).choose_spec.1.exists_omega_vacElem_of_isMixedLaw
  D.isMixedLaw_mixedTerm).elim fun c hc ↦ (wiener_bound D.zeroTerm (right_ne_zero_of_mul_eq_one
  (conj_delta_mul_weilRep_vacElem ..)) (⟨D.lAdelic.toLin', by simp; fun_prop⟩ : _ →L[_] _)
  (((integrable_norm_sq (stdSpace ..).vacElem).ofReal.const_mul c).smul_const V₀.vacElem)
  D.lCoord.mulVec (by intros; erw [← mixedTerm_zero, isMixedLaw_mixedTerm, hc]; simp [← ofReal_norm,
  norm_smul, vacElem]) :)
```

## `tsum_enorm_mixedTerm_le`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 592)**

```lean
lemma tsum_enorm_mixedTerm_le : ∃ M : NNReal, ∀ f, ∑' ξ, ‖D.mixedTerm (toAdele ∘ ξ) f‖ₑ ≤
  M * ‖f‖ₑ := D.exists_tsum_mixedTerm_le.elim fun _ ⟨k, M, h⟩ ↦
  ⟨_, (isCovolOneLattice_ratVectors.finite_preimage k).cast_ncard_eq ▸ h _⟩
```

## `summable_norm_mixedTerm`

**Lemma**

$\mathord{\text{Summable}}\left(\xi \mapsto \left\lVert \mathord{\text{D.mixedTerm}}\left(\mathord{\text{toAdele}} \circ \xi, f\right) \right\rVert\right)$ holds.

$$
\mathord{\text{Summable}}\left(\xi \mapsto \left\lVert \mathord{\text{D.mixedTerm}}\left(\mathord{\text{toAdele}} \circ \xi, f\right) \right\rVert\right)
$$

**Lean declaration (line 596)**

```lean
lemma summable_norm_mixedTerm : Summable fun ξ ↦ ‖D.mixedTerm (toAdele ∘ ξ) f‖
```

## `hasSum_theta_mixedTerm`

> For a splitting of V and f in 𝒮(V), the family θ_{V₀}(f[ξ]), ξ in E^p, is summable with sum
> θ_V(f).
> 
> Known result: Schrödinger and mixed models of the Weil representation; action of parabolic
> subgroups.

**Lemma**

$\mathord{\text{HasSum}}\left(x \mapsto \mathord{\text{V₀.θ}}\left(\mathord{\text{D.mixedTerm}}\left(\mathord{\text{toAdele}} \circ x, f\right)\right), \mathord{\text{V.θ}}\left(f\right)\right)$ holds.

$$
\mathord{\text{HasSum}}\left(x \mapsto \mathord{\text{V₀.θ}}\left(\mathord{\text{D.mixedTerm}}\left(\mathord{\text{toAdele}} \circ x, f\right)\right), \mathord{\text{V.θ}}\left(f\right)\right)
$$

**Lean declaration (line 604)**

```lean
lemma hasSum_theta_mixedTerm : HasSum (fun x ↦ V₀.θ (D.mixedTerm (toAdele ∘ x) f)) (V.θ f)
```

## `IsAdapted.mixedTerm_omega_vacElem`

> If g is adapted to t in the splitting D, there is c ≠ 0 with (ω(g)vac)[x] = c·|e(t*x)|²·vac,
> the vacuum of V₀, for all x in 𝔸^p; here f[x] is the mixed model and e = `vacuumFn`.

**Lemma**

For any parameter $g$, $t$, parameter of type $\mathord{\text{D.IsAdapted}}\left(g, t\right)$ $h$, There exists parameter $c$ such that $c$ does not equal $\left(0 : \mathbb{C}\right)$ and (For any parameter $x$, $\mathord{\text{D.mixedTerm}}\left(x, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)\right)$ equals $\left(c \cdot \left\lVert \mathord{\text{vacuumFn}}\left(\mathord{\text{t.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(x\right)\right) \right\rVert^{2}\right) \cdot \mathord{\text{V₀.vacElem}}$).

$$
\begin{gathered}
\forall\, g, t,\; h : \mathord{\text{D.IsAdapted}}\left(g, t\right), \\
\exists\, c,\quad c \ne \left(0 : \mathbb{C}\right) \land \left(\forall\, x,\quad \mathord{\text{D.mixedTerm}}\left(x, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)\right) = \left(c \cdot \left\lVert \mathord{\text{vacuumFn}}\left(\mathord{\text{t.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(x\right)\right) \right\rVert^{2}\right) \cdot \mathord{\text{V₀.vacElem}}\right)
\end{gathered}
$$

**Lean declaration (line 615)**

```lean
lemma IsAdapted.mixedTerm_omega_vacElem {g t} (h : D.IsAdapted g t) : ∃ c ≠ (0 : ℂ), ∀ x,
  D.mixedTerm x (V.ω g V.vacElem) = (c * ‖vacuumFn (t.1ᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem
```

## Lean context

```lean
noncomputable section

section

attribute [-simp] map_inv₀ smul_mul'

open NumberField Matrix WeilData Fintype G MatMul Function

attribute [local simp] Space.ratMap Space.vecAtPoint conjTranspose_nonsing_inv RingHom.map_mulVec
  comp_def

attribute [-instance] instCoeTOfCoeHTCT

attribute [-simp] Algebra.smul_mul_assoc inv_mul_cancel inv_mul_cancel₀ mul_zero zero_mul

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₁ : Type*} [Fintype n] {s : n → _}
  [Fintype n₁] {s₁ : n₁ → ℤˣ} (g : G E s)

omit [IsCMField E] [Fintype n₁] in

end

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] {s : n → _} [Fintype n₁]
  {s₁ : n₁ → ℤˣ} (g : G E s) {V₁ : Space E n₁ s₁} (V : Space E n s)

variable [WeilData E] {n₀ p q : Type*} [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} (V₀ : Space E n₀ s₀)

variable (p) in

variable {V V₀ g} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)} (c : Matrix n₀ p (𝔸 E))
  (b : Matrix p p (𝔸 E))

namespace Space.Splitting

section

omit [WeilData E]

end

attribute [simp high] gram_kk gram_ll gram_lk gram_kl gram_ii gram_ik gram_il gram_ki gram_li

omit [WeilData E] in

omit [WeilData E] in

section

omit [WeilData E]

end

section

omit [WeilData E]

end

variable (g : G E s) (t : GL p (𝔸 E))

omit [WeilData E] in

attribute [local simp] kAdelic lAdelic iAdelic kCoord iCoord lCoord mem_Γ_iff_range

omit [WeilData E] in

attribute [-simp] Matrix.one_apply coe_units_inv in

omit [WeilData E] in

end Space.Splitting

end

namespace Space.Splitting

section

open NumberField Matrix Prod Complex Fintype ComplexOrder MeasureTheory Heisenberg Rep IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n n₀ p : Type _} [Fintype n] [Fintype n₀] [Fintype p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (L : 𝒮 V →L[ℂ] 𝒮 V₀)
  (A : Matrix n p (𝔸 E)) {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (hT : D.IsMixedLaw T) {g : G E s}
  {t : GL p (𝔸 E)} (h : D.IsAdapted g t)

attribute [local simp] blockDiagonal AddChar.map_add_eq_mul ω_ϱ sum_prod_type
  realVec_realCoordSum

omit [Fintype n] in

omit [WeilData E] [Fintype p] in

include hT h

end

section

attribute [-simp] map_add map_mul Set.compl_union

open MeasureTheory Matrix stdLattice Prod Finset IsIntMatrix RingHom Complex MatMul

variable {E n n₀ p : Type _} [Field E] [CMType E] [WeilData E] [Fintype n] {s : n → ℤˣ} [Fintype n₀]
  [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p)
  (S : Set (FinPlace E)) (g : G E s) (t : GL p (𝔸 E)) (Ψ : _ → ℂ) (a : p → 𝔸f E) (w : n₀ → 𝔸f E)
  (b : p → 𝔸f E)

attribute [local simp] mul_add mul_sum snd_sum fst_sum star_mulVec sliceDatum finHeisOp integralBox
  idem_compl sub_smul semichar frameAt smul_smul idem_mul_self funext_iff
  name_schrodingerAct_boxIndicator smul_mem_stdLattice G.mat

attribute [local simp ←] mul_assoc integral_const_mul conjTranspose_mul Matrix.map_mul
  AddChar.map_add_eq_mul mulVec_finVec sub_eq_add_neg dataInner_vacElem_smul_vacElem mulVec_add
  exp_add

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

omit [WeilData E] in

variable {D} {S} {g} {t} {Ψ} {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (h : D.IsAdapted g t)
  (hT : D.IsMixedLaw T) (x : p → 𝔸f E) (f : 𝒮 V)

include h

omit [WeilData E] in

include hT

omit h in

end

open Matrix IsDualFamily NumberField Heisenberg.IsVacuum ContinuousLinearMap

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n : Type _}
  [Fintype n] {s : n → ℤˣ} {n₀ p : Type _} [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (x) (f : 𝒮 V)

attribute [local simp] ω_ϱ
```
