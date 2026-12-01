# Mathematical notes on `PartnerCut.lean`

Source file `src/New/Rows/PartnerCut.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).
> 
> Part of: Integral comparison forms seeing the twist through one number (see
> New.Rows.ComparisonForms).
> 
> This file: Stabiliser subgroup, data on columns; on that subgroup the datum is a product.

## `FixesColsOff`

> The columns of the square matrix z outside the image of e are those of the identity matrix.

**Definition of the proposition**

For any parameter $z$, $z \cdot \left(1 - \mathord{\text{inclMatrix}}\left(R, e\right) \cdot \mathord{\text{inclMatrix}}\left(R, e, \mathord{\text{ᵀ}}\right)\right)$ equals $1 - \mathord{\text{inclMatrix}}\left(R, e\right) \cdot \mathord{\text{inclMatrix}}\left(R, e, \mathord{\text{ᵀ}}\right)$.

$$
\begin{gathered}
\forall\, z, \\
z \cdot \left(1 - \mathord{\text{inclMatrix}}\left(R, e\right) \cdot \mathord{\text{inclMatrix}}\left(R, e, \mathord{\text{ᵀ}}\right)\right) = 1 - \mathord{\text{inclMatrix}}\left(R, e\right) \cdot \mathord{\text{inclMatrix}}\left(R, e, \mathord{\text{ᵀ}}\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
abbrev FixesColsOff z :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ
```

## `rowStabilizer`

> The subgroup of A in GL_N(R) whose columns outside the image of e are those of 1 and with
> w·φ(A) = w.

**Definition**

define $\mathord{\text{rowStabilizer}}$ as $\mathord{\text{.copy}}\left(\left(s := \left\{ A \;\middle|\; \mathord{\text{FixesColsOff}}\left(e, \mathord{\text{A.1}}\right) \land w \cdot \mathord{\text{A.1.map}}\left(\varphi\right) = w \right\}\right), \mathord{\text{MulAction.stabilizer}}\,\ldots \sqcap \mathord{\text{MulAction.stabilizer}}\left(\mathord{\text{\_}}, \mathord{\text{w.row}}\right).\mathord{\text{comap}}\left(\mathord{\text{Units.opEquiv.symm.toMonoidHom}}\right).\mathord{\text{unop.comap}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\varphi\right)\right), \mathord{\text{rfl}}\right)$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(N, R\right)\right)$.

$$
\mathord{\text{rowStabilizer}} = \mathord{\text{.copy}}\left(\left(s := \left\{ A \;\middle|\; \mathord{\text{FixesColsOff}}\left(e, \mathord{\text{A.1}}\right) \land w \cdot \mathord{\text{A.1.map}}\left(\varphi\right) = w \right\}\right), \mathord{\text{MulAction.stabilizer}}\,\ldots \sqcap \mathord{\text{MulAction.stabilizer}}\left(\mathord{\text{\_}}, \mathord{\text{w.row}}\right).\mathord{\text{comap}}\left(\mathord{\text{Units.opEquiv.symm.toMonoidHom}}\right).\mathord{\text{unop.comap}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\varphi\right)\right), \mathord{\text{rfl}}\right)
$$

**Lean declaration (line 21)**

```lean
noncomputable def rowStabilizer : Subgroup (GL N R) := .copy (s := {A | FixesColsOff e A.1 ∧
  w * A.1.map φ = w}) (MulAction.stabilizer .. ⊓ ((MulAction.stabilizer _ w.row).comap
  Units.opEquiv.symm.toMonoidHom).unop.comap (GeneralLinearGroup.map φ)) rfl
```

## `columnDatum`

> The function of an N×r matrix σ equal to χ(det of the rows e of σ) if w·φ(σ) = w·inc(e), and
> 0 otherwise.

**Definition**

Given parameter $\sigma$, define $\mathord{\text{columnDatum}}\left(\sigma\right)$ as $\mathord{\text{ite}}\left(w \cdot \mathord{\text{map}}\left(\sigma, \varphi\right) = w \cdot \mathord{\text{inclMatrix}}\left(S, e\right), \chi\left(\mathord{\text{submatrix}}\left(\sigma, e, \mathord{\text{id}}\right).\mathord{\text{det}}\right), 0\right)$.

$$
\mathord{\text{columnDatum}}\left(\sigma\right) = \mathord{\text{ite}}\left(w \cdot \mathord{\text{map}}\left(\sigma, \varphi\right) = w \cdot \mathord{\text{inclMatrix}}\left(S, e\right), \chi\left(\mathord{\text{submatrix}}\left(\sigma, e, \mathord{\text{id}}\right).\mathord{\text{det}}\right), 0\right)
$$

**Lean declaration (line 27)**

```lean
noncomputable def columnDatum σ :=
  ite (w * map σ φ = w * inclMatrix S e) (χ (submatrix σ e id).det) 0
```

## `columnDatum_mul_ite_eq`

> Let F be invariant under left multiplication by H = `rowStabilizer`, z square. Then
> `columnDatum` at the columns e of z, times F(y) if `FixesColsOff` e z and 0 if not, equals
> χ(det z)F(z⁻¹y) for z ∈ H and 0 otherwise.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $F$, parameter of type $\mathord{\text{Matrix}}\left(N, a, R\right)$ $y$, parameter $z$, assuming For any parameter $A$, if $A$ belongs to $\mathord{\text{rowStabilizer}}\left(\varphi, w, e\right)$, then For any parameter $y$, $F\left(\mathord{\text{A.1}} \cdot y\right)$ equals $F\left(y\right)$ (denoted by $\mathord{\text{hF}}$), $\mathord{\text{columnDatum}}\left(\chi, \varphi, w, e, \mathord{\text{z.submatrix}}\left(\mathord{\text{id}}, e\right)\right) \cdot \mathord{\text{ite}}\left(\mathord{\text{FixesColsOff}}\left(e, z\right), F\left(y\right), 0\right)$ equals $\mathord{\text{ite}}\left(\exists\, Z,\quad Z \in \mathord{\text{rowStabilizer}}\left(\varphi, w, e\right) \land Z = z, \chi\left(\mathord{\text{z.det}}\right) \cdot F\left(z^{-1} \cdot y\right), 0\right)$.

$$
\begin{gathered}
\forall\, F : \mathord{\text{\_}} \to \mathbb{C},\; \mathord{\text{hF}} : \forall\, A,\quad A \in \mathord{\text{rowStabilizer}}\left(\varphi, w, e\right) \Longrightarrow \left(\forall\, y,\quad F\left(\mathord{\text{A.1}} \cdot y\right) = F\left(y\right)\right),\; y : \mathord{\text{Matrix}}\left(N, a, R\right),\; z, \\
\mathord{\text{columnDatum}}\left(\chi, \varphi, w, e, \mathord{\text{z.submatrix}}\left(\mathord{\text{id}}, e\right)\right) \cdot \mathord{\text{ite}}\left(\mathord{\text{FixesColsOff}}\left(e, z\right), F\left(y\right), 0\right) = \mathord{\text{ite}}\left(\exists\, Z,\quad Z \in \mathord{\text{rowStabilizer}}\left(\varphi, w, e\right) \land Z = z, \chi\left(\mathord{\text{z.det}}\right) \cdot F\left(z^{-1} \cdot y\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma columnDatum_mul_ite_eq {F : _ → ℂ} (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y, F (A.1 * y) = F y)
  (y : Matrix N a R) z : columnDatum χ φ w e (z.submatrix id e) * ite (FixesColsOff e z) (F y) 0 =
  ite (∃ Z ∈ rowStabilizer φ w e, Z = z) (χ z.det * F (z⁻¹ * y)) 0
```

## Lean context

```lean
open Matrix

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [Fintype N] (χ : MulChar R ℂ)
  (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N)
```
