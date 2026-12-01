# Mathematical notes on `Grunwald.lean`

Source file `src/Lib/ClassField/Grunwald/Grunwald.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Grunwald–Wang theorem in prime exponent (known result; see
> Lib.GaloisRep.Main.AttachedDeterminant).
> 
> This file: Grunwald's theorem in prime exponent over a totally complex field; symmetrised
> characters.

## `grunwald`

> Grunwald in prime exponent: for E totally complex, S finite, ψ a ℚ/ℤ-valued character of the
> finite ideles with open kernel, pψ = 0, some Galois character χ, pχ = 0, has χ∘Art = ψ on
> E_u^× for u ∈ S and on local units where N u is not prime.
> 
> Known result: Grunwald–Wang theorem in prime exponent.

**Lemma**

For any parameter $p$, $S$, parameter of type $\mathord{\text{p.Prime}}$ $\mathord{\text{hp}}$, parameter of type $\mathord{\text{Set.Finite}}\left(S\right)$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→*}} \mathord{\text{\_}}$ $\psi$, parameter of type $\mathord{\text{ψ.ker.IsOpen}}$ $c$, assuming an instance of $\mathord{\text{NumberField.IsTotallyComplex}}\left(E\right)$ is available and For any parameter $a$, $\psi\left(a\right)^{p}$ equals $1$ (denoted by $t$), There exists parameter $\chi$ such that $p \cdot \chi$ equals $0$ and (For any parameter $u$, $x$, if ($u$ belongs to $S$ or (it is not the case that $\mathord{\text{u.q.Prime}}$ holds and $\mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\right)$ equals $1$)), then $\mathord{\text{QZChar.abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, \mathord{\text{locIdele}}\left(u, x\right)\right)\right)$ equals $\psi\left(\mathord{\text{locIdele}}\left(u, x\right)\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField.IsTotallyComplex}}\left(E\right)\right],\; p, S,\; \mathord{\text{hp}} : \mathord{\text{p.Prime}},\; \mathord{\text{hS}} : \mathord{\text{Set.Finite}}\left(S\right),\; \psi : \mathord{\text{\_}} \mathbin{\text{→*}} \mathord{\text{\_}},\; c : \mathord{\text{ψ.ker.IsOpen}},\; t : \forall\, a,\quad \psi\left(a\right)^{p} = 1, \\
\exists\, \chi,\quad p \cdot \chi = 0 \land \left(\forall\, u, x,\quad u \in S \lor \neg \mathord{\text{u.q.Prime}} \land \mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\right) = 1 \Longrightarrow \mathord{\text{QZChar.abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, \mathord{\text{locIdele}}\left(u, x\right)\right)\right) = \psi\left(\mathord{\text{locIdele}}\left(u, x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma grunwald [NumberField.IsTotallyComplex E] {p S} (hp : p.Prime) (hS : Set.Finite S)
    (ψ : _ →* _) (c : ψ.ker.IsOpen) (t : ∀ a, ψ a ^ p = 1) : ∃ χ, p • χ = 0 ∧ ∀ u x, u ∈ S ∨
    ¬u.q.Prime ∧ Valued.v x.1 = 1 → QZChar.abelianLift χ (artinMap Gal(Ω/E) (locIdele u x)) =
  ψ (locIdele u x)
```

## `QZChar.symmetrise`

> For a character χ of the absolute Galois group of a CM field, the character g ↦ χ(g) +
> χ(g^c), g^c the conjugate of g by complex conjugation (`conjGal`).

**Abbreviation**

define $\mathord{\text{QZChar.symmetrise}}$ as $\chi + \mathord{\text{comap}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_conjGal}} \right\rangle, \chi\right)$.

$$
\mathord{\text{QZChar.symmetrise}} = \chi + \mathord{\text{comap}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{continuous\_conjGal}} \right\rangle, \chi\right)
$$

**Lean declaration (line 56)**

```lean
noncomputable abbrev QZChar.symmetrise := χ + comap ⟨_, continuous_conjGal⟩ χ
```

## `QZChar.ideleChar`

> For a ℚ/ℤ-valued character χ of Gal(Ω/E), the character exp(2πi χ∘Art) of the finite ideles
> of E.

**Abbreviation**

define $\mathord{\text{QZChar.ideleChar}}$ as $\mathord{\text{QZ.expUnit.comp}}\left(\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(\mathord{\text{artinMap}}\left(\mathord{\text{\_}}\right)\right)\right)$.

$$
\mathord{\text{QZChar.ideleChar}} = \mathord{\text{QZ.expUnit.comp}}\left(\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(\mathord{\text{artinMap}}\left(\mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 60)**

```lean
noncomputable abbrev QZChar.ideleChar := QZ.expUnit.comp ((abelianLift χ).comp (artinMap _))
```

## `QZChar.abelianLift_symmetrise`

**Lemma**

For any parameter $a$, $\mathord{\text{abelianLift}}\left(\mathord{\text{symmetrise}}\left(\chi\right), \mathord{\text{artinMap}}\left(\mathord{\text{\_}}, a\right)\right)$ equals $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\mathord{\text{\_}}, a\right)\right) \cdot \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\mathord{\text{\_}}, \mathord{\text{star}}\left(a\right)\right)\right)$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{abelianLift}}\left(\mathord{\text{symmetrise}}\left(\chi\right), \mathord{\text{artinMap}}\left(\mathord{\text{\_}}, a\right)\right) = \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\mathord{\text{\_}}, a\right)\right) \cdot \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\mathord{\text{\_}}, \mathord{\text{star}}\left(a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma QZChar.abelianLift_symmetrise a : abelianLift (symmetrise χ) (artinMap _ a) =
  abelianLift χ (artinMap _ a) * abelianLift χ (artinMap _ (star a))
```

## Lean context

```lean
open Subgroup

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

variable [NumberField.IsCMField E] (χ : QZChar Gal(Ω/E))
```
