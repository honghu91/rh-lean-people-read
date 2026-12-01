# Mathematical notes on `CupProduct.lean`

Source file `src/Lib/Cohomology/Hodge/CupProduct.lean`

Declarations identified: 55.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
> symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).
> 
> This file: Tensor product of functors, total Ext with Yoneda composition, cup product and
> naturality.

## `addCommGrp_tensor_hom_ext`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 20)**

```lean
@[ext high] lemma addCommGrp_tensor_hom_ext {A B X : Ab} {f g : .of (A ⊗[ℤ] B) ⟶ X} (h : ∀ a b,
  f (a ⊗ₜ b) =
  g (a ⊗ₜ b)) : f = g := AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (ext' h))
```

## `abTensorMap`

> For homomorphisms f: A → A' and g: B → B' of abelian groups, the homomorphism f ⊗ g: A ⊗ B →
> A' ⊗ B' of tensor products over ℤ.

**Abbreviation**

Given parameter of type $\mathord{\text{Ab}}$ $A$, $B$, $A'$, $B'$, parameter of type $A \longrightarrow A'$ $f$, parameter of type $B \longrightarrow B'$ $g$, define $\mathord{\text{abTensorMap}}\left(A, B, A', B', f, g\right)$ as $\mathord{\text{AddCommGrpCat.ofHom}}\left(\mathord{\text{map}}\left(\mathord{\text{f.hom.toIntLinearMap}}, \mathord{\text{g.hom.toIntLinearMap}}\right).\mathord{\text{toAddMonoidHom}}\right)$.

$$
\mathord{\text{abTensorMap}}\left(A, B, A', B', f, g\right) = \mathord{\text{AddCommGrpCat.ofHom}}\left(\mathord{\text{map}}\left(\mathord{\text{f.hom.toIntLinearMap}}, \mathord{\text{g.hom.toIntLinearMap}}\right).\mathord{\text{toAddMonoidHom}}\right)
$$

**Lean declaration (line 26)**

```lean
abbrev abTensorMap {A B A' B' : Ab} (f : A ⟶ A') (g : B ⟶ B') :=
  AddCommGrpCat.ofHom (map f.hom.toIntLinearMap g.hom.toIntLinearMap).toAddMonoidHom
```

## `abTensor`

> The pointwise tensor product over ℤ of two functors from C to abelian groups, as a
> bifunctor.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 31)**

```lean
def abTensor : AbFunctor C ⥤ AbFunctor C ⥤ AbFunctor C :=
  curryObj ⟨fun p ↦ .mk _ fun f ↦ abTensorMap (p.1.map f) (p.2.map f),
  fun f ↦ .mk fun c ↦ abTensorMap (f.1 c) (f.2 c), by intros; ext; rfl, by intros; ext; rfl⟩
```

## `abTensor_hom_ext`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 35)**

```lean
lemma abTensor_hom_ext {f g : abTensor F G ⟶ G'} (h : ∀ c a b, f c (a ⊗ₜ b) = g c (a ⊗ₜ b)
    := by tauto) : f = g := NatTrans.ext (funext (addCommGrp_tensor_hom_ext <| h ·))
```

## `HasFlatValues`

> Every value F(c) of the functor F from C to abelian groups is a flat ℤ-module.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 39)**

```lean
class HasFlatValues (F : AbFunctor C) where flat c : Module.Flat ℤ (F c)
```

## `Instance 1`

**Typeclass instance**

Given parameter $\varphi$, an instance of $\mathord{\text{HasFlatValues}}\left(F\right)$ is available, provide an instance of $\mathord{@}\mathord{\text{HasFlatValues}}\left(C', \mathord{\text{\_}}, \varphi \mathbin{\text{⋙}} F\right)$.

$$
\mathord{@}\mathord{\text{HasFlatValues}}\left(C', \mathord{\text{\_}}, \varphi \mathbin{\text{⋙}} F\right)
$$

**Lean declaration (line 41)**

```lean
instance (φ) [HasFlatValues F] : @HasFlatValues C' _ (φ ⋙ F)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{abTensor}}\left(F\right).\mathord{\text{Additive}}$.

$$
\mathord{\text{abTensor}}\left(F\right).\mathord{\text{Additive}}
$$

**Lean declaration (line 43)**

```lean
instance : (abTensor F).Additive
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{abTensor.flip}}\left(F\right).\mathord{\text{Additive}}$.

$$
\mathord{\text{abTensor.flip}}\left(F\right).\mathord{\text{Additive}}
$$

**Lean declaration (line 45)**

```lean
instance : (abTensor.flip F).Additive
```

## `Instance 4`

**Typeclass instance**

Given an instance of $\mathord{\text{HasFlatValues}}\left(F\right)$ is available, provide an instance of $\mathord{\text{IsExactFunctor}}\left(\mathord{\text{abTensor}}\left(F\right)\right)$.

$$
\mathord{\text{IsExactFunctor}}\left(\mathord{\text{abTensor}}\left(F\right)\right)
$$

**Lean declaration (line 47)**

```lean
instance [HasFlatValues F] : IsExactFunctor (abTensor F)
```

## `Instance 5`

**Typeclass instance**

Given an instance of $\mathord{\text{HasFlatValues}}\left(F\right)$ is available, provide an instance of $\mathord{\text{IsExactFunctor}}\left(\mathord{\text{abTensor.flip}}\left(F\right)\right)$.

$$
\mathord{\text{IsExactFunctor}}\left(\mathord{\text{abTensor.flip}}\left(F\right)\right)
$$

**Lean declaration (line 51)**

```lean
instance [HasFlatValues F] : IsExactFunctor (abTensor.flip F)
```

## `H.add`

> The sum x+y of two classes x, y in Ext^a(N,F).

**Definition**

Given parameter of type $H\left(N, F, a\right)$ $x$, $y$, define $\mathord{\text{H.add}}\left(x, y\right)$ as $x + y$.

$$
\mathord{\text{H.add}}\left(x, y\right) = x + y
$$

**Lean declaration (line 59)**

```lean
@[reducible] def H.add (x y : H N F a) := x + y
```

## `addCommGroupH`

**Typeclass instance**

provide an instance of $\mathord{\text{AddCommGroup}}\left(H\left(N, F, a\right)\right)$.

$$
\mathord{\text{AddCommGroup}}\left(H\left(N, F, a\right)\right)
$$

**Lean declaration (line 61)**

```lean
instance addCommGroupH : AddCommGroup (H N F a)
```

## `TotalH`

> The total Ext group, the direct sum of the Ext^n(N,F) over all n ≥ 0.

**Abbreviation**

Given parameter $N$, $F$, define $\mathord{\text{TotalH}}\left(N, F\right)$ as $\mathord{\text{DirectSum}}\left(\mathbb{N}, \mathord{@}H\left(C, \mathord{\text{\_}}, N, F\right)\right)$.

$$
\mathord{\text{TotalH}}\left(N, F\right) = \mathord{\text{DirectSum}}\left(\mathbb{N}, \mathord{@}H\left(C, \mathord{\text{\_}}, N, F\right)\right)
$$

**Lean declaration (line 64)**

```lean
abbrev TotalH N F := DirectSum ℕ (@H C _ N F)
```

## `TotalH.comp`

> The biadditive map from total Ext(M,N) and total Ext(N,F) to total Ext(M,F) extending the
> Yoneda composition of homogeneous classes.

**Definition**

define $\mathord{\text{TotalH.comp}}$ as $\mathord{@}\mathord{\text{exists\_eq}}\left(\mathord{\text{TotalH}}\left(M, N\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(N, F\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\,\ldots, \mathord{\text{toAddMonoid}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{toAddMonoid}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{bilinearComp}}\left(\left(h := \mathord{\text{rfl}}\right)\,\ldots\right).\mathord{\text{compr₂}}\left(\mathord{\text{of}}\,\ldots\right).\mathord{\text{flip}}\right).\mathord{\text{flip}}\right)\right).\mathord{\text{choose}}$.

$$
\mathord{\text{TotalH.comp}} = \mathord{@}\mathord{\text{exists\_eq}}\left(\mathord{\text{TotalH}}\left(M, N\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(N, F\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\,\ldots, \mathord{\text{toAddMonoid}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{toAddMonoid}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{bilinearComp}}\left(\left(h := \mathord{\text{rfl}}\right)\,\ldots\right).\mathord{\text{compr₂}}\left(\mathord{\text{of}}\,\ldots\right).\mathord{\text{flip}}\right).\mathord{\text{flip}}\right)\right).\mathord{\text{choose}}
$$

**Lean declaration (line 68)**

```lean
@[irreducible] def TotalH.comp := (@exists_eq (TotalH M N →+ TotalH N F →+ TotalH ..) (toAddMonoid
  fun _ ↦ (toAddMonoid fun _ ↦ ((bilinearComp (h := rfl) ..).compr₂ (of ..)).flip).flip)).choose
```

## `TotalH.comp_of`

**Lemma**

For any parameter $x$, $y$, $h$, $\mathord{\text{comp}}\left(\mathord{\text{of}}\left(H\left(M, N\right), a, x\right), \mathord{\text{of}}\left(H\left(N, F\right), b, y\right)\right)$ equals $\mathord{\text{.of}}\left(\mathord{\text{\_}}, n, \mathord{\text{x.comp}}\left(y, h\right)\right)$.

$$
\begin{gathered}
\forall\, x, y, h, \\
\mathord{\text{comp}}\left(\mathord{\text{of}}\left(H\left(M, N\right), a, x\right), \mathord{\text{of}}\left(H\left(N, F\right), b, y\right)\right) = \mathord{\text{.of}}\left(\mathord{\text{\_}}, n, \mathord{\text{x.comp}}\left(y, h\right)\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
@[local simp] lemma TotalH.comp_of x y h :
    comp (of (H M N) a x) (of (H N F) b y) = .of _ n (x.comp y h)
```

## `CategoryTheory.Abelian.Ext.toTotalH`

> A class x in Ext^n(N,F), as the element of the total group ⊕_m Ext^m(N,F) concentrated in
> degree n.

**Abbreviation**

Given parameter of type $H\left(N, F, n\right)$ $x$, define $\mathord{\text{CategoryTheory.Abelian.Ext.toTotalH}}\left(x\right)$ as $\mathord{\text{of}}\left(\mathord{\text{\_}}, n, x\right)$ with values of type $\mathord{\text{TotalH}}\left(N, F\right)$.

$$
\mathord{\text{CategoryTheory.Abelian.Ext.toTotalH}}\left(x\right) = \mathord{\text{of}}\left(\mathord{\text{\_}}, n, x\right)
$$

**Lean declaration (line 76)**

```lean
abbrev CategoryTheory.Abelian.Ext.toTotalH (x : H N F n) : TotalH N F := of _ n x
```

## `map`

> For an exact functor Φ, the additive map from total Ext(N,F) to total Ext(ΦN,ΦF) obtained by
> applying Φ in each degree.

**Definition**

define $\mathord{\text{map}}$ as $\mathord{@}\mathord{\text{exists\_eq}}\left(\mathord{\text{TotalH}}\left(N, F\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\,\ldots, \mathord{\text{DirectSum.map}}\left(\mathord{\text{Φ.mapExtAddHom}}\left(N, F\right)\right)\right).\mathord{\text{choose}}$.

$$
\mathord{\text{map}} = \mathord{@}\mathord{\text{exists\_eq}}\left(\mathord{\text{TotalH}}\left(N, F\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\,\ldots, \mathord{\text{DirectSum.map}}\left(\mathord{\text{Φ.mapExtAddHom}}\left(N, F\right)\right)\right).\mathord{\text{choose}}
$$

**Lean declaration (line 82)**

```lean
@[irreducible, local simp] def map :=
  (@exists_eq (TotalH N F →+ TotalH ..) (DirectSum.map (Φ.mapExtAddHom N F))).choose
```

## `map_map`

**Lemma**

For any parameter $\Theta$, parameter of type $\mathord{\text{TotalH}}\left(N, F\right)$ $x$, assuming an instance of $\mathord{@}\mathord{\text{IsExactFunctor}}\left(\mathord{\text{\_}}, A, \mathord{\text{\_}}, \mathord{\text{\_}}, \Theta\right)$ is available, $\mathord{\text{map}}\left(\Theta, \mathord{\text{map}}\left(\Phi, x\right)\right)$ equals $\mathord{\text{map}}\left(\Phi \mathbin{\text{⋙}} \Theta, x\right)$.

$$
\begin{gathered}
\forall\, \Theta,\; \left[\mathord{@}\mathord{\text{IsExactFunctor}}\left(\mathord{\text{\_}}, A, \mathord{\text{\_}}, \mathord{\text{\_}}, \Theta\right)\right],\; x : \mathord{\text{TotalH}}\left(N, F\right), \\
\mathord{\text{map}}\left(\Theta, \mathord{\text{map}}\left(\Phi, x\right)\right) = \mathord{\text{map}}\left(\Phi \mathbin{\text{⋙}} \Theta, x\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma map_map Θ [@IsExactFunctor _ A _ _ Θ] (x : TotalH N F) : map Θ (map Φ x) =
  map (Φ ⋙ Θ) x
```

## `mapThenComp`

> For an exact functor Φ and u in total Ext(ΦF,K), the additive map x ↦ Φx·u (Yoneda product)
> from total Ext(N,F) to total Ext(ΦN,K).

**Definition**

Given parameter $K$, parameter of type $\mathord{\text{TotalH}}\left(\Phi\left(F\right), K\right)$ $u$, define $\mathord{\text{mapThenComp}}\left(K, u\right)$ as $\mathord{\text{comp.flip}}\left(u\right).\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\left(N := N\right), \Phi\right)\right)$.

$$
\mathord{\text{mapThenComp}}\left(K, u\right) = \mathord{\text{comp.flip}}\left(u\right).\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\left(N := N\right), \Phi\right)\right)
$$

**Lean declaration (line 90)**

```lean
def mapThenComp {K} (u : TotalH (Φ F) K) := (comp.flip u).comp (map (N := N) Φ)
```

## `comp_assoc`

**Lemma**

For any parameter $y$, parameter of type $\mathord{\text{TotalH}}\left(F, G\right)$ $z$, $\mathord{\text{comp}}\left(\mathord{\text{comp}}\left(x, y\right), z\right)$ equals $\mathord{\text{comp}}\left(x, \mathord{\text{comp}}\left(y, z\right)\right)$.

$$
\begin{gathered}
\forall\, y,\; z : \mathord{\text{TotalH}}\left(F, G\right), \\
\mathord{\text{comp}}\left(\mathord{\text{comp}}\left(x, y\right), z\right) = \mathord{\text{comp}}\left(x, \mathord{\text{comp}}\left(y, z\right)\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma comp_assoc y (z : TotalH F G) : comp (comp x y) z = comp x (comp y z)
```

## `homClass`

> A morphism f: N → F as a degree-zero element of total Ext(N,F).

**Abbreviation**

Given parameter of type $N \longrightarrow F$ $f$, define $\mathord{\text{homClass}}\left(f\right)$ as $\mathord{\text{of}}\left(\mathord{\text{\_}}, 0, \mathord{\text{mk₀}}\left(f\right)\right)$ with values of type $\mathord{\text{TotalH}}\left(N, F\right)$.

$$
\mathord{\text{homClass}}\left(f\right) = \mathord{\text{of}}\left(\mathord{\text{\_}}, 0, \mathord{\text{mk₀}}\left(f\right)\right)
$$

**Lean declaration (line 98)**

```lean
abbrev homClass (f : N ⟶ F) : TotalH N F := of _ 0 (mk₀ f)
```

## `pullbackAlong`

> For f: N → F, the additive map from total Ext(F,G) to total Ext(N,G) given by precomposition
> with f.

**Abbreviation**

Given parameter of type $N \longrightarrow F$ $f$, define $\mathord{\text{pullbackAlong}}\left(f\right)$ as $\mathord{\text{comp}}\left(\mathord{\text{homClass}}\left(f\right)\right)$ with values of type $\mathord{\text{TotalH}}\left(F, G\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(N, G\right)$.

$$
\mathord{\text{pullbackAlong}}\left(f\right) = \mathord{\text{comp}}\left(\mathord{\text{homClass}}\left(f\right)\right)
$$

**Lean declaration (line 102)**

```lean
abbrev pullbackAlong (f : N ⟶ F) : TotalH F G →+ TotalH N G := comp (homClass f)
```

## `map_of`

**Lemma**

For any parameter $x$, $\mathord{\text{map}}\left(\Phi, \mathord{\text{of}}\left(H\left(N, F\right), a, x\right)\right)$ equals $\mathord{\text{.of}}\left(\mathord{\text{\_}}, a, \mathord{\text{x.mapExactFunctor}}\left(\Phi\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{map}}\left(\Phi, \mathord{\text{of}}\left(H\left(N, F\right), a, x\right)\right) = \mathord{\text{.of}}\left(\mathord{\text{\_}}, a, \mathord{\text{x.mapExactFunctor}}\left(\Phi\right)\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
@[simp] lemma map_of x : map Φ (of (H N F) a x) = .of _ a (x.mapExactFunctor Φ)
```

## `map_homClass`

**Lemma**

$\mathord{\text{map}}\left(\Phi, \mathord{\text{homClass}}\left(f\right)\right)$ equals $\mathord{\text{homClass}}\left(\mathord{\text{Φ.map}}\left(f\right)\right)$.

$$
\mathord{\text{map}}\left(\Phi, \mathord{\text{homClass}}\left(f\right)\right) = \mathord{\text{homClass}}\left(\mathord{\text{Φ.map}}\left(f\right)\right)
$$

**Lean declaration (line 106)**

```lean
lemma map_homClass : map Φ (homClass f) = homClass (Φ.map f)
```

## `map_comp`

**Lemma**

$\mathord{\text{map}}\left(\Phi, \mathord{\text{comp}}\left(x, y\right)\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\Phi, x\right), \mathord{\text{map}}\left(\Phi, y\right)\right)$.

$$
\mathord{\text{map}}\left(\Phi, \mathord{\text{comp}}\left(x, y\right)\right) = \mathord{\text{comp}}\left(\mathord{\text{map}}\left(\Phi, x\right), \mathord{\text{map}}\left(\Phi, y\right)\right)
$$

**Lean declaration (line 108)**

```lean
lemma map_comp : map Φ (comp x y) = comp (map Φ x) (map Φ y)
```

## `map_homClass_comp`

> For an exact functor Φ, a morphism f: G → M and x in total Ext(M,N), the image under Φ of f^*x
> is (Φf)^*(Φx).

**Lemma**

For any parameter of type $G \longrightarrow M$ $f$, $\mathord{\text{map}}\left(\Phi, \mathord{\text{pullbackAlong}}\left(f, x\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{Φ.map}}\left(f\right), \mathord{\text{map}}\left(\Phi, x\right)\right)$.

$$
\begin{gathered}
\forall\, f : G \longrightarrow M, \\
\mathord{\text{map}}\left(\Phi, \mathord{\text{pullbackAlong}}\left(f, x\right)\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{Φ.map}}\left(f\right), \mathord{\text{map}}\left(\Phi, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma map_homClass_comp {f : G ⟶ M} : map Φ (pullbackAlong f x) =
  pullbackAlong (Φ.map f) (map Φ x)
```

## `homClass_comp`

**Lemma**

For any parameter $g$, $\mathord{\text{homClass}}\left(f \gg g\right)$ equals $\mathord{\text{comp}}\left(\left(F := G\right), \mathord{\text{homClass}}\left(f\right), \mathord{\text{homClass}}\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{homClass}}\left(f \gg g\right) = \mathord{\text{comp}}\left(\left(F := G\right), \mathord{\text{homClass}}\left(f\right), \mathord{\text{homClass}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma homClass_comp g : homClass (f ≫ g) = comp (F := G) (homClass f) (homClass g)
```

## `map_extClass`

**Lemma**

$\mathord{\text{map}}\left(\Phi, \mathord{\text{h.extClass.toTotalH}}\right)$ equals $\mathord{\text{h.map\_of\_exact}}\left(\Phi\right).\mathord{\text{extClass.toTotalH}}$.

$$
\mathord{\text{map}}\left(\Phi, \mathord{\text{h.extClass.toTotalH}}\right) = \mathord{\text{h.map\_of\_exact}}\left(\Phi\right).\mathord{\text{extClass.toTotalH}}
$$

**Lean declaration (line 118)**

```lean
lemma map_extClass : map Φ h.extClass.toTotalH = (h.map_of_exact Φ).extClass.toTotalH
```

## `homClass_comp_of`

**Lemma**

For any parameter $x$, $\mathord{\text{pullbackAlong}}\left(f, \mathord{\text{of}}\left(\mathord{\text{\_}}, n, x\right)\right)$ equals $\mathord{\text{of}}\left(\mathord{\text{\_}}, n, \mathord{\text{.map}}\left(G, f, n, x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{pullbackAlong}}\left(f, \mathord{\text{of}}\left(\mathord{\text{\_}}, n, x\right)\right) = \mathord{\text{of}}\left(\mathord{\text{\_}}, n, \mathord{\text{.map}}\left(G, f, n, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma homClass_comp_of x : pullbackAlong f (of _ n x) = of _ n (.map G f n x)
```

## `of_comp_homClass`

**Lemma**

For any parameter $x$, $\mathord{\text{comp}}\left(\mathord{\text{of}}\left(\mathord{\text{\_}}, n, x\right), \mathord{\text{homClass}}\left(f\right)\right)$ equals $\mathord{\text{of}}\left(\mathord{\text{\_}}, n, \mathord{\text{push}}\left(M, f, n, x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{comp}}\left(\mathord{\text{of}}\left(\mathord{\text{\_}}, n, x\right), \mathord{\text{homClass}}\left(f\right)\right) = \mathord{\text{of}}\left(\mathord{\text{\_}}, n, \mathord{\text{push}}\left(M, f, n, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma of_comp_homClass x : comp (of _ n x) (homClass f) = of _ n (push M f n x)
```

## `comp_id`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 124)**

```lean
@[simp] lemma comp_id : comp x (homClass (𝟙 N)) = x := by apply x.induction_on .. <;> simp_all
```

## `comp_homClass_eq`

**Lemma**

$\mathord{\text{pullbackAlong}}\left(f\right)$ equals $\mathord{\text{DirectSum.map}}\left(\mathord{\text{H.map}}\left(G, f\right)\right)$.

$$
\mathord{\text{pullbackAlong}}\left(f\right) = \mathord{\text{DirectSum.map}}\left(\mathord{\text{H.map}}\left(G, f\right)\right)
$$

**Lean declaration (line 126)**

```lean
lemma comp_homClass_eq : pullbackAlong f = DirectSum.map (H.map G f)
```

## `id_comp`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 128)**

```lean
lemma id_comp : pullbackAlong (𝟙 M) x = x := by ext; simp [comp_homClass_eq]
```

## `map_id`

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 130)**

```lean
lemma map_id : map (𝟭 _) x = x := by ext; simpa using! mapExactFunctor_restrictAlong_id _
```

## `naturality`

**Lemma**

For any parameter of type $\Phi \longrightarrow \Psi$ $\eta$, parameter $x$, $\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\Phi, x\right), \mathord{\text{homClass}}\left(\eta\left(F\right)\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(\eta\left(N\right), \mathord{\text{map}}\left(\Psi, x\right)\right)$.

$$
\begin{gathered}
\forall\, \eta : \Phi \longrightarrow \Psi,\; x, \\
\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\Phi, x\right), \mathord{\text{homClass}}\left(\eta\left(F\right)\right)\right) = \mathord{\text{pullbackAlong}}\left(\eta\left(N\right), \mathord{\text{map}}\left(\Psi, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma naturality (η : Φ ⟶ Ψ) x : comp (map Φ x) (homClass (η F)) = pullbackAlong (η N)
  (map Ψ x)
```

## `smul_eq_comp`

**Lemma**

$r \cdot y$ equals $\mathord{\text{comp}}\left(y, \mathord{\text{homClass}}\left(\mathord{\text{End.asHom}}\left(\mathord{\text{CoeffAction.act}}\left(r\right)\right)\right)\right)$.

$$
r \cdot y = \mathord{\text{comp}}\left(y, \mathord{\text{homClass}}\left(\mathord{\text{End.asHom}}\left(\mathord{\text{CoeffAction.act}}\left(r\right)\right)\right)\right)
$$

**Lean declaration (line 135)**

```lean
lemma smul_eq_comp : r • y = comp y (homClass (End.asHom (CoeffAction.act r)))
```

## `comp_smul`

**Lemma**

$\mathord{\text{comp}}\left(x, r \cdot y\right)$ equals $r \cdot \mathord{\text{comp}}\left(x, y\right)$.

$$
\mathord{\text{comp}}\left(x, r \cdot y\right) = r \cdot \mathord{\text{comp}}\left(x, y\right)
$$

**Lean declaration (line 138)**

```lean
lemma comp_smul : comp x (r • y) = r • comp x y
```

## `comp_assoc_of_eq`

**Lemma**

For any parameter $z$, parameter $u$, assuming $\mathord{\text{comp}}\left(x, y\right)$ equals $z$ (denoted by $e$), $\mathord{\text{comp}}\left(x, \mathord{\text{comp}}\left(y, u\right)\right)$ equals $\mathord{\text{comp}}\left(\left(F := G\right), z, u\right)$.

$$
\begin{gathered}
\forall\, z,\; e : \mathord{\text{comp}}\left(x, y\right) = z,\; u, \\
\mathord{\text{comp}}\left(x, \mathord{\text{comp}}\left(y, u\right)\right) = \mathord{\text{comp}}\left(\left(F := G\right), z, u\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma comp_assoc_of_eq {z} (e : comp x y = z) u : comp x (comp y u) =
  comp (F := G) z u
```

## `homClass_comp_homClass_comp`

> Pulling a total Ext class back along g and then along f is pulling it back along the
> composite of f followed by g.

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{TotalH}}\left(G, G'\right)$ $u$, $\mathord{\text{pullbackAlong}}\left(f, \mathord{\text{pullbackAlong}}\left(g, u\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(f \gg g, u\right)$.

$$
\begin{gathered}
\forall\, g,\; u : \mathord{\text{TotalH}}\left(G, G'\right), \\
\mathord{\text{pullbackAlong}}\left(f, \mathord{\text{pullbackAlong}}\left(g, u\right)\right) = \mathord{\text{pullbackAlong}}\left(f \gg g, u\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma homClass_comp_homClass_comp g (u : TotalH G G') : pullbackAlong f (pullbackAlong g u) =
  pullbackAlong (f ≫ g) u
```

## `map_comp_assoc`

> `map_comp`, reassociated

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{TotalH}}\left(\mathord{\text{\_}}, K\right)$ $u$, $\mathord{\text{TotalH.comp}}\left(\mathord{\text{TotalH.map}}\left(\Phi, \mathord{\text{TotalH.comp}}\left(x, y\right)\right), u\right)$ equals $\mathord{\text{TotalH.comp}}\left(\mathord{\text{TotalH.map}}\left(\Phi, x\right), \mathord{\text{TotalH.comp}}\left(\mathord{\text{TotalH.map}}\left(\Phi, y\right), u\right)\right)$.

$$
\begin{gathered}
\forall\, K,\; u : \mathord{\text{TotalH}}\left(\mathord{\text{\_}}, K\right), \\
\mathord{\text{TotalH.comp}}\left(\mathord{\text{TotalH.map}}\left(\Phi, \mathord{\text{TotalH.comp}}\left(x, y\right)\right), u\right) = \mathord{\text{TotalH.comp}}\left(\mathord{\text{TotalH.map}}\left(\Phi, x\right), \mathord{\text{TotalH.comp}}\left(\mathord{\text{TotalH.map}}\left(\Phi, y\right), u\right)\right)
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma map_comp_assoc {K} (u : TotalH _ K) : TotalH.comp (TotalH.map Φ (TotalH.comp x y)) u =
    TotalH.comp (TotalH.map Φ x) (TotalH.comp (TotalH.map Φ y) u)
```

## `mapThenComp_comp`

**Lemma**

For any parameter $K$, $z$, parameter of type $\mathord{\text{TotalH}}\left(\mathord{\text{\_}}, K\right)$ $u$, assuming $\mathord{\text{map}}\left(\Phi, x\right)$ equals $z$ (denoted by $e$), $\mathord{\text{mapThenComp}}\left(\Phi, u, \mathord{\text{comp}}\left(x, y\right)\right)$ equals $\mathord{\text{comp}}\left(z, \mathord{\text{mapThenComp}}\left(\Phi, u, y\right)\right)$.

$$
\begin{gathered}
\forall\, K, z,\; u : \mathord{\text{TotalH}}\left(\mathord{\text{\_}}, K\right),\; e : \mathord{\text{map}}\left(\Phi, x\right) = z, \\
\mathord{\text{mapThenComp}}\left(\Phi, u, \mathord{\text{comp}}\left(x, y\right)\right) = \mathord{\text{comp}}\left(z, \mathord{\text{mapThenComp}}\left(\Phi, u, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 156)**

```lean
lemma mapThenComp_comp {K z} {u : TotalH _ K} (e : map Φ x = z) : mapThenComp Φ u (comp x y) =
  comp z (mapThenComp Φ u y)
```

## `comp_assoc_of_sq`

**Lemma**

For any parameter $z$, $w$, parameter of type $\mathord{\text{TotalH}}\left(F, G\right)$ $u$, assuming $\mathord{\text{comp}}\left(x, y\right)$ equals $\mathord{\text{comp}}\left(\left(N := N'\right), z, w\right)$ (denoted by $h$), $\mathord{\text{comp}}\left(x, \mathord{\text{comp}}\left(y, u\right)\right)$ equals $\mathord{\text{comp}}\left(z, \mathord{\text{comp}}\left(w, u\right)\right)$.

$$
\begin{gathered}
\forall\, z, w,\; h : \mathord{\text{comp}}\left(x, y\right) = \mathord{\text{comp}}\left(\left(N := N'\right), z, w\right),\; u : \mathord{\text{TotalH}}\left(F, G\right), \\
\mathord{\text{comp}}\left(x, \mathord{\text{comp}}\left(y, u\right)\right) = \mathord{\text{comp}}\left(z, \mathord{\text{comp}}\left(w, u\right)\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma comp_assoc_of_sq {z w} (h : comp x y = comp (N := N') z w) (u : TotalH F G) :
    comp x (comp y u) = comp z (comp w u)
```

## `exact_precomp`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 163)**

```lean
lemma exact_precomp {ξ : H M N e} {ζ : H G M b} (h : ∀ {n} {y : H M F n}, (∀ m e, ζ.comp (c :=
  m) y e = 0) → y = 0 ∨ ∃ a e x, ξ.comp (b := a) x e = y) (w : ζ.comp ξ rfl = 0 := by simp) :
  Exact (comp (F := F) ξ.toTotalH) (comp ζ.toTotalH) := .of_comp_of_mem_range
  (by aesop (add simp comp_assoc_of_eq)) fun y hy ↦ y.sum_support_of ▸ (comp _).range.sum_mem fun n
  _ ↦ (@h n (y n) fun m _ ↦ .trans (by apply y.induction_on .. <;> aesop (add simp of_apply))
  (congr($hy m) :)).elim (by aesop) (by simp_all [← comp_of, eq_comm])
```

## `exact_triangle`

> Long exact Ext sequence in the first variable: for a short exact sequence 0 → X₁ → X₂ → X₃ →
> 0, the triangle of total Ext groups Ext(X₃,F) → Ext(X₂,F) → Ext(X₁,F) → Ext(X₃,F), closed by
> the extension class, is exact at each vertex.

**Lemma**

For any parameter $F$, $\mathord{\text{Exact}}\left(\mathord{\text{pullbackAlong}}\left(\left(G := F\right), \mathord{\text{S.g}}\right), \mathord{\text{pullbackAlong}}\left(\mathord{\text{S.f}}\right)\right)$ holds and ($\mathord{\text{Exact}}\left(\mathord{\text{pullbackAlong}}\left(\left(G := F\right), \mathord{\text{S.f}}\right), \mathord{\text{comp}}\left(\mathord{\text{h.extClass.toTotalH}}\right)\right)$ holds and $\mathord{\text{Exact}}\left(\mathord{\text{comp}}\left(\left(F := F\right), \mathord{\text{h.extClass.toTotalH}}\right), \mathord{\text{pullbackAlong}}\left(\mathord{\text{S.g}}\right)\right)$ holds).

$$
\begin{gathered}
\forall\, F, \\
\mathord{\text{Exact}}\left(\mathord{\text{pullbackAlong}}\left(\left(G := F\right), \mathord{\text{S.g}}\right), \mathord{\text{pullbackAlong}}\left(\mathord{\text{S.f}}\right)\right) \land \mathord{\text{Exact}}\left(\mathord{\text{pullbackAlong}}\left(\left(G := F\right), \mathord{\text{S.f}}\right), \mathord{\text{comp}}\left(\mathord{\text{h.extClass.toTotalH}}\right)\right) \land \mathord{\text{Exact}}\left(\mathord{\text{comp}}\left(\left(F := F\right), \mathord{\text{h.extClass.toTotalH}}\right), \mathord{\text{pullbackAlong}}\left(\mathord{\text{S.g}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma exact_triangle F : Exact (pullbackAlong (G := F) S.g) (pullbackAlong S.f) ∧
  Exact (pullbackAlong (G := F) S.f) (comp h.extClass.toTotalH) ∧
  Exact (comp (F := F) h.extClass.toTotalH) (pullbackAlong S.g)
```

## `sectionEquiv`

> The Yoneda isomorphism from G(c) to the total Ext(ℤ[h_c], G), which is concentrated in
> degree 0; here h_c = Hom(c, −).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 182)**

```lean
def sectionEquiv G (c : C) : G c ≃+ TotalH (freeAb (reprBy c)) G :=
  (homReprEquiv ..).symm.trans ((@addEquiv₀ (AbFunctor C)
  ..).symm.trans (.ofBijective _ ⟨of_injective 0, (⟨· 0, by ext ⟨⟩ <;> subsingleton⟩)⟩))
```

## `IsCohomEquiv.bijective_totalH`

**Lemma**

For any parameter of type $\mathord{\text{IsCohomEquiv}}\left(G, f\right)$ $h$, $\mathord{\text{Bijective}}\left(\mathord{\text{TotalH.pullbackAlong}}\left(\left(G := G\right), f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomEquiv}}\left(G, f\right), \\
\mathord{\text{Bijective}}\left(\mathord{\text{TotalH.pullbackAlong}}\left(\left(G := G\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma IsCohomEquiv.bijective_totalH (h : IsCohomEquiv G f) : Bijective (TotalH.pullbackAlong (G :=
  G) f)
```

## `TotalH.cup`

> For x in total Ext(M,F), y in total Ext(N,G), with M, G of flat values, the Yoneda composite
> of M ⊗ y and x ⊗ G in total Ext(M ⊗ N, F ⊗ G).

**Definition**

define $\mathord{\text{TotalH.cup}}$ as $\mathord{\text{y.map}}\left(\mathord{\text{abTensor}}\left(M\right)\right).\mathord{\text{comp}}\left(\left(F := \mathord{\text{abTensor}}\left(F, G\right)\right), \mathord{\text{x.map}}\left(\mathord{\text{abTensor.flip}}\left(G\right)\right)\right)$.

$$
\mathord{\text{TotalH.cup}} = \mathord{\text{y.map}}\left(\mathord{\text{abTensor}}\left(M\right)\right).\mathord{\text{comp}}\left(\left(F := \mathord{\text{abTensor}}\left(F, G\right)\right), \mathord{\text{x.map}}\left(\mathord{\text{abTensor.flip}}\left(G\right)\right)\right)
$$

**Lean declaration (line 195)**

```lean
def TotalH.cup := (y.map (abTensor M)).comp (F := abTensor F G) (x.map (abTensor.flip G))
```

## `TotalH.cup_comp_homClass_left`

**Lemma**

For any parameter $\beta$, $\mathord{\text{cup}}\left(\mathord{\text{comp}}\left(x, \mathord{\text{homClass}}\left(\left(F := F'\right), \beta\right)\right), y\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{cup}}\left(x, y\right), \mathord{\text{homClass}}\left(\mathord{\text{abTensor.map}}\left(\beta, G\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \beta, \\
\mathord{\text{cup}}\left(\mathord{\text{comp}}\left(x, \mathord{\text{homClass}}\left(\left(F := F'\right), \beta\right)\right), y\right) = \mathord{\text{comp}}\left(\mathord{\text{cup}}\left(x, y\right), \mathord{\text{homClass}}\left(\mathord{\text{abTensor.map}}\left(\beta, G\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 197)**

```lean
lemma TotalH.cup_comp_homClass_left β : cup (comp x (homClass (F := F') β)) y =
  comp (cup x y) (homClass (abTensor.map β G))
```

## `TotalH.cup_comp_homClass_right`

**Lemma**

For any parameter $\gamma$, $\mathord{\text{cup}}\left(x, \mathord{\text{comp}}\left(y, \mathord{\text{homClass}}\left(\left(F := G'\right), \gamma\right)\right)\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{cup}}\left(x, y\right), \mathord{\text{homClass}}\left(\mathord{\text{abTensor}}\left(F\right).\mathord{\text{map}}\left(\gamma\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \gamma, \\
\mathord{\text{cup}}\left(x, \mathord{\text{comp}}\left(y, \mathord{\text{homClass}}\left(\left(F := G'\right), \gamma\right)\right)\right) = \mathord{\text{comp}}\left(\mathord{\text{cup}}\left(x, y\right), \mathord{\text{homClass}}\left(\mathord{\text{abTensor}}\left(F\right).\mathord{\text{map}}\left(\gamma\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 200)**

```lean
lemma TotalH.cup_comp_homClass_right γ : cup x (comp y (homClass (F := G') γ)) =
  comp (cup x y) (homClass ((abTensor F).map γ))
```

## `cup`

> For x in Ext^a(M,F), y in Ext^b(N,G), M and G of flat values, the product in Ext^{a+b}(M ⊗
> N, K): their external product pushed along μ: F ⊗ G → K.

**Definition**

Given parameter $n$, parameter $h$, define $\mathord{\text{cup}}\left(n, h\right)$ as $\mathord{\text{push}}\left(\mathord{\text{\_}}, \mu, n, \mathord{\text{y.mapExactFunctor}}\left(\mathord{\text{abTensor}}\left(M\right)\right).\mathord{\text{comp}}\left(\mathord{\text{x.mapExactFunctor}}\left(\mathord{\text{abTensor.flip}}\left(G\right)\right), h\right)\right)$.

$$
\mathord{\text{cup}}\left(n, h\right) = \mathord{\text{push}}\left(\mathord{\text{\_}}, \mu, n, \mathord{\text{y.mapExactFunctor}}\left(\mathord{\text{abTensor}}\left(M\right)\right).\mathord{\text{comp}}\left(\mathord{\text{x.mapExactFunctor}}\left(\mathord{\text{abTensor.flip}}\left(G\right)\right), h\right)\right)
$$

**Lean declaration (line 208)**

```lean
def cup {n} h :=
  push _ μ n ((y.mapExactFunctor (abTensor M)).comp (x.mapExactFunctor (abTensor.flip G)) h)
```

## `TotalH.cup_of`

**Lemma**

For any parameter $h$, $\mathord{\text{comp}}\left(\mathord{\text{cup}}\left(\mathord{\text{.of}}\left(\mathord{\text{\_}}, a, x\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, b, y\right)\right), \mathord{\text{homClass}}\left(\mu\right)\right)$ equals $\mathord{\text{.of}}\left(\mathord{\text{\_}}, n, \mathord{\text{\_root\_.cup}}\left(\mu, x, y, h\right)\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{comp}}\left(\mathord{\text{cup}}\left(\mathord{\text{.of}}\left(\mathord{\text{\_}}, a, x\right), \mathord{\text{.of}}\left(\mathord{\text{\_}}, b, y\right)\right), \mathord{\text{homClass}}\left(\mu\right)\right) = \mathord{\text{.of}}\left(\mathord{\text{\_}}, n, \mathord{\text{\_root\_.cup}}\left(\mu, x, y, h\right)\right)
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma TotalH.cup_of h : comp (cup (.of _ a x) (.of _ b y)) (homClass μ) =
  .of _ n (_root_.cup μ x y h)
```

## `cup_map`

> The external product is natural in both spaces: for α: M' → M, β: N' → N and γ = (α ⊗ β)∘γ',
> with M, M' flat, γ^*(x × y) = γ'^*(α^*x × β^*y).

**Lemma**

For any parameter $M'$, parameter $e$, $\alpha$, $\beta$, parameter $L$, parameter of type $L \longrightarrow \mathord{\text{\_}}$ $\gamma$, $\mathord{\text{γ'}}$, assuming an instance of $\mathord{\text{HasFlatValues}}\left(M'\right)$ is available and $\mathord{\text{γ'}} \gg \mathord{\text{abTensor.map}}\left(\alpha\right).\mathord{\text{app}}\left(\mathord{\text{\_}}\right) \gg \mathord{\text{abTensor.obj}}\left(M\right).\mathord{\text{map}}\left(\beta\right)$ equals $\gamma$ (denoted by $h$), $\mathord{\text{cup}}\left(\mu, x, y, e\right).\mathord{\text{map}}\left(\mathord{\text{\_}}, \gamma, n\right)$ equals $\mathord{\text{.map}}\left(\mathord{\text{\_}}, \mathord{\text{γ'}}, n, \mathord{\text{cup}}\left(\mu, \mathord{\text{.map}}\left(\left(N' := M'\right), \mathord{\text{\_}}, \alpha, a, x\right), \mathord{\text{.map}}\left(\left(N' := N'\right), \mathord{\text{\_}}, \beta, b, y\right), e\right)\right)$.

$$
\begin{gathered}
\forall\, M',\; \left[\mathord{\text{HasFlatValues}}\left(M'\right)\right],\; e, \alpha, \beta,\; L,\; \gamma, \mathord{\text{γ'}} : L \longrightarrow \mathord{\text{\_}},\; h : \mathord{\text{γ'}} \gg \mathord{\text{abTensor.map}}\left(\alpha\right).\mathord{\text{app}}\left(\mathord{\text{\_}}\right) \gg \mathord{\text{abTensor.obj}}\left(M\right).\mathord{\text{map}}\left(\beta\right) = \gamma, \\
\mathord{\text{cup}}\left(\mu, x, y, e\right).\mathord{\text{map}}\left(\mathord{\text{\_}}, \gamma, n\right) = \mathord{\text{.map}}\left(\mathord{\text{\_}}, \mathord{\text{γ'}}, n, \mathord{\text{cup}}\left(\mu, \mathord{\text{.map}}\left(\left(N' := M'\right), \mathord{\text{\_}}, \alpha, a, x\right), \mathord{\text{.map}}\left(\left(N' := N'\right), \mathord{\text{\_}}, \beta, b, y\right), e\right)\right)
\end{gathered}
$$

**Lean declaration (line 216)**

```lean
lemma cup_map {M'} [HasFlatValues M'] e α β {L} {γ γ' : L ⟶ _} (h : γ' ≫ (abTensor.map α).app _ ≫
    (abTensor.obj M).map β = γ) : (cup μ x y e).map _ γ n =
  .map _ γ' n (cup μ (.map (N' := M') _ α a x) (.map (N' := N') _ β b y) e)
```

## `TotalH.pull_twist`

> Let y be the pull-back of x along c = (ψ, β) and A, and φ an endofunctor of C'. If σ: ψ → ψφ
> has βφ∘Fσ = s∘β and Aφ∘α = Nσ∘A, then α^*(y restricted along φ) = s_*y in total Ext(N',
> F'φ).

**Lemma**

For any parameter $N$, $N'$, $\varphi$, $x$, $y$, parameter of type $N' \longrightarrow \mathord{\text{\_}}$ $A$, parameter of type $F' \longrightarrow \varphi \mathbin{\text{⋙}} F'$ $s$, parameter of type $\mathord{\text{\_}} \longrightarrow \varphi \mathbin{\text{⋙}} \mathord{\text{c.φ}}$ $\sigma$, parameter $\alpha$, assuming $y$ equals $\mathord{\text{c.pull}}\left(A, n, x\right)$ (denoted by $h$) and $\mathord{\text{whiskerRight}}\left(\sigma, F\right) \gg \mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{c.coeffHom}}\right)$ equals $\mathord{\text{c.coeffHom}} \gg s$ (denoted by $e$) and $\alpha \gg \mathord{\text{φ.whiskerLeft}}\left(A\right)$ equals $A \gg \mathord{\text{whiskerRight}}\left(\sigma, N\right)$ (denoted by $w$), $\mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), \mathord{\text{y.toTotalH}}\right)\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{y.toTotalH}}, \mathord{\text{homClass}}\left(s\right)\right)$.

$$
\begin{gathered}
\forall\, N, N', \varphi, x, y,\; A : N' \longrightarrow \mathord{\text{\_}},\; s : F' \longrightarrow \varphi \mathbin{\text{⋙}} F',\; h : y = \mathord{\text{c.pull}}\left(A, n, x\right),\; \sigma : \mathord{\text{\_}} \longrightarrow \varphi \mathbin{\text{⋙}} \mathord{\text{c.φ}},\; \alpha,\; e : \mathord{\text{whiskerRight}}\left(\sigma, F\right) \gg \mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{c.coeffHom}}\right) = \mathord{\text{c.coeffHom}} \gg s,\; w : \alpha \gg \mathord{\text{φ.whiskerLeft}}\left(A\right) = A \gg \mathord{\text{whiskerRight}}\left(\sigma, N\right), \\
\mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right), \mathord{\text{y.toTotalH}}\right)\right) = \mathord{\text{comp}}\left(\mathord{\text{y.toTotalH}}, \mathord{\text{homClass}}\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 228)**

```lean
lemma TotalH.pull_twist {N N' φ x y} {A : N' ⟶ _} {s : F' ⟶ φ ⋙ F'} (h : y = c.pull A n x) (σ : _ ⟶
    φ ⋙ c.φ) α (e : whiskerRight σ F ≫ φ.whiskerLeft c.coeffHom = c.coeffHom ≫ s) (w :
  α ≫ φ.whiskerLeft A = A ≫ whiskerRight σ N) : pullbackAlong α (map (restrictAlong φ) y.toTotalH) =
  comp y.toTotalH (homClass s)
```

## `Comparison.pull_comp_restrictAlong`

> Let c = (φ,β) compare F with F' and η: Θ' → Θ∘φ, with Θ, Θ' functors to A. For ξ in
> Ext^a(N',N) on A and x in Ext^b(N∘Θ,F), the pull-back by c, η of the Yoneda composite
> (ξ∘Θ)·x equals (ξ∘Θ')·(pull-back of x).

**Lemma**

For any parameter of type $H\left(\mathord{\text{\_}}, N, a\right)$ $\xi$, parameter $x$, $h$, $\mathord{\text{TotalH.comp}}\left(\mathord{\text{ξ.mapExactFunctor}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{Θ'}}\right)\right).\mathord{\text{toTotalH}}, \mathord{\text{c.pull}}\left(\mathord{\text{whiskerRight}}\left(\eta, N\right), b, x\right).\mathord{\text{toTotalH}}\right)$ equals $\mathord{\text{c.pull}}\left(\mathord{\text{whiskerRight}}\left(\eta, N'\right), n, \mathord{\text{ξ.mapExactFunctor}}\left(\mathord{\text{restrictAlong}}\left(\Theta\right)\right).\mathord{\text{comp}}\left(x, h\right)\right).\mathord{\text{toTotalH}}$.

$$
\begin{gathered}
\forall\, \xi : H\left(\mathord{\text{\_}}, N, a\right),\; x, h, \\
\mathord{\text{TotalH.comp}}\left(\mathord{\text{ξ.mapExactFunctor}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{Θ'}}\right)\right).\mathord{\text{toTotalH}}, \mathord{\text{c.pull}}\left(\mathord{\text{whiskerRight}}\left(\eta, N\right), b, x\right).\mathord{\text{toTotalH}}\right) = \mathord{\text{c.pull}}\left(\mathord{\text{whiskerRight}}\left(\eta, N'\right), n, \mathord{\text{ξ.mapExactFunctor}}\left(\mathord{\text{restrictAlong}}\left(\Theta\right)\right).\mathord{\text{comp}}\left(x, h\right)\right).\mathord{\text{toTotalH}}
\end{gathered}
$$

**Lean declaration (line 237)**

```lean
lemma Comparison.pull_comp_restrictAlong (ξ : H _ N a) x h : TotalH.comp
  (ξ.mapExactFunctor (restrictAlong Θ')).toTotalH (c.pull (whiskerRight η N) b x).toTotalH =
  (c.pull (whiskerRight η N') n ((ξ.mapExactFunctor (restrictAlong Θ)).comp x h)).toTotalH
```

## `Comparison.pull_cup`

> The external product is natural in the site: if a comparison (φ,β) from F to F' carries the
> pairing μ on F to μ' on F', its pull-back along η: Θ' → Θ∘φ sends x × y to the product of
> the pull-backs (F, F', N flat).

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 246)**

```lean
lemma Comparison.pull_cup [HasFlatValues F] [HasFlatValues F'] [HasFlatValues N] {μ μ'} (hμ :
  (abTensor.map c.coeffHom).app _ ≫ (abTensor.obj _).map c.coeffHom ≫ μ' = c.φ.whiskerLeft μ ≫
  c.coeffHom) (x : H (Θ ⋙ N) F a) (y : H (Θ ⋙ N') F b) h : c.pull (whiskerRight η ((abTensor.obj
  N).obj N')) n (cup μ x y h :) = cup μ' (c.pull (whiskerRight η _) a x) (c.pull (whiskerRight η _)
  b y) h := have := (congr($(mapExactFunctor_naturality (abTensor.flip.map c.coeffHom)
    (x.mapExactFunctor (restrictAlong _))).comp (mk₀ (abTensor.map c.coeffHom _ ≫ μ')) rfl))
  .symm (((cup_map (h := rfl) ..).trans (map_id _)).symm.trans (by
  simp_all [cup]; congr 2 <;> solve_by_elim [abTensor_hom_ext]))
```

## Lean context

```lean
noncomputable section

open CategoryTheory Abelian Ext TensorProduct Functor DirectSum Function H LongExactSeq

variable {C C'} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n A} [Category A]
  (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ] {f :
  N ⟶ F} {R} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)} (h : S.ShortExact)

attribute [local simp] mapExactFunctor_mapExactFunctor Comparison.pull H.map H.push
  Ext.comp_assoc

namespace TotalH

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

variable {y}

variable (Φ) in

attribute [-instance] addCommGroupH in

end TotalH

variable [HasFlatValues M] [HasFlatValues G] (x : TotalH M F) (y : TotalH N G) [HasFlatValues G']

variable {K} (μ : abTensor F G ⟶ K) (x : H M F a) (y : H N G b)

variable {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ'} {F' : AbFunctor C'} {c : Comparison F F'} {η :
  Θ' ⟶ c.φ ⋙ Θ}
```
