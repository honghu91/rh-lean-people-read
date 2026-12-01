# Total Ext, cup products, and naturality

### L20 addCommGrp_tensor_hom_ext

Regard the additive homomorphisms as $\mathbf Z$-linear maps. If they agree on every pure tensor, TensorProduct.ext' makes the linear maps equal. Then toIntLinearMap_injective and AddCommGrpCat.hom_ext give equality of the original arrows. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=22#L20)

### L26 abTensorMap

View $f,g$ as $\mathbf Z$-linear maps and apply TensorProduct.map, then forget to additive groups. It sends $a\otimes b$ to $f(a)\otimes g(b)$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=27#L26)

### L31 abTensor

Define the tensor functor on the product category. At object pair $(F,G)$ its value at $c$ is $F(c)\otimes_{\mathbf Z}G(c)$, and on arrows use abTensorMap in each component. Naturality and both levels of functor laws can be checked on pure tensors by the laws for the two factors. Finally use curryObj to form the bifunctor. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=33#L31)

### L35 abTensor_hom_ext

At each $c$, use addCommGrp_tensor_hom_ext to extend equality on pure tensors to equality of the component maps. Then apply NatTrans.ext. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=36#L35)

### L39 HasFlatValues

HasFlatValues records that $F(c)$ is $\mathbf Z$-flat for every object $c$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L39)

### L41 Type class instance

At $c'$ the composite has value $F(\phi(c'))$. Use the flatness of $F$ at $\phi(c')$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L41)

### L43 Type class instance

Fix the left factor. At each $c$ evaluate the tensor of the sum of two arrows on $a\otimes b$. By tmul_add this agrees with the sum of the tensor maps. Apply abTensor_hom_ext. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L43)

### L45 Type class instance

Fix the right factor and use add_tmul on pure tensors, then apply abTensor_hom_ext. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L45)

### L47 Type class instance

A short exact sequence evaluated objectwise remains short exact. Since $F(c)$ is flat, Module.Flat.lTensor_exact gives exactness after tensoring on the left at each object. By exact_of_app and the exact-functor criterion in ExactFunctor.exact_tfae, the left tensor functor is exact. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=49#L47)

### L51 Type class instance

Evaluate objectwise and use Module.Flat.rTensor_exact for tensoring with the right factor $F(c)$. The pointwise result and the short exact sequence criterion make the right tensor functor exact. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=53#L51)

### L59 H.add

Add two classes of the same degree in the original Ext group. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L59)

### L61 addCommGroupH

Use the original abelian group structure of Ext, with addition expressed by the definitionally equal H.add. The original structure supplies all axioms. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L61)

### L64 TotalH

Take the direct sum of $\operatorname{Ext}^n(N,F)$ over nonnegative degrees $n$. Its elements have finite support. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L64)

### L68 TotalH.comp

Use bilinearComp to take the Yoneda product of classes of degrees $a,b$ and include it in degree $a+b$. Extend this biadditive assignment in both variables by DirectSum.toAddMonoid to obtain a biadditive map on the total groups. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=69#L68)

### L71 TotalH.comp_of

On the two summands, the evaluation rule for DirectSum.toAddMonoid gives Yoneda composition in degree $a+b$. Use the given degree equality to identify this with degree $n$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=72#L71)

### L76 CategoryTheory.Abelian.Ext.toTotalH

Include the homogeneous class $x$ into the degree-$n$ component by DirectSum.of. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L76)

### L82 TotalH.map

Use the exact functor's additive map mapExtAddHom in each degree, then assemble these maps on total Ext by DirectSum.map. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=83#L82)

### L85 TotalH.map_map

On a homogeneous component the equality is mapExactFunctor_mapExactFunctor. Additivity extends the equality from zero and homogeneous generators to the whole direct sum. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=86#L85)

### L90 TotalH.mapThenComp

Apply the map on total groups induced by the exact functor $\Phi$ to $x$, then compose on the right with the fixed total class $u$ by the Yoneda product. Both operations are additive. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L90)

### L94 TotalH.comp_assoc

Both sides are additive separately in the three variables, so DirectSum.induction_on reduces the identity to homogeneous classes. The two products lie in degree $a+b+c$ and agree by Ext.comp_assoc. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=95#L94)

### L98 TotalH.homClass

View the morphism $f$ as the degree-zero class Ext.mk₀ and include it into total Ext. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L98)

### L102 TotalH.pullbackAlong

Take the fixed degree-zero class $\mathrm{homClass}(f)$ as the left Yoneda factor. This is pullback along $f$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L102)

### L104 TotalH.map_of

On a homogeneous generator, DirectSum.map applies the Ext map induced by $\Phi$ in the same degree and includes the result back into the direct sum. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L104)

### L106 TotalH.map_homClass

By map_of, reduce to degree zero and apply mapExactFunctor_mk₀. Thus $\Phi$ sends $\mathrm{mk}_0(f)$ to $\mathrm{mk}_0(\Phi f)$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L106)

### L108 TotalH.map_comp

Induct over the direct sums for $x,y$. Additivity treats zero and sums. On homogeneous classes apply comp_of, map_of, and mapExactFunctor_comp. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=109#L108)

### L113 TotalH.map_homClass_comp

Use map_comp with left factor $\mathrm{homClass}(f)$, then apply map_homClass. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=114#L113)

### L116 TotalH.homClass_comp

Compose the two degree-zero classes by comp_of. Ext.mk₀ preserves composition of morphisms, so the result is the degree-zero class of $f\mathbin{\gg}g$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L116)

### L118 TotalH.map_extClass

Reduce to the degree-one summand of the extension class. By mapExactFunctor_extClass, the exact functor sends the extension class to that of the image short exact sequence. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L118)

### L120 TotalH.homClass_comp_of

By comp_of, pulling back a homogeneous class composes on the left by the degree-zero class of $f$. This is H.map in that degree. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L120)

### L122 TotalH.of_comp_homClass

By comp_of, composing on the right with the degree-zero class of $f$ preserves the degree and applies H.push in that degree. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L122)

### L124 TotalH.comp_id

On each homogeneous component, postcomposing with the degree-zero identity returns the class. Extend by additivity to the total group. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L124)

### L126 TotalH.comp_homClass_eq

Both homomorphisms act on the degree-$n$ summand by H.map in degree $n$, by homClass_comp_of. Extensionality of direct-sum homomorphisms proves equality. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L126)

### L128 TotalH.id_comp

Use comp_homClass_eq and apply H.map_id in each degree. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L128)

### L130 TotalH.map_id

Compare direct-sum components and use mapExactFunctor_restrictAlong_id in each degree. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L130)

### L132 TotalH.naturality

Both expressions are additive in $x$, so it suffices to compare one homogeneous class. The left side pushes $\Phi(x)$ along $\eta_F$ and the right side pulls $\Psi(x)$ back along $\eta_N$. They agree by mapExactFunctor_naturality. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=133#L132)

### L135 TotalH.smul_eq_comp

On a homogeneous component, H.smul_eq_push identifies multiplication by scalar $r$ with pushforward along $\mathrm{CoeffAction.act}(r)$, which is right composition with its degree-zero class. Extend over the direct sum by additivity. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=136#L135)

### L138 TotalH.comp_smul

Use smul_eq_comp to express both scalar actions as right composition with the same degree-zero class. Then use TotalH.comp_assoc. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L138)

### L142 TotalH.comp_assoc_of_eq

Use $e$ to replace $z$ by $\mathrm{comp}(x,y)$, then apply TotalH.comp_assoc. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=143#L142)

### L147 TotalH.homClass_comp_homClass_comp

The two pullbacks compose on the left by the degree-zero classes of $g,f$ successively. Reassociate by TotalH.comp_assoc, then use homClass_comp to combine them into the degree-zero class of $f\mathbin{\gg}g$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=148#L147)

### L152 TotalH.map_comp_assoc

Expand $\Phi(x\cdot y)$ as $\Phi(x)\cdot\Phi(y)$ by map_comp, then change parentheses by TotalH.comp_assoc. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=154#L152)

### L156 TotalH.mapThenComp_comp

Expand mapThenComp, apply map_comp_assoc, then substitute $z$ for $\mathrm{map}(\Phi)(x)$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=157#L156)

### L159 TotalH.comp_assoc_of_sq

Use TotalH.comp_assoc on both sides to compose the first pair before composing on the right with $u$. Substitute the given equality $h$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=160#L159)

### L163 TotalH.exact_precomp

Let the degrees of $\xi$ and $\zeta$ be $e$ and $b$, respectively. Associativity and $\zeta\cdot\xi=0$ put the image of the first homomorphism inside the kernel of the second. Conversely, if a total class $y$ satisfies $\zeta\cdot y=0$, its degree-$b+n$ component gives $\zeta\cdot y_n=0$. Check the component formula on homogeneous generators, using $b+i=b+n$ exactly when $i=n$. By hypothesis, $y_n=0$ or there are $a,x$ with $e+a=n$ and $\xi\cdot x=y_n$. Thus each homogeneous component of $y$ is in the image of the first homomorphism. Their sum is finite and is $y$, so it too is in the image. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=168#L163)

### L173 TotalH.exact_triangle

Apply LongExactSeq.contravariant to $0\to S_1\xrightarrow{f}S_2\xrightarrow{g}S_3\to0$. The three adjacent composites vanish by $g\circ f=0$ and the two long exact sequence relations for the connecting arrow. Use exact_precomp to reduce to the homogeneous degrees. At $S_2$ and $S_1$ use L.exact_f_g and L.exact_g_delta, respectively. At $S_3$ in degree $n+1$ use L.exact_delta_f, whose preimage is in degree $n$ at $S_1$. In degree zero, injectivity of $g^*$ makes its kernel zero. This proves exactness at all three vertices. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=178#L173)

### L182 TotalH.sectionEquiv

The maps homReprEquiv and Ext.addEquiv₀ identify $G(c)$ additively with $\operatorname{Ext}^0(\mathbf Z[h_c],G)$. The free abelian representable $\mathbf Z[h_c]$ is projective, so positive-degree Ext vanishes. The degree-zero inclusion is injective by DirectSum.of_injective, and every total class is its degree-zero component included into the sum. Thus the inclusion is bijective. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=184#L182)

### L188 IsCohomEquiv.bijective_totalH

By comp_homClass_eq, pullback on total Ext is the direct sum of the pullbacks in each degree. IsCohomEquiv makes each component bijective. The component isomorphisms and their inverses give the direct-sum isomorphism. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=189#L188)

### L195 TotalH.cup

First tensor $y$ on the left by $M$ to get a total Ext class from $M\otimes N$ to $M\otimes G$. Compose with the class obtained by tensoring $x$ on the right by $G$, giving a class from $M\otimes N$ to $F\otimes G$. Both tensor functors are exact by the assumed pointwise flatness. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L195)

### L197 TotalH.cup_comp_homClass_left

By map_comp, tensoring with $G$ on the right sends the composition of $x$ with $\beta$ to the composition of $(x\otimes G)$ with the degree-zero class of $\beta\otimes G$. By associativity the last factor can be applied after the entire cup product. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=198#L197)

### L200 TotalH.cup_comp_homClass_right

By map_comp, tensoring on the left by $M$ sends the composition of $y$ with $\gamma$ to one with an intermediate degree-zero arrow $M\otimes\gamma$. Apply TotalH.naturality to $-\otimes\gamma$. Moving the arrow across the tensor class of $x$ gives $F\otimes\gamma$ at the end. Apply associativity. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=202#L200)

### L208 cup

Apply the exact functor $M\otimes-$ to $y$ and the exact functor $-\otimes G$ to $x$. Compose in that order by Yoneda composition, with degree specified by $b+a=n$. Finally push forward along $\mu:F\otimes G\to K$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=209#L208)

### L211 TotalH.cup_of

For homogeneous classes expand TotalH.cup. By map_of and comp_of the result is their homogeneous Yoneda composition in degree $b+a=n$. Use of_comp_homClass to express composition with $\mu$ as pushforward in that degree. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=212#L211)

### L216 cup_map

Let $z$ be the class obtained by tensoring $x$ by $-\otimes G$ and pushing along $\mu$. Apply mapExactFunctor_naturality to $\alpha\otimes-$ and $y$. It equates pushing $M'\otimes y$ along $\alpha\otimes G$ with pulling $M\otimes y$ back along $\alpha\otimes N$. Postcompose with $z$. Yoneda associativity and functoriality express the two pullbacks along $\alpha$ and $\beta$ by the source arrow $\gamma'\mathbin{\gg}(\alpha\otimes 1)\mathbin{\gg}(1\otimes\beta)=\gamma$. Thus pulling back each factor of the product gives the same class as pulling back the product along $\gamma$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=220#L216)

### L228 TotalH.pull_twist

Expand $y=c.\mathrm{pull}(A)(x)$. Apply Comparison.pull_whiskerRight to $\sigma:\psi\to\phi\mathbin{\gg}\psi$. It exchanges pushforward along the coefficient map $\sigma_F$ with pullback along the source map $\sigma_N$. The coefficient square gives $\beta\mathbin{\gg}s=\sigma_F\mathbin{\gg}\phi^*\beta$, and the source square gives $\alpha\mathbin{\gg}\phi^*A=A\mathbin{\gg}\sigma_N$. Composition of restrictions expresses both sides as the same pullback. Include into the total group. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=232#L228)

### L237 Comparison.pull_comp_restrictAlong

Restriction along a site functor preserves Yoneda composition. Apply mapExactFunctor_naturality to $\xi$ and the natural transformation between the restriction functors induced by $\eta$. This exchanges pushforward along $\eta_N$ at $N$ with pullback along $\eta_{N'}$ at $N'$. Postcompose with the restricted class $x$ and the coefficient map. Associativity and composition of restrictions give the two Comparison.pull expressions. Include into degree $n$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=241#L237)

### L246 Comparison.pull_cup

Restrict $x,y$ along $c.\phi$ and then push along $\beta=c.\mathrm{coeffHom}$ to give $x',y'$. Restriction commutes with pointwise tensor products and preserves Yoneda composition by mapExactFunctor_comp. Apply mapExactFunctor_naturality to $-\otimes\beta$ and the restricted class $x$ to move the intermediate coefficient arrow of $y'$ across $x$. The final coefficient composite becomes $(\beta\otimes\beta)\mathbin{\gg}\mu'$. By $h_\mu$ it equals the restricted $\mu$ followed by $\beta$. Thus the pushforward of the restricted product is the product of $x',y'$ with pairing $\mu'$.

On the source, the action of $\eta$ on $N\otimes N'$ is the arrow $\eta_N\otimes\eta_{N'}$, as can be checked on pure tensors. Apply cup_map to replace pullback along that arrow by pullback on the two factors. Removing the identity pullback gives the claim. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=253#L246)
