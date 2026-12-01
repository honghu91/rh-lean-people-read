# The Hodge–Tate map and its product formula

### L18 PairH

Let `PairH N` be total Ext on the category of test pairs. Its first argument is the abelian-group functor obtained by composing $N$ with $(S,M)\mapsto B_{S,M}$, and its second is the scalar coefficient functor `scalarCoeff`. Total Ext is the direct sum over the cohomological degrees. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source#L18)

### L22 hodgeTateMap

For $x\in\operatorname{HodgeH}^q(N)$, restrict along `toHodgeTest` and pull back in the first argument along $B_{S,M}\to T\oplus M$. Include the resulting degree-$q$ class in total Ext and compose it with `contractionPow h`, the $h$-fold Yoneda power of the contraction class followed by projection onto exterior degree zero. Restriction, pullback, the inclusion of the degree summand, and composition are additive. Coefficient scalars are represented by degree-zero action classes. The lemmas `act_comp_contractionPow` and `comp_smul` move this action past the contraction power and factor out the scalar, proving $k$-linearity. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=25#L22)

### L29 PairH.map

The transformation $\alpha:N'\to N$ gives $N'(B_{S,M})\to N(B_{S,M})$ at each object of `pairAlg`. Precomposition with this transformation in the first argument of total Ext gives the contravariant map. Precomposition is additive, and `comp_smul` shows compatibility with the coefficient action of $k$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=30#L29)

### L34 restrictToPairs

Forget the module in the test pair along `toTest` and pull back the degree-$n$ class in the first argument along $B_{S,M}\to T$. Include it in the degree-$n$ summand of total Ext. These maps are additive. Express a scalar from $k$ as a class acting by postcomposition on the coefficients. Since restriction and inclusion of the degree summand commute with that postcomposition, the map is $k$-linear. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=36#L34)

### L38 restrictToPairs_map

Apply `Comparison.pull_comp_restrictAlong` to the degree-zero class `mk₀ α`. Pulling back along $\alpha$ on the original test category and then restricting to test pairs gives the same class as restricting first and then pulling back along the restriction of $\alpha$. Include this equality in the degree-$n$ summand of total Ext. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=43#L38)

### L46 hodgeTateMap_map

For $\alpha:N'\to N$, use `Comparison.pull_comp_restrictAlong` to move the pullback along $\alpha$ after restriction to test pairs. Include the homogeneous class in total Ext and compose with the same `contractionPow`. Associativity moves precomposition with $\alpha$ to the resulting class, yielding $\lambda_h(\alpha^\ast x)=\alpha^\ast\lambda_h(x)$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=47#L46)

### L51 hodgeTateMap_scale

The map $\operatorname{scale}(t)$ comes from $(a,m)\mapsto(a,tm)$ on test objects. By `mapExactFunctor_naturality`, after restriction to test pairs its pullback in the first argument is scaling on the form coefficients. By `scaleModule_comp_contractionPow`, composing this scaling with `contractionPow h` gives $t^h$ times the original contraction power. Associativity and `comp_smul` factor $t^h$ out of the class, giving $\lambda_h(\operatorname{scale}(t)x)=t^h\lambda_h(x)$. [The scaling formula for contraction powers](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l133-hodgetatepairscalemodule_comp_contractionpow) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=55#L51)

### L62 HodgeTatePair.cross

Fix $y$. Take the external product $x\mathbin{\mathrm{cup}}y$ in total Ext and postcompose with the degree-zero class of pointwise multiplication $T\otimes T\to T$ on the scalar coefficients. This is additive in $x$. Represent the scalar $t$ by a degree-zero map on the first coefficient factor. After the external product, it acts on the tensor product. On a pure tensor $(ta)\otimes b$, multiplication gives $(ta)b=t(ab)$. By `abTensor_hom_ext` the equality extends to the natural transformations, so the construction is $k$-linear. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=66#L62)

### L72 HodgeTatePair.contractionPow_cup

Write $\Lambda=\bigwedge_T M_{\rm test}$ for the form coefficients, $D$ for the contraction cocycle, and $u_l$ for its $l$-fold Yoneda power followed by projection onto exterior degree zero. Let $x$ have degree $a$ and let $y$ be any total Ext class. We show that the wedge product followed by $u_l$ is $\sum_{h=0}^{l}\binom lh(-1)^{(a+h)(l-h)}(x u_h)\times(y u_{l-h})$, where the product means external product followed by scalar coefficient multiplication. Induct on $l$. For $l=0$, wedging and then projecting to degree zero amounts to projecting both factors and then multiplying. On pure tensors this is multiplicativity of `ExteriorAlgebra.algebraMapInv`, so it holds on the external product classes.

For the induction step, use a cocycle $E$ from $\Lambda\otimes\Lambda$ to two copies of $\Lambda\otimes\Lambda$. At a test morphism $f$, its components are $D(f)\otimes\Lambda(f)$ and $\Lambda(f)\otimes D(f)$. Substituting the cocycle identity for $D$ into both components and expanding on pure tensors gives the cocycle identity for $E$. After composing the extension class of $E$ with $x\mathbin{\mathrm{cup}}y$, the two components are $(xD)\mathbin{\mathrm{cup}}y$ and $(-1)^a x\mathbin{\mathrm{cup}}(yD)$. To see this, tensor the objectwise splitting $v\mapsto(0,v)$ of the extension defined by $D$ with the identity on each side in turn. These lift the identity and their defects of naturality are the corresponding components of $E$. Thus `Cocycle.cohomClass_comp_eq_extClass` identifies the extension classes. In the second component, crossing the degree-one extension past $x$ of degree $a$ contributes $(-1)^a$ by `extClass_sign_comm`.

By the graded Leibniz rule `contraction_mul`, pulling one contraction back along wedge multiplication amounts to taking these two components, applying the exterior grading involution $\sigma=\operatorname{scale}(-1)$ to the first factor of the second component, adding them, and wedging. Naturality and associativity let us apply the induction hypothesis to the remaining $l$ contractions in each contribution. When the first contraction acts on $x$, its degree becomes $a+1$ and the left factor receives $j=h+1$ contractions in total, where $h$ counts the remaining ones on that factor. The sign exponent $(a+1+h)(l-h)$ becomes $(a+j)(l+1-j)$. When it acts on $y$, the left count is still $j=h$. The action of $\sigma$ on $u_h$ contributes $(-1)^h$ by `scaleModule_comp_contractionPow`. Together the sign exponents give [The graded Leibniz rule for contraction](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l525-contraction_mul)
$$
a+h+(a+h)(l-h)=(a+h)(l+1-h).
$$
For each left count $j$, the coefficients add by $\binom{l}{j-1}+\binom{l}{j}=\binom{l+1}{j}$, taking out-of-range terms to be zero at the endpoints. This proves the finite sum formula. [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=104#L72)

### L110 hodgeTateMap_cup

When restricting Hodge classes to test pairs, `Comparison.pull_cup` identifies the restriction of the product with the external product of the restrictions followed by wedge multiplication, in degree $b+a=n$. Include these classes in total Ext and compose with `contractionPow l`. By `contractionPow_cup`, the $h$-th contribution has factors $\lambda_h(x)$ and $\lambda_{l-h}(y)$ with coefficient $\binom lh(-1)^{(a+h)(l-h)}$. Hence $\lambda_l(x\wedge y)=\sum_{h=0}^l\binom lh(-1)^{(a+h)(l-h)}\lambda_h(x)\times\lambda_{l-h}(y)$. [The binomial formula for contraction powers](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean#l72-hodgetatepaircontractionpow_cup) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=113#L110)
