# Regular functions on functorial points and descent

### L15 LandsIn.mono

Since $U$ is contained in $V$, any morphism with image in $U$ also has image in $V$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L15)

### L17 landsIn_iff_mem

Every prime ideal of the local ring $B$ is contained in its maximal ideal, which represents the closed point. Opens are stable under generalization, so $z^{-1}(U)$ contains the closed point exactly when it is all of $\operatorname{Spec}B$, as in closed_point_mem_iff. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=18#L17)

### L20 LineBundle.exists_landsIn

The morphism $t$ sends the closed point of the local spectrum to a point of $Y$. The open cover of the line bundle $M$ places it in some $M.\mathrm{opens}(i)$. By landsIn_iff_mem the whole image of $t$ lies in that open. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=21#L20)

### L23 landsIn_fromSpec

The canonical morphism $h_U.\mathrm{fromSpec}:\operatorname{Spec}\Gamma(X,U)\to X$ of the affine open has image $U$. Precomposition with any morphism still gives image contained in $U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L23)

### L25 landsIn_opensRange

If the image of $t$ lies in the open image of the open immersion $c$, then IsOpenImmersion.lift factors $t$ through $c$. The resulting map $\operatorname{Spec}A\to\operatorname{Spec}R$ comes from a ring homomorphism $\phi:R\to A$ by full faithfulness of $\operatorname{Spec}$ on affine schemes. Conversely, $t=c\circ\operatorname{Spec}\phi$ has image in the open image of $c$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=26#L25)

### L28 landsIn_comp_incl

The composite factors through the inclusion of the open subscheme $U$, so its image lies in $U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L28)

### L30 landsIn_iInf

The underlying set of the infimum of finitely many opens is their intersection by coe_iInf. The image of a morphism is contained in the intersection exactly when it is contained in each $V_a$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=31#L30)

### L33 hom_ext_of_cover

Take an affine refinement of the line-bundle cover. Each affine inclusion lands in one of the original opens. The hypothesis makes the two morphisms agree when restricted to it. Apply Cover.hom_ext to the affine cover. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=35#L33)

### L40 exists_hom_of_cover

First establish compatibility. If $t:\operatorname{Spec}A\to Y$ and $s:\operatorname{Spec}B\to Y$ land in $V_i,V_j$, respectively, then $F_i(t)$ and $F_j(s)$ agree after pulling back along the two fiber-product projections. Use hom_ext_of_cover with the single top open to test on each affine point of the fiber product. Composing with the two projections gives maps of affine schemes and hence ring homomorphisms. Composing further to $Y$ gives the same point, lying in $V_j$. Compatibility identifies both sides with the $F_j$ value of this point.

Take an affine refinement of the cover $V_i=M.\mathrm{opens}(i)$. For the inclusion $u$ of each affine open choose a member $V_i$ containing its image and use $F_i(u)$. The compatibility just proved makes these maps glue by Cover.glueMorphisms to a map $f:Y\to X$. For an arbitrary $t$ landing in $V_i$, pull the refinement back to $\operatorname{Spec}A$. On each piece, the fiber-product identity, the gluing property of $f$, and compatibility identify $f\circ t$ with $F_i(t)$. Apply Cover.hom_ext to get the full equality. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=46#L40)

### L48 le_of_cover

Take $x\in U$ and let $t=\mathrm{fromSpecStalk}(x):\operatorname{Spec}\mathcal O_{Y,x}\to Y$. Its closed point maps to $x$, so landsIn_iff_mem puts $t$ in $U$. By LineBundle.exists_landsIn it also lands in a member of the cover. The hypothesis makes $t$ land in $W$, so its closed-point image gives $x\in W$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=50#L48)

### L52 Typeclass instance at L52

Quasi-compactness gives the factorization of $p$ through its scheme-theoretic image, whose inclusion is a closed immersion. An effective epimorphism is extremal, so the image inclusion in this factorization is an isomorphism by ExtremalEpi.isIso. Its ideal sheaf is zero. By the definition of the image, this is the kernel ideal sheaf of $p$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=53#L52)

### L57 PointFn.ofSection_eq

When $t$ lands in $U$, the conditional in ofSection takes the evaluation branch, giving $\mathrm{evalSection}(t,h)(s)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L57)

### L59 PointFn.ofSection_appLE

Suppose $W\subseteq p^{-1}U$ and $x$ lands in $W$. Then $p\circ x$ lands in $U$. Expand evalSection on both sides and compose the pullbacks and restrictions by appLE_comp_appLE, followed by $\Gamma(\operatorname{Spec}A,\top)\simeq A$. This identifies pulling back along $p$, restricting to $W$, and evaluating at $x$ with direct evaluation at $p\circ x$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=60#L59)

### L62 PointFn.isRegularOn_ofSection

Given $\phi:A\to B$ and a point $t$ landing in $U$, precomposition with $\operatorname{Spec}\phi$ still lands in $U$. By ofSection_appLE its evaluation is pullback of a global section. Naturality of ΓSpecIso says the resulting value in $B$ is $\phi$ applied to the value at $t$ in $A$. This is naturality under scalar change for regularity. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=63#L62)

### L65 PointFn.ofSection_map

Restriction to $V$ is pullback along $\mathrm{id}_X$ with restriction to $V$. On points landing in $V$ use ofSection_appLE. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=66#L65)

### L68 PointFn.landsIn_fromSpecStalk

The closed point of $\operatorname{Spec}\mathcal O_{X,x}$ maps to $x$. The inclusion $x\in U$ and landsIn_iff_mem give the claim. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L68)

### L70 PointFn.map_evalSection_fromSpec

The map evalSection pulls back sections on $U$ by $t$ and uses the global-section isomorphism for an affine spectrum. Apply IsAffineOpen.SpecMap_appLE_fromSpec to the affine open and identify the source affine spectrum by IsAffineOpen.fromSpec_top. This gives $\mathrm{fromSpec}_U\circ\operatorname{Spec}(\mathrm{evalSection}(t,h))=t$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=71#L70)

### L73 PointFn.point_eq_of_ofSection_eq

By ofSection_eq, equality of the values on every section makes the two evaluation ring maps equal. Take spectra and postcompose with the canonical map of the affine open $U$. By map_evalSection_fromSpec these are the original points, so they agree. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=75#L73)

### L77 PointFn.ofSection_map_fromSpec

For $t=\mathrm{fromSpec}_U\circ\operatorname{Spec}\phi$, applying the spectrum functor to the evaluation homomorphism and postcomposing with $\mathrm{fromSpec}_U$ recovers $t$ by map_evalSection_fromSpec. Cancel the open immersion and use injectivity of Spec on ring maps. The evaluation map is $\phi$, so the value is $\phi(s)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=78#L77)

### L80 PointFn.ofSection_fromSpecStalk

By landsIn_fromSpecStalk, evaluation on $U$ is defined. Expand evalSection and use fromSpecStalk_app, which sends a section to its germ at $x$. The global-section isomorphism of the affine spectrum and its inverse cancel, leaving the germ of $s$ at $x$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=82#L80)

### L84 PointFn.landsIn_basicOpen

By basicOpen_appLE, pulling back the basic open of $s$ along $t$ gives the basic open of its value on $\operatorname{Spec}A$. This is the whole spectrum exactly when that value is a unit, by the single-element case of PrimeSpectrum.iSup_basicOpen_eq_top_iff. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=87#L84)

### L89 PointFn.ofSection_appTop

Evaluation of a global section first pulls it back, then uses the global-section isomorphism for the spectrum. Pullback along a composite is successive pullback, so the formula is definitional. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L89)

### L94 PointFn.exists_ofSection_glue

Let $W=Y\times_X U$ with projections $\pi_Y,\pi_U$, and take $\operatorname{Spec}\mathbb Z[T]$ as the affine line. For an affine point $t:\operatorname{Spec}A\to W$ with $\pi_Y\circ t$ landing in $M.\mathrm{opens}(a)$, define its map to the affine line by the ring map $T\mapsto f_a(A,\pi_Y\circ t)$. The fiber-product identity makes $p\circ\pi_Y\circ t$ land in $U$. Under a change of ring, use regularity of $f_a$ on $p^{-1}U\cap M.\mathrm{opens}(a)$. To change the open in the cover, use the assumed equality on points with the same image. The two maps agree on the generator $T$, giving the compatibility of exists_hom_of_cover and a morphism $q:W\to\operatorname{Spec}\mathbb Z[T]$.

Suppose two maps $Z\to W$ have equal composite with $\pi_U$. Pull back the two covers and intersect them. By hom_ext_of_cover, compare the composites to $q$ on affine points of these intersections. The two paths on such a point have the same image in $X$ and land in $U$. The assumed compatibility makes their values on $T$ equal, so the composites agree. The map $\pi_U$ is a base change of $p$, hence flat, surjective, and quasi-compact. It is therefore an effective epimorphism by Mathlib.AlgebraicGeometry.Sites.Fpqc. Apply EffectiveEpi.desc to get $d:U\to\operatorname{Spec}\mathbb Z[T]$ with $d\circ\pi_U=q$.

Take $d^*T$ as $s\in\Gamma(X,U)$ via the global-section isomorphism of the open immersion. For an affine point $t:\operatorname{Spec}A\to Y$ in the claim, factor $p\circ t$ through $U$ and lift $t$ to $W$ by the fiber product. The descent identity and the evaluation formula for $q$ identify the value of $s$ at $p\circ t$ with the pulled-back value $f_a(A,t)$ of $T$ at the lifted point. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=104#L94)

### L110 PointFn.IsRegularOn.exists_ofSection

Use exists_ofSection_glue with $p=\mathrm{id}_X$, the cover consisting of the whole space, and the function $f$ on its single member. Regularity is the hypothesis, and equal images here mean equal points. Thus the resulting section gives $f$ on every point landing in $U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=111#L110)

### L113 PointFn.IsRegularOn.pull

If $t$ lands in $p^{-1}U$, then $p\circ t$ lands in $U$. Use regularity of $f$ at that point. Associativity of precomposition with $p$ gives the scalar-change identity for the pullback of $f$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L113)

### L115 PointFn.IsRegularOn.mono

If $V\subseteq U$, any point landing in $V$ also lands in $U$. The scalar-change identity for $f$ on $U$ therefore applies to every test point on $V$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L115)

### L117 PointFn.IsRegularOn.mul

The scalar-change identities for both $f$ and $g$ apply to any point landing in $U\cap V$. Multiply them and use preservation of multiplication by the ring homomorphism to get the identity for the pointwise product. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source#L117)

### L123 PointFn.IsRegularOn.ext_of_dominant

By exists_ofSection for regular functions, choose sections $s,s'$ representing the values of $f,g$ on $U$. For $x\in p^{-1}U$, its stalk point $t$ lands in $p^{-1}U$ and in some $M.\mathrm{opens}(a)$ by LineBundle.exists_landsIn. By ofSection_fromSpecStalk and ofSection_appLE, the germs of $p^*s,p^*s'$ at $x$ are the respective values of $f,g$ at $p\circ t$. These agree by hypothesis, so section_ext gives equality of the pulled-back sections. For quasi-compact schematically dominant $p$, p.app_injective gives injectivity of pullback on sections. Thus $s=s'$, and $f,g$ agree at every point landing in $U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean&view=source&end=128#L123)
