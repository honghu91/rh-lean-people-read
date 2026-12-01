# Isogenies, theta families, and tangent-space structures

### L30 exists_factor_through_isogeny

Let $k$ be Artinian, let $f$ be an isogeny, and let $g$ be a homomorphism into an abelian scheme. Suppose $g$ kills the kernel of $f$ on points over every finite Noetherian local $k$-algebra. The finite-kernel lemma gives $\ker f=\operatorname{Spec}S$ with $S$ finite as a $k$-module. Since the zero section is a closed immersion, vanishing of $g$ on the kernel is equivalent to the image of its defining ideal being zero in $S$. The ring $S$ is Artinian, so its localizations at primes are local factors of a finite product. They remain finite over $k$ and are Noetherian. Apply the hypothesis to points over these localizations to get zero image of the ideal in each localization. Localization detects zero, giving $g|_{\ker f}=0$. [The finite coordinate ring of an isogeny kernel](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l155-exists_finite_kernel_ring)
 
Use $f(x)=y$ as the lifting relation. The difference of two lifts lies in the kernel, so their images under $g$ agree. The map $f$ is finite, flat, and surjective, providing lifts locally for the fpqc topology. Apply exists_hom_of_rel to descend $g$ along this cover. The lifting relation respects the group law, so the descended morphism $j$ is a homomorphism. Taking $y=f(x)$ gives $f\gg j=g$. [Descent of a morphism from a local lifting relation](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean#l36-exists_hom_of_rel) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=42#L30)

### L49 finite_flat_of_quasiFinite

**Choose a base change.** The source is proper and the target separated over the base, so $f$ is proper. Together with local quasi-finiteness, IsFinite.of_isProper_of_locallyQuasiFinite makes $f$ finite. Choose an affine open $\operatorname{Spec}L$ containing the point of the zero section of $B$ over the closed point of $R$. Below the corresponding prime choose a prime $\mathfrak q$ minimal over $\mathfrak m_R L$ and set $D=L_{\mathfrak q}$. The morphism $B/R$ is smooth, so its residue-field fiber is geometrically reduced. Therefore $\mathfrak m_R D$ is radical, and by minimality its radical is $\mathfrak m_D$. Thus $\mathfrak m_R D=\mathfrak m_D$. The map $u:\operatorname{Spec}D\to B$ is the composite of localization and an open immersion, so is flat. The algebra $D$ is flat over $R$ and its structure map is local, so it is faithfully flat.
 
**Flatness after this base change.** Pull back $f$ along $u$ to get $\operatorname{Spec}P\to\operatorname{Spec}D$. The map is finite and locally of finite presentation, making $P$ a finite and finitely presented $D$-module. The projection to $A$ is a base change of the flat map $u$. Because $A/R$ is smooth, $P$ is also flat over $R$. Flatness over $R$ makes multiplication $\mathfrak m_R\otimes_R P\to P$ injective. From $\mathfrak m_R D=\mathfrak m_D$ and right exactness of tensor product, this factors as a surjection onto $\mathfrak m_D\otimes_D P$ followed by its multiplication map to the module. Thus the latter map is injective. By free_of_maximalIdeal_rTensor_injective the module $P$ is free over $D$, hence flat.
 
**Descent.** Take $q:A\times_S\operatorname{Spec}D\to B$, where $S=\operatorname{Spec}R$ and $q(a,d)=f(a)+u(d)$. For flatness, factor it as the base change of $u$ along $A$, the automorphism of $A\times_S B$ translating its second coordinate by $f(a)$, and projection to $B$. This projection is flat because $A\to S$ is flat. For surjectivity, first base change $f$ along $\operatorname{Spec}D$, then translate the first coordinate of $B\times_S\operatorname{Spec}D$ by $u(d)$, and finally project faithfully flatly to $B$. Each step is surjective. The pullback of $f$ along $q$ has equation $f(x)=f(a)+u(d)$, equivalent to $f(x-a)=u(d)$. It is thus the base change by $A$ of the already flat map $\operatorname{Spec}P\to\operatorname{Spec}D$. Faithfully flat descent gives flatness of $f$. Together with finiteness and surjectivity, this makes $f$ an isogeny. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=90#L49)

### L100 Uniformisation.linear_ext

The exponential map is additive with kernel the period lattice, so $F-G$ takes values in $u.L$. This difference is continuous. Its source $V'$ is connected and the lattice is totally disconnected, so the map is constant with its value at zero. Linearity makes that value $0$, hence $F=G$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=102#L100)

### L107 relIndex_comap_lattice

Let $F$ be an injective complex-linear endomorphism of a finite-dimensional space, with $F(L)\subseteq L$. Finite dimension makes $F$ invertible. Transport an integral basis of $L$ by $F^{-1}$ to a basis of $F^{-1}L$. In these bases, the integer matrix of $L\hookrightarrow F^{-1}L$ consists of the coordinates of the images of the original basis vectors under $F$. Thus the relative index is the absolute value of its determinant. The same matrix represents $F$ over the reals, since a basis of a full-rank lattice is a real basis. The real determinant is the field norm $\det F\,\overline{\det F}$ of the complex determinant, which is nonnegative and therefore equals the index. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=114#L107)

### L119 Uniformisation.card_torsion

Take $m\ne0$. The uniformization is surjective with kernel $L$, so the kernel of multiplication by $m$ corresponds to $m^{-1}L/L$ in $V/L$. Its cardinality equals the relative index. Apply relIndex_comap_lattice to the scalar operator $m\operatorname{id}$. The complex determinant is $m^{\dim_\mathbb C V}$, whose product with its conjugate gives $m^{2\dim_\mathbb C V}$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=124#L119)

### L135 ThetaFamily

Specify an abelian scheme $A$ over $S$ with an $\mathcal O_E$-action, a line bundle $N$ with coordinates giving a projective embedding, and a linear map $\eta$ from the level torsion to sections. Every group base change over a local ring must have the corresponding theta structure for the level Lagrangian. The Picard class of $N$ satisfies the PEL class identities and the relative dimension is abelianDim. At every local-ring point and for each integer $b$, require a Lie chart with the designated signature. Finally two affine test points are equal if their projections to $\operatorname{Spec}\mathcal O_E$ agree and the pullbacks of the coordinate line bundle along every level section agree. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=151#L135)

### L158 ThetaObject

For a fixed family $X$, an object on a test scheme $T$ is a morphism to the family base $Z$. It specifies a base change of the family. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L158)

### L166 ThetaObject.groupScheme

Pull back $X.A$ along the object morphism $x$. The fiber product carries the group law, ring-of-integers action, and abelian-scheme structure by base change. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L166)

### L170 ThetaObject.toFamily

The counit of mapPullbackAdj at $X.A$ gives the projection from the pullback to the original group scheme, viewed as a morphism over $Z$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L170)

### L172 ThetaObject.isGroupBaseChange

Apply isGroupBaseChange_counit to this counit. Its Cartesian square is the original pullback square, and its point map respects the ring-of-integers action. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L172)

### L174 ThetaObject.smoothOfRelativeDimension

Expand groupScheme. The field relative_dim specifies the relative dimension of the family. Smoothness of fixed relative dimension is preserved under base change. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=175#L174)

### L181 ThetaObject.lineBundle

Pull back $N$ and its coordinate data along $x.\operatorname{toFamily}$, the projection from the group scheme of $x$ to that of the original family. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L181)

### L183 ThetaObject.isProjEmbedding

Base change $X.\mathrm{embeds}$ along the pullback square of isGroupBaseChange to get the relative projective embedding of the object. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=184#L183)

### L188 ThetaObject.levelPoints

Use $X.\eta$ to obtain the level section of the family. Then use the linear pullback of sections for the group base change to obtain a section of the object. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L188)

### L190 ThetaObject.levelPoints_comp_toFamily

For a group base change, pullSection_comp says that the pulled-back section and the original section form a commuting square with the base map. Apply it to $X.\eta(l)$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=191#L190)

### L193 ThetaObject.hasClassLaws

Use atPoint_picClass_pull to express pullback of the object's Picard class at a point as pullback at the corresponding point of the family. Group base change respects addition, zero, and the integer-ring action. Therefore the parallelogram identity, the pairing adjoint identity, and the diagonal identity reduce to $X.\mathrm{classLaws}$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=195#L193)

### L199 ThetaObject.pairing_pow_smul_adjoint

First prove the single-factor adjoint identity. For integer $b$, compare $\langle(\beta-b)y,z\rangle$ and $\langle y,(\bar\beta-b)z\rangle$. At $b=0$ this is the PEL adjoint law. At $b=1$, use $\bar\beta=1-\beta$, symmetry of the pairing, and its change of sign under negation in one argument. The latter follows by taking the center zero in the parallelogram identity for the pairing. Applying pairing_add_add_pairing_sub at $b$ and its neighbors shows that both sides satisfy the same recurrence where the next and previous terms sum to twice the current term. Two-sided integer induction by Polynomial.Chebyshev.induct proves the one-factor identity for every $b$. Now induct on $k$. The zeroth power is the identity. In the successor step, move the existing power across by induction and then move the remaining factor across by the one-factor identity, giving the next power on the other side. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=208#L199)

### L212 ThetaObject.IsPullbackAlong

The assertion $x'=x\circ b$ witnesses pullback along $b$. Lean writes the composite in the order first $b$ and then $x$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L212)

### L220 ThetaObject.IsPullbackAlong.schemeMap

By $b\gg x=x'$, the projection from the group scheme of $x'$ to the family is a point compatible with $x$. The inverse of pointEquiv for base change along $x$ lifts it uniquely to a morphism over $S$ into the group scheme of $x$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=221#L220)

### L223 ThetaObject.IsPullbackAlong.comp_toFamily

The schemeMap is the unique lift into the pullback. Its composite to the family is the projection for $x'$ by lift_fst, the first-projection identity for the pullback lift. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=224#L223)

### L228 ThetaObject.IsPullbackAlong.isGroupBaseChange

Use the pullback squares for $x'$ and $x$ over the original family and the identity comp_toFamily. Cancellation of pullback squares shows that the group scheme of $x'$ is the base change along $b$. On points the map is the composite of pointEquiv for $x'$ into the family and the inverse of pointEquiv for $x$. The first projection characterizes this composite uniquely. It is linear, yielding the group base change. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=232#L228)

### L234 ThetaObject.IsPullbackAlong.lineBundle_eq_pull

Expand lineBundle. By comp_toFamily, pullback along the composite projection equals first pulling back to the abelian scheme of $x$ and then along schemeMap. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=235#L234)

### L237 ThetaObject.IsPullbackAlong.lineBundle_pow_eq_pull

Apply lineBundle_eq_pull and then pull_pi to commute pullback with the factors defining the tensor power of the line bundle. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=238#L237)

### L240 ThetaObject.IsPullbackAlong.levelPoints_eq_pullSection

Compare the two maps using the base-change square for $x'$. Their projections to the family are both $x'\gg(X.\eta(l))$ by levelPoints_comp_toFamily and comp_toFamily. Their other projections are the structure maps of the corresponding test point. Hence the two maps are equal. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=242#L240)

### L246 ThetaObject.exists_isPullbackAlong

Take $x'=b\gg x$. The required equality holds by reflexivity. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L246)

### L250 ThetaObject.baseHom

Compose $y$ with $\tau$ to obtain $\operatorname{Spec}R\to\operatorname{Spec}\mathcal O_E$. Contravariance of the affine spectrum gives the ring map $\mathcal O_E\to R$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L250)

### L255 ThetaObject.FullStructure

A full structure specifies an $\mathcal O_E$-linear injection from all finite-adelic torsion classes into sections of the object and extends its level points. For each ring homomorphism $\iota:R\to\mathbb C$, require a unit $\varepsilon\in\widehat{\mathbb Z}^{\times}$ for all pairings under this homomorphism. If $m$ kills the torsion classes of finite-adelic vectors $x,z$, require a scalar $c$ such that any two lifts of their translations to $N^m$ commute on every coordinate section up to the factor $c$. Require $\iota(c)=\psi_f(\varepsilon m\,\xi(x,z))$, with $\varepsilon$ embedded in the finite adeles of $E$ and $\xi$ the specified pairing. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=263#L255)

### L265 ThetaObject.IsPullbackAlong.baseHom_eq_comp

Expand baseHom using $y=\operatorname{Spec}(\phi)\gg x$. Contravariance of Spec turns the composition of schemes into $\phi\circ x.\mathrm{baseHom}$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=267#L265)

### L274 ThetaObject.exists_tangent_log

Suppose the structure map $\rho$ into the local base satisfies $\rho(\beta-b)=0$. The signature condition of $X$ supplies a Lie chart, vectors $Y,\xi$, and an index $k$ with $Y_k$ invertible. On a test ring use pointEquiv to send $x$ to the family, act by $\bar\beta-b$, and take the $k$-th tangent coordinate in the Lie chart as $\omega(x)$. If $x$ reduces to zero in the square-zero quotient, that property is preserved by the point equivalence and the scalar action. The signature formula makes the tangent action of $\bar\beta-b$ the outer product $Y\xi^{\mathsf T}$, whose image lies on the line generated by $Y$. On that line $c$ acts by the image of $\rho(c)$ in the test ring. Hence $\omega$ is semilinear as required. If $\omega(x)=0$, invertibility of $Y_k$ makes all tangent coordinates of the projected vector zero. Uniqueness in the étale chart makes the projected infinitesimal point zero. Injectivity of pointEquiv gives $(\bar\beta-b)x=0$.
 
The addition formula in the Lie chart makes $\omega$ additive on infinitesimal points. Reduction of the point to the zero section in the square-zero quotient makes the tangent-coordinate difference vanish there, so the value of $\omega$ lies in the square-zero ideal. Finally tangentCoords_comp shows that a compatible map of test rings applies to each tangent-coordinate difference. This gives the base-change formula. [Compatibility of tangent coordinates with maps of test rings](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean#l134-isetalecharttangentcoords_comp) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=290#L274)

### L292 ThetaObject.FullStructure.exists_isTranslationLift

The existence criterion for a translation lift reduces the problem to vanishing of the relevant Picard pairing for the tensor power $N^m$. By the parallelogram identity nsmul_class_pairing, replace the pairing for the tensor power by the original pairing with one argument multiplied by $m$. Since $m l=0$ and torsionPoint is linear, multiplication by $m$ gives the zero section, whose pairing is zero. This gives the lift. [Existence criterion for a translation lift](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l22-exists_istranslationlift_iff) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=295#L292)

### L300 ThetaObject.FullStructure.exists_pullback

Let $R$ be local and $\phi:R\to\mathbb C$ a local homomorphism. The new torsion map is the original torsion map followed by pullback of sections. Suppose a torsion point pulls back to zero and choose a nonzero natural number $m$ killing that point. It is a unit in $\mathbb C$, so locality makes it a unit in $R$. The zero-detection lemma for torsion sections killed by a unit gives that the original section is zero. Injectivity of the original torsion map then gives that the torsion point is zero. Compatibility with level sections follows from levelPoints_eq_pullSection. [Detecting a zero torsion section when its annihilator is a unit](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean#l50-section_eq_zero_of_torsion)
 
For any comparison homomorphism $\iota$, apply the original Weil pairing condition to $\iota\phi$. Keep its $\varepsilon$ and map the comparison scalar along $\phi$. Choose two original translation lifts by exists_isTranslationLift. Translation of the group, tensor powers of the line bundle, and coordinate sections all commute with base change, so pullback of sections preserves the resulting commutation identity. Compose each of the two arbitrary new lifts with pullback. By IsSectionLift.exists_eq_smul and constancy of global functions along the fibers, the resulting maps differ from the corresponding pullbacks of the chosen original lifts by scalar factors. Linearity extracts the same product of the two scalar factors from both orders of composition. The original identity therefore gives the required identity for arbitrary new lifts on the pulled-back coordinate sections. The pulled-back torsion map thus defines a FullStructure. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=314#L300)
