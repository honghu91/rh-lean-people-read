# Principal levels, split-place isogenies, and complex points of the universal family

### L20 levelGU_inf_one

Elements of the principal level $K(\mathfrak N)$ are integral unitary similitudes. Since no prime contains $1$, mem_levelGU_of_local places all these elements in $K(1)$. Intersecting with that group leaves the original level. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=21#L20)

### L25 exists_level_conj_mem

For each pair $(\mathfrak m,g)$ in the original finite set or equal to $(1,1)$, conjugation $k\mapsto g^{-1}kg$ is continuous at the identity. Both level parameters are nonzero, so the intersection of the two integral congruence conditions is an open identity neighborhood. Intersect the finitely many inverse images. By exists_congruenceGL_subset, this intersection contains a principal congruence neighborhood at some level $m\ne0$. Conjugation preserves $GU$, so an element of $K(m)$ satisfies both required level conditions after conjugation. For the added pair $(m,1)$, the second condition is membership in the original level and the first already follows from $(1,1)$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=32#L25)

### L36 NonzeroTorsion

NonzeroTorsion consists of the nonzero elements in the submodule of adelic torsion killed by the nonzero element $\mathfrak m$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L36)

### L38 finite_torsionBy

Being killed by $\mathfrak m$ is equivalent to being killed by the principal ideal $(\mathfrak m)$. By card_torsionBySet_adelicTorsion the cardinality of this submodule is a nonzero power of the ideal norm, giving finiteness of its type. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=40#L38)

### L42 Finite index of the intersection of principal levels

Since $\mathfrak m\ne0$, its principal congruence condition gives an open subgroup of the compact group $\mathrm{GL}_n(\widehat O_E)$ and hence has finite index there. Restricting to its intersection with the subgroup $K(\mathfrak N)$ preserves finiteness of the relative index. This is the index of the subgroupOf construction in this case. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=44#L42)

### L56 exists_residue_torsion_emb

Lift the residue-field vector $x$ to an integral vector $\tilde x$. Form the finite-adelic vector $v$ with component $\varpi_w^{-1}\tilde x$ at $w$ and zero elsewhere. The criterion v_uniformizer_inv_mul_le_one_iff says that $[v]=0$ exactly when $\tilde x$ reduces to zero modulo $w$. Thus taking the torsion class has the same kernel as the surjection onto the residue-field vector space. The quotient equivalence for that surjection yields a well-defined injection $\rho$.
 
The ideal $w$ kills the image of $\rho$. By card_torsionBySet_adelicTorsion and the size of the residue field, both the image and the whole torsion submodule have $q_w^n$ elements, so they agree. Applying an integral matrix $g$ keeps the vector supported at $w$ and changes its numerator to $g_w\tilde x$. The same integrality criterion says that its torsion class is zero exactly when $\bar g_w x=0$, or equivalently when $x$ lies in the corresponding residueKer. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=71#L56)

### L79 smul_torsionClass_eq_zero_iff

Scalar multiplication on the quotient is componentwise multiplication by $a$. The resulting class is zero exactly when every component is integral. Apply multiplicativity of the valuation and identify the local valuation of $a$ with $u.\mathrm{intValuation}(a)$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=81#L79)

### L83 heckeIsogeny_inv_at_eq_basicCosetRep

The splitting condition in safety makes the place below $w$ in the quadratic subfield different from its conjugate. Thus the central scalar is $1$ at $w$. The operator conjAtSplit takes inverse transpose at $w$, so its application after transposition gives the inverse of basicCosetRep. Taking the inverse of the whole isogeny matrix recovers that representative. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=85#L83)

### L87 heckeIsogeny_inv_mulVec_of_ne

Taking the component at $u$ commutes with matrix-vector multiplication. The hypothesis on the place below it makes the central scalar equal to $1$ there and excludes $u$ from the conjugate of $w$. The local embedding is the identity by evalAt_conjAtSplit_of_ne, so the inverse action fixes that component of the vector. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=90#L87)

### L92 isScalarFrame_heckeIsogeny

Write $j$ for the residue-field dimension of $C$. Use finIdeleAbs_adeleNorm to compute the absolute value of the inverse central scalar at $w$. The local norm formula gives $q_w^j$. By centralScalar_mem_GU the central part is a scalar frame for the rational multiple with that factor. Multiplication by the other factor, which is unitary, preserves this frame identity. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=95#L92)

### L97 heckeIsogeny_torsionClass

Write $g$ for heckeIsogeny and $t=D.\beta-b$. Suppose $[v]$ is in the given level torsion submodule. At primes containing $\mathfrak N$, safety and L87 give equality of the components of $g^{-1}v$ and $v$. At all other primes, $\mathfrak N$ is a local unit, so $v$ is integral there. The matrix $g^{-1}$ is integral entrywise, hence the difference is integral too. Passing to the quotient gives $[g^{-1}v]=[v]$.
 
Now suppose $t^N[v]=0$ and $[g^{-1}v]=0$. At $w$, L83 makes the latter condition integrality of $A v_w$, where $A$ is basicCosetRep. The basic double-coset condition gives integrality of $\varpi_w A^{-1}$ and hence of $\varpi_w v_w$. Thus every $a\in w$ makes $av_w$ integral. At $u\ne w$ with $t\notin u$, the element $t$ is a local unit, and the first torsion condition makes $v_u$ integral. If $t\in u$, the place $u$ cannot lie above the conjugate of the place below $w$. Indeed, $D.\beta$ comes from the quadratic subfield, so conjugating the contracted containment would put $\overline{D.\beta}-b$ in $w$, contrary to coprimality. Thus L87 gives $v_u=(g^{-1}v)_u$, which is again integral. At every place multiplication by an element $a\in w$ therefore makes the vector integral, so $[v]$ is killed by that ideal. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=113#L97)

### L126 UniversalFamily

The universal family specifies a Dedekind base ring $R$, a base scheme over it, and a theta family. The base has a projective embedding and is smooth of relative dimension $|D.\mathrm{Index}|-1$. Every analytic-family parameter gives a complex point and a corresponding torus model. Require holomorphic dependence on the analytic parameter and uniformization variable, and density of these complex points in the base. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=136#L126)

### L143 Limits of finite discrete diagrams in the slice category

A finite discrete limit is a finite product. The category $\mathrm{Over}(S)$ has these products, giving HasLimit from its existing limit instance. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L143)

### L147 ThetaFamily.fibrePower

The fibrePower is the finite product of copies of the abelian scheme $X.A$ indexed by $\kappa$, taken in the slice over the base scheme. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L147)

### L151 ThetaFamily.proj

Take the projection of the slice product to component $i$, then take its underlying scheme morphism. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L151)

### L155 ThetaObject.pointOf

Apply the point equivalence for group base change to $Q_i$ to obtain the components in the abelian family over the same base point. The product universal property in the slice gives a unique product point. Take its underlying scheme morphism. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=156#L155)

### L163 ThetaFamily.IsPointOf

A witness for IsPointOf consists of a period map for the frame and reflection and its TorusModel. The model maps the nonzero $\mathfrak m$-torsion classes and the points $P_i$ to sections of the abelian scheme. The product point constructed from these by L155 must equal $t$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=165#L163)

### L167 ThetaObject.pointOf_hom

L155 constructs a morphism in the slice. Its composite with the structure map of the product is therefore the prescribed base point $y$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=168#L167)

### L170 ThetaObject.pointOf_proj

By the universal property, projection of the product map to component $i$ recovers the given arrow. On the underlying schemes, the point equivalence for group base change makes this the composite from $Q_i$ to the family. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=171#L170)

### L175 UniversalFamily.datumPoint

The lemma exists_ball_family places the period data of $a$ in an analytic family over a ball and recovers the original data at parameter zero. Use the universal family's model there to construct the point from the torsion sections and the $P_i$ by L155. This existence permits choosing a datumPoint. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=176#L175)

### L178 fibrePower_ext_iff

Equal points have the same composite with the structure map and the same components. Conversely, the common base point puts the two morphisms in the same slice category. Equality of all product projections gives equality by the product universal property. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=179#L178)

### L188 ThetaFamily.IsPointOf.of_generic

The model condition on the generic point and L167 identify the object there with the pullback of the arc object to the generic point. The lemma exists_model_over_arc extends the model over the arc and makes its torsion and uniformization points agree at the generic point. By L167 and L170 the two product points therefore agree generically. The generic-point map is schematically dominant and the target is separated over the base. Apply ext_of_isDominant_of_isSeparated to get equality over the arc, giving the witness. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=191#L188)

### L196 ThetaFamily.IsPointOf.eq_iff

First suppose $s=u$. By L178 the base objects and all marked points agree. Applying exists_matrix_of_hom to the identity on the base object gives $z\in\mathrm{GL}_n(E)$. It conjugates the reflections, preserves the Riemann forms, and compares the uniformizations by the action of $z$. Put $k=b.x^{-1}za.x$. By torsionPoint_comp, comparison on torsion classes is multiplication by $k$. Injectivity of the full torsion structure makes $k$ and $k^{-1}$ carry integral vectors to integral vectors. Test on the standard basis to obtain entrywise integrality of both. The equality of polarizations and the nondegenerate trace pairing make the two polarization matrices agree after conjugation by $z$. Their frame identities then give the scalar-frame factor $1$ for $k$, proving $k\in GU$.
 
The full level marking makes $k$ fix the torsion classes killed by $\mathfrak N$. The fiber power has a coordinate for every nonzero $\mathfrak m$-torsion class, so equality of the product points makes $k$ fix each such class, and the zero class is fixed as well. For either level parameter $d$, use this invariance on the class of $d^{-1}e_j$. It makes $(k-I)e_j$ lie entrywise in $d\widehat O_E$, giving $k\in K(\mathfrak N)\cap K(\mathfrak m)$. Finally, all $P_i$ have the same images. Comparing the uniformizations by $z$, this says that each difference $zP_i-P'_i$ lies in the target frame lattice. Together these give IsLevelIso.
 
Conversely, let $z$ satisfy the level, reflection, and lattice conditions. The level condition gives integrality and scalar-frame factor $1$ for the inverse matrix. Applying exists_isogeny gives a ring-of-integers-linear isogeny preserving the Picard class and comparing the uniformizations, with action $k$ on torsion classes. If $k-I$ is divisible entrywise by $d$, then $k$ fixes every $d$-torsion class, since $(k-I)v$ results from applying an integral matrix to the integral vector $dv$. At $d=\mathfrak N$ this gives level-point compatibility. The rigidity result eq_of_hom then gives equality of the base objects and compatibility of the isogeny with the family maps. At $d=\mathfrak m$ the torsion components of the product agree. The lattice condition gives equality of all the $P_i$ components. L178 gives $s=u$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=232#L196)

### L238 UniversalFamily.GraphClosure

For each $a$, take product coordinate $j$ to be datumPoint for $a$ acted on by $g_j$ and marked at level $\mathfrak m_j$. GraphClosure is the reduced closure of these tuples of complex points in the finite product of the corresponding fiber powers. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L238)

### L242 UniversalFamily.isPointOf_datumPoint

The point datumPoint was chosen from the existence statement for IsPointOf, so it satisfies the property by choice. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L242)

### L244 UniversalFamily.IsPt.eq_datumPoint

Both $u$ and datumPoint are model product points for the same $a$. The identity $z=1$ satisfies the level, reflection, and lattice conditions of L196, so the points are equal. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=245#L244)

### L247 UniversalFamily.datumPoint_eq_iff

Morphisms in the slice agree exactly when their underlying morphisms agree. By L242 both underlying points come from their respective models. Apply L196 to them. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=248#L247)

### L250 Projective embedding of the abelian family

The ThetaFamily data supply a linear system giving a projective embedding of the abelian scheme. Use that system as the witness for HasProjEmbedding. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L250)

### L252 Projective embedding of the fiber power

All factors have projective embeddings by L250. Use the identity as the fiber power's closed immersion into itself and apply HasProjEmbedding.pi. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L252)

### L254 Projective embedding of the graph closure

GraphClosure has a closed immersion into the product of the fiber powers. All factors have projective embeddings by L252, so HasProjEmbedding.pi gives projectivity of the closure. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L254)

### L256 UniversalFamily.GraphClosure.exists_level_point_eq

Apply L25 to the finite image of $\gamma$ to choose a principal level $m$. If $z$ gives an isomorphism of $a,b$ at this level, the level matrix after applying each $g_j$ is the original one conjugated by $g_j$. It belongs to $K(\mathfrak N)\cap K(\mathfrak m_j)$. The reflection condition persists. The original marked-point difference is in the frame lattice of $b.x$. Since $g_j^{-1}$ is integral, realVecAction_mem_frameLattice puts it in the frame lattice of $b.x g_j$ as well. By L247 each product coordinate agrees. The reduced closure embeds in the product, so equality on all coordinates makes its points equal. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=261#L256)

### L266 UniversalFamily.fibrePower_spec

The index set of nonzero torsion classes killed by $1$ is empty, leaving $\nu$ factors of the abelian family. Construct the finite product inductively. With zero factors its structure map is the identity. Each new factor base changes the smooth morphism of the abelian scheme along the preceding product. Relative dimensions add, so the product is smooth over the universal base of relative dimension $\nu\,\mathrm{abelianDim}$. Composing with the smooth map of the universal base to $R$ gives relative dimension $|D.\mathrm{Index}|-1+\nu\,\mathrm{abelianDim}$.
 
The model complex points are dense in the universal base. For such a base point and a complex point of its fiber, choose preimages componentwise using surjectivity of the model uniformization. Use these as the $P_i$. By L178 and L244 the resulting datumPoint is the chosen point of the fiber. The density lemma for fibers of a smooth morphism gives density of the datumPoints in the total space.
 
Apply multiplication by $\alpha_i$ on factor $i$. The product universal property gives an endomorphism over $R$. In a model of datumPoint, equivariance of uniformization identifies this action with multiplication of $P_i$ by $\alpha_i$ in the analytic data. Compare all projections by L178 and use L244 to get the stated action on points. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=281#L266)
