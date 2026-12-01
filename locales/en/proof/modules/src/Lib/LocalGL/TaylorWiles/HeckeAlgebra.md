# The Hecke algebra at auxiliary level

### L16 Finite dimension of the level space

The base-level data give an open subgroup $K$ and a character $\chi$ by which forms in $D.Y$ transform under translation by the $S$ component. Restrict $\chi$ to the open subgroup $K\cap\operatorname{levelOf}(L,\bot)$. Each member $k$ decomposes into the component on the $S$ side and the component outside its conjugation closure. On $D.\mathrm{formsOfLevel}(L)$ the second component acts trivially, and the first acts by $\chi(k)$. Thus our space is contained in the finite-dimensional space for this open subgroup and restricted character. [Finite dimension of forms at an open level](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean#l29-spacefinite_formtranslation_levelspace) · [Lean source · Finite dimension at the auxiliary level](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=20#L16)

### L22 Finiteness of the eigensystems at the level

For each eigensystem $x$, choose a nonzero form $f_x$ in the intersection of its isotypic space with $D.\mathrm{formsOfLevel}(L)$. Independence of the isotypic spaces makes these vectors linearly independent in the full space. Under inclusion the vectors in the level space give the same family, so they are independent there as well. Finite dimension of the level space makes the index set of systems finite. [Independence of isotypic spaces](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l107-isotypicisupindep_val) · [Finite dimension of the level space](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean#l16-baselevel%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l16) · [Lean source · A finite set of level eigensystems](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=24#L22)

### L30 BaseLevel.eventually_isOffLevel

Discard finitely many places so that $w,\bar w\notin S$ and $w\nmid\ell$. For each system $x$, choose finitely many generators of its isotypic intersection with the level space. The cofinite description of the isotypic space gives the required sphericity and eigenvalues for each generator away from finitely many $w$. On the common cofinite set, the local eigenspaces are subspaces, so the property extends to the whole intersection. Intersect these cofinite sets for the finitely many systems to obtain IsOffLevel. [Avoiding the excluded places on a cofinite set](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean#l16-eventually_notmem_star_notmem) · [Cofinite characterization of an isotypic space](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l84-isotypicmem_iff_eventually) · [Condition for a place to be off the level](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l178-baselevelisofflevel) · [Lean source · Almost every place is off the level](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=34#L30)

### L36 BaseLevel.formsOfLevel_le_levelSpace

Let $f$ be in the level space and $k$ belong to $K_f$ and be trivial on the range of $L$ and on $S$. Its components at auxiliary places are identities, so it is in `levelOf L ⊥` and the level condition gives $D.\mathrm{repOff}(k)f=f$. Since it is trivial on $S$, `repOff_eq_of_mem_trivialOn` identifies this action with the original translation. Thus $f$ is in the stated fixed space. [Lean source · The level fixed space contains the forms](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=38#L36)

### L42 BaseLevel.diagOp

Let $j$ be the summation map from the external direct sum of the isotypic spaces into the space of forms. The map $j$ is injective by `Isotypic.iSupIndep_val`. Compose a linear left inverse with the weighted sum $(f_x)_x\mapsto\sum_x\iota_\ell^{-1}(t(x))f_x$ to obtain a complex-linear endomorphism. [Lean source · Construction of the diagonal operator](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=43#L42)

### L46 BaseLevel.diagOp_apply

Regard $f\in x$ as the vector in the direct sum supported only in summand $x$. Summation sends it to $f$. Independence of the isotypic spaces and `leftInverse_apply_of_inj` show that the left inverse in the construction recovers this vector from $f$. Thus the weighted sum is $\iota_\ell^{-1}(t(x))f$. [Lean source · The scalar on an isotypic summand](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=48#L46)

### L52 BaseLevel.formsOfLevel_le_of_eigensystem

Invariance of the level space makes it spherical away from the range of $L$, the set $S$, and their conjugates. At a split place there, local spherical Hecke operators commute with translation supported on the $S$ side, so $D.\mathrm{map\_mem\_Y}$ gives preservation of $D.Y$. They also commute with auxiliary-level translation because its component there belongs to the maximal compact subgroup and the forms are spherical there. Thus the operators preserve the level space. [Commutation of the spherical operator with maximal compact translations](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l72-heckesplit_comm_of_atplace_mem)

The spherical spectral decomposition for the unitary translation action gives a spanning family of nonzero forms that are simultaneously spherical and eigenvectors at the relevant split places. Each such generator belongs to an isotypic space. It is already in the level space, so it witnesses a system in $D.\mathrm{Eigensystem}(L)$. By hypothesis every such intersection lies in $N$, so their span lies in $N$. [Spherical eigenforms span at the given level](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l46-le_span_issphericaloff) · [Isotypic space containing a spherical eigenform](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l100-exists_isotypic_of_issphericaloff) · [Lean source · Inclusion from the isotypic intersections](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=57#L52)

### L59 BaseLevel.formEnd_ext

Include the equalizer $\ker(a-b)$ of the operators into the full space of forms. The hypothesis puts every isotypic intersection with the level space in that equalizer. The spanning result therefore puts the whole level space in it, and the operators agree on every level form. [Lean source · Equality of operators from their values on isotypic intersections](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=61#L59)

### L65 BaseLevel.systemAction

The diagonal operator scales each isotypic intersection by a complex scalar, preserving it. The spanning result therefore lets us restrict it to the whole level space. Check zero, the identity, addition, multiplication, and the structural map from $O$ on each isotypic intersection. The scalar formula reduces these checks to the ring identities for $\iota_\ell^{-1}$, which also respects the structural map from $O$ by `iota_ell_algebraMap`. Equality on all the intersections gives equality on the level space, yielding the $O$-algebra homomorphism. [Lean source · The system action is an algebra homomorphism](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=68#L65)

### L72 BaseLevel.heckeAlgebra

Take the preimage under the system-action homomorphism of the subalgebra preserving integral forms. Thus a function $t$ on eigensystems is in the Hecke algebra exactly when its diagonal operator preserves all integral forms at the level. [Lean source · Definition of the Hecke algebra](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source#L72)

### L76 BaseLevel.heckeAction

Include the Hecke algebra into all system functions and apply the system-action homomorphism. By the defining membership condition, the image preserves integral forms. Restrict the codomain to $D.\mathrm{integralEnd}(L)$ to obtain the $O$-algebra action. [Lean source · Integral action of the Hecke algebra](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=77#L76)

### L80 BaseLevel.isClosed_heckeAlgebra

Expand preservation of integral forms over integral level forms $f$, points $g$ integral above $\ell$, and coordinates $i$. Each condition asks that the output coordinate mapped by $\iota_\ell$ have norm at most $1$. For fixed $f,g,i$, the chosen left inverse in the diagonal operator gives finitely many summands independent of $t$. After applying $\iota_\ell$, the coordinate is a finite linear combination of the values $t(x)$, with coefficients from the evaluated summands at $g,i$. The coordinate and its norm are therefore continuous for the pointwise topology. Each norm inequality defines a closed set, and their intersection is closed. [Lean source · Closedness of the lattice-preserving systems](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=83#L80)
