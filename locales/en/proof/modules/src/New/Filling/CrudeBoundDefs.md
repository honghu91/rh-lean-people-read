# Congruence conditions and geometric sets for the crude bounds

The filling argument uses reduction at auxiliary places, pairings of frame vectors, and size in the archimedean boxes. Define these conditions for use in the estimates. [Reduction conditions](#l16-fillingreduction_apply_congr "Starts at the first subsection for these definitions or lemmas")

## Vector stabilizers at auxiliary places

### L16 Filling.reduction_apply_congr

Two integral matrices have equal entries at $(a,b)$. Map the equality into the residue field at $w$. Because reduction is entrywise, the reduced entries remain equal. [Lean source · Reducing equal entries to the residue field](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=17#L16)

### L19 Filling.exists_reduceAboveG_eq

For each chosen place $w$ and Boolean index $b$, choose an integral lift $a_{w,b}$ of the prescribed residue $t_{w,b}$. Let $e_w$ be the idempotent equal to $1$ at $w$ and $0$ at all other finite places. For direct reduction use $a_{w,0}e_w$. For conjugation before reduction use $\overline{a_{w,1}e_w}$, supported at $\bar w$. Sum these integral adeles to obtain $y$. The chosen places are distinct and disjoint from their conjugates. Hence each prescribed direct or conjugate reduction sees only its own summand, which gives $t_{w,b}$. [Lean source · Lifting each residue using its place idempotent](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=23#L19)

### L27 Filling.vectorFixer

Let $w$ be chosen and $v$ a nonzero vector of frame coordinates. Embed $v$ into the full space by the frame inclusion matrix. For the reduced matrix $s$, if the Boolean is false require its component at $w$ to fix this vector. If it is true require the inverse transpose conjugated by the Gram matrix to fix it. Both groups are pullbacks of the general linear stabilizer of the vector along a group homomorphism. [Lean source · Pulling back a vector stabilizer](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=29#L25) · [Conjugate reduction and the inverse transpose](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l130-intgl_map_reduceaboveg)

### L33 Filling.FixesNormAtLeast

Choose a finite set among the chosen places over the two auxiliary primes and their conjugates. If the product of their residue-field cardinalities is at least $x$ and $s$ fixes some nonzero frame vector at each place, write $\mathrm{FixesNormAtLeast}(s,x)$. The fixed vector may vary with the place. [Lean source · Defining the norm-product bound and the local fixed-vector conditions](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=34#L31)

### L38 Filling.fixingSet

Prescribe fixed vectors at a set $\Sigma$ of places chosen over the first auxiliary prime. Require $s$ to fix the corresponding vector at each place in $\Sigma$. If $\Sigma$ contains all the chosen places over the first prime, this is the full condition. Otherwise also require a chosen place over that prime at which every leading minor of the frame-product matrix of $s_w$ is nonzero. [Lean source · Fixed vectors and nonzero leading minors](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=39#L36)

## Links and frame conditions

### L45 Filling.zFormPair

Take the row for $z$ in the middle Gram matrix and put two copies of it into block diagonal form. Applied to a pair of middle vectors it gives their respective pairings with $z$. [Lean source · Block diagonal matrix with two copies of the $z$ row](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=45#L43)

### L51 commonLink

Intersect the links of $\gamma$ and $\gamma'$. Intersect again with the kernel of the preceding matrix to require that both components be orthogonal to $z$. Project to the $X_0$ coordinates of the first component. The image is the common link. [Lean source · Intersecting the links and projecting onto $X_0$](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=52#L49)

### L56 HasCommonFlagVector

Choose coefficient vectors $x,y$ for the frame $F$ and its image $\gamma F$. Both use only frame vectors through index $a$, with coefficients $c,c'$ at index $a$. The equality $Fx=\gamma Fy$ means that the two flags share a vector at that level with the prescribed leading coefficients. [Lean source · Coefficients of the common flag vector](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=57#L54)

### L61 IsNormalForm

For every $a\ge j$ require a common vector as above with leading coefficients given by the same $c$ and by $1$. Require $c$ to satisfy $c\bar c=1$. This defines normal form at level $j$. [Lean source · One unit-modulus coefficient for the common vectors at all indices](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=62#L59)

### L68 Filling.ratGram

The rational form pairs the two outer directions by hyperbolic pairs and uses the middle form on $X_0\oplus Ez$. Its block Gram matrix is $\mathrm{ratGram}$. [Lean source · Rational Gram matrix of the full space](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=68#L66)

### L72 Filling.linkForm

On the direct sum of two middle spaces take the first form minus the second. The Gram matrix $\operatorname{diag}(T,-T)$ tests orthogonality of link subspaces. [Lean source · The difference form for the links](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=72#L70) · [A link equals its orthogonal complement](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal)

### L76 Filling.classCoord

The lattice basis matrix of class $c$ carries lattice coordinates into the rational frame. Its inverse sends those coordinates back to the lattice basis of $c$ and defines $\mathrm{classCoord}(c)$. [Lean source · Inverting the lattice basis of the class](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=76#L74)

### L80 Filling.classCoordX₀

For a vector of $X_0$, first apply the inverse class representative $c^{-1}$ and then the middle lattice change-of-basis matrix $C$. Thus the standard $X_0$ basis vectors are the columns of $C c^{-1}$ in the middle lattice coordinates of the class. [Lean source · Restricting the lattice coordinates to $X_0$](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=80#L78)

### L85 Filling.countWeight

Write $\overline{\mathcal S}$ for the finite reduction image of the Bessel subgroup, $C$ for the set of column classes, and $\tau$ for the tail scale. At layer $i$ the counting weight is $|\overline{\mathcal S}|\,|C|\,N^{-k f}(2\tau^2)^i$. Its factors account for the reduction image, the classes, and the scale at that layer. [Lean source · Definition of the counting weight](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=86#L82)

### L92 Filling.HasLevel

Level $j$ requires normal form and a nonzero $j$th leading minor. For $j\le\varrho$ the frame discriminant must be zero, while for $j>\varrho$ it must be nonzero. [Lean source · Normal form, the leading minor, and the discriminant](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=93#L90)

### L97 Filling.CongruentTerms

Fix the two end column classes $c,c'$. Rational elements $\gamma,\gamma'$ are congruent terms if there is a single finite residue class $s$ for which both are terms over $(c,s,c')$. [Lean source · Congruent terms share the same finite residue class](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=98#L95)

### L102 Filling.termDiscNorm

Take the complex absolute value of the frame discriminant $\mathrm{termDisc}(\gamma)$ at each infinite place and multiply. This gives $\mathrm{termDiscNorm}(\gamma)$. [Definition of the frame discriminant](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l167-fillingtermdisc) · [Lean source · Multiplying the infinite-place absolute values of the discriminant](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=102#L100)

## Archimedean boxes and phases

### L106 Filling.boxedPoints

Take the archimedean points $y$ for which each component $y_v$ lies both in the frame box at the prescribed scale and in the Bessel cutoff region. This controls the frame sizes and the cutoff support simultaneously. [Bessel cutoff region](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l33-incut) · [Lean source · Intersecting the frame box with the cutoff region at each place](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=107#L104)

### L111 Filling.IsNear

A rational element $\gamma$ is near if some $y$ in the box also has $\gamma_\infty^{-1}y$ in the box. Equivalently, the archimedean box meets its left translate by $\gamma_\infty$. [Lean source · Requiring the original and moved point to lie in the box](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=111#L109)

### L115 Filling.CharsAgree

For rational unipotent elements $u,u'$ with $u\gamma=\gamma u'$, require equal values of the finite unipotent character on $u$ and $u'$. This says that on $\mathcal U\cap\gamma\mathcal U\gamma^{-1}$ the character agrees with the character pulled back by the inverse of conjugation by $\gamma$. [Lean source · Comparing character values on rational elements related by conjugation](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=116#L113)
