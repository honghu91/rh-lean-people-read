# Integral and period lattices from adelic frames

### L20 ker_frameTorsionClass_one

For the frame $1$, the finite adelic coordinates of $y$ are its diagonal image. Its torsion class is zero exactly when each coordinate is integral at the finite places, equivalently when each coordinate lies in $\mathcal O_E$. The kernel is therefore $\mathcal O_E^n$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=21#L20)

### L23 denseRange_frameCoords

The diagonal image of $E^n$ in finite adelic vectors is dense by coordinatewise density and the product topology. Multiplication by $g^{-1}$ is a continuous surjection, so the composite still has dense image. [Density of the number field in the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=24#L23)

### L26 frameTorsionClass_surjective

Represent a point in the torsion quotient by a finite adelic vector. Its preimage under the quotient map is nonempty and open because the integral vector subgroup is open. Density of the frame coordinates gives one in this preimage, so the point is attained by the torsion-class map. [Density of the frame coordinates](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l23-denserange_framecoords) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=27#L26)

### L38 toRealVectors_injective

The CM embedding is injective in every coordinate, so applying it coordinatewise gives an injective map to real vectors. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=39#L38)

### L42 toRealVectors_smul

In coordinate $i$ the CM embedding preserves multiplication, so the image of $(cy)_i$ is the product of the images of $c$ and $y_i$. Combining the coordinate equalities proves the identity. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=43#L42)

### L45 mem_classLattice

Take the vectors over the number field whose framed torsion classes belong to $S$, then map them by the CM embedding followed by $Q$. Expanding membership in this image gives the stated existence condition. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=46#L45)

### L48 realVecAction_toRealVectors

The CM embedding preserves the finite sums and products in matrix-vector multiplication. Applying $A$ to the number-field vector and then passing to infinite coordinates gives the same result as first embedding and then applying the image of $A$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=49#L48)

### L51 realVecAction_mem_frameLattice

Represent $P$ by the number-field vector $y$, so $g^{-1}y$ is integral at the finite places. Every entry of $g'^{-1}Ag$ is integral, hence it sends $g^{-1}y$ to the integral vector $g'^{-1}Ay$. Thus the real image of $Ay$ belongs to the frame lattice for $g'$. Compatibility of the real action with the embedding identifies it with the action on $P$. [The real vector action commutes with the embedding](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l48-realvecaction_torealvectors) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=52#L51)

### L54 realVecAction_apply

In the finite sum for matrix-vector multiplication, take the component at the infinite place $v$ term by term. The coefficients go to their images under $\Phi_v$ and the vector entries to their corresponding components. This gives the right side. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=55#L54)

### L58 denseRange_toRealVectors

The CM-type embedding of $E$ is dense in the space of infinite coordinates. The product of these maps has dense image under the product topology. [Density in the infinite-place embeddings](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l35-denserange_%CF%86) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=59#L58)

### L61 Typeclass instance at line 61

First take $S=0$. For a compact set $K$ in $V$, if $Q(y_\infty)\in K$ and $y$ has zero framed torsion class, then $y_\infty\in Q^{-1}K$ and $y_f\in g\widehat{\mathcal O}_E^n$. Both sets are compact, so the full adelic diagonal image of $y$ lies in a fixed compact set. Compact sets have finite preimage in the rational adelic lattice, so there are finitely many such $y$. The frame lattice meets every compact set in finitely many points, hence is discrete in the induced topology of the locally compact ambient space. [The rational lattice in the full adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l111-iscovolonelattice_ratvectors) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=66#L61)

### L68 Typeclass instance at line 68

Now suppose the class lattice for a given $S$ is discrete. A nonzero natural number $m$ kills the framed torsion class of any number-field vector $y$. Since the zero class belongs to $S$, the vector $mQ(y_\infty)$ belongs to the class lattice. Divide by $m$ in the real span to see that it contains the images of all number-field vectors under $Q$. These images are dense by density of the real vector image and the homeomorphism $Q$. Real subspaces in this finite-dimensional space are closed, so this span is the whole space. Together with the assumed discreteness, this gives the lattice property. [Every adelic torsion class is killed by a nonzero integer](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean#l34-exists_nsmul_adelictorsion_eq_zero) · [Density of the real vector image](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l58-denserange_torealvectors) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=72#L68)
