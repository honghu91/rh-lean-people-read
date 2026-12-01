# Theta coordinates, torsion points, and Appell–Humbert uniqueness

### L17 ThetaObject.IsRigid

For each Noetherian local ring $B$ and each object $y$ obtained by pulling back $x$ along a base map to it, require the abelian scheme to satisfy `HasConstFunctions`. Also require the coordinate sections of its projective embedding to span the entire section module over $B$. These conditions define rigidity. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=20#L17)

### L22 ThetaObject.obj_isThetaStructure

Restrict the level points of $x$ to the corresponding Lagrangian by the inclusion from $D.T$ into level torsion. Applying the `theta_law` of $X$ to the group-scheme base change over the local base ring gives a witness with property `IsThetaStructure`. The property of this chosen witness is the assertion. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=25#L22)

### L35 card_torsionBySet_adelicTorsion

Write $\mathcal O=\mathcal O_E$. For the identity frame, `frameTorsionClass` surjects from $E^n$ onto adelic torsion with kernel $\mathcal O^n$. The class of a column is killed by $I$ exactly when multiplication by $a$ puts its coordinates in $\mathcal O$ for every $a\in I$. By `mem_inv_iff` for the nonzero fractional ideal, this means that the vector is in $(I^{-1})^n$. Thus the torsion submodule is $(I^{-1}/\mathcal O)^n$. Since $I$ is invertible, `FractionalIdeal.quotientEquiv` and $I^{-1}I=\mathcal O$ give equal cardinalities for $I^{-1}/\mathcal O$ and $\mathcal O/I$. The latter has absolute norm $N(I)$ as its cardinality. Multiplying across coordinates gives $N(I)^{\#n}$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=46#L35)

### L57 ThetaObject.finite_flat_surjective_smul

Let $N$ be the absolute norm of $(a)$. Since $a\ne0$ we have $N\ne0$, and $N\in(a)$ gives $c$ with $ac=N$. By `IsAbelianScheme.nsmul_surjective`, multiplication by $N$ on the abelian scheme is surjective. It pulls the polarization's Picard class back to $N^2$ times itself, so `locallyQuasiFinite_of_pull_picClass` makes it locally quasi-finite. Factoring multiplication by $N$ through multiplication by $a$ followed by $c$ gives local quasi-finiteness of multiplication by $a$. Use the opposite order to infer surjectivity of multiplication by $a$ from surjectivity of the composite. The local-base criterion `finite_flat_of_quasiFinite` now makes multiplication by $a$ finite, flat, and surjective. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=64#L57)

### L68 ThetaObject.exists_apply_eq_of_torsion

Choose a positive integer $m$ killing $y$ and let $I=(m)\subseteq\mathcal O_E$. By $\mathcal O_E$-linearity, $f$ injects the adelic submodule killed by $I$ into the $m$-torsion of the abelian variety. By complex uniformization and `card_torsion`, the target has $m^{2d}$ points, where $d=\operatorname{abelianDim}(E,D.\mathrm{Index})$. By `card_torsionBySet_adelicTorsion` the source has $N(I)^{\#D.\mathrm{Index}}$ points. Since $N((m))=m^{[E:\mathbb Q]}$ and the CM degree is twice the number of infinite places, the source also has $m^{2d}$ points. Thus the injection between these finite sets is bijective and $y$ has a preimage. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=77#L68)

### L89 Uniformisation.atGeneric_add

The exponential map `expMap` is additive, so $u.\mathrm{expMap}(z+a)=u.\mathrm{expMap}(z)+u.\mathrm{expMap}(a)$. The sum translates the first point by the second. Taking the generic points gives the required composite identity. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=90#L89)

### L96 HasThetaCoords.pull

Pullback preserves linear systems. Pulling $(B,\chi)$ back along $F$ preserves symmetry of the real part. Since $F(L')\subseteq L$, the multiplier conditions of unit norm and the semicharacter law apply to $F(l),F(m)$, and the Riemann form also pulls back term by term. Each $\theta_i\circ F$ is complex differentiable, and its lattice transformation law is the original law at $F(z+l)=Fz+Fl$. The compatibility $e(Fz)=f\circ e'(z)$ identifies the original homogeneous coordinate formula with that of the pulled-back system at the new point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=99#L96)

### L103 HasThetaCoords.pow

The charts of the $m$th tensor power are intersections of $m$ coordinate charts, and their transition functions are the corresponding products, giving a linear system. By `IsAppellHumbert.nsmul` the type is $(mB,\chi^m)$. Each $m$-fold coordinate product is complex differentiable. Under a lattice translation each factor is multiplied by $\chi(l)\exp(B(l,z)+B(l,l)/2)$, so the combined factor is its $m$th power. A coordinate product is nonzero exactly when every factor is nonzero, and the coordinate ratios on that chart are products of ratios. This gives the required homogeneous coordinates. When $m=0$, the products are empty and equal to $1$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=106#L103)

### L108 HasThetaCoords.pull_translate

Pullback preserves linear systems. By `IsAppellHumbert.shift` and `thetaShift_mem`, $B$ is unchanged, the translated multiplier is $l\mapsto\chi(l)B.\mathrm{riemannPhase}(l,a)$, and the coordinates are given by `thetaShift`. At $z$ this coordinate vector is $\theta(z+a)$ times a common nonzero exponential factor. The compatibility $e(z+a)=f\circ e(z)$ and invariance of homogeneous coordinates under unit rescaling give the required coordinates of the pulled-back bundle. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=110#L108)

### L114 HasThetaCoords.mul

The charts and transition functions for the tensor product come from pairwise products of those of the two linear systems, so they still form a linear system. The identity `IsAppellHumbert.add` combines the types as $(B+B',\chi\chi')$. Multiplication by `thetaSpace.mul` makes the product of the two theta functions have this type. At every $z$, pairwise products of the coordinate vectors are homogeneous coordinates for the tensor product bundle. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=115#L114)

### L120 HasThetaCoords.exists_theta_of_isSection

For each $z$, choose a product chart $(i,a)$ containing $e(z)$. By the homogeneous coordinate conditions, this means $\theta_i(z)\ne0$ and $\theta'_a(z)\ne0$. Define
$$
G(z)=w_{ia}(e(z))\,\frac{\theta_i(z)}{\theta'_a(z)}.
$$
If another chart $(j,b)$ also contains the point, the section law for $w$ gives the transition factor $(\theta_j/\theta_i)(\theta'_a/\theta'_b)$ from $w_{jb}$ to $w_{ia}$. Substituting this factor gives the same value in chart $(j,b)$. Thus $G$ is independent of the choice, and on any of these charts the formula is equivalent to $w_{ia}=G\theta'_a/\theta_i$.

Since $e$ is holomorphic, a chart containing $e(z)$ also contains the nearby images, and $w_{ia}\circ e$ is holomorphic. The functions $\theta_i,\theta'_a$ are holomorphic and the denominator does not vanish at the point, so the expression is complex differentiable at $z$. For $l\in L$, the theta factors under translation are nonzero, so one chart works for both $z$ and $z+l$. The value of $w$ is unchanged by hypothesis. Dividing the transformation factors of $\theta_i$ and $\theta'_a$ gives
$$
\frac{\chi(l)}{\chi'(l)}
 \exp\bigl((B-B')(l,z)+(B-B')(l,l)/2\bigr).
$$
This is the prescribed theta-space law for $G$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=128#L120)

### L134 HasThetaCoords.riemannForm_eq_of_isFrame

Periodicity of $e$ for $L$ makes the everywhere invertible section $w$ periodic along $e$. Its theta representation writes it as $G\theta'_a/\theta_i$. Each $e(z)$ lies in a common chart with both coordinates nonzero, where $w$ has nonzero value. Hence $G(z)\ne0$. Apply the Appell–Humbert nonvanishing criterion to the difference type $(B-B',\chi/\chi')$ and the full lattice. The difference of Riemann forms is zero, $\chi/\chi'$ is $1$ on $L$, and $G(z)=G(0)\exp((B(z,z)-B'(z,z))/2)$. The original multipliers are units on the lattice, so they agree. Substitute the formula in the expression for the section and take $c=G(0)$. [Representing a section in theta coordinates](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l120-hasthetacoordsexists_theta_of_issection) · [Nonvanishing Appell–Humbert sections](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l91-isappellhumberteq_exp_of_ne_zero) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=141#L134)
