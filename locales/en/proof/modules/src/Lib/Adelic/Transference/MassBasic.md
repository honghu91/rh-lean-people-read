# Short bases, Mahler compactness, and the mass of norm-one vector classes

Let $E$ be a CM field with $f$ infinite places and let $V$ have rank $n$, Gram matrix $J$ over the field, and adelic frame $X=(X_\infty,X_f)$. Its lattice is $L=\{\xi\in E^n:X_f^{-1}\xi\in\widehat{\mathcal O}_E^n\}$. Write $\operatorname{arch}(\xi)$ for $X_\infty^{-1}\xi$ viewed as a Euclidean vector in real dimension $2fn$. Let $\lambda$ be the first minimum capped at $1$. [Characterization of the first minimum](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l27-exists_smul_mem_baselattice "Starts at the first subsection for these definitions or lemmas")

The capped first minimum equals $1$ in a definite space and is strictly positive for any frame. [Proof of positivity for an arbitrary frame](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l85-firstminimum_pos) · [Proof of the value in a definite space](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l79-one_le_firstminimum)

The covering-radius transference theorem uses the covolume to find a short vector and then projects onto its orthogonal complement. [Proof of the Euclidean covering-radius bound](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l135-weak_transference_covering_radius)

## Bounding the covering radius using trace duality

### L33 Space.exists_norm_sub_archCoords_le

Take a nonzero element $d$ of the different and put $\Lambda=\operatorname{arch}((2/d)L)$. To apply the covering-radius transference theorem, we show that every nonzero vector $x$ in the real dual of $\Lambda$ has length at least $\lambda$. At each infinite place $v$ put $t_v=X_v^{-*}(x_v/\overline{\Phi_v(d)})$. For $\xi\in L$ the real inner product is

$$
\langle x,\operatorname{arch}(2\xi/d)\rangle_{\mathbb R}
=\sum_v 2\Re\bigl(\overline{\Phi_v(\xi)}\cdot t_v\bigr).
$$

For a dual vector $x$, this sum is an integer. Put $\bar b$ in a single coordinate for any $b\in E$. Some nonzero integer multiple of the resulting vector lies in $L$. Dividing out that integer shows that the trace pairing in that coordinate takes rational values for every $b$. By nondegeneracy of the trace pairing, the vectors $t_v$ are the embedded images of a single $t\in E^n$. Since $J$ is invertible, write $t=Ja$. [Lemma · A rational trace pairing identifies a diagonal field element](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l64-exists_eq_emb_of_trace_rat) · [Lean source · Recover a vector over the field from the real dual](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=46#L33)

The integral trace condition gives $\psi_f(\bar\xi^{\mathsf T}Ja)=1$ for all $\xi\in L$. The finite frame has $X_f^*JX_f=I$, so this condition reads $\psi_f((X_f^{-1}\xi)^*X_f^{-1}a)=1$. Rational points are dense in the finite adeles, and the standard integral lattice is open. Thus $X_f^{-1}L$ is dense in that lattice, and continuity extends the character identity to every integral vector. Testing one coordinate at a time and using the duality formula for the standard finite character gives integrality of every coordinate of $dX_f^{-1}a$, hence $d a\in L$. [Lemma · Duality of the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_%CF%88f_mul_eq_one) · [Lean source · Extend the character identity by density](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=61#L52)

Recover $x_v$ from $t_v=\Phi_v(Ja)$. The matrix $X_v^*JX_v$ is diagonal with signs on the diagonal, and $\Phi_v(d)$ and its conjugate have equal absolute value. Hence $\|x\|=\|\operatorname{arch}(d a)\|$. If $x\ne0$, the lattice vector is nonzero, and its length is at least $\lambda$. The weak transference theorem in real dimension $2fn$ now gives distance at most $(2fn)^2/\lambda$ from any $u$ to $\Lambda$. [Lean source · Compare Euclidean lengths using the frame identity](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=51#L47) · [Lemma · The dual minimum bounds the covering radius](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l135-weak_transference_covering_radius)

[Lean source](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=61#L33)

### L67 The norm of the different is nonzero

The different of a number field is a nonzero ideal of its ring of integers. Its absolute norm is therefore a positive integer. [Lean source · Nonzero norm of a nonzero ideal](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=68#L67)

### L73 shortBasisConst

Set $c_N=6N(fn)^2$. Multiply the covering-radius constant $(2fn)^2$ by $N$ and then by $3/2$ to obtain the constant $c_N$ for the short basis. [Lean source · The explicit short-basis constant](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=73#L71)

### L83 Space.exists_short_basis

Let $N$ be a nonzero natural number in the different and put $C=c_N/\lambda$. We show that lattice vectors of length at most $C$ span $E^n$. Every vector over the field has a nonzero integer multiple in $L$, so it suffices to show that $L$ is contained in the $E$-span of the short vectors. The rank-zero case is immediate. In positive rank, induct on $k\ge0$ to prove that lattice vectors of length at most $C+kC/6$ belong to the span. The case $k=0$ holds by definition. [Lean source · Reduce to spanning the lattice and set up induction on length](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=91#L83)

Given $y\in L$, apply the covering-radius bound to $\operatorname{arch}(y)/N$ and obtain $a\in L$ with

$$
\|\operatorname{arch}(y-2a)\|\le N(2fn)^2/\lambda=2C/3.
$$

If $\|\operatorname{arch}(y)\|\le C+kC/6$, the triangle inequality gives $\|\operatorname{arch}(a)\|\le5C/6+kC/12\le C+(k-1)C/6$ for $k\ge1$. Thus $a$ belongs to the span by induction, and $y-2a$ is short. Adding gives $y$ in the span. By the Archimedean property some $k$ covers any given length, so we can extract an $E$-basis from the short vectors. [Lean source · Split the vector into a short part and a part covered by induction](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=96#L92)

[Lean source](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=96#L83)

### L101 Space.exists_short_basis_stdSpace

Move the standard positive definite space by a finite point $g$. Its lattice becomes $\{\xi:g^{-1}\xi\in\widehat{\mathcal O}_E^n\}$ and its infinite frame remains the standard one. Positive definiteness gives $\lambda=1$, so the short-basis theorem produces $Y$ with integral lattice coordinates and column Euclidean norms at most $c_N$. Each entry at a complex embedding is bounded by that column norm, and conjugate embeddings give the same absolute value. [Lemma · The first minimum in a positive definite space](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l79-one_le_firstminimum) · [Lean source · Apply the short-basis bound to the moved standard space](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=107#L98)

### L116 exists_rat_near_of_mem_differentIdeal

Given infinite coordinates $z$ and a finite adele $y$, additive strong approximation gives $r\in E$ with $y-r$ integral. Apply the covering-radius estimate in the standard positive definite space of rank one to $((z_v-\Phi_v(r))/\Phi_v(d))_v$. Since $\lambda=1$, some $a_0\in\mathcal O_E$ gives distance at most $(2f)^2$ to $(2\Phi_v(a_0)/\Phi_v(d))_v$. Put $a=r+2a_0$. Then $y-a$ is still integral. Multiplying each coordinate estimate by the absolute value of $\Phi_v(d)$ gives $|z_v-\Phi_v(a)|\le(2f)^2|\Phi_v(d)|$. [Lean source · Solve the finite condition first and apply the covering-radius bound at infinity](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=124#L113)

### L126 Space.exists_short_basis_matrix

Take $N$ to be the absolute norm of the different. This integer is nonzero and belongs to the different. Apply the short-basis theorem to each moved space $Vg$. Since $\mathrm{height}(g)=1/\lambda(Vg)$, the same constant $c_N$ bounds each column length by $c_N\,\mathrm{height}(g)$. [Lean source · Apply the short-basis theorem with the norm of the different](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=127#L126)

## From short bases to compactness

### L132 Space.exists_isCompact_of_bounded_frame

Let $H\subset\mathrm{GL}_n(E)$ be a subgroup and let $C$ be compact. Suppose $g$ admits an $r\in H$ with $M=Xg^{-1}X^{-1}r$ in $C$. Since $Xg^{-1}X^{-1}$ preserves $J$, we have $M^*JM=r^*Jr$. The right side is a matrix over the field, while $M^*JM$ ranges over a compact set as $M$ ranges over the given compact set. Matrices over the field embed diagonally as a closed discrete subset of the adelic matrix ring, so only finitely many Gram matrices can occur. For each realized value $T$, choose $r_T\in H$ such that $r_T^*Jr_T=T$. [Lean source · Finiteness of the Gram matrices by compactness and discreteness](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=137#L129)

Then $\gamma=r_T r^{-1}$ belongs to $H$ and preserves $J$. Its rational embedding satisfies

$$
\bigl(\mathrm{ratEmbed}(\gamma)g\bigr)^{-1}
=X^{-1}M r_T^{-1}X.
$$

The right side lies in the compact set $X^{-1} C\{r_T^{-1}X\}_T$. Intersect with the matrix image of the unitary group and take inverses. This gives the desired compact set because the matrix representation of the unitary group is a closed embedding. [Lean source · Choose the unitary translate and locate it in the compact set](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=140#L138)

[Lean source](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=140#L132)

### L147 Space.mahler_criterion

Fix a height bound $R$. Whenever $\mathrm{height}(g)\le R$, use the short-basis lemma to choose $Y\in\mathrm{GL}_n(E)$. In the frame of $Vg$, the matrix $g^{-1}X^{-1}Y$ has integral finite entries and infinite entries of absolute value at most $c_NR$. An infinite closed ball times the finite integral ring is compact. Multiplying the resulting compact matrix set by $X$ gives a compact set containing every $Xg^{-1}X^{-1}Y$. Apply the bounded-frame lemma with $H=\mathrm{GL}_n(E)$. Each such $g$ has a rational unitary left translate in one fixed compact set. [Lean source · Construct a common compact set using the short-basis bound](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=152#L142)

### L156 Space.exists_isCompact_of_definite

When all signs agree, the moved space stays definite and the capped first minimum equals $1$. Thus every $g$ has height at most $1$. Mahler's criterion at $R=1$ gives a compact set of representatives modulo the rational subgroup. [Lean source · Definiteness puts the entire group within height one](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=157#L154)

### L159 Space.exists_isCompact_finitePart

For each finite point $g_f$, consider the adelic point $(1,g_f)$. The previous lemma gives a rational left translate inside the compact representative set. The projection of that set to the finite part is compact and contains the corresponding rational left translate of $g_f$. This provides a compact representative set in the finite group. [Lean source · Project compact representatives to the finite group](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=161#L159)

### L169 Space.hasFiniteType_of_isLevel

Let $K$ be a compact open level. The coset space $G_f/K$ is discrete, so the compact representative set has finite image there. That image meets every double coset with the rational group on the left and $K$ on the right. A class stabilizer is the intersection of the rational discrete subgroup with $gKg^{-1}$. It is closed and discrete in a compact set, hence finite. These properties and the compact openness of $K$ give the finite-type condition. [Lean source · Use compactness for the class number and stabilizers](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=175#L169)

## Counting norm-one vectors

### L177 mem_stdRatPoints_iff

The finite adelic image of a rational unitary matrix has entries from the ground field. Conversely, if each entry of a finite adelic unitary matrix comes from $E$, form the matrix of its preimages. The diagonal embedding is injective and preserves conjugation, so the finite unitary equation yields the same equation over the field. The point therefore comes from a rational unitary matrix. [Lean source · Lift rational entries to a rational unitary matrix](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=180#L177)

### L182 classSum_stdRatPoints_eq_mass

Relabel any $n$-element index set as $\{0,\ldots,n-1\}$. Relabeling the matrices preserves the standard Hermitian form, the rational points, and the integral lattice stabilizer. It identifies the double cosets and their stabilizers, so the weighted class sum of the constant function is the mass in rank $n$. The orbit class-sum formula also gives this identification by taking a one-point orbit. [Lean source · Identify the standard mass by reindexing matrices](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=185#L182)

### L188 mass_pos

The identity gives a double coset. Each class has positive weight, the reciprocal of its finite stabilizer order. Hence the class sum of the constant function $1$, which is the mass, is positive. [Lean source · Positivity of the constant class sum](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=188#L187)

### L192 classSum_card_norm_one_eq_mass

Assume the CM field contains a primitive $5040$th root of unity, the stable unramifiedness condition. In the standard space of rank $j+1$, the final basis vector $e$ has Hermitian norm $1$. Witt extension over the field puts any rational norm-one vector $y$ in the rational unitary orbit of $e$. Fix a finite adelic point $g$. If $g^{-1}y$ is integral, it is an integral norm-one vector. Integral Witt extension under the stated condition carries $e$ to $g^{-1}y$, which puts it in the orbit of the integral lattice stabilizer $K$. Conversely, if $y$ belongs to the rational orbit and $g^{-1}y\in K e$, then it has norm one and satisfies the integrality condition. [Lemma · Extend orthonormal frames in the standard integral lattice](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l61-witt_ohat_of_orthonormal) · [Lean source · Express the norm and integrality tests as orbit conditions](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=213#L202)

A unitary matrix fixing $e$ acts by an arbitrary unitary matrix of rank $j$ on $e^\perp$. Under this embedding the preimages of the rational group and the integral lattice stabilizer in rank $j+1$ are the corresponding groups in rank $j$. The orbit class-sum formula therefore identifies the weighted count of norm-one vectors in rank $j+1$ with the constant class sum $M_j$ in rank $j$. [Lemma · Orbit-counting class sum for the stabilizer](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l123-classsum_card_orbit) · [Lean source · Identify the stabilizer of the norm-one basis vector](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=201#L190)

[Lean source](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=213#L192)
