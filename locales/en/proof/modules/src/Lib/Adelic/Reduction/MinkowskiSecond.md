# Lattice-point counts in the adeles and Minkowski's second theorem

Let $E$ be a CM field, let $f$ be the number of infinite places, let $d_E$ be the root discriminant, and let $n$ be the number of coordinates. Put $\mathcal O=\widehat{\mathcal O}_E$ and write $|\det y|_{\mathbb A}$ for the determinant modulus of $y\in\mathrm{GL}_n(\mathbb A_E)$. The proof averages lattice-point counts under translation and then controls the product of basis-vector lengths by replacing one basis vector. [Minkowski's second theorem over the adeles](#l161-minkowski_second)

## Averaging over translates and finding a nonzero vector

### L18 eq_zero_of_norm_Φ

If an algebraic integer $x\ne0$, the absolute value of its field norm is a positive integer. If $|\Phi_v(x)|<1$ at every infinite place, the conjugate embeddings obey the same bound. The product of the absolute values at all embeddings is less than $1$, contradicting the positive integer norm. Thus $x=0$. [Lean source · Using the lower bound on the largest conjugate of a nonzero algebraic integer](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=20#L18)

### L27 lintegral_encard_rat_points

Let $S\subset\mathbb A_E^n$ be measurable. Unfold the lattice $E^n$ to express the integral of $\sum_{\xi\in E^n}1_S(y^{-1}(\xi+x))$ on the additive quotient as $\int_{\mathbb A_E^n}1_S(y^{-1}t)\,dt$. This last integral is the volume of $y S$. The Haar change of variables for matrices gives

$$
\int_{\mathbb A_E^n/E^n}\#\{\xi:y^{-1}(\xi+x)\in S\}\,d\bar x
=|\det y|_{\mathbb A}\operatorname{vol}(S).
$$

[Lemma · The determinant factor in adelic matrix change of variables](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l73-volume_map_mulvec_adele) · [Lean source · Unfolding and summing against counting measure](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=32#L25)

### L37 minkowski_first

At each finite coordinate use $\mathcal O$ and at each infinite coordinate a complex disk of radius $1/2$ to form $S$. Fix a translate $x$. If its box contains a lattice point, choose one $\xi_0$. The map $\xi\mapsto \xi-\xi_0$ is injective and satisfies $y^{-1}(\xi-\xi_0)\in S-S$. The difference is integral at the finite places and has absolute value less than $1$ at each infinite coordinate. Thus each translated count is at most the count $A$ for the unit box at the origin. [Lean source · Subtracting one lattice point to embed the translated set into the original count](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=44#L39)

The additive quotient has normalized volume $1$, so the average from the preceding result is at most $A$. The disk of radius $1/2$ has area $\pi/4$ and the finite integral ring has volume $(d_E/2)^{-f}$. Hence $\operatorname{vol}(S)=(\pi/(2d_E))^{fn}\ge(2d_E)^{-fn}$. Rearranging gives $|\det y|_{\mathbb A}\le(2d_E)^{fn}A$. [Lemma · Volume of the finite integral ring](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq) · [Lean source · Substituting the box volume and the quotient normalization](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=46#L44)

[Lean source](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=46#L37)

### L48 exists_ne_zero_inv_mulVec_mem

If $|\det y|_{\mathbb A}>(2d_E)^{fn}$, the preceding bound forces the unit box to contain more than $1$ point. It contains the zero vector, so it also contains a nonzero vector satisfying finite integrality and the unit-disk bounds at infinity. [Lean source · Using the count greater than one to find a nonzero vector](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=51#L48)

## Frames, lattice coordinates, and height

### L58 dilationGroup

Given a matrix $A$, require $gA=cA$ and require $g$ to preserve the pairing $w^*Jgv=w^*Jv$ in the orthogonal directions specified by $A^*Jv=A^*Jw=0$. The identity satisfies the conditions. If $(g,c_g),(h,c_h)$ satisfy them, then $g h^{-1} A=(c_g/c_h)A$. Unitarity together with $hA=c_h A$ shows that $h^{-1}$ preserves the space where $A^*Jv=0$. For such $v,w$, apply the condition for $g$ to the transformed vector and the condition for $h$ to obtain

$$
w^*Jg h^{-1}v=w^*Jh^{-1}v=w^*Jv .
$$

Thus the conditions are closed under taking quotients, and they define a subgroup. [Lean source · Verifying the conditions at the identity and under division](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=63#L56)

### L67 Space.archCoords

For $\xi\in E^n$, apply the inverse frame matrix. Take the infinite components and list them using $(v,i)$ as coordinates of a vector in $\mathbb C^{fn}$. Matrix multiplication and taking components are additive, giving an additive homomorphism. [Lean source · Arranging the infinite components in Euclidean coordinates](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=68#L65)

### L72 Space.latticeBall

The Euclidean norm of the preceding coordinates gives the length. The lattice ball of radius $r$ is the intersection of the base lattice with $\|\operatorname{arch}(\xi)\|\le r$. [Lean source · Defining the lattice ball](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=72#L70)

### L76 Space.firstMinimum

Take the infimum of the lengths of all nonzero lattice vectors together with $1$. This cuts off the usual first minimum at $1$ and gives the value $1$ also in rank zero. [Lean source · Defining the first minimum with a cutoff at one](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=77#L74)

### L81 Space.height

Move the frame by $g$ and define the height as the reciprocal of the corresponding lattice's truncated first minimum. [Lean source · Defining height](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=81#L79)

### L85 Space.IsModerate

The function $F$ has moderate growth if there exist a fixed real constant $C$ and natural number $B$ such that $|F(g)|\le C\,\mathrm{height}(g)^B$ for every $g$. [Lean source · The quantifiers and bound for moderate growth](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=85#L83)

### L88 Space.IsRapid

The function $F$ has rapid decay if for every natural number $B$ there is $C_B$ such that $|F(g)|\mathrm{height}(g)^B\le C_B$ for every $g$. [Lean source · The quantifiers and bound for rapid decay](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=88#L87)

### L95 G.isClosedEmbedding_mat

Combine the infinite and finite components of an element of the standard adelic unitary group into one matrix. Its form-preserving equation is closed entrywise. Because the Gram matrix $J$ is invertible, $A^*J A=J$ gives a left inverse, and square matrices over the commutative adele ring with a left inverse are invertible. The topology on the component matrices agrees with the product topology, and recovering all the components is continuous. Hence the matrix realization of the group is a closed embedding. [Lean source · Composing the component embeddings with the closed embedding of the unitary group](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=99#L93)

### L101 G.ext_mat

A closed embedding is injective. Thus equality of the adelic matrices of two elements implies equality of the group elements. [Lean source · Using injectivity of the matrix embedding](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source#L101)

### L103 G.continuous_iff

The matrix embedding induces the topology of the group. A map into the group is continuous exactly when its composition with the matrix embedding is continuous. [Lean source · Recognizing continuity using the topology induced by the embedding](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=104#L103)

### L106 Discreteness of the finite image of the definite rational group

The rational points form a closed discrete subgroup of the full adelic group. In the positive-definite case the archimedean unitary group is compact. Above any compact set $C$ in the finite adelic group, the rational points lie in the compact product of the archimedean group with $C$. Only finitely many rational points occur, since the subgroup is closed and discrete. The finite image thus meets each compact neighborhood in a finite set, so smaller neighborhoods isolate each of its points. [Lean source · Passing discreteness to the finite component using archimedean compactness](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=110#L106)

## Dyadic scaling and determinants

### L118 twoAtInfinity

Take the adelic unit with all infinite components equal to $2$ and all finite components equal to $1$. Its inverse is $1/2$ at infinity and $1$ at all finite places. [Lean source · Defining the idele used for dyadic scaling](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=119#L117)

### L126 sum_norm_sq_mulVec_of_isometry

If $Q^*Q=I$, then $\|Qv\|_2^2=(Qv)^*Qv=v^*Q^*Qv=v^*v$. Expanding gives equality of the sums of the squared coordinate absolute values. [Lean source · Using $Q^*Q=I$ to cancel the isometry](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=128#L126)

### L130 ideleAbs_det_mkAdelicGL

Combine the infinite matrices $a_v$ and the finite matrix $b$ into $y$. Each determinant component is the determinant of the corresponding matrix. In the idele modulus each complex place contributes $|\det a_v|^2$ and the finite part contributes $\mathrm{finIdeleAbs}(\det b)$. Their product is $|\det y|_{\mathbb A}$. [Lean source · Separating the infinite and finite determinant moduli](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=131#L130)

### L135 dyadicDiag

For the integer vector $x=(x_i)$, take the diagonal matrix $D_x$ with entries $\mathrm{twoAtInfinity}^{x_i}$. Its $i$th diagonal entry at infinity is $2^{x_i}$, and its finite component is the identity. [Lean source · Taking integer powers to form the dyadic diagonal matrix](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=136#L133)

### L140 profileBases

For a box $M$, exponent vector $x$, and frame $y$, take the rational bases $Y$ with $y^{-1}Y D_x^{-1}\in M$. First express $Y$ in the frame coordinates for $y$, then scale each column at infinity by $2^{-x_i}$. [Lean source · Defining the set of rational bases at a dyadic scale](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=140#L138)

### L142 isCompact_closedBall_prod_integral

Closed balls in the product over finitely many complex places are compact, and the integral finite adeles are compact. Their product is compact in the adelic topology. [Lean source · Taking the compact product of an archimedean closed ball and the integral finite adeles](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=143#L142)

### L145 ideleAbs_det_dyadicDiag

The determinant of $D_x$ at each infinite place is $2^{\sum_i x_i}$ and its finite determinant is $1$. The modulus at each complex place uses the square of the absolute value. Thus $|\det D_x|_{\mathbb A}=(2^{2f})^{\sum_i x_i}$. [Lean source · Multiplying the dyadic factors over the places](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=146#L145)

### L148 ideleAbs_det_dyadicDiag_natCast

If every $x_i$ is a natural number, rewrite the integer powers as natural powers. Then $(2^{2f})^{\sum_i x_i}=\bigl((2^f)^{\sum_i x_i}\bigr)^2$. [Lean source · Regrouping natural powers and extracting a square](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=149#L148)

### L151 dyadicDiag_inv_mem

If $x_i\ge0$ for every index, the infinite diagonal entries $2^{-x_i}$ of $D_x^{-1}$ are at most $1$, and the off-diagonal entries are zero. The finite component is the identity. Thus every entry lies in the product of the archimedean closed unit ball and the integral finite ring. [Lean source · Checking each entry of the inverse dyadic diagonal matrix](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=152#L151)

### L154 ideleAbs_det_map_toAdele

The determinant commutes with the adele embedding of the field. Thus the determinant of a rational basis $Y$ defines a principal idele. By the product formula its modulus is $1$. [Lemma · The product formula for a principal idele](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean#l35-ideleabs_toadele) · [Lean source · Applying the product formula to $\det Y$](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=155#L154)

## Replacing one column to bound the product of lengths

### L161 minkowski_second

In rank zero use the empty basis. Suppose $n>0$. Consider rational bases $Y$ and integers $x_i$ such that each column of $y^{-1}Y$ is integral at the finite places and the Euclidean length of the infinite coordinates of its $i$th column is at most $2^{x_i}$. Such pairs exist. Taking $Y=N I$ clears the finite denominators of $y^{-1}$, after which sufficiently large dyadic exponents bound the columns. Suppose every such pair violates

$$
|\det y|_{\mathbb A}(2^{2f})^{\sum_i x_i}\le(8fn\,d_E)^{fn}.
$$

Then the integer $\sum_i x_i$ has a uniform lower bound, so choose a feasible pair minimizing it. Change coordinates by that basis and put $A_v=(Y^{-1}y)_v$ and $B=(Y^{-1}y)_f$. The principal-idele product formula gives the same determinant modulus for $Y^{-1}y$ as for $y$. [Lean source · Constructing a feasible pair and minimizing the sum of exponents](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=174#L161)

At each infinite place apply Gram–Schmidt in the order determined by $x_i$. Choose an invertible matrix $b_v$ such that $Q_v=2\sqrt{fn}\,A_v^{-1} b_v$ is an isometry and $b_v$ is block upper triangular for the exponents $x_i$. Its inverse has the same block triangularity. Since $|\det Q_v|=1$, we have $|\det b_v|=|\det A_v|/(2\sqrt{fn})^n$. Combine $b_v$ with $B$ to form the adele matrix $b$ and multiply it by $D_x$. Its determinant modulus is

$$
|\det(bD_x)|_{\mathbb A}
=\frac{|\det y|_{\mathbb A}(2^{2f})^{\sum_i x_i}}{(4fn)^{fn}}
>(2d_E)^{fn}.
$$

The nonzero-vector consequence of the first theorem gives $0\ne c\in E^n$ such that $B^{-1}c_f$ is integral and $|(b_v^{-1}c_v)_i|<2^{x_i}$ for every $v,i$. [Lemma · Weighted block-triangular orthogonalization](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l67-exists_orthonormal_mul) · [Lean source · Computing the determinant modulus after orthogonalization and finding a nonzero vector](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=182#L175)

Choose $j$ with $c_j\ne0$ and $x_j$ maximal on the support of $c$. If $x_i>x_j$, block upper triangularity gives $(b_v^{-1}c_v)_i=0$. The other coordinate absolute values are at most $2^{x_j}$. Thus

$$
\sum_v\|A_v^{-1}c_v\|_2^2
=\frac1{4fn}\sum_v\|b_v^{-1}c_v\|_2^2
\le \frac{fn\,2^{2x_j}}{4fn}
=2^{2(x_j-1)} .
$$

Replace column $j$ of $Y$ by $Yc$. Since $c_j\ne0$, the new determinant is $c_j\det Y$ and the result remains a basis. The new column is integral at the finite places in the frame of $y$, and its archimedean bound is $2^{x_j-1}$. The other columns and exponents are unchanged. This gives a feasible pair with sum of exponents smaller by $1$, contradicting minimality. Hence the claimed product bound holds. [Lean source · Choosing the largest exponent on the support and shortening the replacement column](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=193#L183)

[Lean source](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=193#L161)

## Lattice-point counts in dyadic boxes

### L197 tsum_prod_le_prod_tsum

Given a finite set of tuples, project it onto each coordinate. The set is contained in the product of these finite projections. Since $f\ge0$, enlarging the sum to the whole product and factoring the coordinate sums gives an upper bound of $\prod_i\sum_a f(a)$. Taking the supremum over finite sets of tuples proves the bound. [Lean source · Enlarging a finite tuple set to the product of its projections](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=199#L195)

### L201 encard_le_of_dyadic_box

Let $B$ be a fixed compact set, with $a\mapsto f(a)\in E^n$ injective on $S$ and $D_x^{-1} f(a)\in B$. Put $x_i^+=\max(x_i,0)$. Let $P$ be the compact set whose infinite components lie in the closed unit ball and whose finite components are integral in each coordinate. The matrix $D_{x^+}^{-1}D_x$ only decreases coordinate absolute values at infinity and is the identity at the finite places, so

$$
D_{x^+}^{-1} f(a)\in P B .
$$

Take a compact set $F$ of representatives for the additive quotient. For each adele point $v$, choose $\eta\in E^n$ with $\eta+v\in F$. Since all $x_i^+\ge0$, we have $D_{x^+}^{-1}(\eta+v)\in P F$. Adding gives

$$
D_{x^+}^{-1}(f(a)+\eta+v)\in P B+P F.
$$

Translation $f(a)\mapsto f(a)+\eta$ preserves injectivity. Hence every translated box with shape $P B+P F$ has at least $|S|$ points. Average over the quotient of volume $1$ and apply the determinant change of variables to get $|S|\le\operatorname{vol}(P B+P F)|\det D_{x^+}|_{\mathbb A}$. The first factor is finite by compactness and independent of $x$. The second is $\bigl((2^f)^{\sum_i x_i^+}\bigr)^2$. [Lean source · Translating by a compact set of representatives and applying the lattice-point average](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=213#L201)
