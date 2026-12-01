# Adelic unitary groups, finite levels, and framed Hermitian spaces

Let $E$ be a number field, with full adeles $\mathbb A_E$, finite adeles $\mathbb A_{E,f}$, and integral finite adeles $\widehat{\mathcal O}_E$. The unitary groups use CM conjugation. A framed space has the identity form at the finite places in its standard coordinates. [Definition · The standard adelic form](#l126-stdform) · [Definition · A framed Hermitian space](#l268-space)

### L20 matrix_ext_evalAt

If two matrices of finite adeles have the same value at each finite place, every pair of corresponding entries has the same component at every place. Those components determine a finite adele, so the matrices agree entrywise. [Lean source · Reducing matrix equality to equality of every entry at each place](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=21#L20)

### L24 evalInf

Take the infinite part of the adele and evaluate at the specified place $v$. This gives a ring homomorphism to $\mathbb C$. [Lean source · Composing projection to the infinite part with evaluation at one place](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=24#L23)

### L26 matrix_ext_𝔸

An adele is determined by its infinite components and its finite adele component. If two matrices agree under these projections, both kinds of components agree for every entry. Thus the matrices are equal. [Lean source · Comparing the infinite and finite components of each entry](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=27#L26)

### L31 locGL

For a local matrix $g$, place the entries of $g-I$ at the finite place $w$ and add the identity matrix of finite adeles. The resulting matrix is $g$ at $w$ and $I$ elsewhere. Multiplication is componentwise, so this map preserves identity and multiplication and restricts to a group homomorphism on invertible matrices. [Lean source · Constructing the one-place embedding by adding a correction to the identity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=32#L29)

### L34 evalAt_locGL

Evaluating at the selected place $w$ recovers the inserted matrix $g-I$. Adding the identity gives $g$. [Lean source · Evaluating the inserted matrix at its selected place](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=35#L34)

### L37 evalAt_locGL_of_ne

At a place $u\ne w$, every entry of the added part $g-I$ is zero. Thus the evaluation is the identity matrix. [Lean source · Evaluating to the identity at the other finite places](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=38#L37)

### L40 GL_ext_evalAt

Pass from equality of local invertible matrices to equality of their underlying matrices. By L20 the underlying finite adelic matrices agree. An invertible matrix element is determined by its matrix, so the group elements agree. [Mathematical proof · Placewise equality of matrices of finite adeles](#l20-matrix_ext_evalat) · [Lean source · Lifting equality of matrices to equality in the group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=41#L40)

### L45 isOpen_intGL

Membership in $\operatorname{GL}_n(\mathcal O)$ requires every entry of the matrix and its inverse to belong to $\mathcal O$. The dimension is finite, so the integral matrices form a finite product of open subsets. Take the preimage under the map giving the matrix and its inverse. It is open for the topology of the invertible group. [Lean source · Identifying the integral invertible group with the units of an open matrix subring](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=46#L45)

### L50 isCompact_intGL

If $\mathcal O$ is compact, the entries of the matrix and its inverse lie in two compact matrix spaces. Requiring both products to be $I$ is a closed condition in a Hausdorff topological ring. The inverse pairs therefore form a closed subset of the compact product and are compact. Their topology is the topology of the integral invertible group. [Lean source · Using compactness of the unit group of the compact matrix subring](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=51#L50)

### L56 isOpen_congruenceGL

Assume the integral subring and the submodule $M$ are open. Congruence of the specified rows requires the corresponding entries of the difference from $I$ to lie in $M$. These are finitely many open conditions under continuous coordinate maps. Intersect with the open integral invertibility condition of L45 to obtain an open congruence subgroup. [Lean source · Expressing row congruence as a continuous preimage of an open matrix condition](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=57#L53)

### L61 eventually_congruenceGL_subset

Suppose $M_i$ is eventually contained in every neighborhood of zero along the given filter. For $g$ in the corresponding principal congruence subgroup, every entry of $g-I$ lies in $M_i$, so these matrices approach $I$ uniformly over the subgroup. The inverse $g^{-1}$ is in the same subgroup, giving the same control on the inverse matrices. The group topology is induced by the matrix and its inverse together. Hence the whole congruence subgroup eventually lies in any given identity neighborhood. [Lean source · Controlling the matrix entries and using the subgroup condition to control the inverse](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=67#L59)

### L73 Kw

At a finite place $w$, the group $K_w$ consists of elements of $\operatorname{GL}_n(E_w)$ whose matrices and inverses have entries in the local ring of integers $\mathcal O_w$. [Lean source · Defining the local integral invertible group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=73#L71)

### L77 basicDoubleCoset

For a nonnegative integer $j$, take the local invertible matrices $g$ for which $g$ and $\varpi g^{-1}$ are integral and the additive valuation of $\det(g)$ is $j$. These conditions define the basic Hecke set. Local elementary divisors identify its double coset. [Lean source · The three valuation conditions on the matrices and determinant](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=78#L75)

### L83 Gf

The finite adelic unitary group consists of matrices $g\in\operatorname{GL}_n(\mathbb A_{E,f})$ satisfying $g^*g=I$. It has the subgroup operations and the subspace topology and measurable structure, and acts on finite adelic vectors by matrix multiplication. The matrix equality $g^*g=I$ is closed by continuity and Hausdorffness, so this subgroup inherits the Polish and second countable structures. Coercion to the general linear group and to matrices gives the underlying invertible matrix and then its matrix. [Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=85#L83)

### L87 Continuity of the finite adelic unitary action

Each coordinate of matrix-vector multiplication is a finite sum of continuous products. Taking the underlying matrix is continuous, so the action is jointly continuous in the group element and the vector. [Lean source · Obtaining continuity of the action from matrix-vector multiplication](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=87#L87)

### L90 Derived instance L90

If the index type $n$ is empty, any two $n\times n$ matrices agree entrywise. The underlying matrix determines the invertible matrix, which determines the unitary element. Thus every pair of elements of $G_f(E,n)$ agrees, giving `Subsingleton`. [Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source#L90)

### L92 Gf.coe_mul

The finite adelic unitary group is a subgroup of the general linear group, so its product is the multiplication of the underlying invertible matrices. Taking the underlying matrix therefore preserves products. [Lean source · Expanding multiplication in the subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=92#L92)

### L94 Gf.coe_mul'

A second factor written directly as an isometry of the identity form denotes the same type of element as a finite adelic unitary element. The underlying product still expands into the product of the underlying factors. [Lean source · Reading the product in the two equivalent presentations of the group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=94#L94)

### L96 Gf.coe_inv

Inversion in the subgroup is inversion in the general linear group. Thus taking the inverse and forgetting the isometry condition gives the same result as taking the underlying invertible matrix first and inverting it. [Lean source · Expanding inversion in the subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=96#L96)

### L98 Gf.coe_one

The identity element of the finite adelic unitary group is the identity matrix with its proof of preserving the identity form. Its underlying matrix is the identity. [Lean source · Reading the underlying matrix of the unitary identity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=98#L98)

### L100 Gf.subtype_apply

The inclusion homomorphism takes a unitary element to its underlying finite adelic invertible matrix. [Lean source · Expanding the subgroup inclusion homomorphism](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=100#L100)

### L102 Gf.codRestrict_apply

If every value of a multiplicative map preserves the identity form, restrict its codomain to the finite adelic unitary group. At $x$ the value consists of $f(x)$ with its form-preservation proof. [Lean source · Evaluating the homomorphism after restricting its codomain](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=103#L102)

### L105 Gf.val_ext

If two finite adelic unitary elements have the same underlying invertible matrix, their form-preservation proofs establish the same proposition. Hence the subtype elements are equal. [Lean source · Comparing finite adelic unitary elements by their underlying matrices](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=105#L105)

### L109 Kf

Intersect $\operatorname{GL}_n(\widehat{\mathcal O}_E)$ with the finite adelic unitary group to obtain the compact integral subgroup $K_f$. Equivalently, its elements are the isometries preserving the standard integral lattice at the finite places. [Lean source · Restricting the integral general linear group to the finite adelic unitary group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=109#L107)

### L115 GInf

For a sign vector $s$, take the complex matrix group preserving $\operatorname{diag}(s)$ at each infinite place. Their product defines $G_\infty(E,s)$. [Lean source · Defining the product of isometry groups at infinity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=115#L113)

### L119 G

The standard adelic unitary group is $G_\infty(E,s)\times G_f(E,n)$. Its infinite part preserves the diagonal sign form, and its finite part preserves the identity form. [Lean source · Forming the direct product of the infinite and finite groups](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=119#L117)

### L122 The adelic embedding of a finite adelic unitary element

Embed a finite adelic unitary element $k$ into the full adelic group as $(1,k)$. Its infinite components are identities and its finite component is $k$. [Lean source · Appending the infinite identity components](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=122#L121)

### L126 stdForm

Let $\varepsilon_s$ be the diagonal adelic matrix with $i$th diagonal entry equal to $s_i\in\{1,-1\}$ at all infinite places and $1$ at all finite places. Thus $\varepsilon_s$ is $\operatorname{diag}(s)$ at infinity and $I$ on the finite part. [Lean source · Combining the infinite sign form and finite identity form in one matrix](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=126#L124)

### L132 HasLevel

The function $F$ has finite level $K$ if $F(g(1,k))=F(g)$ for every $k\in K$ and $g\in G$. Equivalently $F$ is constant on the cosets $g(1,K)$. [Lean source · Defining the level by finite adelic right translation](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=133#L130)

### L137 heckeGL

For a representation $\pi$ of the local group, use the indicator of the $j$th basic double coset as the Hecke function. Over $\operatorname{GL}_n(E_w)/K_w$, sum the action of $\pi$ at the chosen representatives, weighted by the indicator. [Lean source · The Hecke operator given by an indicator function on the representation](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=138#L135)

### L140 evalAt_star_GL

To evaluate $g^*$ at $w$, first take the component of $g$ at the conjugate place $u$. Apply the local conjugation isomorphism into $w$ to the entries and then transpose. This is the entrywise formula for conjugate transpose on finite adeles. [Lean source · Combining the conjugate place with matrix transpose](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=141#L140)

### L143 evalAt_star_locGL

If the conjugate place of $u$ differs from $w$, the component of $\operatorname{locGL}_w(g)$ at the conjugate of $u$ is the identity. By L140 its conjugate transpose then evaluates to the identity at $u$. [Lean source · Moving the support of the single-place matrix to the conjugate place](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=144#L143)

### L147 Gf.atPlace

Forget the form-preservation condition of a finite adelic unitary element and evaluate the entries at the finite place $w$. Evaluation of coefficients is a ring homomorphism, so this gives a local invertible matrix and preserves multiplication. [Lean source · Defining the local component homomorphism from the finite adelic unitary group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=148#L146)

### L152 atSplit

Suppose $w\ne\bar w$. Put $g$ at $w$, its inverse conjugate transpose at $\bar w$, and the identity elsewhere. In finite adelic notation the matrix is $\operatorname{locGL}_w(g)\operatorname{locGL}_w(g^{-1})^*$. The two factors have disjoint support. At each of the two places the unitary identity follows by comparing that component with the conjugate transpose at the other place. Each component map preserves multiplication, since inversion and transpose each reverse the order of the factors at the conjugate place. Placewise equality then gives a homomorphism into the finite adelic unitary group. [Mathematical proof · Placewise equality of invertible matrices of finite adeles](#l40-gl_ext_evalat) · [Lean source · Assembling the two conjugate components and checking form preservation](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=154#L150)

### L158 atPlace_atSplit

At $w$, the factor $\operatorname{locGL}_w(g)$ gives $g$. The other factor is supported at $\bar w$ and equals the identity at this place. Thus evaluation recovers the original local matrix. [Lean source · Retaining the first factor at the split place](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=159#L156)

### L165 Kf.map

The matrices of $K_f$ and their inverses are integral. Apply the ring map $\widehat{\mathcal O}_E\to R$ entrywise to both matrices. The inverse equations are preserved, giving an invertible matrix over $R$ and a group homomorphism. [Lean source · Applying the given ring homomorphism to integral invertible matrices](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=166#L163)

### L170 Gf.supportedOn

For each $w\notin S\cup\bar S$, require the local component to be the identity, meaning membership in the kernel of that component homomorphism. Intersect the kernels for all these places to obtain the subgroup supported on $S\cup\bar S$. [Lean source · Defining the support subgroup by kernels of local component homomorphisms](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=170#L168)

### L174 localLevel

Choose a local subgroup $K_w$ for each finite place. At the places in $S$ require $g_w\in K_w$, retaining the original finite adelic unitary group condition at the other places. The local conditions define a subgroup, and the default choice of $K_w$ is the local integral invertible group. [Lean source · Intersecting the group conditions at the specified places](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=175#L172)

### L179 Gf.trivialOn

Intersect the kernels of the local component maps at all places of $S$. This makes all components on $S$ equal to the identity. Unitarity also makes the components at the conjugate places identities. [Lean source · Defining the subgroup trivial at the specified places](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=179#L177)

### L185 Kf.reduceAt

Apply the entrywise construction of L165 to $K_f$, using the reduction map from the integral finite adeles to the residue field at $w$. This supplies a homomorphism from $K_f$ to the invertible matrices over the residue field. [Lean source · Reducing both the integral matrix and its inverse to the residue field](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=185#L183)

### L187 mem_localLevel

By definition, an element is in the local level if its component belongs to $K_w$ at every $w\in S$. Expanding the definition gives the equivalence. [Lean source · Reading the membership criterion for the local level](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=187#L187)

### L189 mem_Kf

The inverse of a finite adelic unitary element is its conjugate transpose. Integrality of the entries implies integrality of the inverse because the integral adeles are stable under conjugation. Thus membership in $K_f$ can be tested on the original matrix alone. [Lean source · Using conjugate transpose to prove integrality of the inverse](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=190#L189)

### L192 isOpen_Kf

The integral finite adeles $\widehat{\mathcal O}_E$ are open. By L45 the integral invertible group is open. Its preimage under the subgroup inclusion is $K_f$ and is open in the finite adelic unitary group. [Lean source · Taking the open preimage of the integral invertible group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=192#L192)

### L195 isCompact_Kf

The integral finite adeles are compact. By L50 this gives compactness of the integral invertible group, and the unitary condition is a closed matrix equation. Their intersection is compact and gives the compact subgroup $K_f$ with its subtype topology. [Lean source · Combining compactness of the integral invertible group with closedness of the isometry condition](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=196#L194)

### L200 IsLevel

A subgroup $K$ of the finite adelic unitary group is a level if $K$ is contained in the standard integral subgroup $K_f$ and $K$ is open in the finite adelic unitary group. [Lean source · Defining the containment and openness conditions for a finite level](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=202#L198)

### L204 The standard integral subgroup is a finite level

The subgroup $K_f$ is contained in itself and is open by L192. The two conditions give the level instance for $K_f$. [Lean source · Using self-containment and the openness already proved](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=204#L204)

### L208 stdLevelIndex

For a finite adelic unitary subgroup $K$, the index relative to the standard level is $[K_f:K\cap K_f]$. The index takes natural-number values in Lean, with value $0$ for infinite index. [Lean source · Defining the standard level index as a relative subgroup index](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=208#L206)

### L212 mkAdelicGL

Take an invertible matrix at each infinite place and one on the finite part. Assemble the adele coefficients entry by entry. Doing the same with the inverses gives an inverse matrix. Multiplication is componentwise and agrees with assembling the matrices, so the construction is a group homomorphism. [Lean source · Assembling the full adelic matrix from its infinite and finite entries](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=214#L210)

### L218 G.toUnitary

Assemble the underlying adelic matrix from $G_\infty\times G_f$. Its infinite components preserve the sign form and the finite part preserves the identity form. Componentwise equality therefore shows that the matrix preserves $\varepsilon_s$. Conversely, reading the components of an adelic isometry gives elements of the two groups. Reading and assembling are inverse operations and preserve multiplication componentwise, giving the group isomorphism. [Mathematical proof · The components of the standard adelic form](#l126-stdform) · [Lean source · Defining inverse homomorphisms by assembling and reading the components](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=223#L216)

### L226 G.mat

Apply L218 to $g$ to obtain an invertible isometry of the standard adelic form and take its underlying matrix. [Lean source · Defining the matrix representation of an adelic unitary element](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=226#L225)

### L228 G.mat_fst

The $(i,j)$ entry of the assembled matrix at the infinite place $w$ is that entry of $g_\infty(w)$. [Lean source · Reading an entry at an infinite place](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=228#L228)

### L230 G.mat_snd

The finite part of the $(i,j)$ entry of the assembled matrix is the $(i,j)$ entry of $g_f$. [Lean source · Reading a matrix entry of the finite part](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=230#L230)

### L232 G.mat_one

The group isomorphism and the underlying matrix map preserve identity. Thus the underlying matrix of the identity of $G$ is $I$. [Lean source · Mapping the group identity to the identity matrix](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=232#L232)

### L234 G.mat_mul

The map from L218 preserves multiplication, and so does taking the underlying matrix. Thus the matrix for $(gk)$ is the matrix for $g$ times the matrix for $k$. [Lean source · Composing the two multiplicative maps](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=234#L234)

### L236 G.continuous_mat

Each entry of the assembled matrix combines continuous projections to infinite and finite coordinates. The matrix topology is the topology on its finite product of entries, so the full matrix map is continuous. [Lean source · Expanding the matrix map and proving continuity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=237#L236)

### L239 Polish structure of the finite adelic general linear group

The matrix space is a finite product of finite adele spaces, so it is separable and completely metrizable. The unit topology on invertible matrices identifies them with pairs of mutually inverse matrices. Requiring both products to equal the identity is closed, so this space is Polish. [Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source#L239)

### L241 Derived instance L241

The group $G_f$ is the closed subgroup in the invertible matrix group given by $g^*g=I$. The invertible matrix group is locally compact by its closed realization as inverse pairs in the product of locally compact matrix spaces. Thus `isClosed_U` gives local compactness of $G_f$ by the closed subspace property. Its subspace measurable structure is Borel and its multiplication and inverse are continuous. The same holds for each infinite-place unitary group. The set of infinite places is finite, so the properties also hold for $G=G_\infty\times G_f$. [Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source#L241)

### L243 IsLevel.isCompact

An open subgroup is closed because its complement is a union of the other open cosets. A level subgroup is contained in the compact group $K_f$ and is closed there. Thus it is compact. [Lean source · Viewing the open level as a closed subset of the compact standard subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=244#L243)

### L246 A finite level is a compact space

By L243 the underlying set of a level is compact. The subtype topology gives compactness of the level as a space. [Lean source · Passing from a compact subset to a compact subgroup space](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=246#L246)

### L249 Normalized Haar measure for the finite adelic unitary group

The subgroup $K_f$ is compact and open with nonempty interior. Use it as the normalizing compact neighborhood for left Haar measure on the finite adelic unitary group, so it has volume $1$. [Lean source · Normalizing finite adelic Haar measure by the standard integral subgroup](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=250#L248)

### L252 The Haar property of the finite adelic unitary measure

The measure just chosen comes from the Haar measure construction. It is left invariant on the entire finite adelic unitary group, locally finite, and positive on nonempty open sets. [Lean source · Obtaining the Haar measure instance for the chosen measure](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=252#L252)

### L256 volume_Kf

Haar measure was chosen by normalizing at $K_f$, so $\operatorname{vol}(K_f)=1$. [Lean source · Applying the Haar normalization identity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=256#L254)

### L268 Space

A framed Hermitian space consists of a rational matrix $J$ and an invertible adelic frame $x$ satisfying

$$
x^*Jx=\varepsilon_s .
$$

Here $J$ is embedded entrywise in the adeles. The identity makes $x$ the coordinate change from the standard coordinates to the rational form. [Mathematical proof · The standard form at the infinite and finite places](#l126-stdform) · [Lean source · Specifying the rational form, frame, and Gram identity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=271#L266)

### L278 Space.toRatCoords

If $g$ preserves $\varepsilon_s$, then $xgx^{-1}$ preserves $J$ by $x^*Jx=\varepsilon_s$. The inverse map conjugates by $x^{-1}$. Thus the standard adelic group is isomorphic to the adelic unitary group of the rational form. [Lean source · Using the Gram identity to define an isometry-group isomorphism by conjugation](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=278#L277)

### L282 Space.ratEmbed

Embed a rational isometry $\gamma$ of $J$ diagonally into the adeles. Then apply the inverse of the isomorphism in L278 to put it in standard coordinates as $x^{-1}\gamma x$. Both operations are group homomorphisms. [Lean source · Embedding rational matrices and returning to standard coordinates](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=282#L280)

### L286 Space.embFin

After the rational embedding $x^{-1}\gamma x$, retain only the finite component. Since finite projection preserves multiplication, this defines a homomorphism from the rational unitary group to $G_f$. [Lean source · Composing the rational embedding with finite projection](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=286#L284)

### L290 Space.Γ

The rational subgroup $\Gamma$ in standard coordinates is the image of L282. Its elements are $x^{-1}\gamma x$, where $\gamma$ preserves the rational form $J$. [Lean source · Taking the image of the rational unitary embedding](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=290#L288)

### L294 Space.Γf

Take the image of the finite rational embedding in L286. This is the subgroup of $G_f$ formed by the finite components of the adelic rational subgroup. [Lean source · Taking the image of the finite rational embedding](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=294#L292)

### L297 Space.vecAtPoint

Embed the rational vector $y$ entrywise in the adeles, then multiply by the inverse frame $x^{-1}$ to obtain the standard coordinates $x^{-1}y$. This is semilinear along the diagonal embedding of the number field. [Lean source · Composing the diagonal embedding of vectors with the inverse frame](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=298#L296)

### L302 Space.baseLattice

The base lattice consists of the rational vectors $y$ with $(x^{-1}y)_f\in\widehat{\mathcal O}_E^n$. Equivalently it is $E^n\cap x_f\widehat{\mathcal O}_E^n$ in the finite adelic coordinates. The integral lattice is closed under addition and negation, so this defines an additive subgroup. [Lean source · Defining the rational base lattice from finite integrality in standard coordinates](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=303#L300)

### L310 stdSpace

In rank $n$, take the rational form $J=I$, frame $x=I$, and all positive signs at infinity. Its Gram matrix is the identity form at every place and satisfies the framed-space condition. The base lattice is the standard lattice of integers. [Lean source · Constructing the standard positive definite space](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=310#L309)

### L314 mass

In rank $\ell$, use the double cosets of the finite rational subgroup $\Gamma_f$ and the standard integral subgroup $K_f$ for the standard positive definite space. Take the class sum of the constant function $1$. Each class is weighted by the reciprocal order of its stabilizer, giving the mass of the standard genus of lattices. [Lean source · Taking the weighted double-coset sum for the standard positive definite space](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=314#L312)

### L320 stdEmbFin

The standard space has the identity frame, so the conjugation into standard coordinates in L286 is the identity. This homomorphism embeds a rational matrix entrywise into the finite adeles. [Lean source · Specializing the finite rational embedding to the standard space](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=320#L318)

### L324 stdRatPoints

The finite rational point group of the standard space is the image of the preceding homomorphism. Its elements are the finite adelic images of the rational matrices preserving the identity form. [Lean source · Taking the subgroup image of the finite rational points of the standard space](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=324#L322)
