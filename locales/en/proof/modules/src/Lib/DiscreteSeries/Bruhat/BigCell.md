# Heisenberg layers, group measures, and the big Bruhat cell

The groups $H_l,Q_l,\mathcal N_{<l}$ are the layer stabilizer, the frame-prefix unitriangular group, and the unipotent group of earlier layers, respectively. At layer $a$ the local unipotent group is $\mathcal N_a=H_a\cap\mathcal N_{<a+1}$. Indices start at zero. [Definitions and proofs for the frame layer groups](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean)

## Product measures and kernel operators

### L24 lintegral_pi_prod

Let the $f_i$ be nonnegative measurable and the $\mu_i$ be σ-finite. Induct on the number of indices. For the empty set the product and integral are $1$. On adding an index, Tonelli separates its integral. Since $f_i$ depends only on its own coordinate, the new factor $\int f_i\,d\mu_i$ multiplies the old integral. Thus the product integral is the product of the integrals. [Lean source · Integrating a finite product one coordinate at a time](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=28#L21)

### L30 enorm_toReal_smul_le

If the extended nonnegative real $x$ is finite, scaling the vector by the real value of $x$ gives extended norm $x\|v\|$. If $x=+\infty$, real coercion gives $0$ and the left-hand norm is zero, so the bound still holds. [Lean source · Finite and infinite scalar values](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=31#L30)

### L33 integrable_toReal_smul

Measurability of $\phi$ gives measurability of its real value, and multiplying the almost everywhere strongly measurable $F$ by it preserves this property. The preceding norm bound is $\phi\|F\|$, whose nonnegative integral is finite by hypothesis. Thus the scaled function is integrable. [Lean source · Strong measurability and finiteness of the norm integral](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=35#L33)

### L37 measurable_integral

A jointly measurable function into a second-countable Borel normed space is jointly strongly measurable. Taking the Bochner integral in the second variable against the fixed $s$-finite measure preserves strong measurability in the parameter, hence measurability. [Lean source · Measurability under parameter integration](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=39#L37)

### L43 IsL2Contraction

For kernels $k_i(x,y)$ define output component $i$ as $\int \phi(y)k_i(x,y)\,d\mu(y)$. Contraction means that for each bounded measurable $\phi$ the sum of squared moduli of the output components, integrated against $m$, is at most $\int|\phi|^2\,dn$. [Lean source · The input and output squared integral condition](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=44#L41)

### L49 IsL2Contraction.pi

Assume each coordinate kernel is contractive and integrable in its input for each fixed output. Induct on the number of coordinates, starting with the empty product. Split off the first coordinate and fix the remaining output $x'$ and component $i'$. Integrate first in the remaining input coordinates to give the following function of $y_0$

$$
h_{x',i'}(y_0)=\int \phi(y_0,y')\prod_{v\ne0}k_{v,i_v}(x_v,y_v)\,d\mu'(y').
$$

Boundedness of $\phi$ and integrability of the product of the kernel moduli make the function of $y_0$ bounded and measurable. Fubini also allows integrating in the first variable afterwards. Apply contraction on the first coordinate and then sum and integrate over $i',x'$. By Tonelli the $n_0$ integral moves to the outside. At fixed $y_0$ the induction hypothesis bounds the remaining squared output integral by $\int|\phi(y_0,y')|^2\,dn'(y')$. Integrating against $n_0$ proves the product bound. [Lean source · Separating the first coordinate and applying contraction to each factor](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=67#L46)

### L71 padTuple

Extend a tuple of length $n$ to a sequence on the natural numbers. Keep the first $n$ entries, use $t$ at index $n$, and put $1$ at all later indices. [Lean source · Extending the tuple in three ranges](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=71#L69)

### L74 unitOrOne

For ring element $c$, return the unit with underlying value $c$ when it is invertible. Otherwise return $1$ of the unit group. [Lean source · Converting a ring element to a unit group value](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=74#L73)

### L76 unitOrOne_val

An input from the unit group satisfies the invertible branch. The returned unit has the same underlying value, so it is the original unit. [Lean source · The identity on the unit group](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source#L76)

### L78 continuousAt_unitOrOne

If the value map of the unit group is an open embedding, a neighborhood of every unit lies inside its image. There the return value has the input as underlying value, giving continuity at the point by the embedding criterion. [Lean source · Continuity from the open embedding of the unit group](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=79#L78)

## Root coordinates and Heisenberg elements

### L88 Filling.besselCharMatrix

For adjacent frame vectors $e_a,f_{a+2}$ the chain matrix has two contributions. Put $1$ at row $f_{a+2}$ and column $e_a$, and in row $e_a^*$ insert row $f_{a+2}$ of the Gram matrix. Sum over $a$. [Lean source · Building the matrix from adjacent frame vectors](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=89#L86)

### L93 Filling.trace_besselCharMatrix_mul

Expand $\operatorname{tr}(Cu)$. The first matrix terms give $\sum_a u_{e_a,f_{a+2}}$, which is $\operatorname{simpleRootSum}(u)$. The second give $\sum_a (Ju)_{f_{a+2},e_a^*}$. The isometry equation gives $Ju=(u^{-1})^*J$, and column $e_a^*$ of $J$ has its sole nonzero entry $1$ at $e_a$. Thus the second part is the conjugate of $\operatorname{simpleRootSum}(u^{-1})$. [Lean source · Expanding the trace and using the isometry equation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=97#L93)

### L99 Filling.simpleRootSum_inv

The frame superdiagonal root sum is additive under multiplication in the Bessel subgroup. The product of $u$ and $u^{-1}$ is the identity, whose root sum is zero. Thus $\operatorname{simpleRootSum}(u^{-1})=-\operatorname{simpleRootSum}(u)$. [Lean source · Applying additivity of the root sum to inverses](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=100#L99)

### L123 TraceOne.heisenbergElem

For $v$ in the layer-$a+1$ residual space and skew $\beta$, define $\nu_a(v,\beta)$ by the Eichler transformation with $x=e_a$, $u=-v$, and $\varsigma=\tau h(v,v)-\beta$. The vector $x$ is isotropic and orthogonal to $v$. By $\tau+\bar\tau=1$ and $\bar\beta=-\beta$, $\varsigma+\bar\varsigma=h(v,v)$, giving a unitary element. [The isometry condition for the Eichler transformation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l29-exists_unitary_eq_eichlermap) · [Lean source · Substituting the trace-one element in the Eichler parameter](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=125#L121)

### L127 heisenbergElem_mulVec

For any vector $w$, $h(e_a,w)=w_{e_a^*}$. Substitution into the Eichler action gives

$$
\nu_a(v,\beta)w=w+w_{e_a^*}v+
\bigl((\beta-\tau h(v,v))w_{e_a^*}-h(v,w)\bigr)e_a .
$$

[Lean source · Expanding the action on a vector](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=130#L127)

### L133 heisenbergElem_mem_floorUnipotent

For earlier basis vectors $w_{e_a^*}=0$ and $h(v,w)=0$, so $\nu_a(v,\beta)$ fixes their columns and belongs to $H_a$. Nonidentity matrix entries can only send $e_a^*$ to earlier degrees or add a multiple of $e_a$ to a residual vector. This is the unitriangular condition of $\mathcal N_{<a+1}$. [Lean source · Using the action formula to check both subgroups](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=134#L132)

### L138 mul_heisenbergElem

Let $s\in H_{a+1}$. It fixes $e_a,e_a^*$, acts on the residual space, and preserves the Hermitian pairing. Substitute $s^{-1}w$ for $w$ in the previous identity and apply $s$ to the result. The quantities $w_{e_a^*}$ and $\beta$ are unchanged, and $v$ becomes $sv$ by the residual block action. Thus $s\nu_a(v,\beta)=\nu_a(sv,\beta)s$. [Invariance of the residual block](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l181-inclmatrix_mulvec_floor_block) · [Lean source · The form-preserving action in Heisenberg coordinates](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=142#L138)

### L144 heisenbergElem_mul

Apply the vector action twice. The residual parameter of $\nu_a(v,\beta)\nu_a(w,\gamma)$ is $v+w$. Acting on $e_a^*$ gives coefficient $\beta+\gamma-\tau(h(v,v)+h(w,w))-h(v,w)$ at $e_a$. Adding back $\tau h(v+w,v+w)$ shows that the skew parameter is

$$
\beta+\gamma+\tau h(w,v)-\bar\tau h(v,w)
=\beta+\gamma+\operatorname{skewPart}(\tau h(w,v)).
$$

The action on the residual vectors and on the other basis columns agrees with this parameter too. This proves the multiplication formula. [Lean source · Computing the entries of the product](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=146#L144)

### L150 exists_col_eq_heisenbergElem

Let $g\in H_a$ act on a basis vector of hyperbolic pair $a$ scaled by $c$, with image $w$ having coordinate $1$ at $e_a^*$. Earlier coordinates vanish, so $w=e_a^*+v+d e_a$ with $v$ residual. Since the input is isotropic, $h(w,w)=0$ and therefore $d+\bar d=-h(v,v)$. Put $\beta=d+\tau h(v,v)$. It is skew and equals $\operatorname{skewPart}(\bar\tau d)$. The action formula for $\nu_a(v,\beta)e_a^*$ then gives $w$. [Lean source · Reading the residual vector and determining the skew coordinate by isotropy](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=157#L148)

### L161 exists_heisenbergElem_mem_floorGroup

Assume $g\in Q_{a+1}\cap H_a$. The dual-row condition gives entry $1$ at $e_a^*$ in $ge_a^*$. Use the preceding result to take $\nu\in\mathcal N_a$ with $\nu e_a^*=ge_a^*$. The element $g^{-1}\nu$ is already in $H_a$ and fixes $e_a^*$. It is also in $Q_{a+1}$, which together with $H_a$ forces it to fix the new frame vector $e_a$. It therefore fixes every column of layer below $a+1$, so $g^{-1}\nu\in H_{a+1}$. [The dual-row condition](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l235-unitrigroup_dual_row) · [Lean source · Matching the column and checking the next stabilizer](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=167#L159)

### L169 exists_floorGroup_mul_floorUnipotent

Let $s\in Q_{l+1}\cap H_l$. If $l<\varrho$ apply the preceding claim to $s^{-1}$ to choose $\nu$ with $s\nu\in H_{l+1}$. Then $s=(s\nu)\nu^{-1}$ has second factor in $\mathcal N_l$. If $l=\varrho$, $Q_{\varrho+1}\cap H_\varrho=H_{\varrho+1}$ and the identity is a valid unipotent factor. At still higher layers the intersection of the full unipotent group with $H_l$ is trivial, giving the same decomposition. [Lean source · Decomposing according to whether a hyperbolic pair remains](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=172#L169)

### L174 exists_floorGroup_mul_unipotentBelow

Induct on $j$, writing $s\in Q_j$ as $\gamma\nu$ with $\gamma\in H_j$ and $\nu\in\mathcal N_{<j}$. At $j=0$, $H_0$ is the full group, so take $\nu=1$. If $s\in Q_{j+1}$, it is also in $Q_j$, giving the earlier decomposition. Since $\nu$ belongs to every $Q_l$, $\gamma=s\nu^{-1}\in Q_{j+1}\cap H_j$. Decompose $\gamma=g n$ with $g\in H_{j+1}$ and $n\in\mathcal N_j$. The product $n\nu$ belongs to $\mathcal N_{<j+1}$, completing the induction. [Lean source · Moving the new Heisenberg factor to the right at each step](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=179#L174)

### L184 mem_besselS

The Bessel subgroup is $Q_{\varrho+1}$, for the final frame prefix. Its decomposition gives $s=h\nu$, where $h\in H_{\varrho+1}$ is the Bessel stabilizer factor and $\nu$ is in the Bessel unipotent subgroup. Conjugation by $h$ preserves that subgroup, so $s=(h\nu h^{-1})h=uh$. Conversely both factors belong to $Q_{\varrho+1}$, hence so does their product. [Lean source · Moving the unipotent factor to the left](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=187#L181)

### L191 besselS_le_normalizer_besselU0

Let $s$ be in the Bessel subgroup and $u$ a Bessel unipotent element fixing each frame vector. The element $s$ normalizes the full Bessel unipotent subgroup, so conjugation preserves unipotence in it. Also $s$ preserves the span of the frame, on which $u$ is the identity. Thus $sus^{-1}$ fixes each frame vector. This proves normalization of the frame-fixing unipotent subgroup by $s$. [Lean source · Checking the unipotent subgroup and the frame action together](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=195#L189)

### L199 unipotentBelow_induction

Only the identity lies in $\mathcal N_{<0}$, where the initial condition applies. For $s\in\mathcal N_{<j+1}$, $s\in Q_j$ gives a decomposition $s=\gamma\nu$ with $\gamma\in H_j$ and $\nu\in\mathcal N_{<j}$. Then $\gamma=s\nu^{-1}$ also lies in $\mathcal N_{<j+1}$, so $\gamma\in\mathcal N_j$. Use induction for $\nu$ and the recursion for left multiplication by $\gamma$, giving $C(j+1,s)$. [Lean source · Splitting off the new unipotent layer](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=203#L197)

### L206 exists_eq_heisenbergElem_of_mem

For $g\in\mathcal N_a$ choose $\nu_a(v,\beta)$ with $g^{-1}\nu_a(v,\beta)\in H_{a+1}$. The product also lies in $\mathcal N_{<a+1}$, whose intersection with the stabilizer is trivial. Thus $g^{-1}\nu_a(v,\beta)=1$, giving the parametrization. [Trivial intersection of the two types of subgroups](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l145-eq_one_of_mem_floorgroup_inf) · [Lean source · Using the trivial intersection to identify the unipotent elements](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=209#L205)

### L211 heisenbergElem_inv

In the multiplication formula set the second vector to $-v$ and its skew coordinate to $\operatorname{skewPart}(\tau h(v,v))-\beta$. The vectors cancel. The skew correction $-\operatorname{skewPart}(\tau h(v,v))$ makes the central coordinate vanish too, giving the inverse parameter. [Lean source · Substituting in the group law to obtain the identity](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=213#L211)

### L217 simpleRootSum_conj_heisenbergElem

Let $s\in H_{a+1}$. Conjugation replaces vector parameter $v$ by $sv$. Only the $a$-th adjacent term can contribute to the frame superdiagonal sum in layer $a$. Substitute $f_{a+2}$ into the Heisenberg action to get $-h(sv,f_{a+2})$. Since $s$ preserves the form, this is $-h(v,s^{-1}f_{a+2})$, the pairing with the orbit point. [Only the root coordinate of this layer can contribute](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l148-floorunipotent_superdiag_eq_zero) · [Lean source · Reading that root and transferring the isometry](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=222#L215)

## Bases and volume of the residual spaces

### L231 floorVolume

The layer-$l$ residual space $V_l$ retains coordinates of layers at least $l$. Give these coordinates product volume and push it to the full space by padding with zeros. This is the layer volume. [Lean source · Pushing forward the product volume of the residual space](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=232#L229)

### L236 HyperbolicBasis

For $V_\varrho=X_0\oplus A z$ specify a column frame of $m+1$ hyperbolic pairs and $\iota$ orthonormal vectors. Require the standard direct sum Gram matrix, the column-count identity $k+1=|\iota|+2m+2$, and modulus $1$ for the determinant of the original middle block. These conditions will give preservation of volume. [Lean source · The Gram, dimension, and determinant modulus conditions](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=240#L234)

### L248 Place.weylLaw

Set $d_l=k+1+2(\varrho-l-1)$, using truncated subtraction for natural numbers. Weight scalar volume at $c$ by $\operatorname{md}(c)^{d_l}$ and push forward along $c\mapsto w_l(c)^{-1}$ for the Weyl measure of the layer. [Lean source · The modulus weight and pushforward](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=249#L246)

### L251 measurePreserving_inclMatrix

If $g$ bijects the coordinate indices, the inclusion matrix just permutes coordinates. Each coordinate has the same scalar volume, so the map preserves product measure. [Lean source · Recognizing the inclusion matrix as a coordinate permutation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=252#L251)

### L255 gram_inclMatrix

Column $j$ of $E_g$ is the unit vector at $g(j)$. Thus $(E_g^*JE_g)_{ij}=J_{g(i),g(j)}$, the principal submatrix obtained by selecting rows and columns by $g$. [Lean source · Extracting entries by unit columns on the two sides](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=256#L254)

### L258 map_inclMatrix_eq_floorVolume

Suppose $f$ is injective and its image is exactly the set of indices in layers at least $l$. Then $f$ identifies the source coordinates with these indices. The inclusion matrix for $f$ first reindexes the coordinates and then applies the standard inclusion. Reindexing preserves volume, so both pushforwards give $\operatorname{floorVolume}(l)$. [Lean source · The coordinate bijection given by the image](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=261#L258)

### L265 FloorPairs

In a local basis of $V_b$ separate the chosen hyperbolic pair of the middle frame. Index the other pairs by the disjoint union of the $m$ middle-frame pairs and the original pairs in layers at least $b$. [Lean source · The two sets of remaining hyperbolic pairs](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=265#L263)

### L269 HyperbolicBasis.floorBasis

Combine the prescribed basis of the middle part with the original basis of the remaining pairs to make a basis of $V_b$. Act by the middle basis matrix on its block and by the identity elsewhere. Reorder into the chosen pair, the other first vectors, the orthonormal part, and the other dual vectors. Include into the full space. [Lean source · Block change of basis, reindexing, and inclusion](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=272#L267)

### L274 HyperbolicBasis.gram_floorBasis

Restrict the full Gram matrix to the residual coordinates. It is the direct sum of the middle Gram matrix and the remaining hyperbolic blocks. The prescribed basis change puts the middle block into standard hyperbolic and orthonormal parts. Reindexing the hyperbolic pairs gives the specified standard Gram matrix. [Lean source · Restricting the Gram matrix and using the middle frame identity](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=277#L274)

### L281 HyperbolicBasis.measurePreserving_mulVec

By the column count reindex to make the basis matrix $E$ square. The matrix $E^*TE$ is a standard Gram matrix with square the identity. Thus $\det E$ is a unit. Take determinants and local moduli in the Gram identity. By modulus $1$ for the determinant of $T$ and conjugation invariance, $\operatorname{md}(\det E)^2=1$ and hence $\operatorname{md}(\det E)=1$. The determinant formula for linear pushforward gives volume preservation. [Lean source · The Jacobian from the Gram identity](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=288#L279)

### L290 HyperbolicBasis.map_floorBasis_volume

Column permutations and block regrouping preserve product volume. The preceding result gives volume preservation for the middle basis change, and the other blocks use the identity. Inclusion into the full space is the map defining layer volume. Thus pushforward along $F.\operatorname{floorBasis}$ is $\operatorname{floorVolume}(b)$. [Lean source · Composing the measure-preserving maps](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=295#L290)

## Heisenberg measure and translations

### L302 Place.heisenbergMeasure

If $l<\varrho$, push the product of residual volume and skew-center Haar measure along $(v,\beta)\mapsto\nu_l(v,\beta)$ to obtain $\eta_l$. Beyond the hyperbolic layers use the point mass at the identity. [Lean source · Pushing product measure through Heisenberg coordinates](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=303#L300)

### L305 measurableSet_floorGroup

The subgroup $H_l$ is defined by specified entries equalling their identity values. Each condition is a closed fiber of a continuous function, so the intersection is closed and $H_l$ is measurable. [Lean source · The coordinate equations define a closed set](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=306#L305)

### L308 heisenbergMeasure_eq_dirac_one

For $l\ge\varrho$ the second branch of the definition gives $\eta_l=\delta_1$. [Lean source · The branch with no remaining hyperbolic pair](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=310#L308)

### L312 continuous_orbitPoint

Group inversion, taking the matrix, and acting on a fixed vector are continuous. Thus $g\mapsto g^{-1}f_{b+1}$ is continuous. [Lean source · Composing the continuous maps](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=313#L312)

### L316 s-finiteness of Heisenberg measure

With a hyperbolic pair the source product is s-finite, and pushforward preserves s-finiteness. The other branch is a finite point mass. [Lean source · s-finiteness in both branches](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=317#L315)

### L319 isClosedEmbedding_unitary_coe

For an invertible Hermitian form the condition $g^*Jg=J$ is a closed equation in the matrix space. The formula $J^{-1}g^*J$ recovers the inverse continuously. Thus the underlying matrix map is a topological embedding with closed image. [Lean source · The closed embedding of the unitary group into matrices](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=321#L319)

### L323 measurable_unitary_of_coe

A closed embedding is a measurable embedding and the domain's Borel structure is pulled back from the matrix coordinates. Measurability of the underlying matrix function therefore gives measurability of the group-valued function. [Lean source · Measurability via the embedding](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=325#L323)

### L327 continuous_weylElem

With fixed length and unit parameters every matrix entry is constant or a unit coordinate or its conjugate inverse. All are continuous, and the closed embedding gives continuity of the group-valued map. [Lean source · Continuity at each fixed matrix entry](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=330#L327)

### L334 measurable_floorWeyl

Now parameters may be arbitrary scalars. The measurable unit-group embedding has measurable image, so being a unit is measurable. The matrix entries in the branches come from constants, the parameter, or the measurable total inverse. Entrywise measurability and the unitary embedding prove the claim. [Lean source · The invertible branch and coordinatewise measurability](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=339#L332)

### L341 continuous_heisenbergElem

The Eichler matrix entries use the parameters, conjugation, the pairing, and matrix operations. These are continuous, so the closed unitary embedding gives continuity of the Heisenberg parametrization. [Lean source · Continuity of the Eichler matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=343#L341)

### L345 measurePreserving_floor_block_mulVec

The element $s\in H_l$ fixes earlier columns. Its matrix is block triangular with identity earlier block, so the residual determinant is $\det s$. Preservation of the form by $s$ gives $\det s\,\overline{\det s}=1$ with local modulus $1$. Thus the residual action preserves volume. [Lean source · Comparing the residual and full determinants](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=349#L345)

### L351 ae_mem_floorUnipotent

With a hyperbolic pair every value of the parametrization lies in the measurable subgroup $\mathcal N_l$. Thus its pushforward is concentrated there. The point mass branch is also concentrated in $\mathcal N_l$ since it is at the identity. [Lean source · Concentration of the pushforward and point mass](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=354#L351)

### L356 heisenbergMeasure_mconv_dirac

For $s\in\mathcal N_l$ in a hyperbolic layer write $s$ as $\nu_l(v_0,\beta_0)$. The group law makes left or right multiplication by $s$ translate the vector parameter by $v_0$. At each fixed vector parameter the central translation is by a fixed skew element. Apply translation invariance of skew Haar measure and then of vector volume. Thus both translations preserve $\eta_l$. For $l\ge\varrho$ the subgroup $\mathcal N_l$ is trivial, so the same holds. [Lean source · Translating the center and vector coordinates in succession](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=364#L356)

### L366 dirac_mconv_heisenbergMeasure_comm

Let $s\in H_{l+1}$. Its conjugation is $(v,\beta)\mapsto(sv,\beta)$ in Heisenberg coordinates. The residual action preserves volume and the center is fixed, so $\eta_l$ is invariant under conjugation. This is $\delta_s*\eta_l=\eta_l*\delta_s$. The point mass at the identity also satisfies the relation. [Lean source · Changing vector coordinates under conjugation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=370#L366)

## Convolution and quadrics

### L374 descConv

Starting at $a$, convolve $i$ consecutive layer measures in decreasing order as $\sigma_{a+i-1}*\cdots*\sigma_a$. For the empty family use the identity point mass. [Lean source · Recursing from the lower end for descending convolution](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=374#L372)

### L378 ascConv

The first $j$ measures convolved in increasing order give $\sigma_0*\cdots*\sigma_{j-1}$. The empty family gives the identity point mass. Append each new layer on the right. [Lean source · The initial measure and recursion for ascending convolution](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=378#L376)

### L380 s-finiteness of descending convolution

A point mass is finite. The product of two s-finite measures and its pushforward under multiplication are s-finite. Add the lower layers successively to get the result. [Lean source · Induction on the length of convolution](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source#L380)

### L382 s-finiteness of ascending convolution

Start with the finite identity point mass and convolve one s-finite measure on the right at each step. Product and pushforward preserve this property, proving the result by induction. [Lean source · Adding the layers in increasing order](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source#L382)

### L386 lintegral_mconv_dirac

With $\delta_s$ in the second variable, convolution is the pushforward of $\mu$ along $x\mapsto xs$. Right translation is a measurable isomorphism, so for a nonnegative function the pushforward integral is $\int f(xs)\,d\mu(x)$. [Lean source · The integral under right translation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=387#L386)

### L389 lintegral_dirac_mconv

With $\delta_s$ in the first variable, convolution pushes $\mu$ forward along $x\mapsto sx$, giving integral $\int f(sx)\,d\mu(x)$. [Lean source · The integral under left translation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=390#L389)

### L392 lintegral_eq_of_dirac_mconv_eq

If $\delta_s*\mu=\mu*\delta_t$, integrate $y\mapsto f(s^{-1}y)$ against both measures. The left side gives $\int f\,d\mu$ and the right gives $\int f(s^{-1}xt)\,d\mu(x)$. [Lean source · Integrating the same test function against the two translations](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=394#L392)

### L396 lintegral_mconv_symm

Write the convolution integral as the product-measure integral of $f(xy)$. By Tonelli exchange the integrals to integrate first in $x$ and then in $y$. [Lean source · Exchanging integrals while preserving the order of the group product](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=397#L396)

### L399 mconv_apply_eq_lintegral

For measurable $Y$ its convolution mass is the product-measure mass of its inverse image under multiplication. At fixed $y$ the $x$-section of that inverse image is $\{x:xy\in Y\}$. Integrate the $\mu$-masses of these sections. [Lean source · Sections of the inverse image under multiplication](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=400#L399)

### L403 ae_mem_mconv

If $\mu,\nu$ are concentrated on the measurable subgroup $S$, the product measure is concentrated on $S\times S$. Multiplication takes this into $S$, so the convolution is concentrated on $S$. [Lean source · Passing concentration from the product measure to the pushforward](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=405#L402)

### L407 mconv_comm_of_ae

For a nonnegative measurable test function, express both convolution integrals with outer measure $\mu$. Inside, a fixed $s$ translates the variable of $\nu$ on the left or on the right. Almost everywhere the point mass convolutions agree by hypothesis. The outer integrals therefore agree, giving equality of measures. [Lean source · Comparing convolutions by point mass commutation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=410#L407)

### L412 descConv_add

In descending convolution of length $i+j$, the higher $j$ factors are on the left and the lower $i$ on the right. Induct on the length from the lower end. Associativity puts the new lowest layer into the right segment. The empty segment uses $\delta_1$. [Lean source · Splitting the descending convolution at the specified length](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=413#L412)

### L415 descConv_succ

In the preceding identity start at zero and take a one-factor higher segment. The left factor is $\sigma_i$, and the right is the descending convolution of the first $i$ layers. [Lean source · Separating the highest layer](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=416#L415)

### L419 exists_ne_zero_of_ae

If $p$ holds almost everywhere and $p$ implies $f=0$, then $f$ vanishes almost everywhere and its nonnegative integral is zero. Contraposition gives a point satisfying $p$ and $f\ne0$ when the integral is nonzero. [Lean source · Contraposition using almost-everywhere vanishing](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=420#L418)

### L424 HyperbolicBasis.floorQuadric

In the standard Gram coordinates for layer $b$ take the flat quadric measure of Hermitian square $h(f_{b+1},f_{b+1})$ and push forward by the layer basis matrix. One may instead use any skew parameter $\beta$, corresponding to square $\delta^{-1}\beta$. [The flat quadric measure](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l123-placequadricmeasure) · [Lean source · Pushing forward the standard quadric by the layer basis](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=426#L422)

### L428 HyperbolicBasis.isDisintegration_floorVolume

Standard flat quadric measures disintegrate standard volume by the Hermitian square. The layer-basis Gram identity makes that square agree with the original Hermitian square under pushforward, and the volume pushforward is $\operatorname{floorVolume}(b)$. This gives a continuous disintegration of layer volume. [The standard disintegration lemma](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l210-placeisdisintegration_quadricmeasure) · [Lean source · Pushing forward the disintegration and layer volume together](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=432#L428)

### L434 exists_factor_orbitPoint

Let $\Phi$ be measurable and left invariant under $Q_{b+1}\cap H_b$. If $\sigma,\tau\in H_b$ have the same orbit point, then $\sigma\tau^{-1}$ is in this stabilizer, so $\Phi(\sigma)=\Phi(\tau)$. Thus $\Phi$ on $H_b$ factors as a function of the orbit point. The set $H_b$ is a measurable subspace of the group and the orbit map is continuous with nonempty standard Borel target. The measurable factorization lemma gives a measurable function on the entire vector space. [The stabilizer of a common orbit point](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l114-inv_mul_mem_of_orbitpoint_eq) · [Lean source · Measurable factorization of a function constant on fibers](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=440#L434)

### L442 ae_descConv_mem

If every layer measure $\sigma_l$ is concentrated on $H_l$, then the higher layers beginning at $l$ are also concentrated on $H_l$, since $H_{l'}\subseteq H_l$. At each step the convolution of two measures concentrated on a subgroup is again concentrated there, so the descending convolution is concentrated on $H_l$. [Lean source · Induction on concentration via inclusions of layer groups](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=443#L442)

### L447 ascConv_heisenbergMeasure_dirac_comm

For $s\in H_j$, each $a<j$ has $s\in H_{a+1}$. Thus $\delta_s$ commutes with $\eta_a$. By associativity pass it through every factor, obtaining commutation with $\eta_{<j}$. [Lean source · Using the one-layer commutation in each factor](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=449#L447)

### L451 ascConv_heisenbergMeasure_succ

By definition $\eta_{<j+1}=\eta_{<j}*\eta_j$. The measure $\eta_j$ is concentrated on $\mathcal N_j\subseteq H_j$, and each point mass there commutes with $\eta_{<j}$. Integrate the point mass identities over $\eta_j$ to move the new factor to the left. [Lean source · From point mass commutation almost everywhere to convolution commutation](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=453#L451)

### L455 ascConv_heisenbergMeasure_invariant

Induct on the unipotent layers of $\mathcal N_{<j}$. Start at the identity. In the step write $s=n\nu$ with $n\in\mathcal N_j$ and $\nu\in\mathcal N_{<j}$. Write $\eta_{<j+1}$ as $\eta_j*\eta_{<j}$ or in the reverse factor order. Put the factor to be translated on the appropriate side. One-layer invariance absorbs $n$ and the previous-layer invariance absorbs $\nu$. Thus left and right translation by $s$ preserve convolution. [Lean source · Absorbing the two parts of a translation in the two convolution orders](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=458#L455)

### L460 ae_ascConv_mem_unipotentBelow

The empty convolution is concentrated at the identity. If the old convolution is concentrated on $\mathcal N_{<j}$, it is also concentrated on $\mathcal N_{<j+1}$, and the new factor $\eta_j$ is concentrated on $\mathcal N_j\subseteq\mathcal N_{<j+1}$. The subgroup concentration lemma gives the claim for the new convolution. [Lean source · Concentration as each unipotent layer is added](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=462#L460)

## The local Plancherel bound

### L466 Place.plancherel_inequality

Let $\eta$ be a unit and $f$ measurable and integrable, with $D=|\iota|$. Write $F_\eta(v)=\int \psi(\eta\bar v\cdot w)f(w)\,dw$. Use the continuous integrable nonnegative kernel $G$ in the local place data, with $G(0)=1$ and Fourier transform $\widehat G(z)=\int G(v)\psi(\bar v z)\,dv$ satisfying $\int|\widehat G|\le c$. For a unit $u$ first bound the truncated integral

$$
I_u=\int |F_\eta(v)|^2\prod_{i\in\iota}G(\bar u v_i)\,dv .
$$

Since $G$ is continuous at zero and equals one there, the weight converges pointwise to one as $u$ tends to zero through units. The units are dense near zero by the almost-everywhere unit condition for Haar measure. Fatou's lemma bounds the untruncated integral by any uniform bound for the truncations. [The Fourier kernel hypothesis for a place](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l21-place) · [Lean source · Removing the cutoff by taking units tending to zero](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=473#L464)

In $I_u$ change variables by $v'=\bar u v$, producing $\operatorname{md}(u)^{-D}$ and replacing the frequency by $\eta/u$. Expand the squared modulus with the two $f$ variables $x,y$. The absolute integrand is bounded by integrable $\prod_iG(v'_i)|f(x)||f(y)|$, so exchange the integrals. Integrate $v'$ first to get $\prod_i\widehat G((\eta/u)(y_i-x_i))$ by the coordinate product. Thus

$$
I_u\le \operatorname{md}(u)^{-D}
\int \left(\prod_i|\widehat G((\eta/u)z_i)|\right)
\left(\int |f(x)f(x+z)|\,dx\right)\,dz .
$$

Here $z=y-x$ preserves product volume. Cauchy–Schwarz in the inner integral and translation invariance of volume give bound $\int|f|^2$. Coordinate changes bound the outer integral by $(c/\operatorname{md}(\eta/u))^D$. Multiply by $\operatorname{md}(u)^{-D}$ to get $(c/\operatorname{md}\eta)^D\int|f|^2$, independent of $u$. The Fatou step now proves the claim. [Lean source · Expanding the square, changing variables, and applying Cauchy–Schwarz](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=495#L473)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=495#L466)

### L499 measurePreserving_shuffle_coords

Express the two composite coordinate spaces as products, then merge the three finite groups $x,w,y$ into coordinates on a disjoint union. For each nonnegative measurable function both integrals agree after product integration and exchange of the order. The final factor $\zeta$ is unchanged. Thus reindexing preserves measure. [Lean source · Comparing the product measures on test functions](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=502#L497)

## The big Bruhat cell

### L517 Filling.exists_big_cell_decomp

Assume all leading principal minors of the frame Gram matrix of $\gamma$ are nonzero. Construct the following decomposition by induction on $j$

$$
\gamma=u^{-1}w_{p,j}\sigma u',
\qquad u,u'\in\mathcal U,\quad \sigma\in H_j .
$$

At $j=0$ take both unipotent elements to be $1$ and $\sigma=\gamma$. At stage $j$ the left and right unipotent actions preserve leading principal minors. The first $j$ frame entries are on the Weyl diagonal, with $\sigma\in H_j$ fixing the corresponding hyperbolic pairs. In the enlarged principal block of size $j+1$, the first $j$ entries of the added column vanish and the diagonal entry is $x=\sigma_{e_j^*,e_j}$. If $x=0$ the minor would vanish. Since the ground ring here is a field, $x$ is a unit. [Preservation of the minors under both translations](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l34-fillingleadingminor_framegram_besselu_mul) · [Lean source · The nonzero principal minor supplies the pivot](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=525#L511)

The vector $x^{-1}\sigma e_j$ has dual coordinate $1$. Choose $\nu\in\mathcal N_j$ making it $\nu e_j^*$. Thus $g=\nu w_j(x)$ and $\sigma$ agree on $e_j$, giving $\sigma^{-1}g\in Q_{j+1}\cap H_j$. The dual-column matching lemma gives $\nu'\in\mathcal N_j$ with $\sigma' = g^{-1}\sigma\nu'\in H_{j+1}$. Therefore

$$
\sigma=\nu w_j(x)\sigma'(\nu')^{-1}.
$$

The first $j$ Weyl factors commute with $\nu$ and $w_j(x)$. Absorb $\nu,(\nu')^{-1}$ into the two unipotent factors and append $x$ to the Weyl parameters. This is the stage $j+1$ decomposition. Take $j=\varrho$. [Matching the dual column of the new layer](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l161-exists_heisenbergelem_mem_floorgroup) · [Lean source · Adding the pivot to the Weyl element and absorbing the unipotent factors](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=533#L526)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=533#L517)

### L537 Filling.coe_weylElem_mul

For $\sigma\in H_\varrho$ the columns of both kinds of hyperbolic vectors are fixed. The remaining block is the action on $X_0\oplus Az$. Left multiplication by $w_{p,\varrho}$ sends the ordinary columns to $p_a e_a^*$ and the dual columns to $\overline{p_a}^{-1}e_a$, and preserves the middle block action of $\sigma$. This gives the block matrix columnwise. [Lean source · The two types of hyperbolic columns and the middle block](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=539#L537)

### L541 Filling.frameGram_weylElem_mul

Use the Hermitian pairing on the frame vectors of the block matrix. Between ordinary hyperbolic frame vectors the only nonzero entries can be the diagonal values $h(e_a,p_a e_a^*)=p_a$. They have no cross terms with the final $z$ entry, whose diagonal value is $h(z,\sigma z)$ from $\sigma$. This gives the stated diagonal frame Gram matrix. [Lean source · Taking the frame pairings in the block matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=543#L541)

### L545 Filling.big_cell_unique

Fix $\sigma\in H_\varrho$. Normalize two big-cell expressions by the pair of unipotent factors on one side to obtain

$$
u\,w_q\sigma=w_p\sigma\,u',
\qquad u,u'\in\mathcal U .
$$

Read the column at each $e_b$. The left side is $q_b u e_b^*$. The right side is $p_b e_b^*$ plus a linear combination of earlier $e_a^*$, since $u'$ is upper unitriangular on the frame. In $u e_b^*$ the $e_b^*$ coordinate is $1$, and the earlier $e_a^*$ have greater degree so their entries vanish by unitriangularity. Comparing entries yields $p_b=q_b$ and $u e_b^*=e_b^*$. [Lean source · Comparing parameters in the hyperbolic columns and fixing the dual frame](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=552#L545)

Fixing the dual frame gives $u=1$ for the Bessel unipotent element. The parameters agree, so the Weyl elements agree. Cancel that element and $\sigma$ in the normalized equation to get $u'=1$. Hence the original pairs of unipotent factors agree. [A unipotent element fixing the dual columns is the identity](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l174-eq_one_of_mem_besselu_of_fix) · [Lean source · Cancelling the Weyl element and the residual factor](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=554#L553)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=554#L545)
