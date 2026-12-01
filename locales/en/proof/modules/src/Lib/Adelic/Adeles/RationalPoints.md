# Fundamental domains and covolumes of rational points in adele spaces

Rational points enter the adele space through the diagonal embedding at all places. For a totally imaginary number field the infinite part has one complex coordinate per place. Approximation first moves the finite part into the integral adeles. A fundamental domain for the remaining integral lattice then handles the infinite places. [Definitions of the diagonal rational points and the volume-one fundamental domain](#l22-ratadeles "Starts at the first subsection for these definitions or lemmas")

Approximation at the finite places follows from local approximation by integers and the Chinese remainder theorem. The finite measure is normalized by the reciprocal of the Minkowski covolume. [Mathematical proof · Congruence approximation at the finite places](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l118-exists_dvd_sub_algebramap) · [Mathematical proof · Volume of the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l57-volume_ô)

The construction for the unit ideal also applies to any invertible fractional ideal. The volume gains a factor of its absolute norm. [Mathematical proof · Product fundamental domain for a fractional ideal](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l119-exists_funddomain_prod)

The relative different of a CM field can be handled using a particular algebraic integer. It is constructed from a 28th root of unity and differs from its conjugate by a unit. [Mathematical proof · An algebraic integer whose conjugate difference is a unit](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star)

## The diagonal lattice and its fundamental domain

### L16 Φ_eq_or

The infinite places are complex embeddings modulo complex conjugation. For an embedding $\phi$, the map $\Phi_{[\phi]}$ is the embedding chosen for the same infinite place. Hence it equals either $\phi$ or the complex conjugate of $\phi$. [Lean source · Recovering the two embeddings representing the same infinite place](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source#L16)

### L22 ratAdeles

Take the diagonal map $E\to\mathbb A_E$ and its image of $E$ as a subgroup of the additive adele group. [Lean source · Taking the image of the diagonal additive map](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=22#L21)

### L26 ratVectors

On the given set of indices, take the image of the coordinatewise diagonal embedding $E\to\mathbb A_E$. This is the additive subgroup of rational vectors. [Lean source · Taking the image of the coordinatewise embedding](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=26#L24)

### L30 ratMatrices

Embed each matrix entry diagonally. The image is the additive subgroup of rational matrices in the group of adelic matrices. [Lean source · Applying the diagonal additive map to each matrix entry](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=30#L28)

### L34 HasFundDomain

For an additive homomorphism $f:I\to B$, the condition requires a compact set $C$ containing a measurable set $D$ of volume one, such that for every $x\in B$ there is exactly one $a\in I$ with $f(a)+x\in D$. Thus $D$ selects one point from each translation orbit. [Lean source · Volume one and the unique-translation condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=34#L32)

### L38 IsCovolOneLattice

A covolume-one lattice is a discrete additive subgroup $\Lambda$ with compact quotient of total quotient measure one and a compact set whose $\Lambda$-translates cover the original space. [Lean source · Discreteness, compact quotient, and probability quotient measure](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=39#L36)

### L43 mem_ratVectors

If an adelic vector comes from an $E$-vector, each coordinate lies in the diagonal image of $E$. Conversely choose a preimage for each coordinate and assemble these into a vector giving a preimage of the whole adelic vector. [Lean source · Expressing existence of a rational vector preimage coordinatewise](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=44#L43)

### L46 mem_ratMatrices

As with vectors, choose a number-field preimage of each entry and assemble these into a rational matrix. Thus a matrix is in the rational matrix subgroup exactly when each entry lies in the diagonal image. [Lean source · Identifying matrix preimages by entrywise equality](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=47#L46)

### L49 toAdele_half_add_half

The two copies of $1/2$ sum to $1$ in the number field. The diagonal ring map preserves addition and identity, so the same equality holds in the adeles. [Lean source · Transporting the addition identity to the adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=50#L49)

### L52 toAdele_inv_mul_cancel

For nonzero $x\in E$, we have $x^{-1}x=1$. The diagonal embedding preserves multiplication, so the images of $x^{-1}$ and $x$ multiply to one. [Lean source · Transporting the inverse identity to the adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=53#L52)

### L59 HasFundDomain.pi

Let $D\subseteq C$ be the fundamental domain in one coordinate. Form the product of $D$ over the finite coordinate set. It lies in the compact product of $C$, is measurable, and has product volume one. For any vector the unique translates coordinate by coordinate give a unique translating vector. Thus the product is a fundamental domain. [Lean source · Taking the finite product and proving uniqueness in each coordinate](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=61#L58)

### L66 HasFundDomain.isCovolOneLattice

Let $D\subseteq C$ be the volume-one fundamental domain and let $\Lambda=f(I)$. For $\lambda\in\Lambda\cap(D-D)$, write $x=y+\lambda$ with $x,y\in D$. The zero translation and the translation giving $\lambda$ both take $y$ into $D$. Uniqueness forces $\lambda=0$. The fundamental domain has positive Haar measure, so its difference set contains a neighborhood of zero by the Steinhaus theorem. Thus zero is isolated in $\Lambda$ and $\Lambda$ is discrete. [Lean source · Using a neighborhood in the difference set and excluding nonzero lattice points](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=71#L63)

The fundamental-domain condition makes the image of $C$ cover the quotient, so the quotient is compact as a continuous image of a compact set. Along each $\Lambda$-orbit, the sum of $1_D$ is one. Apply the Weil integration formula to the integral over $B$ of that indicator to get $\operatorname{vol}(D)=\operatorname{vol}(\Lambda\backslash B)=1$. Together with the covering by translates of $C$, this is the covolume-one condition. [Mathematical proof · Normalizing the orbit integral](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l28-iscutoff) · [Lean source · Covering the quotient by a compact image and integrating the indicator of the domain](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=77#L72)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=77#L66)

### L82 exists_mixedEquiv

The Minkowski space of a totally imaginary field has no real coordinates. Reindex its complex coordinates by all infinite places. At each place the embedding used in the Minkowski map and $\Phi_v$ differ at most by complex conjugation. Conjugate the necessary coordinates to obtain a real-linear isomorphism carrying the Minkowski image to $(\Phi_v(x))_v$. Reindexing preserves product Lebesgue measure, and complex conjugation preserves Lebesgue measure on each complex plane. The whole isomorphism is therefore measure-preserving. [Lean source · Removing the empty real factor, reindexing, and choosing conjugation by place](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=87#L79)

### L92 exists_hasFundDomain

Suppose the infinite embedding $\phi$ is obtained from the Minkowski embedding by a measure-preserving real-linear isomorphism. For the finite part, subtract a rational point to put any finite adele in $\widehat{\mathcal O}_K$. A diagonal rational translation preserves this integrality exactly when it comes from $\mathcal O_K$. Take a half-open Minkowski fundamental domain $F$ for the image of that integral lattice. The unique remaining translation by an element of $\mathcal O_K$ then puts the pair in $F\times\widehat{\mathcal O}_K$. [Lemma · Approximation by integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele "Starts at the first subsection for these definitions or lemmas") · [Lemma · An adelic product fundamental domain](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l119-exists_funddomain_prod) · [Lean source · Using the product fundamental domain for the unit ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=99#L89)

The set $F$ is bounded and measurable and has volume $2^{-r_2}\sqrt{|\operatorname{disc}K|}$. Normalize Haar volume of the integral finite adeles as the reciprocal of this number, so the product domain has volume one. Take a closed ball large enough to contain $F$ and multiply it by the compact integral finite adeles to get the required compact set. [Normalization of the volume of the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l21-vol%C3%B4) · [Lean source · Obtaining a volume-one domain in the product of a closed ball and the integral finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=99#L96)

### L104 exists_hasFundDomain_toAdele

The chosen infinite embeddings of a totally imaginary field come from the measure-preserving Minkowski isomorphism constructed above. Use it in the product-domain construction to get the compact set and volume-one fundamental domain for the diagonal embedding in the full adeles. [Lean source · Applying the general construction to the measure-preserving isomorphism at the complex places](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=105#L101)

### L108 isCovolOneLattice_ratAdeles

The diagonal embedding has a volume-one fundamental domain contained in a compact set. Applying the criterion from that domain makes the diagonal image of $E$ in $\mathbb A_E$ a covolume-one lattice. [Lean source · Producing the lattice structure in one adele coordinate](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=109#L107)

### L111 isCovolOneLattice_ratVectors

Take the product of the fundamental domain across the finite set of vector coordinates. It still has volume one. Apply the same criterion to obtain a covolume-one lattice of diagonally embedded rational vectors. [Lean source · Taking the product of fundamental domains and constructing the lattice](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=112#L111)

### L115 instLatMatrix𝔸RatM

Regard a matrix as coordinates indexed first by rows and then by columns, both finite. Take the product of fundamental domains over each index set in turn. The result is a volume-one fundamental domain for the rational matrices inside the adelic matrices, giving the lattice structure. [Lean source · Applying the product construction to the two matrix index sets](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=116#L114)

### L119 IsCovolOneLattice.finite_preimage

Let $f$ be injective with discrete lattice image, and let $C$ be compact. Choose a neighborhood $U$ of zero so small that only zero of the lattice lies in $U-U$. Finitely many translates of $U$ cover $C$. A translate contains at most one lattice point, since the difference of two such points would be in $U-U$. Hence there are finitely many lattice points in $C$, and injectivity gives a finite preimage. [Lean source · Bounding the preimage of a compact set using discreteness](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=121#L118)

## CM conjugation, the different, and normalization

### L127 Closedness of the fixed-point set of conjugation

Conjugation and the identity map are continuous. Their equalizer in a Hausdorff space is closed, so the elements with $x=\bar x$ form a closed set. [Lean source · Using closedness of the fixed-point set of a continuous map](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source#L127)

### L129 mem_maximalRealSubfield_iff_star_eq

The maximal totally real subfield of a CM field is the fixed field of complex conjugation. Thus $x$ lies in this subfield exactly when $\bar x=x$. [Lean source · Applying the fixed-field description for complex conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=130#L129)

### L132 pair_complexConj_eq_univ

The extension $E/E^+$ is quadratic and Galois, so it has two automorphisms. The identity and the nontrivial complex conjugation are distinct and therefore exhaust the group. [Lean source · Counting the automorphisms of the quadratic extension](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=133#L132)

### L135 trace_maximalReal_eq_add_star

The trace sums the images under the relative Galois automorphisms. Here the images are $x$ and $\bar x$, so $\operatorname{Tr}_{E/E^+}(x)=x+\bar x$ after embedding into $E$. [Lean source · Expanding the sum over the two automorphisms](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=137#L135)

### L139 norm_maximalRealSubfield_eq_mul_star

The relative norm is the product over the relative automorphisms. Using the same two elements gives $\operatorname{Nm}_{E/E^+}(x)=x\bar x$. [Lean source · Expanding the product over the two automorphisms](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=141#L139)

### L145 differentIdeal_eq_top

Under the stable unramifiedness hypothesis, take $y\in\mathcal O_E$ such that $y-\bar y$ is a unit. Let $x$ lie in the relative inverse different. Trace duality says that both $t_1=\operatorname{Tr}(x)$ and $t_y=\operatorname{Tr}(xy)$ lie in $\mathcal O_{E^+}$. The quadratic trace formula gives

$$
t_y-\bar y t_1=x(y-\bar y)\in\mathcal O_E.
$$

This holds for every $x$ in the inverse different, hence $y-\bar y$ belongs to the different. Since this element is a unit, the different is the unit ideal. [Lemma · A stable unramifiedness assumption gives an integer whose conjugate difference is a unit](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star) · [Lean source · Taking traces against $1,y$ to exhibit a unit in the different](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=150#L143)

### L152 abs_discr_eq_discr_sq

The discriminant tower formula gives $|\operatorname{disc}E|=|\operatorname{disc}E^+|^{[E:E^+]}\operatorname{Nm}(\mathfrak D_{E/E^+})$, with the absolute ideal norm of the different. The previous result makes the ideal-norm factor one, and the extension has degree two. Thus $|\operatorname{disc}E|=(\operatorname{disc}E^+)^2$. [Lean source · Substituting the different and extension degree in the discriminant formula](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=154#L152)

### L156 volÔ_eq

Put $f=\#\{v\mid\infty\}$. A CM field is totally imaginary, so it has $f$ complex places and degree $2f$. Thus $\sqrt{|\operatorname{disc}E|}=\mathrm{rd}_E^f$. Substitute this in the volume $2^f/\sqrt{|\operatorname{disc}E|}$ of the integral finite adeles to obtain

$$
\operatorname{vol}(\widehat{\mathcal O}_E)=(\mathrm{rd}_E/2)^{-f}.
$$

[Mathematical proof · Discriminant and root discriminant of a totally imaginary field](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l41-abs_discr_eq_rootdiscr_pow) · [Lean source · Expanding the volume formula for the integral finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=158#L156)

### L163 exists_mixedEquiv_maximalReal

The field $E^+$ is totally real, so its Minkowski space has only real coordinates. Its real places correspond by restriction to the infinite places of $E$. Reindex the real coordinates by that correspondence, which preserves product Lebesgue measure. For $a\in E^+$, the number $\Phi_v(a)$ is real, and its real part is the value of the restricted real embedding. Thus reindexing sends the Minkowski image to $(\operatorname{Re}\Phi_v(a))_v$. [Lean source · Removing the empty complex factor and reindexing by the CM field's infinite places](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=170#L160)

### L172 Nontriviality of the finite adele ring

The ring of integers has nonzero nonunits, so it has a nonzero maximal ideal defining a finite place. Evaluation in the completion there preserves zero and one, and those elements differ in the local field. Thus they differ in the finite adeles. [Lean source · Detecting nontriviality by evaluation at a finite place](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=173#L172)

## Embedding rational unitary elements

### L182 Space.mat_ratEmbed

Let $x$ be the adelic change of basis for the space. Embed a rational unitary element $\gamma$ entrywise in the adeles and conjugate it into the space's coordinates. Its matrix is $x^{-1}\gamma_{\mathbb A}x$. [Lean source · Expanding the rational unitary embedding](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source#L182)

### L185 Space.xFin

Take the finite part of each entry in the change of basis $x$. This gives the invertible finite adelic matrix $x_f$. [Lean source · Applying the ring projection to the finite part](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=185#L184)

### L187 Space.coe_embFin

Take the finite part of $x^{-1}\gamma_{\mathbb A}x$. The projection preserves products and inverses of units, so the finite embedding has matrix $x_f^{-1}\gamma_f x_f$. [Lean source · Moving the finite-place projection through the conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=188#L187)

### L190 stdSpace_embFin

The change of basis in the standard space is the identity matrix. The conjugation in the preceding formula is therefore the identity, leaving the entrywise diagonal embedding $E\to\mathbb A_{E,f}$. [Lean source · Using the identity change of basis in the standard space](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=191#L190)

### L195 Space.fact_embFin_injective

If two rational unitary elements have equal finite images, cancel the common invertible conjugation. Then the diagonal images agree in each entry. The diagonal ring map from a field into the nontrivial finite adele ring is injective. Thus the original matrices and the unitary elements agree. [Lean source · Canceling the change of basis and using the injective entrywise embedding](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=196#L195)

### L198 Space.ratEmbed_injective

The full adele embedding followed by the projection to the finite part is the finite embedding. The latter is injective, so the full embedding is injective. [Lean source · Using injectivity of the composite map](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=199#L198)

### L202 Space.discreteTopology_Gamma

For elements of the rational subgroup $\Gamma$, apply the inverse of conjugation by the fixed change of basis to recover rational matrix coordinates. This defines a continuous injection into the lattice of rational adelic matrices. Since the lattice is discrete, each singleton has open preimage in $\Gamma$, making $\Gamma$ discrete. [Lean source · Continuously injecting the rational subgroup into the discrete rational matrix lattice](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=205#L201)

### L207 Discreteness of the images of rational subgroups

The adelic image of any subgroup of the rational unitary group is contained in $\Gamma$. Every subspace of a discrete space is discrete, so the image inherits the discrete topology. [Lean source · Restricting the discrete topology on $\Gamma$ to the subgroup image](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=208#L207)
