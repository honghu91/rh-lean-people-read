# Counting finite-field subspaces, base change for finite adeles, and Hilbert 90

## Minors in variables and finite-field subspaces

### L21 letterMinor

Given a common finite index set $l$, let $i$ and $j$ select the rows and columns respectively. Put the indeterminates $X_{\tau,i(a),j(b)}$ in the matrix indexed by $a,b\in l$. Its determinant is the specified minor. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L21)

### L23 letterMinor_ne_zero

If both index maps are injective, each position of the minor uses a distinct indeterminate. Set the variables in the diagonal positions to $1$ and those in the remaining positions to $0$. The determinant evaluates to $1$, so it is a nonzero polynomial. Lean obtains the minor from a generic determinant by an injective variable renaming. [Lean source · Preserving nonvanishing under injective variable renaming](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=25#L20)

### L28 trivialHecke

For natural numbers $q,m$ and a complex number $X$, take $\prod_{0\le l<m}(1-q^l X)$. When $m=0$, the empty product is $1$. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L28)

### L32 heckePolyCoeff

Put $d=\dim_k U$ and $q=\operatorname{Nat.card}(k)$. The number assigned to the subspace $U$ is $(-X)^d q^{\binom d2}$. The convention for an infinite field gives $\operatorname{Nat.card}(k)$ the value $0$. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=33#L32)

### L38 q_binomial_submodule

Put $c_X(U)=(-X)^{\dim U}q^{\binom{\dim U}{2}}$, where $q$ is the cardinality of the finite base field. For any subspace $W$ we prove

$$
\sum_{U\le W}c_X(U)=\prod_{i=0}^{\dim W-1}(1-q^iX).
$$

If $W=0$, both sides are $1$. Otherwise choose a hyperplane $H$ of $W$. Subspaces contained in $H$ contribute $\sum_{V\le H}c_X(V)$. For any other subspace $U$, put $V=U\cap H$. Then $U/V$ is a line in $W/V$ outside $H/V$. Fix a nonzero vector of $W/H$. Each line has exactly one vector projecting to that chosen vector, and this identifies the lines with its lifts modulo $V$. Thus each $V$ gives $q^{\dim H-\dim V}$ such lines.

Since $\dim U=\dim V+1$, we have $c_X(U)=(-X)q^{\dim V}c_X(V)$. Summing over the lines for fixed $V$ gives $-Xq^{\dim H}c_X(V)$. Combining both families gives $\sum_{U\le W}c_X(U)=(1-q^{\dim H}X)\sum_{V\le H}c_X(V)$. Induction gives the formula. Lean gets the same recurrence by counting the vectors of each $U\setminus H$ in two ways. [Lean source · Recurrence through a hyperplane and double counting](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=52#L35)

## Principal powers of integral ideals

### L56 exists_ideal_pow_eq_span_singleton

If $I=0$, choose exponent one and generator $0$. If $I\ne0$, its class has finite order in the finite ideal class group. Taking the order of the class group for the exponent makes the class of $I^n$ the identity. A nonzero integral ideal in the identity class is principal, giving a generator $y$ with $I^n=(y)$. [Lean source · Finiteness of the class group and the zero ideal case](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=58#L54)

### L62 exists_pow_eq_span_inv_lt

Let $N(I)>1$ and $r>0$. Choose a sufficiently large positive integer $M$. A further positive power of $I^M$ is a principal ideal $(a)$. The ideal norm grows geometrically with the exponent, so $|N_{K/\mathbb Q}(a)|$ can be made arbitrarily large and $a$ is a nonunit.

A bounded fundamental region of the unit lattice gives the following bound. Multiplying any nonzero $x$ by some unit $\varepsilon$ makes every embedding have absolute value at most $C\,|N_{K/\mathbb Q}(x)|^{1/[K:\mathbb Q]}$, for a constant $C$ depending only on the field. Apply this to $a^{-1}$, having arranged that $C\,|N(a)|^{-1/[K:\mathbb Q]}<r$. Then $a\varepsilon^{-1}$ is another generator of $(a)$ whose reciprocal absolute value at every embedding is less than $r$. Multiplication by a unit preserves the ideal and the nonunit condition. [Lean source · Increasing the ideal power and using units to balance the embeddings](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=73#L60)

## Functoriality of the finite adeles

### L76 FinPlace.mem_comap

Pullback of a finite place $w$ uses the inverse image of its prime ideal under the ring map. Hence $x$ belongs to the pulled-back ideal exactly when its image in the extension belongs to the prime ideal of $w$. [Lean source · Expanding the inverse image of a prime ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L76)

### L78 adeleMap_adeleMap

The two successive finite-adele maps along $K\to L\to M$ and the direct map along the composite agree on the diagonal image of $K$, since both restrict there to the composed field embedding. The diagonal image is dense, both maps are continuous, and the target is Hausdorff, so they agree on all finite adeles. [Lean source · Checking the maps on the dense diagonal image](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=80#L78)

### L82 adeleMap_id

The finite-adele map induced by the identity field embedding acts as the identity on the diagonal image. By density and continuity it is the identity everywhere. [Lean source · Extending equality from the dense diagonal image](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L82)

### L85 FinPlace.comap_surjective

Take a nonzero finite prime ideal of the base field. The extension of rings of integers is integral, so there is a prime ideal lying above it. The prime upstairs contains the image of a nonzero element of the prime downstairs, so it is nonzero and defines a finite place. Contraction recovers the given place. [Lean source · Choosing a nonzero prime above the base prime](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=86#L84)

### L88 FinPlace.exists_gal_comap_eq

For a finite Galois extension $M/K$, the Galois group acts transitively on primes above a fixed base prime. If two places have the same contraction, choose an automorphism sending one prime ideal to the other. Pullback is inverse image, so orient the automorphism so that the target prime is the image of the desired pulled-back prime. This gives the required equality. [Lean source · Applying Galois transitivity above the same base place](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=90#L88)

### L92 adeleMap_mem_Ohat

At a place $w$ of the extension, the local element is the image of a component at the base place below $w$. The inverse image of the local ring of integers is the base local ring of integers. Thus integrality of that component is equivalent to integrality of the base component. Since each base place has a place above it, componentwise integrality is equivalent for the two finite adeles. [Lean source · Testing local integrality and using surjectivity on places](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=93#L92)

### L99 star_eq_adeleMap

Conjugation on the finite adeles of a CM field is induced by extending complex conjugation to the places and their completions. The equality therefore holds by definition. [Lean source · Expanding conjugation on the finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L99)

### L101 below_star

Embeddings of CM fields commute with complex conjugation. Contraction of prime ideals is inverse image along the embedding, so conjugating before or after contracting gives the same prime ideal. [Lean source · Using commutation with conjugation to compare prime-ideal membership](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=102#L101)

### L104 adeleMap_star

The two composites agree on the diagonal image of the number field because CM embeddings commute with conjugation. Both are continuous maps of finite adeles, so density of that image gives equality everywhere. [Lean source · Extending commutation from the number field](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=105#L104)

### L107 adeleMap_injective

Suppose a finite adele maps to zero. For each base place choose a place above it. The field embedding between the completions is injective, so the base component is zero. All the components vanish, proving that the kernel is trivial and the map is injective. [Lean source · Checking the kernel at each completion](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=108#L107)

## Base change and Galois descent

### L110 adeleAlgebra

Include the finite adele ring of the base field in the finite adele ring of the extension by the natural map. This ring homomorphism defines the algebra structure. [Lean source · Defining the algebra structure from the inclusion](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=111#L110)

### L113 algebraMap_eq_finAdeleIncl

The algebra structure just constructed comes from the natural inclusion. Thus its algebra map is that inclusion by definition. [Lean source · Expanding the algebra structure](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L113)

### L117 adeleCombination

Let $b_i$ be a finite basis of $L/K$. Embed each $b_i$ diagonally in $\mathbb A_{L,f}$ and use scalar multiplication along $\mathbb A_{K,f}\to\mathbb A_{L,f}$. The image of $(a_i)$ is $\sum_i a_i b_i$. The finite sum defines an $\mathbb A_{K,f}$-linear map in $(a_i)$. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L117)

### L119 adeleCombination_repr

If $b_i$ is a basis of $L/K$ and $x\in L$ has coordinates $a_i$, then $\sum_i a_i b_i=x$. The diagonal map into the finite adele ring preserves this finite sum of products, so the same coordinates recover $x$ by the finite-adele linear combination. [Lean source · Transporting the basis-coordinate identity to the finite adele ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=120#L119)

### L127 isHomeomorph_adeleCombination

Let $b_i$ be a finite field basis. The map $\Xi((a_i))=\sum_i a_i b_i$ is continuous. To control the inverse coordinates, use the basis $b_i^\ast$ dual for the trace pairing. For diagonal coefficients, if $\Xi(a)b_i^\ast/N$ belongs to the integral finite adeles, the corresponding number-field element is an algebraic integer. Its trace is $a_i/N$ and is again integral. The condition on the coordinate is closed, whereas the premise on $\Xi(a)$ defines an open neighborhood of zero. The diagonal coefficient tuples are dense, so the implication holds throughout this open set. As $N$ varies, the sets $N\widehat{\mathcal O}_K$ form a basis at zero. Pulling back neighborhoods along $\Xi$ therefore recovers a basis for the product topology. Thus the original product topology is induced by $\Xi$, which is therefore a topological embedding. [Lean source · Controlling neighborhoods of zero using the trace-dual basis](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=138#L125)

The map $\Xi$ is an additive group homomorphism, so its topological embedding also preserves the uniform structure. The finite product in the domain is complete, hence its image is closed. By the coordinate formula the image contains the diagonal image of $L$, which is dense in the finite adele ring. Thus the image is the whole ring, and $\Xi$ is a homeomorphism. [Lean source · Using completeness to get a closed image and density to get surjectivity](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=141#L139)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=141#L127)

### L145 adeleBasis

The preceding homeomorphism is given by a linear combination map and is linear and bijective. Its inverse gives the unique coordinates of every finite adele in terms of the $b_i$. Thus these vectors form a basis for the finite adeles. [Lean source · Obtaining a basis from the linear coordinate isomorphism](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=146#L143)

### L150 mem_range_finAdeleIncl_iff

Every element $y$ from the base is fixed by the Galois group. Conversely, suppose $y$ is fixed, choose $c\in L$ with $\operatorname{Tr}_{L/K}(c)=1$, and use the finite-adele basis to write $cy=\sum_i a_i b_i$ with $a_i$ from the base. Apply each $\sigma$ to the equality and sum. The left side is $(\sum_\sigma \sigma(c))y=y$, and the right side is $\sum_i a_i\operatorname{Tr}_{L/K}(b_i)$. This is in the image of the base, so $y$ is also in the image. [Lean source · Descending the basis expansion using an element of trace one](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=157#L148)

### L161 adeleMap_gal_pow

The zeroth power corresponds to the identity. If the finite-adele map for $\sigma^i$ is the $i$-fold composition, functoriality under composition gives the same statement for the power $i+1$. [Lean source · Induction on the exponent](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=162#L161)

### L166 hilbert90_finite_idele

Suppose $\sigma$ has order $n$ and $\prod_{i=0}^{n-1}\sigma^i(u)=1$. Define $T(x)=u\sigma(x)$, with $\sigma$ also denoting its induced action on $\mathbb A_{L,f}$. Since the product is $1$, $u$ is a unit and that $T^n=1$. Regard $\mathbb A_{L,f}$ as an $L$-vector space and apply semilinear descent to $T$, using the zero prime of the field $L$. There is a nonzero $r\in L$ such that every $rx$ lies in the $L$-linear span of the vectors fixed by $T$. Taking $x=r^{-1}$ puts $1$ in that span. [Mathematical proof · Local spanning by fixed vectors](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l104-istameatlevelexists_smul_mem_span_fixedpoints) · [Lean source · Local spanning by fixed vectors](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=112#L101) · [Lean source · Defining the twisted operator and evaluating at $r^{-1}$](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=171#L164)

Now show that $I=\{x:\exists c,\ T(c)=c\ \land\ c\mid x\}$ is closed under addition and $L$-scalar multiplication. Given witnesses $a,b$, use the idempotent of the set of places where the first has at least the valuation of the second to form $c$ from the component of larger valuation at each place. Both $a,b$ are fixed by the twisted operator. The automorphism $\sigma$ preserves the normalized valuations as it permutes places, and twisting multiplies both valuations at a place by the same nonzero factor. The comparison is preserved. The chosen set is therefore stable under $\sigma$ and $c$ is fixed. At each component $|c|\ge|a|,|b|$, so the local quotients $a/c,b/c$ are integral. Take each quotient to be $0$ where $c=0$, which also forces both numerators to vanish at that component. The quotients are integral finite adeles, so $c$ divides $a,b$ and the sum of their respective multiples. Scalar multiplication preserves divisibility by the same fixed witness. Hence $I$ contains the span of the fixed vectors and in particular contains $1$. Some fixed $c$ divides $1$, so $c$ is a unit and $u\sigma(c)=c$. [Proof of the componentwise criterion for an integral quotient](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l107-exists_eq_mul_iff_v_le) · [Lean source · Gluing a common divisor by comparing the valuations at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=178#L171)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=178#L166)
