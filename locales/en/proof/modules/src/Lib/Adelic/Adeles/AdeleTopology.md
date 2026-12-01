# Local completions and rational approximation in the finite adeles

Write $\mathcal O_E$ for the ring of integers of the number field $E$, and $E_w,\mathcal O_w$ for the completion at the finite place $w$ and its ring of integers. The finite adele ring $\mathbb A_{E,f}$ is the restricted product of the completions with respect to the $\mathcal O_w$. The subring $\widehat{\mathcal O}_E$ consists of the tuples integral at every place.

The maps at finite places induced by extensions and conjugation come from extending the number-field embeddings to the completions. [Mathematical proof · Maps and valuations on completions](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l155-locmap)

## Local integers and residue fields

### L19 residue_eq_iff_valuation_sub_lt_one

The residue field of a valuation ring is its quotient by the maximal ideal. Two elements have the same residue exactly when their difference lies in the maximal ideal, which consists of the elements of valuation strictly less than one. [Lean source · Equality in the residue field and membership in the maximal ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=21#L17)

### L23 algebraMap_ResField_eq_zero

A global integer maps to zero in the residue field at $w$ precisely when its local image has valuation less than one. The diagonal embedding preserves this valuation, and a global integer has valuation less than one exactly when it lies in the corresponding prime ideal $w$. [Lean source · Identifying the kernel of the global residue map](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=24#L23)

### L26 isOpen_v_lt

The valuation map is continuous, and the set of values strictly below $\gamma$ is open in the value space. Thus the local elements satisfying $v(x)<\gamma$ form an open set. [Lean source · Taking a strict sublevel set of the continuous valuation](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L26)

### L28 exists_int_approx

Given a local integer $x$ and a precision threshold $\exp(n)$, density of the number field in its completion gives $y\in E$ whose image lies in the prescribed open ball around $x$ and in $\mathcal O_w$. Since $y$ is integral at $w$, it can be written as $a/b$ in the localization at the corresponding prime, with $a,b\in\mathcal O_E$ and $b$ outside that prime ideal. The element $b$ is invertible modulo any positive power of the prime, since the powers and the prime have the same radical. Choose a power high enough for the prescribed precision and take a global integer representing $a/b$ in the finite quotient. The difference between this integer $z$ and $y$ has valuation less than $\exp(n)$. The non-Archimedean triangle inequality gives the same bound for the difference between $z$ and $x$. [Lean source · Approximating a local integer by a number-field element and then by a global integer](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=32#L28)

### L34 algebraMap_ResField_surjective

Lift any residue class to a local integer. Approximate it by a global integer with difference of valuation less than one. The two have the same residue, giving surjectivity of the map from the global integers. [Lean source · Applying integral approximation with threshold one](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=35#L34)

### L37 card_ResField

The kernel of this surjection is the global prime ideal $w$. By the quotient-ring isomorphism theorem the local residue field is isomorphic to $\mathcal O_E/w$, so it has cardinality $q_w$. [Lean source · Identifying the residue field with the quotient of the global integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=38#L37)

### L40 instFiniteResField

The number $q_w$ is the finite positive absolute norm of the prime ideal. The local residue field has cardinality $q_w$, so it is finite. [Lean source · Deducing finiteness from nonzero finite cardinality](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=41#L40)

### L43 Compactness of closed bounded sets in the local field

The field $E_w$ is complete with a discrete valuation and finite residue field. A closed valuation ball can be covered at each smaller valuation scale by finitely many balls, using the finite quotients by powers of the maximal ideal. It is therefore totally bounded, and it is complete since it is closed. Thus closed valuation balls are compact, giving the local field its proper metric-space structure. [Lean source · Applying the compactness criterion for a complete discretely valued field](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=45#L43)

### L47 compactSpace_LocInt

The local ring of integers is the closed bounded ball about zero of valuation at most one. Properness of the local field gives compactness of this ball. [Lean source · Applying properness to the local ring of integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=48#L47)

### L50 isCompact_LocInt

The inclusion of the compact local ring of integers into the local field is continuous, so its image is a compact subset of the field. [Lean source · Passing from a compact subtype to a compact subset](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=51#L50)

### L53 Characteristic zero of the local field

There is a field embedding of $\mathbb Q$ into the local field. A nonzero integer has nonzero image in $\mathbb Q$ and hence in the local field. Thus the characteristic is zero, as expressed by `algebraRat.charZero`. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L53)

### L55 Derived instance L55

The local field $E_w$ is a valuation completion with a complete metric coming from its discrete valuation. The field $E$ is dense in $E_w$ and countable since it is finite-dimensional over $\mathbb Q$. Thus $E_w$ is separable and completely metrizable, giving a `PolishSpace` structure. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L55)

### L57 Countability of the number field

Coordinates in a finite basis embed the number field into a finite product of copies of the rationals. The product is countable, so the number field is countable. [Lean source · Using an injective basis-coordinate map](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L57)

### L59 Countability of the finite places

Each finite place is uniquely determined by its nonzero prime ideal. There are finitely many integral ideals of any specified absolute norm. The finite places therefore form a countable union of finite sets, indexed by their natural-number norms. [Lean source · Using finite fibers of the ideal norm](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=60#L59)

### L62 Openness of each local ring of integers

In the discrete valuation topology, having valuation at most one is equivalent to having valuation strictly below the smallest value above one. This is an open condition, so each $\mathcal O_w$ is open. In Lean this applies `isOpen_integer` at each place. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L62)

## Integral adeles and the neighborhood basis

### L64 Derived instance L64

The finite adeles are a restricted product with respect to the $\mathcal O_w$. Two distinct elements differ in some coordinate. Continuity of that projection and Hausdorffness of the local field separate the elements, giving in particular the $T_0$ property. For any finite adele, choose a finite set containing its nonintegral coordinates. At these coordinates choose compact neighborhoods, and at the other coordinates use the compact open sets $\mathcal O_w$. The product is a compact neighborhood of the given point, proving local compactness. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L64)

### L66 isCompact_Ô

The ring $\widehat{\mathcal O}_E$ is the image of the product of all $\mathcal O_w$ in the restricted product. Each factor is compact, so the product is compact by Tychonoff's theorem. Its image under the continuous inclusion is compact. [Lean source · Viewing the integral adeles as the image of a product of compact local rings](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=68#L66)

### L70 isOpen_Ô

A basic open set in the restricted product specifies open conditions at finitely many places and uses the local rings of integers at the other places. Take the set of places with additional conditions to be empty. This gives the open set $\widehat{\mathcal O}_E$. [Lean source · Using the restricted-product topology to show openness](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L70)

### L72 continuous_evalAt

Coordinate projections from the restricted product are continuous. Thus taking the component at $w$ by the map $\operatorname{eval}_w$ is continuous. [Lean source · Continuity of a restricted-product projection](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L72)

### L74 continuous_singleAdele

Insert $x\in E_w$ at one place and put zero at all others. The image lies in the piece of the restricted product allowing a nonintegral coordinate only at $w$. The map to that piece with its product topology has one identity component and the rest constant. Composing it with the continuous inclusion gives continuity. [Lean source · Checking continuity in the piece with a single unrestricted coordinate](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=76#L74)

### L78 algebraMap_mem_Ô

The diagonal image of a number-field element lies in the integral adeles exactly when it is integral at every finite place. The ring of integers is the intersection in $E$ of the finite-place valuation rings, giving precisely the algebraic integers. [Lean source · Characterizing a global integer by its finite-place integrality](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=79#L78)

### L81 coe_mem_Ô

An element $a\in\mathcal O_E$ is an algebraic integer, so by the preceding result its diagonal image belongs to $\widehat{\mathcal O}_E$. [Lean source · Applying the criterion to an algebraic integer](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L81)

### L83 isUnit_natCast_finAdele

A nonzero natural number is invertible in the characteristic-zero field $E$. The diagonal ring homomorphism preserves units and their inverses, so the number remains a unit in the finite adele ring. [Lean source · Mapping a number-field unit into the finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=84#L83)

### L89 exists_natCast_smul_mem_of_isCompact

Let $K$ be a compact subset of a finite-adele module and let $U$ be a neighborhood of zero. Continuity of scalar multiplication and compactness give a neighborhood $W$ of zero in the finite adele ring such that every element of $W$ sends all of $K$ into $U$. In the compact additive group $\widehat{\mathcal O}_E$, positive integer multiples $n\cdot1$ come arbitrarily close to zero. To see this, take a small neighborhood $V$ with $V-V\subseteq W$ and cover the integral adeles by finitely many translates of $V$. Two terms of the sequence $n\cdot1$ lie in one translate, so their positive index difference gives a natural number $N\ne0$ in $W$. Therefore $NK\subseteq U$. [Lean source · Uniform control on a compact set and recurrence of integer multiples](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=93#L86)

### L95 mem_nhds_zero_finAdele_iff

If $U$ is a neighborhood of zero, apply the previous lemma to the compact set $\widehat{\mathcal O}_E$ to obtain $N\widehat{\mathcal O}_E\subseteq U$. Conversely, $N$ is nonzero, so multiplication by it is a homeomorphism of the ring. It carries the open set $\widehat{\mathcal O}_E$ to an open set containing zero. Any set $U$ containing this multiple of the integral adeles is a neighborhood of zero. [Lean source · Using invertibility of the nonzero integer to get an open neighborhood](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=97#L95)

### L99 exists_forall_mul_mem_Ô

A finite family of adeles has compact range. Apply the compact-set scaling lemma to that range and the neighborhood $\widehat{\mathcal O}_E$ to find a single nonzero integer $N$ with every $N x_i$ an integral finite adele. [Lean source · Scaling the compact range of a finite family into the integral adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=101#L99)

### L103 finAdele_mul_apply

Multiplication of finite adeles is componentwise, giving $(xy)_w=x_wy_w$. [Lean source · Expanding multiplication in the restricted product](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L103)

### L107 exists_eq_mul_iff_v_le

If $x=cy$ with $y$ integral everywhere, then $v(x_w)=v(c_w)v(y_w)\le v(c_w)$ at every place. Conversely, given these inequalities set $y_w=x_w/c_w$ where $c_w\ne0$. Its valuation is at most one. Where $c_w=0$, the inequality forces $x_w=0$, so take $y_w=0$. The resulting integral coordinates form an integral finite adele $y$ satisfying $x=cy$ componentwise. [Lean source · Choosing the integral quotient separately at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=110#L105)

### L112 Algebra structure on the integral adeles over the ring of integers

The diagonal map from the global ring of integers takes values in the integral adeles, so it restricts to a ring homomorphism into this subring. This homomorphism makes $\widehat{\mathcal O}_E$ into an $\mathcal O_E$-algebra. [Lean source · Restricting the codomain of the diagonal map to define the algebra structure](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L112)

### L114 coe_algebraMap_Ô

Taking the image of this algebra map back into the full ring of finite adeles recovers the diagonal embedding. [Lean source · Forgetting the integrality subtype](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L114)

## Strong approximation and conjugation

### L118 exists_dvd_sub_algebraMap

Take nonzero $a\in\mathcal O_E$ and $x\in\widehat{\mathcal O}_E$. For each prime $\mathfrak p$ dividing $(a)$, let $e_{\mathfrak p}$ be its exponent in $(a)$. By integral approximation choose $c_{\mathfrak p}\in\mathcal O_E$ with $c_{\mathfrak p}-x_{\mathfrak p}$ of valuation at most $v_{\mathfrak p}(a)$. Powers of the finitely many distinct primes are coprime. The Chinese remainder theorem gives $b\in\mathcal O_E$ satisfying $b\equiv c_{\mathfrak p}\pmod{\mathfrak p^{e_{\mathfrak p}}}$ at each of these places. The congruence gives $v_{\mathfrak p}(b-c_{\mathfrak p})\le v_{\mathfrak p}(a)$ because the exponent of the prime in the modulus equals its exponent in the principal ideal. The ultrametric inequality then gives $v_{\mathfrak p}(b-x_{\mathfrak p})\le v_{\mathfrak p}(a)$. At all other places, $a$ is a unit and $b$ and $x$ are integral, giving the same inequality. By the componentwise divisibility criterion, $a$ divides $b-x$ in the integral adeles. [Proof of local approximation by global integers](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l28-exists_int_approx) · [Proof of the componentwise divisibility criterion](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l107-exists_eq_mul_iff_v_le) · [Lean source · Combining local approximations via the Chinese remainder theorem and checking valuations](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=127#L116)

### L129 dense_Ô

Every neighborhood of an integral adele $x$ contains some $x+N\widehat{\mathcal O}_E$. Apply the preceding congruence result with $a=N$ to find a global integer in this coset. Thus the global integers are dense in the integral adeles. [Lean source · Approximating in each neighborhood given by an integer multiple of the integral adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=132#L129)

### L134 denseRange_algebraMap_finAdele

Given a finite adele $x$, take a nonzero integer $N$ such that $Nx$ is integral. By density of the global integers in the integral adeles, global integers approximate $Nx$. Multiplication by $N^{-1}$ is a homeomorphism that sends these approximations into the neighborhoods of $x$ and sends global integers to elements of the number field. Thus the diagonal image of $E$ is dense in the finite adeles. [Lean source · Clearing denominators and scaling back integral approximations](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=136#L134)

### L138 exists_sub_mem_Ô

The coset $x+\widehat{\mathcal O}_E$ is open and contains $x$. By density of the number field choose $a\in E$ in that coset. Since the integral adeles are an additive subgroup, $x-a$ is integral. [Lean source · Choosing a number-field point in an open coset of the integral adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=139#L138)

### L146 Polish structure of the finite adeles

The countable dense number field gives separability. The integral adeles are an open subgroup whose topology is the product of countably many first-countable local rings of integers. Hence zero has a countable neighborhood basis. The finite adeles form a locally compact Hausdorff abelian topological group, so the compatible translation-invariant uniformity is complete. Its countable basis and separability give the Polish structure. [Lean source · Using the countable dense set and the countably based uniformity of the integral subgroup](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=148#L141)

### L150 Conjugation of the finite adele ring

Extend conjugation of the CM field to the local completions, exchanging conjugate places. This gives a continuous ring map on the finite adeles. Its square is the identity on the dense diagonal number field. By continuity and Hausdorffness the square is the identity on the whole ring, so the map is a ring involution. [Lean source · Extending field conjugation and checking the involution on a dense subset](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=151#L150)

### L153 finAdele_star_apply

To compute the component at $w$ of the conjugate, take the original component at the conjugate place $\bar w$ and apply the local conjugation isomorphism into $E_w$. This is the component formula for conjugation of finite adeles. [Lean source · Expanding conjugation at one place](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L153)

### L155 Continuity of finite-adele conjugation

Conjugation permutes the finite places and the local isomorphisms are continuous and preserve the rings of integers. It preserves the basic open conditions of the restricted product and is continuous in each local coordinate. [Lean source · Applying continuity of the extended finite-adele map](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L155)

### L157 star_algebraMap_finAdele

Local conjugation extends conjugation of the number field. Thus conjugating the diagonal image in the finite adeles agrees with conjugating in the number field and then embedding. [Lean source · Using compatibility of the extended map with the number field](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L157)

### L159 star_toAdele

The preceding result treats compatibility with the diagonal embedding at the finite places. At an infinite place, CM conjugation becomes ordinary complex conjugation under the chosen complex embedding. Both sets of coordinates agree, giving compatibility of the full adele embedding. [Lean source · Checking conjugation on the infinite and finite components](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L159)

### L161 star_mem_Ô

If every local component is integral, permuting the places and applying the local conjugation isomorphisms sends each component into the corresponding ring of integers. Thus $\widehat{\mathcal O}_E$ is stable under conjugation. [Lean source · Checking integrality at every place using the conjugation formula](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L161)
