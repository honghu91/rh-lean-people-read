# Finite places, completions, and CM conjugation

Let $E$ be a number field and $\mathcal O_E$ its ring of integers. For a finite place $w$, write $E_w$ for the completion and $\mathcal O_w$ for its ring of integers. We use multiplicative valuations, so higher divisibility gives a smaller value. The final part uses a primitive 5040th root of unity to construct a global integer whose difference from its conjugate is a unit at every finite place. [Definition of a finite place](#l32-finplace) · [Definition of a local completion](#l54-locfield) · [Definition of the local ring of integers](#l57-locint)

## From the number field to the adeles

### L16 PlaceEmbedding

The infinite places are the classes of complex embeddings under complex conjugation. For each infinite place $w$, choose an embedding $\Phi_w:E\hookrightarrow\mathbb C$ representing $w$. [Lean source · The embeddings and their representative condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=18#L15)

### L24 Chosen embeddings representing infinite places

Each equivalence class of embeddings defining an infinite place is nonempty. Choosing one representative per class gives the family $\Phi_w$. [Lean source · Use the existing chosen representative of each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=25#L24)

### L29 CMType

Here a CM type includes the number field and CM structures, with a representative embedding at each infinite place. The CM field is totally imaginary, so its embeddings form conjugate pairs, and the type contains exactly one from each pair. [Lean source · Number field, CM structure, and chosen embeddings](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=29#L27)

### L32 FinPlace

The ring of integers is Dedekind. Finite places are indexed by its nonzero prime ideals, each yielding a discrete valuation of the number field. [Lean source · Finite places as the height-one spectrum](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=32#L31)

### L35 𝔸f

The finite adele ring $\mathbb A_{E,f}$ is the restricted product of the fields $E_w$ with respect to their subrings $\mathcal O_w$. Its elements have a coordinate at each place with all but finitely many coordinates in $\mathcal O_w$. [Lean source · The abbreviation for the finite adele ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=35#L34)

### L39 𝔸

Take a copy of $\mathbb C$ at each infinite place and form the product of these with the finite adeles. This is the full adele ring of a totally imaginary number field. [Lean source · The product of the infinite and finite parts](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=39#L37)

### L46 toAdele

Send $a\in E$ to its infinite coordinates $(\Phi_w(a))_w$ and its diagonal image at the finite places. Each coordinate preserves the ring operations, and $a$ can have a denominator at only finitely many places. This gives a ring homomorphism into the adeles. [Lean source · Combine the infinite embeddings with the finite diagonal map](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=47#L44)

### L49 Coercion from the field into the full adeles

Regard field elements as full adeles via the preceding diagonal map $\operatorname{toAdele}$. [Lean source · Register the diagonal embedding into the full adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L49)

### L51 Coercion from the field into the finite adeles

Use the coordinatewise algebra map to regard a field element as a finite adele. This is the finite part of the full diagonal map. [Lean source · Register the diagonal embedding into the finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L51)

### L54 LocField

The field $E_w$ is the completion of $E$ for the valuation defined by the prime ideal $w$. [Lean source · Complete at the valuation of the height-one prime](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=54#L53)

### L57 LocInt

The ring $\mathcal O_w$ consists of elements in the completion whose valuation is at most one. [Lean source · The ring of integers of the local completion](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=57#L56)

### L59 The commutative semiring of local integers

The local integers inherit the commutative ring operations of the completion. The same addition and multiplication give the commutative semiring structure. [Lean source · Obtain the commutative semiring from the commutative ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L59)

### L61 The local ring structure on the local integers

An element of $\mathcal O_w$ of valuation one has an inverse of valuation one and is a unit. The remaining elements have valuation strictly less than one and form an ideal. It is the unique maximal ideal, so $\mathcal O_w$ is local. [Lean source · Use the local ring structure of the valuation ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L61)

### L64 ResField

The residue field is $\mathcal O_w/\mathfrak m_w$. Embed the global integers into $\mathcal O_w$ and reduce to obtain the algebra structure over $\mathcal O_E$. [Lean source · The residue field and its algebra structure](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=64#L63)

### L67 FinPlace.q

Write $q_w$ for the absolute norm $|\mathcal O_E/w|$ of the finite place. Localization and completion preserve that residue field, so this is also the cardinality of the local residue field. [Lean source · The absolute norm of the prime ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=67#L66) · [Proof · Approximate by local integers to compute the residue-field cardinality](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l37-card_resfield)

### L69 FinPlace.one_lt_q

The quotient by the nonzero prime ideal $w$ is a finite field, with $0$ distinct from $1$. Hence $q_w$ is strictly greater than one. [Lean source · The absolute norm of a height-one prime is greater than one](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L69)

### L71 FinPlace.q_bounds

From $q_w>1$ we get $q_w-1>0$, $q_w\ne0$, $q_w\ge1$, and $q_w>0$. These allow division by $q_w$ and $q_w-1$ in local factors. [Lean source · Derive the basic inequalities from the norm bound](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L71)

### L74 uniformizer

The discrete valuation of the completion is surjective onto the value group. Choose an element of valuation $\exp(-1)$ as the order-one uniformizer $\pi_w$. Its valuation is nonzero, so $\pi_w$ is invertible in $E_w$. [Lean source · Choose a uniformizer by surjectivity of the valuation](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=75#L73)

### L77 v_uniformizer

The choice of uniformizer gives $v(\pi_w)=\exp(-1)$. [Lean source · Read off the valuation specified in the choice](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L77)

### L80 evalAt

The ring operations on finite adeles are coordinatewise, so evaluation at $w$ is a ring homomorphism $\mathbb A_{E,f}\to E_w$. [Lean source · The coordinate ring homomorphism of the restricted product](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=80#L79)

### L82 evalAt_apply

Evaluation on the coordinate gives $\operatorname{eval}_w(x)=x_w$. [Lean source · Unfold to the $w$th coordinate](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L82)

### L87 singleAdele

Put $a\in E_w$ in the $w$ coordinate and use zero everywhere else. This yields a finite adele. Addition, multiplication, and zero are preserved coordinatewise, giving a nonunital ring homomorphism from $E_w$ to the finite adeles. [Lean source · Construct the homomorphism from a single-coordinate function](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=88#L84)

### L90 singleAdele_same

At the place where the element was inserted, evaluation gives the original $a$. [Lean source · Evaluate at the same place](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L90)

### L92 singleAdele_of_ne

If $v\ne w$, evaluation at $v$ gives zero. [Lean source · Evaluate at a different place](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=93#L92)

### L96 Ô

Pull each $\mathcal O_w$ back along the coordinate projection and intersect the resulting subrings. This gives the ring of integral finite adeles $\widehat{\mathcal O}_E$. [Lean source · Intersect the preimages of the local rings](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=96#L95)

### L98 mem_Ô

By the intersection definition, $x\in\widehat{\mathcal O}_E$ exactly when $v(x_w)\le1$ at every $w$. [Lean source · Unfold membership to a valuation inequality at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L98)

### L102 reduceAt

For an integral finite adele $x$, take its integral coordinate $x_w$ and reduce modulo the maximal ideal of $\mathcal O_w$. Each step is a ring homomorphism, so their composite gives the reduction at $w$. [Lean source · Restrict to the integral coordinate and reduce](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=103#L100)

### L105 Measurable sets of the local field

Use the Borel sigma-algebra generated by the open sets of the local field as its measurable structure. [Lean source · Choose the Borel measurable structure of the local field](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L105)

### L107 The local field is a Borel space

The measurable structure of the local field is the Borel sigma-algebra of its given topology by definition. [Lean source · The Borel space instance on the local field](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L107)

### L109 Measurable sets of the finite adeles

Use the Borel sigma-algebra of the restricted-product topology as the measurable structure of the finite adeles. [Lean source · Choose the Borel measurable structure of the finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L109)

### L111 The finite adeles form a Borel space

The previous definition takes the measurable structure to be the Borel sigma-algebra of the restricted-product topology. This gives the Borel space instance. [Lean source · The Borel space instance on the finite adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L111)

## Maps between completions

### L115 starRingOfInvolution

Suppose an endomorphism $\sigma$ of a commutative ring satisfies $\sigma^2=\operatorname{id}$. It preserves addition and multiplication, and commutativity gives $\sigma(ab)=\sigma(b)\sigma(a)$. Thus $a^*=\sigma(a)$ defines a ring involution. [Lean source · Make a star ring from an involutive ring endomorphism](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=116#L113)

### L118 v_algebraMap_eq_valuation

The valuation on the completion extends the original valuation at $w$. Thus the embedding of the number field into its completion preserves the valuation. [Lean source · The embedding into the valuation completion preserves the valuation](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=119#L118)

### L121 mem_LocInt

The local ring of integers is the valuation subring, so $x\in\mathcal O_w$ exactly when $v(x)\le1$. [Lean source · Unfold the definition of the local integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L121)

### L125 v_algebraMap_eq_intValuation

The valuation of the number field extends the valuation on its ring of integers. The valuation of the local completion in turn extends that of the number field. Thus the value of a global integer is unchanged in the completion. [Lean source · Identify the completion valuation with the value of the integer](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=126#L125)

### L128 v_algebraMap_eq_one

For a global integer $x$ outside $w$, the exponent of $w$ in $(x)$ is zero. Its multiplicative valuation in the completion is therefore one. [Lean source · Nonmembership in the prime ideal gives valuation one](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L128)

### L132 continuous_v

The completion has a discrete multiplicative value group with zero adjoined. Neighborhoods of zero there contain all values below a positive threshold. The condition $v(x)<\gamma$ defines an open neighborhood of zero in the completion. For $x\ne0$, the bound $v(y-x)<v(x)$ gives $v(y)=v(x)$, so the valuation is locally constant near each nonzero element. This proves continuity. [Lean source · Apply the continuity criterion for the surjective valuation](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=133#L132)

### L135 finite_natCast_mem

A nonzero natural number $n$ belongs to $w$ exactly when $w$ divides the nonzero ideal $(n)$. The ideal has only finitely many prime divisors, giving finitely many such places. [Lean source · Use the finite set of prime divisors of the principal ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=136#L135)

### L140 FinPlace.comap

A field embedding $f:K\hookrightarrow L$ induces $\mathcal O_K\to\mathcal O_L$. The place of $K$ below $w$ is the contraction of its prime ideal along this map. The ring extension is integral, so a nonzero prime ideal contracts to a nonzero prime ideal. [Lean source · Contract the prime ideal to obtain the lower place](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=140#L138)

### L145 FinPlace.below

For the structure embedding $f$ of $L/K$, the preceding contraction is the place of $K$ below $w$. [Lean source · Specialize the contraction to the structure embedding](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=145#L144)

### L149 DenseRange.eq

Let continuous maps $f,g:X\to Y$ agree on a dense subset, with $Y$ Hausdorff. The diagonal is closed, so the equalizer $\{x:f(x)=g(x)\}$ is closed. It contains the dense subset and hence all of $X$. [Lean source · Use density in the closed equalizer](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=151#L147)

### L155 locMap

If $w$ lies above $u$, the valuation $\operatorname{ord}_w$ on $K^\times$ equals $e_{w/u}\operatorname{ord}_u$, with $e_{w/u}>0$. Hence the embedding $K\to L_w$ is uniformly continuous for the additive uniform structures and extends uniquely to $K_u\to L_w$. The extension preserves the ring operations by continuity and density of the original field. [Lean source · Extend the number field embedding using compatibility of the valuations](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=157#L153)

### L159 continuous_locMap

The local map comes from the extension of a uniformly continuous map to a completion, so it is continuous. [Lean source · Continuity of the induced map on completions](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=160#L159)

### L162 locMap_algebraMap

For $x\in K$, evaluation on the image of $x$ in the completion gives the image of $f(x)$ in $L_w$. This follows because the extension agrees with the original map on the dense subfield. [Lean source · Recover the field embedding on the dense subfield](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=163#L162)

### L167 exists_v_locMap_eq_pow

Take the positive ramification index $e=e_{w/u}$. Factorization of prime ideals gives $v_w(f(x))=v_u(x)^e$ for $x\in K^\times$, and at zero the equality also holds. Both sides extend continuously, so equality on the dense subfield implies equality for all $x\in K_u$. [Lean source · Extend the ramification-index power formula by density](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=169#L167)

### L171 v_locMap_le_one

For a multiplicative valuation value $\gamma$ and positive integer $e$, the inequality $\gamma^e\le1$ holds exactly when $\gamma\le1$. Substitute the power formula for the local map to obtain equivalence of the two integrality conditions. [Lean source · Positive powers preserve the comparison with one](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=172#L171)

### L174 isEquiv_comap_locMap

The preceding result shows that $v_w\circ\operatorname{locMap}$ and $v_u$ give the same valuation ring. The valuation ring determines comparisons of values by comparing the value of a quotient with one. Hence the valuations are equivalent. [Lean source · A common valuation ring gives equivalent valuations](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=175#L174)

### L177 v_locMap_eq_of_isUnit_log

Assume that the logarithm of some image valuation is a unit of $\mathbb Z$, namely $1$ or $-1$. By the power formula, this logarithm is $e$ times the logarithm of the original valuation. Thus the positive integer $e$ divides $1$ and equals one. The local map therefore preserves every valuation value. [Lean source · A unit logarithm forces the exponent to be one](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=178#L177)

### L180 v_locMap_eq_of_surjective

If $f:K\to L$ is surjective, take an element of $L$ of valuation $\exp(1)$ and choose a preimage in $K$. Map the preimage into $K_u$. Compatibility of the extension gives an image of logarithm one, so the previous result shows that the local map preserves valuations. [Lean source · Surjectivity gives an image whose valuation logarithm is one](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=182#L180)

### L184 tendsto_place_comap_cofinite

Fix a place $u$ of $K$. Every place of $L$ contracting to $u$ divides the nonzero ideal of $\mathcal O_L$ extended from $u$. Thus the fiber is finite. Preimages of finite sets are then finite, which is the condition for convergence along the cofinite filters. [Lean source · Upper places in a fiber divide a nonzero ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=187#L184)

### L191 adeleMap

For each place $w$ of $L$, take the place $u$ of $K$ below it and map the input $x_u$ into $L_w$ using the local map. This preserves integrality. Only finitely many $w$ lie above the finitely many input places $u$ with nonintegral coordinates, so the images form a finite adele. Coordinatewise preservation of the ring operations gives the ring homomorphism. [Lean source · Construct the restricted-product homomorphism using the place map and local integrality](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=192#L189)

### L197 finAdeleIncl

Taking $f$ to be the structure embedding of $L/K$ gives the finite-adele extension map $\mathbb A_{K,f}\to\mathbb A_{L,f}$. [Lean source · Specialize the adele map to the field extension](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=197#L194)

### L199 adeleMap_apply

Let $u$ be the place below $w$. The definition gives $\operatorname{locMap}_{u,w}(x_u)$ as the output coordinate at $w$. [Lean source · Unfold the coordinate definition of the adele map](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L199)

### L201 continuous_adeleMap

On an open product defining the restricted product, only a finite set of input coordinates is allowed to leave its local ring of integers. The places above that set are finite, so the map lands in an analogous product for the output. Every output coordinate is a projection followed by a continuous local map. This gives continuity on each product and therefore on the restricted product. [Lean source · Integrality, continuous coordinate maps, and finite fibers give continuity](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=202#L201)

### L204 adeleMap_algebraMap

On a diagonal element $a\in K$, each output coordinate is the image of $f(a)$ in the respective completion. Equality in all coordinates gives the diagonal finite adele of $f(a)$. [Lean source · Use compatibility with the field embedding at every place](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L204)

## CM conjugation and an integer with unit conjugate difference

### L206 CM conjugation on the ring of integers

Field automorphisms preserve algebraic integrality, so CM conjugation restricts to $\mathcal O_E$. Its square is still the identity and gives the ring involution on the integers. [Lean source · Restrict CM conjugation to an involution on the ring of integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=207#L206)

### L209 coe_star_ringOfIntegers

Conjugation on the integers is defined by restriction of field conjugation. Conjugating before inclusion in the field gives the same result as conjugating after inclusion. [Lean source · Unfold the restriction of conjugation to the integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L209)

### L211 map_star_complex

For each complex embedding $\phi:E\hookrightarrow\mathbb C$, CM conjugation on $E$ maps to complex conjugation. Hence $\phi(\bar a)=\overline{\phi(a)}$. [Lean source · The complex-embedding characterization of CM conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=212#L211)

### L214 map_star_CM

Let $f:K\hookrightarrow L$ be an embedding of CM fields and take $\phi:L\hookrightarrow\mathbb C$. Apply compatibility with complex conjugation to $\phi\circ f$ and $\phi$, giving $\phi(f(\bar a))=\overline{\phi(f(a))}=\phi(\overline{f(a)})$. Injectivity of $\phi$ shows that $f$ commutes with conjugation. [Lean source · Compare in the complex numbers and use injectivity](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=215#L214)

### L217 Involution of the finite places

Define $\bar w$ to be the preimage of the prime ideal under conjugation on the ring of integers. Taking two preimages is pulling back along the square of conjugation and gives $w$. Thus conjugation on finite places is an involution. [Lean source · Pull back a prime ideal along conjugation on the integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=218#L217)

### L222 FinPlace.IsSplit

Define $w$ to be split over the maximal real subfield when $\bar w\ne w$. In the quadratic extension, this means that the place below has two distinct conjugate places above it. [Lean source · Define splitting by distinction of the conjugate places](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=222#L220)

### L226 mem_star_place

By the preimage definition of the conjugate place, a global integer satisfies $a\in\bar w$ exactly when $\bar a\in w$. [Lean source · Unfold membership in the preimage ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L226)

### L231 StablyUnram

This hypothesis requires the CM field $E$ to contain a root of unity of order exactly $5040=7!$. It supplies a primitive 28th root for the construction below and roots for other constructions involving small integers. [Lean source · The primitive 5040th root assumption](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=231#L228)

### L235 StablyUnram.exists_i_c₀

Take a root of unity $\zeta$ of order $5040$. It is an algebraic integer, and $y=\zeta^{180}$ has order $28$, with $\bar y=y^{-1}$. Set $i=y^7$. Then $i^2=-1$ and $\bar i=i^{-1}=-i$.

Put $t=y^2$, of order $14$. Then $t^7=-1$ and $t+1\ne0$, so

$$
0=\frac{t^7+1}{t+1}=t^6-t^5+t^4-t^3+t^2-t+1.
$$

Put $\omega=t-t^2-t^4$. Using $\bar t=t^{-1}$ and $t^{-j}=-t^{7-j}$ for $1\le j\le6$, we get

$$
\begin{aligned}
\omega+\bar\omega
&=t-t^2+t^3-t^4+t^5-t^6=1,\\
\omega\bar\omega
&=3-(t+t^{-1})+(t^2+t^{-2})-(t^3+t^{-3})=2.
\end{aligned}
$$

Both $i,\omega$ are algebraic integers, since each is an integer polynomial in the integral root of unity. [Lean source · Expand the geometric sum for the chosen 28th root and compute conjugates](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=243#L233)

### L245 StablyUnram.exists_isUnit_sub_star

Set $a=i\omega$. Since $\bar i=-i$ and $\omega+\bar\omega=1$, we have

$$
a-\bar a=i\omega+i\bar\omega=i.
$$

Since $i(-i)=1$, the difference $a-\bar a$ is a unit in the ring of integers. This unit can be used to eliminate local divisibility in the relative different. [Lean source · Take $-i$ as inverse of the conjugate difference](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=246#L245) · [Proof · A unit conjugate difference makes the relative different the unit ideal](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l145-differentideal_eq_top)

### L250 conjLoc

When $\bar u=w$, conjugation maps the number field with valuation at $u$ to the same field with valuation at $w$. Extend conjugation by the preceding construction of local maps to obtain $E_u\to E_w$. [Lean source · Apply the local completion map to CM conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=250#L248)

### L252 v_conjLoc

Conjugation on the field is surjective. Apply the valuation formula for surjective field embeddings to see that the local conjugation preserves the valuation. [Lean source · Use surjectivity of conjugation to obtain preservation of the valuation](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=253#L252)

### L255 valuation_star

Send $x\in E$ into $E_w$ and then apply local conjugation to get the image of $\bar x$ in $E_{\bar w}$. The maps into the completions and local conjugation all preserve their respective valuations, so $v_{\bar w}(\bar x)=v_w(x)$. [Lean source · Compare valuations in the completions and return to the number field](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=256#L255)

### L260 Nat.Coprime.valuation_eq_one

Let $p,q$ be coprime natural numbers with $v(p)<1$ in the valuation ring $B$ of a field. Then $p$ lies in the maximal ideal of $B$. If $q$ lay there too, the left side of the Bézout equation $rp+sq=1$ would belong to the maximal ideal, a contradiction. Thus $q$ is a unit of $B$ and $v(q)=1$. [Lean source · Coprime elements cannot both lie in the maximal ideal](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=262#L260)
