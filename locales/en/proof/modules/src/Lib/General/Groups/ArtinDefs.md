# Continuous characters, topological abelianization, and Artin maps

### L18 QZChar.ofZModCocycle

Let $n\ne0$. Compose the continuous 1-cocycle $G\to\mathbb Z/n$ for the trivial action with the integer-linear map $\bar a\mapsto a/n+\mathbb Z$. For trivial coefficients the cocycle identity is the homomorphism identity in additive notation. The composition is therefore a continuous $\mathbb Q/\mathbb Z$-valued character. This construction is additive in the cocycle. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=19#L18)

### L23 Open kernel of a continuous character

The kernel is the inverse image of the singleton $\{0\}$ in the discrete group $\mathbb Q/\mathbb Z$. The character is continuous and the singleton is open, so the kernel is open. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L23)

### L25 QZChar.abelianLift_mk

Project $g$ to the topological abelianization and apply the lifted character. By definition of the quotient lift, its value on this representative is $\chi(g)$ written multiplicatively. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L25)

### L27 QZChar.continuous_abelianLift

The lift composed with the quotient projection is the continuous original character. The quotient-topology criterion `quotient_lift` therefore gives continuity of the lift. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L27)

### L30 QZChar.isOpen_ker

This is the same kernel whose openness the instance in L23 establishes. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L30)

### L32 QZChar.exists_apply_ne_zero_of_notMem_ker

Since $\ker f$ is closed and does not contain $\sigma$, use the open subgroup basis to choose a subgroup $V$ such that $\sigma V$ is disjoint from the kernel. We have $f(\sigma)\notin f(V)$, since membership would give some $v\in V$ satisfying $f(\sigma v^{-1})=1$, a contradiction. Thus $f(\sigma)$ is nontrivial in the abelian quotient $C/f(V)$. The lemma `QZ.eq_zero_of_forall_hom_eq_zero` supplies a homomorphism to $\mathbb Q/\mathbb Z$ detecting this element. Pulling it back along $G\to C\to C/f(V)$ gives a character that kills $\ker f$ and $V$ and is nonzero at $\sigma$. Its kernel contains an open subgroup and hence is open. Continuity follows from `Continuous.of_isOpen_ker`. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=38#L32)

### L42 Open subgroup neighborhoods in a compact totally disconnected group

A compact totally disconnected topological group has a clopen neighborhood basis at $1$. Each clopen neighborhood of $1$ contains an open subgroup by `IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one`. It follows that every identity neighborhood contains an open subgroup. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=43#L42)

### L47 QZChar.mem_of_forall_abelianLift

Project $G$ to $G^{\mathrm{ab}}/H$. Its kernel is the inverse image of the closed subgroup $H$ and is closed. If $\sigma\notin H$, take a representative $g$. $g$ is outside that kernel, so L32 gives a character that kills the kernel and is nonzero at $g$. The lift of this character to the abelianization kills $H$, as is seen on representatives, yet is nontrivial at $\sigma$, a contradiction. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=50#L47)

### L54 QZChar.abelianization_ext

Apply L47 to $g(g')^{-1}$ with the trivial closed subgroup. Every lifted character sends this quotient to the identity because its values at $g,g'$ are equal. Hence the quotient is in the trivial subgroup and $g=g'$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=55#L54)

### L60 QZChar.exists_hom_abelianLift_eq

Fix $x$ and require $\chi(g)=s(x)(\chi)$ simultaneously in the compact group $G$. Each condition defines a closed set, so it suffices that every finite intersection is nonempty. For finitely many chosen characters let $T$ be the additive group they generate. The open kernel of each continuous character has finite index by compactness of $G$, and the index kills the character. Hence $T$ is a finitely generated torsion abelian group and is finite.

Let $E$ be the subgroup of $T^\vee=\operatorname{Hom}(T,\mathbb Q/\mathbb Z)$ consisting of evaluations at $g\in G$. The map $T\to E^\vee$ is injective because characters with the same value at every evaluation are equal. The cardinality formula `card_hom_QZ` gives $|T^\vee|=|T|\le |E^\vee|=|E|$, so $E=T^\vee$. Thus evaluation realizes $s(x)|_T$, giving the finite intersection property. By compactness choose $g_x$ realizing all character values at each $x$, and let $f(x)$ be its abelianization class. Additivity of $s$ gives the same character values on $f(xy)$ and $f(x)f(y)$. By L54 these are equal. Multiplicativity also sends the identity to the identity, giving the desired homomorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=69#L60)

### L71 QZChar.continuous_iff_isOpen_ker

Embed the topological abelianization by all its lifted characters into a product of discrete groups. The map is continuous by L27 and injective by L54. Its compact domain and Hausdorff target make it a closed embedding. Thus $f$ is continuous exactly when every character composite is continuous. For a discrete-valued homomorphism this implies an open kernel, and the converse is `Continuous.of_isOpen_ker`. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=75#L71)

### L79 star_locIdele

Compute conjugation of a finite idele on its underlying finite adele. By `star_singleAdele`, the nontrivial component moves from $v$ to $\bar v$ and is acted on by local conjugation `conjLoc`. All others stay equal to $1$. Extensionality for units gives the idele identity. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=81#L79)

### L87 algHeckeChars

A pair belongs to the carrier when its finite idele character has open kernel and value $\prod_\sigma \sigma(x)^{-n_\sigma}$ at each principal idele. The identity has both properties. The quotient of two such characters has kernel containing the intersection of their open kernels and hence open kernel. Division on principal ideles subtracts the integer exponents, giving the difference of the infinity types. Closure under the identity and division gives the subgroup. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=90#L87)

### L94 AlgHeckeChar

Take the element type of the subgroup in L87. Each element consists of a finite idele character, an infinity type, and evidence of the stated conditions. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L94)

### L100 artinAt

Use the local Artin homomorphism of the chosen place above $v$, with values in the topological abelianization of its decomposition group. Inclusion of that group takes commutators to commutators in the full group. Continuity also sends the closure of the commutator subgroup into the corresponding closure. Inclusion therefore induces a map between the topological abelianizations, and we compose the local Artin homomorphism with this map. [Definition of the local Artin homomorphism](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean#l92-localartin) · [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=103#L100)

### L107 artinMap

Use classical choice for a homomorphism from the finite idele group to $\Gamma^{\mathrm{ab}}$. The defining condition is that for each $\chi,a$, the lifted character evaluated at $f(a)$ equals the finite-support product of its evaluations on the local Artin values. In additive notation this is a finite-support sum. The cited existence proof shows that a homomorphism realizing the condition exists. [Existence of the global map with the local product formula](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l147-abelianlift_artinmap_eq_finprod) · [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=108#L107)
