# Heisenberg orthogonal sums, tensor products, and a Wiener bound

The coefficient bound on each compact translate uses the vacuum model's rank-one integral identity. [Vacuum reproduction under Heisenberg integration](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul)

### L23 Heisenberg.OrthogonalSum

An orthogonal sum has an additive topological group isomorphism $\phi:W_1\times W_2\to W$. In the coordinates given by $\phi$ the Heisenberg bicharacter is the product of the factor bicharacters, and the vacuum function is the product of the factor vacuum functions. [Lean source · Coordinates, bicharacters, and vacuum conditions for the orthogonal sum](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=26#L21)

### L37 Heisenberg.IsVacuum.wiener_bound

Let $T$ be a bounded linear operator from the model to a normed space, and let $\kappa:W_1\to W$ be a continuous additive homomorphism. Suppose $u(0)\ne0$ and that an integrable function $g$ and a function $t$ satisfy

$$
\|T\varrho(z+\kappa x)u\|=\|g(t(z)+x)\|.
$$

Choose a compact neighborhood $K$ of zero in $W_1$. Since $u(0)\ne0$, continuity and positivity of Haar measure on nonempty open sets give $\int_K|u(-\kappa h)|\,dh>0$. Choose a positive integer $r$ for which this integral times $r$ is at least $1$, and put $B=K-K$, a compact set. For any additive homomorphism $\phi:I\to W_1$, a point belongs to at most $N=\#\phi^{-1}(B)$ translates $\phi(i)+K$. Fix one translate containing the point. Subtracting its index from the other indices gives distinct differences that map under $\phi$ into $B$. [Lean source · Choosing a compact neighborhood with positive integral and bounding overlap by its difference set](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=54#L34)

For a model vector $v$, set $F(x)=\int_W |v(z)|\,\|T\varrho(z+\kappa x)u\|\,dz$. The hypothesis and translation in $x$ give $\int_{W_1} F=\|g\|_1\|v\|_1$ by Tonelli. The rank-one identity in the model also gives $u(\kappa(\phi(i)-x))v$ when integrating $\varrho(z)\varrho(\kappa(\phi(i)-x))u$ weighted by $v(z)$. Apply $T\varrho(\kappa x)$ to the identity and take norms. Combining the Heisenberg operators introduces only unit-modulus factors, so

$$
|u(\kappa(\phi(i)-x))|\,
\|T\varrho(\kappa\phi(i))v\|\le F(x).
$$

Integrate over $\phi(i)+K$ to obtain a coefficient on the left of at least $1/r$. Sum over $i$ and use the overlap bound of $N$ to get

$$
\sum_i\|T\varrho(\kappa\phi(i))v\|
\le rN\|g\|_1\|v\|_1.
$$

The model norm is the $L^1$ norm of the coefficient function. Take $M=r\|g\|_1+1$. In the extended nonnegative reals, if $N$ is infinite and $v$ is nonzero, the bound is infinite. If $v$ is zero, both sides are zero. The same inequality therefore covers all cases. [Rank-one integral in the vacuum model](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul) · [Lean source · Bounding each translate and summing](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=59#L45)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=59#L37)

### L65 Heisenberg.Rep.left

Send $x\in W_1$ to $\phi(x,0)$ and apply the original representation. The coordinate isomorphism preserves addition and the other factor's bicharacter has value $1$ at zero. The restricted multiplication bicharacter is therefore $\beta_1$. Continuity and preservation of norms are inherited. [Lean source · Restriction along the first factor](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=65#L63)

### L69 Heisenberg.Rep.right

Similarly restrict along $x\mapsto\phi(0,x)$. The multiplication bicharacter is $\beta_2$, and the restricted representation remains continuous and norm-preserving. [Lean source · Restriction along the second factor](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=69#L67)

### L73 Heisenberg.OrthogonalSum.tmul

Start from the vacuum in the full space. Integrate the second-factor Heisenberg translations with coefficient $w$, then integrate the first-factor translations with coefficient $v$. Composing the bounded integration operators gives $v\boxtimes w$, bounded bilinearly in the two model vectors. [Lean source · Composing bounded integration in the two factors](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=74#L71)

### L76 Heisenberg.OrthogonalSum.isVacuum

In product coordinates the full vacuum is continuous, has value $1$ at zero, is real and even, and is integrable, by the corresponding factor properties. Pull the vacuum twisted-convolution identity back through $\phi$ to the product group. The bicharacter and vacuum products separate the integral into two factor integrals. Their separate reproducing identities multiply to give the full vacuum identity. Thus $e$ is a vacuum for the pushforward of the product Haar measure. [Lean source · Separating the vacuum conditions and the convolution integral](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=80#L76)

### L82 Heisenberg.OrthogonalSum.measurePreserving_equiv

The original Haar measure on the full space and the pushforward of the product Haar measure are both normalized by the vacuum $e$. Its reproducing identity at zero gives $\int|e|^2=1$. Haar uniqueness makes the measures positive scalar multiples of one another. This integral forces the scalar to be $1$, so $\phi$ preserves measure. [Squared-norm normalization of the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean#l36-heisenbergisvacuumintegral_norm_sq_eq_one) · [Lean source · Fixing the Haar scalar by the same nonzero vacuum](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=85#L82)

### L88 Heisenberg.OrthogonalSum.integral_eq_integral_prod

Pull the integral on $W$ back along the measure-preserving isomorphism $\phi$. This gives the product-measure integral of $f(\phi(x,y))$ on $W_1\times W_2$. [Lean source · Changing variables by the measure-preserving isomorphism](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=90#L87)

### L94 Heisenberg.OrthogonalSum.tmul_apply

Fix $x=\phi(x_1,x_2)$ and move point evaluation through the two integrals defining $v\boxtimes w$. The vacuum and the translation bicharacter separate into the two variables. The integrals are the reproducing integrals of $v$ at $x_1$ and $w$ at $x_2$. Hence $(v\boxtimes w)(x)=v(x_1)w(x_2)$. [Lean source · Applying the reproducing identity in each factor](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=99#L92)

### L101 Heisenberg.OrthogonalSum.weilRep_tmul

Suppose the group element acts factorwise through $(g_1,g_2)$ in the coordinates of $\phi$, and $\Delta(g)=\Delta_1(g_1)\Delta_2(g_2)$ for the normalizing multipliers. Expand the Weil integral at each point and rewrite it as a product-space integral. The action, vacuum, bicharacter, and input coefficient all factor, so the integral is the product of two factor integrals. The multiplier condition gives each factor its own normalization. The pointwise tensor formula identifies this with $\omega_1(g_1)v\boxtimes\omega_2(g_2)w$. [Lean source · Comparing the Weil integrals in product coordinates](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=107#L101)

### L109 Heisenberg.Rep.integrated_tmul

The tensor coefficient $v\boxtimes w$ is $v(x)w(y)$ in product coordinates. The cross bicharacter between the two Heisenberg embeddings is $1$, so the action factors as $\varrho(\phi(x,0))\varrho(\phi(0,y))$. The vector-valued integrand has norm bounded by $|v(x)w(y)|\|f\|$, allowing Fubini. Integrating in $y$ and then in $x$ gives the composition of the two integrated operators. [Lean source · Factoring the action and using Fubini for the integrable product](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=113#L109)

### L117 Heisenberg.OrthogonalSum.tmul_vacElem

The point values of the tensor product of the two vacua are the products of the two vacuum functions. By the orthogonal-sum condition, they are the point values of the full-space vacuum. [Lean source · Evaluating the tensor product of the vacua](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=117#L115)

### L120 Heisenberg.OrthogonalSum.heisOp_tmul

Write the displacement $x$ as $\phi(x_1,x_2)$. In its action on the tensor product, the coefficients translate factorwise and the Heisenberg bicharacter splits accordingly. Thus translating the tensor product gives the tensor product of the two translated factors. [Lean source · Expanding the translations and bicharacter in product coordinates](/?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean&view=source&end=121#L119)
