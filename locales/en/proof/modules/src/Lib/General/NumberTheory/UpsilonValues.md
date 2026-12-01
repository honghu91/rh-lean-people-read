# Integral structures and splitting character values in Weil data

Let $\upsilon$ be a splitting character for the CM field $E$. It is trivial on principal ideles and satisfies $\upsilon(\bar x)=\upsilon(x)^{-1}$. On a full idele $x$ with integral unit finite part, its value is the product $\prod_v x_v/|x_v|$ of the archimedean phases. [Splitting character conditions](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l22-splittingchar) · [Proof of existence of a splitting character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean#l19-nonempty_splittingchar)

## Integral elements and reduction of finite adeles

### L22 SplittingChar

A splitting character is a Hecke character $\upsilon$ whose value on ideles with finite part in the unit group of the integral finite adeles is the product of the complex unit phases at infinity. It also satisfies $\upsilon(\bar x)=\upsilon(x)^{-1}$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=25#L22)

### L30 WeilData

Weil data include the stable unramified condition `StablyUnram` and a splitting character as above. They give $j\in E$ and a finite idele $\alpha\in\mathbb A_{E,f}^{\times}$. Require $\bar j=-j$, $\operatorname{Im}\Phi_w(j)>0$ at the specified complex embeddings, and $(1-j^{-1})/2$ integral over $\mathbb Z$. If $e_w$ is the multiplicity of the place $w$ in the different, require $v_w((j\alpha\bar\alpha)_w)=\exp(e_w)$. At a place fixed under conjugation the splitting character takes value $-1$ on the chosen uniformizer. [Stable unramified condition](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l231-stablyunram) · [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=37#L30)

### L49 WeilData.scaleIdele

At each infinite place take the component $(2\pi\operatorname{Im}\Phi_w(j))^{-1/2}$. The inequality $\operatorname{Im}\Phi_w(j)>0$ makes the square root and its inverse nonzero, so the component is a complex unit. Assemble the infinite components using `MulEquiv.piUnits`, then combine them with the finite idele $\alpha$ using `MulEquiv.prodUnits`. This gives the stated adelic unit. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=50#L49)

### L56 WeilData.traceOne

Set $c_0=(1-j^{-1})/2$. The integrality condition on Weil data gives $c_0\in\mathcal O_E$. From $\bar j=-j$ we get $\overline{j^{-1}}=-j^{-1}$, hence $\bar c_0=(1+j^{-1})/2$. Adding gives $c_0+\bar c_0=1$. [Lean source · The Weil data conditions and the definition of $c_0$](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=58#L30)

### L58 WeilData.j_ne_zero

The Weil data require $\operatorname{Im}(\Phi_v(j))>0$ for every embedding $\Phi_v$ of the CM type. The set of infinite places is nonempty. If $j=0$, the imaginary part at every embedding is $0$, contradicting positivity. [Lean source · Deducing nonvanishing from positivity at infinity](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=58#L47)

### L67 exists_reduction_and_idele_generator

Let $I\subseteq\mathcal O_E$ be a nonzero ideal and let $e_w=\operatorname{ord}_w(I)$. Its prime ideal exponents are nonnegative, with finitely many nonzero. Take the finite idele $t$ to have component $\varpi_w^{e_w}$ at each place with $e_w>0$ and component $1$ elsewhere. Then $t$ is integral everywhere, with multiplicative valuation $\exp(-e_w)$ at each $w$. Here $\exp$ identifies the additive valuation group $\mathbb Z$ with the multiplicative value group. The extension of the ideal to $\mathcal O_w$ is $\varpi_w^{e_w}\mathcal O_w$, giving

$$
I\widehat{\mathcal O}_E
=\prod_w\varpi_w^{e_w}\mathcal O_w
=t\widehat{\mathcal O}_E .
$$

Finite support of the exponents leaves only integrality at places outside the prime factors of $I$. To justify the first equality, fix a finite system of generators of $I$. In each $\mathcal O_w$, express the coordinate as a linear combination of these generators. For each generator, assemble the integral coefficients at all places into an integral finite adele. The resulting global linear combination lies in the extended ideal. [Constructing finite ideles from uniformizer powers](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean#l46-exists_idele_eq_uniformizer_zpow) · [Lean source · Choosing powers of uniformizers and identifying the generated ideal](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=78#L64)

The Chinese remainder theorem identifies $\mathcal O_E/I$ with $\prod_{w:e_w>0}\mathcal O_E/\mathfrak p_w^{e_w}$. Each factor can be identified with $\mathcal O_w/\varpi_w^{e_w}\mathcal O_w$ because completion at a finite place preserves this finite quotient. Reduce each coordinate, then use the inverse of the Chinese remainder isomorphism to obtain the ring homomorphism extending the original reduction

$$
\rho:\widehat{\mathcal O}_E\longrightarrow\mathcal O_E/I,\qquad
\ker\rho=I\widehat{\mathcal O}_E .
$$

Since the kernel is $t\widehat{\mathcal O}_E$, we have $\rho(x)=0$ exactly when $t^{-1}x$ is integral. Let $y$ be any finite adele. If $cy$ is integral for every $c\in I$, then $ty$ is integral because $t$ is a finite integral-adelic linear combination of elements of the ideal. Conversely, if $ty$ is integral, then $t^{-1}c$ is integral for every $c\in I$, so $cy=(t^{-1}c)(ty)$ is integral. [Ideal quotients of the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l381-bijective_quot_%C3%B4) · [Lean source · Extending reduction and using the generator to describe its kernel and integrality](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=84#L78)

[Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=84#L67)

## Recovering the finite part from valuations

### L89 upsilon_toAdele

The diagonal idele of any $y\in E^\times$ lies in the principal idele subgroup. The Hecke character $\upsilon$ therefore has value $1$ on it. [Lean source · Triviality on principal ideles](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source#L89)

### L91 upsilon_eq_prod_mul_of_v_eq

Let the finite part of a full idele $x$ and a finite idele $y$ have equal valuations at every $w$. Extend $y$ to $\tilde y$ by inserting archimedean components $1$. Then $x/\tilde y$ has finite components that are all units, and archimedean components $(x_v)_v$. The phase rule for the splitting character gives

$$
\upsilon(x/\tilde y)=\prod_v\frac{x_v}{|x_v|}.
$$

Multiply by $\upsilon(\tilde y)$ to get $\upsilon(x)=(\prod_v x_v/|x_v|)\upsilon(\tilde y)$. [Lean source · Reducing equal finite valuations to the integral unit case](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=94#L91)

### L96 upsilon_eq_atUnif_zpow

Suppose the finite part of $x$ is a unit at every place outside $w$. Set $e=-\log v_w(x_w)$, the additive order for the local uniformizer. Take $y$ to be the finite idele with component $\varpi_w^e$ at $w$ and identity components elsewhere. Their finite valuations agree. Applying the phase decomposition and multiplicativity gives

$$
\upsilon(x)=\left(\prod_v x_v/|x_v|\right)\upsilon_w(\varpi_w)^e .
$$

[Lean source · Matching the valuations by a uniformizer power at one place](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=99#L96)

### L101 upsilon_atUnif_mul_star

Let $x$ be the full idele with a uniformizer $\varpi_w$ at $w$ and with archimedean components $1$. Its conjugate $\bar x$ has nonzero order only at $\bar w$, where its order is $1$. Therefore $\upsilon(\bar x)=\upsilon_{\bar w}(\varpi_{\bar w})$. The splitting character relation also gives $\upsilon(\bar x)=\upsilon(x)^{-1}$, hence $\upsilon_w(\varpi_w)\upsilon_{\bar w}(\varpi_{\bar w})=1$. [Lean source · Conjugation swaps places and inverts the character value](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=103#L101)
