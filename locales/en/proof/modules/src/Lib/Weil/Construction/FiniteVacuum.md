# Self-duality of the finite integral lattice and the vacuum function

Write $K=\widehat{\mathcal O}_E^{\,n}$, let $\tau$ be the trace-one integral finite adele, and let $\psi_0$ be the normalized finite additive character. The finite Heisenberg bicharacter is $\beta(x,y)=\psi_0(y^*x/2)$. The vacuum equals $\operatorname{semichar}(x)$ on $K$ and is zero elsewhere. [The finite Heisenberg bicharacter and the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l80-finheis)

### L15 stdLattice.isOpen_stdLattice

The ring of integral finite adeles is an open additive subgroup. A product over the finitely many coordinates is open, so $K$ is open. [Lean source · Openness of the product of integral rings](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source#L15)

### L21 stdLattice.mem_stdLattice

Membership in the standard lattice means that every vector coordinate is an integral finite adele. [Lean source · Definition of the integral lattice](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source#L21)

### L23 stdLattice.isCompact_stdLattice

The ring of integral finite adeles is compact. Its product over the coordinates is therefore compact. [Lean source · Compactness in each coordinate](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=24#L23)

### L30 latticeMeasure

The standard lattice is compact and open and has nonempty interior because it contains the origin. Normalize additive Haar measure on the finite adelic vector space using this compact set. [Lean source · Normalizing Haar measure by the lattice](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=32#L28)

### L34 latticeMeasure_stdLattice

The Haar measure is normalized by the standard lattice, so its measure is $1$. [Lean source · Measure of the normalization set](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=35#L34)

### L37 stdLattice.star_mulVec_dot_mulVec

The standard form for the finite unitary group has identity Gram matrix. Thus $g^*g=1$ gives $(gx)^*(gy)=x^*g^*gy=x^*y$. [Lean source · Preservation of the standard unitary form](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=38#L37)

### L43 stdLattice.smul_mem_stdLattice

Multiplying each integral coordinate by an integral scalar gives an integral coordinate, so the lattice is stable under integral scalar multiplication. [Lean source · Closure under multiplication in each coordinate](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=44#L42)

### L46 stdLattice.dot_mem

The Hermitian pairing of two integral vectors is a finite sum of products of one coordinate and the conjugate of another. The integral adele ring is closed under conjugation, multiplication, and addition, so the pairing is integral. [Lean source · Integrality of the finite sum](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=47#L46)

### L51 stdLattice.semichar_add

Set $s(x)=\psi_0(\tau x^*x/2)$. Expand $s(x+y)$ and use $\tau+\bar\tau=1$. The argument of the additive character in $s(x)s(y)\beta(x,y)/s(x+y)$ is $\tfrac12(\bar\tau y^*x-\tau x^*y)$. Its difference from $\bar\tau y^*x$ is a sum of an adele and its conjugate, on which the character is trivial. Thus

$$
s(x)s(y)\beta(x,y)=\psi_0(\bar\tau\,y^*x)s(x+y).
$$

[Triviality of the character on conjugate sums](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l66-psi₀_congr) · [Lean source · Combining the cross terms](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=53#L51)

### L55 stdLattice.finVac_add

Assume $y\in K$. If $x\notin K$, then $x+y\notin K$ and both sides are zero. If $x\in K$, then $y^*x$ and $\bar\tau$ are integral, so the extra factor in the semicharacter law is $\psi_0(\bar\tau\,y^*x)=1$. Hence $\mathrm{finVac}(x)\mathrm{finVac}(y)\beta(x,y)=\mathrm{finVac}(x+y)$. [The semicharacter law](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l51-stdlatticesemichar_add) · [Lean source · Translation by an integral vector](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=57#L55)

### L59 stdLattice.semichar_mul_self

For integral $y$, apply the vacuum addition law to $-y$ and $y$. Their sum is zero and $\beta(-y,y)=1$. The semicharacter has equal values at opposite vectors because it depends on $y^*y$. The vacuum has value one at zero, so $s(y)^2=1$. [Lean source · The vacuum law for opposite vectors](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=60#L59)

### L62 stdLattice.mem_stdLattice_iff_psi₀

If $x\in K$, then $y^*x$ is integral for every $y\in K$, so $\psi_0(y^*x)=1$. Conversely, fix a coordinate $i$. Choose $y$ supported there, with that coordinate the conjugate of an arbitrary integral adele $a$. Then $\psi_0(a x_i)=1$ for every $a\in\widehat{\mathcal O}_E$. The integral adele ring is its own annihilator for the normalized character, so $x_i$ is integral. This holds at every coordinate, giving $x\in K$. [Self-duality of the integral adele ring](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi%E2%82%80_mul_eq_one_iff) · [Lean source · Testing one coordinate at a time](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=64#L62)

### L66 integral_psi₀_stdLattice

Integrate the character $y\mapsto\psi_0(x^*y)$ over $K$. For the trivial character the integral is $\operatorname{vol}(K)=1$. Otherwise, translate by a lattice vector at which the character differs from $1$. The translation preserves Haar measure and $K$ and multiplies the integral by that character value, so the integral vanishes. Interchanging the arguments of the pairing inverts the character value. By self-duality the character is trivial exactly when $x\in K$. [Self-duality of the lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Character integration over an open subgroup](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l60-setintegral_char) · [Lean source · Applying character orthogonality](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=68#L66)

### L70 stdLattice.isVacuum_finVac

Set $e=\mathrm{finVac}$. It agrees with a continuous semicharacter on the compact open lattice and vanishes elsewhere, so it is continuous with compact support and is integrable. It has value $1$ at zero and is even because its argument in the character is quadratic. On the lattice $s(y)^2=1$, so $e$ is real. For the twisted convolution, consider the integrand

$$
e(z)\,\beta(z,y)\,\beta(z+y,x)\,e(x-y-z)
$$

Only $z\in K$ contributes. There $e(x-y-z)=e(x-y)e(-z)\beta(x-y,-z)$ by the vacuum addition law, and $e(z)e(-z)=1$. Expand the bicharacters. The mixed factors involving the integration variable and the second argument cancel by alternation. The remaining two factors involving the integration variable combine into the character with the undivided pairing. The result is

$$
\frac{e(x-y)}{\beta(x,y)}\psi_0(x^*z).
$$

The character integral over $K$ gives the preceding constant factor times $1_K(x)$. If $x\notin K$, the integral and $e(x)e(y)$ both vanish. If $x\in K$ but $y\notin K$, then $x-y\notin K$ and both still vanish. For $x,y\in K$, apply the vacuum addition law to $y,x-y$. Alternation gives $\beta(y,x-y)=\beta(x,y)^{-1}$, and $e(y)^2=1$, so $e(x-y)/\beta(x,y)=e(x)e(y)$. This proves the vacuum reproducing identity. [The character average over the lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l66-integral_psi%E2%82%80_stdlattice) · [The vacuum addition law](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l55-stdlatticefinvac_add) · [Lean source · The vacuum reproducing identity](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=80#L70)
