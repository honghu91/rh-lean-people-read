# Products, quotients, localizations, and valuation subrings of test rings

### L15 Typeclass instance

An algebraically closed field is a local domain, and every monic polynomial of positive degree has a root. These are the conditions in `IsAICLocal`. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source#L15)

### L17 Typeclass instance

A valuation subring is a local domain integrally closed in its fraction field $K$. Each monic polynomial of positive degree has a root in the algebraically closed field $K$. The root is integral over the subring, so lies in it. This gives the required property by `of_isIntegrallyClosedIn`. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source#L17)

### L21 locallyConstant_mem_of_indicator

The locally constant function $y$ has finite range by quasi-compactness of the spectrum. Each fiber $y^{-1}(a)$ is clopen and thus by `PrimeSpectrum.isClopen_iff` equals $D(e_a)$ for an idempotent $e_a$. Express $y$ pointwise as the finite sum of functions taking value $a$ on the corresponding fiber and zero elsewhere. Each summand belongs to $S$ by hypothesis, so $y$ belongs to $S$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=26#L21)

### L30 exists_map_dvd_of_mem_map

Induct on membership of $x$ in the extended ideal $f(J)B$ using generators, zero, addition, and scalar multiplication. A generator $f(i)$ is divisible by itself, and for zero choose $i=0$. For two summands divisible by $f(i)$ and $f(j)$ respectively, divisibility in $A$ compares $i,j$. Applying $f$ to whichever divides the other gives a divisor of both summands and thus their sum. Multiplication by a scalar from $B$ preserves divisibility by the same factor. Each step therefore supplies a witness in the original ideal. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=32#L30)

### L34 isTest_of_preValuationRing

The domain hypothesis gives reducedness, and the root property of absolute integral closedness is assumed. For any $a,b$, choose the idempotent $1$ if $a\mid b$ and $0$ if $b\mid a$. Total divisibility ensures one of these choices works, establishing `IsComparableRing`. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=35#L34)

### L38 IsTest.pi

The product of an arbitrary family of reduced rings is reduced because a power vanishes exactly when it does so in each coordinate. For a monic polynomial of positive degree, choose a root in each factor and assemble the roots into an element of the product. Its evaluation is zero coordinatewise. For two product elements, assemble the idempotents that witness comparability in each factor. Idempotence and both divisibility conditions hold coordinatewise, so the product is a test ring. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=42#L38)

### L44 IsTest.isComparableRing_of_associated

Assume each target element is associated to the image of a source element. Choose $x,z\in A$ with $f(x),f(z)$ associated to the given $y,w\in B$, respectively. Since $A$ is a test ring, choose an idempotent $e\in A$ with $x\mid ez$ and $z\mid(1-e)x$. Apply $f$ to the divisibilities and use invariance under association. This gives $y\mid f(e)w$ and $w\mid(1-f(e))y$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=47#L44)

### L49 IsComparableRing.id

Replace the witness $e$ in `IsComparableRing` for $f$ with its image $f(e)$ in $B$. A ring homomorphism preserves idempotence, and the two divisibilities are exactly the conditions for comparability of $B$ itself. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=50#L49)

### L52 exists_associated_localization

Write $y$ as $x/s$ in the localization. The image of $s$ is a unit, so $y$ is associated to the image of $x$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=53#L52)

### L55 IsTest.localization

The lemma `of_isLocalization` transfers the monic root property to the localization, and localization preserves reducedness. Each element of the localization is associated to the image of an element of the original ring, so L44 and L49 give idempotent comparability in the localization. These three properties make it a test ring. [An element of a localization is associated to an image element](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l52-exists_associated_localization) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=56#L55)

### L58 IsTest.quotient

The quotient map is surjective, so a monic polynomial of positive degree over the quotient lifts to a monic polynomial of the same degree, and the image of a root is a root. Using a preimage of each quotient element, L44 and L49 transfer comparability to the quotient. The ideal $J$ is radical, so the quotient is reduced. Together these make the quotient a test ring. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=60#L58)

### L65 IsTest.exists_valuationSubring_atPrime

Put $L=A_{\mathfrak p}$. By L55 it is still a test ring, and it is local. To compare $x,y\in L$, take an idempotent witness in $L$. At least one of $e$ and $1-e$ is a unit in the local ring. If $e$ is a unit, $x\mid ey$ gives $x\mid y$. If $1-e$ is a unit, the other divisibility gives $y\mid x$. Thus $L$ is a prevaluation ring.

If $xy=0$ and $x\mid y$, write $y=xz$. Then $y^2=xyz=0$. If $y\mid x$, the same reasoning gives $x^2=0$. Since $L$ is reduced and is the nonzero local ring at a prime, it is a domain. The test-ring condition gives absolute integral closedness of $L$. Its fraction field is also a localization, inherits the root property for monic polynomials of positive degree, and is thus algebraically closed. Take the corresponding valuation subring of that field. By `equivInteger` it is isomorphic to $L$. Transport the $A$-algebra and localization structures across the isomorphism to obtain the required valuation subring. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=76#L65)

### L78 Typeclass instance

The residue-field map is surjective. Monic polynomials of positive degree lift to monic polynomials of the same degree, so their roots in the local domain give roots in the residue field. A field with this root property is algebraically closed. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=79#L78)
