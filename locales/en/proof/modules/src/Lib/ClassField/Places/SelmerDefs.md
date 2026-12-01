# Anticyclotomic characters, locally constant cocycles, and odd classes

### L23 UnramCMField

This typeclass combines three structures. The field $E$ is embedded in $\Omega$, is a CM number field, and satisfies `StablyUnram`. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L23)

### L26 ellVal

If $\|x\|=0$, set the value to $\infty$ in the extended nonnegative reals. Otherwise take $-\log_\ell\|x\|$ as an extended nonnegative real, truncating negative values to $0$. The normalization gives $\ell$ value $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L26)

### L29 cmConj

At the real infinite place of $\mathbb Q$, apply `exists_isComplexConj` to choose a complex conjugation in the absolute Galois group. Define $c$ to be the chosen element. [Existence of complex conjugation](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l265-exists_iscomplexconj) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L29)

### L33 isComplexConj_cmConj

The existence lemma in L29 also gives the witness property. For some embedding $j:\Omega\to\mathbb C$, the identity $j(cx)=\overline{j(x)}$ holds for every $x$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L33)

### L36 placesDividing

Take the finite places whose prime ideals contain the integer $N$. These are the finite places above $N$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L36)

### L38 Typeclass instance L38

By `finite_natCast_mem`, the finite places containing the prime $\ell$ form a finite set, since $\ell$ is nonzero. Turn finiteness into a finite enumeration of the corresponding subtype. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L38)

### L42 cmConj_cmConj

By L33 the square of complex conjugation $c$ is the identity. Apply this equality of group elements to $x$ to obtain $c(cx)=x$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L42)

### L46 cmConj_algebraMap

Use L33 to choose an embedding $j:\Omega\to\mathbb C$ realizing $c$ as complex conjugation. Its composite with $E\hookrightarrow\Omega$ is a complex embedding of $E$, so it takes $\bar x$ in the CM field to the complex conjugate of the image of $x$. Injectivity of $j$ gives that $c$ restricts to the prescribed conjugation on $E$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=47#L46)

### L51 conjGal

Put $\theta(g)=cgc^{-1}$ using $c^{-1}=c$. By L46, $c$ preserves $E$, so if $g$ fixes $E$, then $\theta(g)$ also fixes $E$. Cancellation of $c^{-1}c$ gives $\theta(gh)=\theta(g)\theta(h)$, making this a group homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=52#L51)

### L56 IsFromU1

Require $\chi$ to be locally constant. Also require a finite idèle character $\eta$ trivial on principal idèles. Require $\eta$ to be trivial also on idèles that are units outside $S\cup\bar S$ and congruent to $1$ modulo the maximal ideal at the places in $I\setminus(S\cup\bar S)$. If $[g]=\operatorname{Art}(x)$, require $\chi(g)=\eta(x/\bar x)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=60#L56)

### L64 twistRep

Change the coefficients of $\rho$ entrywise using the ring homomorphism $e$, and multiply by $\psi(g)$. Changing coefficients preserves matrix products, and the scalar from the commutative coefficient ring commutes with matrix multiplication. This defines the twisted representation. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=65#L64)

### L71 locConst

Take the submodule of locally constant functions. The zero function is locally constant. For addition, intersect the neighborhoods on which the two functions are constant. Composition with multiplication by a fixed scalar also preserves local constancy. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=72#L71)

### L76 selmerModule

On locally constant functions with values in $B^n$, impose three families of linear relations. The cocycle relations give $c(gh)=c(g)+\rho(g)c(h)$, and the single-point relations on inertia give $c|_{\mathrm{Ine}(S^\complement)}=0$. Impose the relations in $L$ as well. The resulting membership criterion is `mem_selmerModule_iff`. [Membership criterion for the Selmer module](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerMembership.lean#l17-mem_selmermodule_iff) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L76)

### L83 cycInv

Extend the $\ell$-adic cyclotomic character to the unit group of the coefficient ring $\Lambda$, then take inverses and view the results as elements of $\Lambda$. Inversion is a homomorphism on the commutative unit group. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L83)

### L87 tateTwist

Raise the character of L83 to the power $e$ and regard its values as scalar matrices of size one. This gives the rank-one representation acting by $\operatorname{cyc}^{-e}$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L87)

### L91 shaLocalSet

Take the union over places $A$ satisfying $|\,\ell\,|_A<1$. For $e=0$, use the inertia group at each such place. For $e\ne0$, use the elements of each decomposition group on which the cyclotomic character is $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=92#L91)

### L96 shaOdd

For the twist of L87 with coefficients in $\Lambda/\ell^\nu\Lambda$, take the Selmer module with $S$ the places above $\ell$ and with no extra relations. Require vanishing on the set of L91. When $e\ne0$, additionally take the kernel of $1+\text{pullback along conjugation}$, which imposes $z(g^c)=-z(g)$. Intersect the corresponding submodules to impose both conditions. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=97#L96)
