# The idele modulus and the product formula

For an idele $x$ of a number field $E$, let $x_v$ and $x_w$ denote its infinite and finite components, respectively. The absolute values at the finite places are normalized by the residue field sizes, and almost all finite components are units.

### L15 ideleAbs

The modulus used here is

$$
|x|_{\mathbb A}=\prod_{v\mid\infty}|x_v|^2
\prod_{w\nmid\infty}|x_w|_w .
$$

In Lean the adele ring uses a complex coordinate at every infinite place, and the modulus uses its squared absolute value. The finite product involves only the finitely many components that are nonunits. Each local absolute value is multiplicative, and the union of the finite nonunit supports of two ideles is still finite. Thus the modulus is multiplicative and takes value one at the identity. [Lean source · Defining the modulus and using finite support to prove multiplicativity](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=18#L13)

### L20 ideleAbs_nonneg_and_ne_zero

The factors in the modulus are nonnegative, so the product is nonnegative. Every idele is invertible, and multiplicativity gives $|x|_{\mathbb A}|x^{-1}|_{\mathbb A}=1$. Hence $|x|_{\mathbb A}\ne0$. [Lean source · Nonnegativity and preservation of the identity](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=21#L20)

### L23 ideleAbs_pos

Nonnegativity and nonvanishing give $|x|_{\mathbb A}>0$. [Lean source · Combining nonnegativity and nonvanishing](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source#L23)

### L25 ideleAbs_eq_prod_of_v_eq_one

If the valuation at each finite place is one, every finite absolute value equals one. The modulus is therefore the product of squared absolute values at infinity. [Lean source · Removing the unit factors in the finite product](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=26#L25)

### L28 continuous_ideleAbs

The ideles whose finite components are all local units form an open subgroup. On it the modulus is a finite product of squared absolute values of the infinite components. Coordinate projections and squared absolute values are continuous, so the modulus is continuous at the identity. Multiplicativity transfers continuity from the identity to every point by translation. [Lean source · Using the infinite product on the open subgroup of finite local units](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=31#L28)

### L35 ideleAbs_toAdele

Suppose $E$ is totally imaginary, with a chosen complex embedding at each infinite place. For $x\in E^\times$, the principal idele has components given by the local images of $x$. Each infinite place corresponds to a pair of conjugate embeddings and its normalized local absolute value is the squared complex modulus. Reindexing the finite places by nonzero prime ideals gives precisely the left side of the number-field product formula. The product is therefore one. [Lean source · Identifying the principal idele's local factors with the product formula](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=37#L33)

### L39 ideleAbs_star

In a CM field, complex conjugation preserves the modulus at infinity, permutes conjugate finite places, and preserves the corresponding normalized absolute values. Reindexing the finite product along this permutation gives $|\bar x|_{\mathbb A}=|x|_{\mathbb A}$. [Lean source · Conjugation preserves the infinite norms and reindexes the finite product](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=40#L39)

### L42 ideleAbs_eq_one_of_mem_unitary

Let $E$ be a CM field. If $\bar x x=1$, then multiplicativity and conjugation invariance give $|x|_{\mathbb A}^2=1$. The modulus is strictly positive, so $|x|_{\mathbb A}=1$. [Conjugation invariance of the idele modulus](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean#l39-ideleabs_star) · [Lean source · Taking the modulus of the unitary identity and using the nonnegative square root](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean&view=source&end=43#L42)
