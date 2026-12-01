# Automorphic characters, Hecke characters, and base change

Let $E$ be a CM field. Here a Hecke character is a continuous circle-valued character of the full idele group taking value $1$ at every principal idele. An automorphic character is a continuous circle-valued character of $U(1)(\mathbb A)$ taking value $1$ on the diagonal images of norm-one elements of the field. [Definition of the triviality subgroup (`charsTrivialOnRat`)](#l18-charstrivialonrat) · [Definition of `HeckeChar`](#l23-heckechar) · [Definition of `AutChar`](#l27-autchar)

## Character operations and base change

### L14 circleChar_inv_apply

Inversion in the character group is pointwise inversion. Thus $\chi^{-1}(x)=\chi(x)^{-1}$ for every $x$. [Lean source · inversion is pointwise by definition](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L14)

### L18 charsTrivialOnRat

Fix $f:G\to\mathbb A_E$ and consider continuous characters taking value $1$ at each $x$ for which $f(x)$ comes from $E$. The trivial character satisfies this condition. The product of two such characters has value $1\cdot1$ at those $x$, and the inverse has value $1^{-1}$. So the condition defines a subgroup. [Lean source · closure under the identity, products, and inverses](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=19#L16)

### L34 HeckeChar.finPart

Adjoin an infinite component identically $1$ to the finite idele $y$ to get the full idele $\tilde y$. Set $\chi_f(y)=\chi(\tilde y)$, viewing the unit circle as a subgroup of $\mathbb C^\times$ through its natural inclusion. Both the inclusion of finite ideles and the inclusion of the range preserve multiplication. Thus taking the finite part is multiplicative on characters. [Lean source · composing with the inclusion of finite ideles](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=35#L32)

### L43 divStar

In a commutative topological monoid $R$ with continuous multiplication and continuous involution, take a unit $x$ and put $z=x/\bar x$. Its conjugate is $\bar x/x$, so $z\bar z=1$. The map $x\mapsto z$ therefore takes values in the norm-one group. Commutativity gives $(xy)/\overline{xy}=(x/\bar x)(y/\bar y)$. Multiplication, involution, and inversion on the unit group are continuous, so the map is a continuous homomorphism. [Lean source · constructing the continuous conjugate-ratio homomorphism](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=44#L41)

### L46 coe_divStar

By definition the underlying element of the ratio map is $x\overline{x^{-1}}$, which equals $x/\bar x$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L46)

### L50 AutChar.baseChange

Given an automorphic character $\mu$, set $\operatorname{BC}(\mu)(x)=\mu(x/\bar x)$. The continuous conjugate-ratio homomorphism makes this a continuous circle-valued homomorphism. If $x$ is the principal idele of $y\in E^\times$, then $x/\bar x$ is the diagonal image of $y/\bar y$, since the diagonal embedding commutes with involution and inversion. That element has norm $1$, so $\mu(x/\bar x)=1$, as required for a Hecke character. The construction preserves pointwise multiplication of characters, so $\operatorname{BC}$ itself is a homomorphism. [The continuous conjugate-ratio homomorphism](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l43-divstar) · [Lean source · defining base change and checking principal ideles](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=52#L48)

## Character values and weights

### L23 HeckeChar

Take continuous circle-valued characters of the full idele group and use `charsTrivialOnRat` to impose the value $1$ on principal ideles. This is the group of unitary Hecke characters. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L23)

### L27 AutChar

Take continuous circle-valued characters of the norm-one adele group. Apply L18 to its underlying adeles with the condition of coming from $E$. This gives the group of characters trivial on rational points. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L27)

### L39 HeckeChar.atUnif

Embed the chosen uniformizer at $w$ as the finite idele whose components away from $w$ are the identity. Evaluate the finite part from L34 and take its complex value. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L39)

### L56 AutChar.HasWeight

This typeclass requires only finitely many of the residue-field characters $\psi_w$ to be nontrivial. For a norm-one adele $u$ with integral finite part, it prescribes $\mu(u)$ as the product of the infinite components $u_v$ to powers $e(v)$, multiplied by the finite product of the values of $\psi_w$ on the corresponding reductions. [Lean source · the weight and the tame part](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=59#L56)
