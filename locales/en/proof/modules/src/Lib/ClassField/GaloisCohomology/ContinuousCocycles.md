# Continuous cocycles, coboundaries, and functoriality

### L17 Typeclass instance L17

For each fixed scalar $a$, the scalar multiplication map $x\mapsto ax$ has the discrete domain $M$, so it is continuous. This supplies continuity of multiplication by a fixed scalar. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L17)

### L21 Z1

Take the continuous functions satisfying $f(gh)=f(g)+\rho(g)f(h)$. The zero function satisfies the equation. The sum of two such functions is continuous, and its cocycle identity follows by adding the two identities and interchanging the middle summands. Multiplication by a constant scalar is continuous and commutes with $\rho(g)$, so it also preserves the identity. These functions therefore form a submodule. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=22#L21)

### L25 d0

At each $g$ take the linear map $\rho(g)-\mathrm{id}$ and assemble these maps into a linear map to the product of the coordinate modules. This gives $d^0$ with value $\rho(g)m-m$ at the coordinate indexed by $g$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L25)

### L29 Z2

Take continuous functions $f:G^2\to M$ satisfying $f(gh,k)=f(g,hk)-f(g,h)+\rho(g)f(h,k)$. The zero function satisfies the equation. For two functions $f,f'$ satisfying it and scalars $a,b$, the combination $af+bf'$ is continuous. Since each term of the equation is linear, $af+bf'$ also satisfies it. These functions form a submodule. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=31#L29)

### L35 B2

Write $dc(g,h)=\rho(g)c(h)-c(gh)+c(g)$ and take the functions of this form with continuous preimage $c$. The zero function has preimage $0$. If $dc,dc'$ are two such functions, then $a\,dc+b\,dc'=d(ac+bc')$ because $\rho(g)$ is linear. The preimage $ac+bc'$ is continuous, so the coboundaries form a submodule. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=37#L35)

### L41 H2

Pull the coboundary submodule $B^2$ back along the inclusion of $Z^2$. The result is the submodule of $Z^2$ consisting of cocycles that are also coboundaries. Quotient $Z^2$ by this submodule to obtain the second continuous cohomology module. [Continuous 2-cocycles](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l29-z2) · [Coboundaries of continuous 1-cochains](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l35-b2) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L41)

### L47 pairMapZ1

Send $f$ to $F=u\circ f\circ\phi$. The maps $\phi,f$ are continuous, and the domain of $u$ is discrete, so $F$ is continuous. Use $\phi(gh)=\phi(g)\phi(h)$ in the cocycle identity for $f$, then use $u\rho(\phi(g))=\rho'(g)u$ to move the action across the coefficient map. This gives $F(gh)=F(g)+\rho'(g)F(h)$. Composition with these maps commutes with pointwise addition, giving an additive homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=48#L47)

### L52 pairMapH2

For $F:G^2\to M$ put $F'(h,k)=u(F(\phi(h),\phi(k)))$. Continuity is preserved because $\phi$ is continuous and the domain of $u$ is discrete. Substituting multiplicativity of $\phi$ and equivariance of $u$ into the identity in L29 shows that $F'$ is again a cocycle. If $F=dc$, substitution term by term gives $F'=d(u\circ c\circ\phi)$, with a continuous preimage. Thus $B^2$ maps into the new coboundary submodule, and the pointwise linear map descends to the quotient. [The 2-cocycle identity](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l29-z2) · [The quotient defining second continuous cohomology](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l41-h2) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=53#L52)

### L58 actionRep

In the action, each $s\in S$ gives an additive endomorphism commuting with the scalars in $R$, hence an $R$-linear endomorphism. The identity and multiplication laws of the action make this assignment a monoid homomorphism. Composing with $\chi$ gives the representation, in which $g$ acts by $\chi(g)$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=59#L58)

### L63 charRep

Regard the unit $\chi(g)\in R^\times$ as an element of $R$, and apply L58 to the ordinary scalar action of $R$ on $M$. Then $g$ acts on $M$ by scalar multiplication by $\chi(g)$. [Constructing a representation from an action](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l58-actionrep) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L63)
