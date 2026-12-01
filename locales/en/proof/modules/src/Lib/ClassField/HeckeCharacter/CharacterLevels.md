# Tame levels and finite class groups of the norm-one torus

Write $G=U(1)(\mathbb A)$ and let $R$ be the diagonal image of the norm-one elements of the field. For a finite set $S$ of finite places, $K_S$ consists of elements $u\in G$ with everywhere integral finite part reducing to $1$ at every $w\in S$. For elements of $G$, integral finite coordinates are units because their inverses are their conjugates. Finiteness of the tame-level class group $G/(R K_S)$ is used to construct automorphic characters and bound their finite components. [Tame-level subgroup (`integralU1`)](#l22-integralu1) · [Rational points (`rationalU1`)](#l17-rationalu1) · [Extending automorphic characters and their finite components](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean)

Finiteness follows from a finite-index open subgroup of the finite idele group. [The three steps proving finite index](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l74-finiteindex_idele_subgroup_of_isopen)

## The subgroups and reduction maps

### L22 integralU1

The identity has integral finite part and reduces to $1$ everywhere. If $u,v$ satisfy the tame-level condition, the finite part of $uv^{-1}=u\bar v$ is integral. For $w\in S$, the integral unit $v_w$ has inverse $v_w^{-1}$ reducing to $1^{-1}=1$. Thus $u_wv_w^{-1}$ also reduces to $1$. The identity and closure under division make $K_S$ a subgroup. [Lean source · Use conjugation as inversion and check closure under division](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=27#L20)

### L29 isOpen_integralU1

Integrality of the finite part is open since $\widehat{\mathcal O}_E$ is open in the finite adeles. At $w\in S$, reduction to $1$ is the condition $v_w(u_w-1)<1$ for the multiplicative valuation $v_w$. Each condition is the inverse image of an open ball under a continuous coordinate map. Intersecting the conditions indexed by the finite set $S$ with integrality and pulling back to $G$ shows that $K_S$ is open. [Lean source · Express reduction by local open balls and take their finite intersection](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=32#L29)

### L34 mem_integralU1_of_snd_eq_one

If the finite part of $u$ is $1$, it is integral and reduces to $1$ at every $w\in S$. Thus $u\in K_S$, with any norm-one archimedean part allowed. [Lean source · Check the tame-level conditions for finite part $1$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=35#L34)

### L41 exists_divStar

Take $u\in G$ with finite part $u_f$. The identity $u_f\overline{u_f}=1$ means that the quadratic norm to the CM fixed field is $1$. Hilbert 90 for finite ideles gives a finite idele $y$ with $u_f\bar y=y$, or $u_f=y/\bar y$. View $y$ as a full idele with archimedean part $1$. Then $u/(y/\bar y)$ has finite part $1$. [Hilbert 90 for finite ideles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l166-hilbert90_finite_idele) · [Lean source · Apply Hilbert 90 to the norm-one finite part](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=44#L39)

### L48 reduceU1

For $u\in K_\varnothing$, the finite parts of it and its inverse are integral. Reducing their product $1$ at $w$ gives inverse residue classes. Hence $u_w\bmod w$ takes values in $\kappa(w)^\times$ and respects multiplication, giving the reduction homomorphism $K_\varnothing\to\kappa(w)^\times$. [Lean source · Restrict the reduction ring map to units](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=49#L46)

## Finiteness of the class group

### L52 finite_u1_classGroup

Define $F:\mathbb A_{E,f}^\times\to G$ by extending a finite idele $y$ with archimedean component $1$ and taking $y/\bar y$. Put $H=F^{-1}(R K_S)$. Since $K_S$ is open, $R K_S$ is open as a union of translates of $K_S$. Continuity of $F$ makes $H$ an open subgroup. [Lean source · Construct the open preimage in the finite idele group](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=55#L51)

For $z\in E^\times$, the image under $F$ of the principal finite idele $z_f$ has finite component $(z/\bar z)_f$, the same as that of the rational point $z/\bar z\in R$. Their quotient has finite part $1$ and belongs to $K_S$. Therefore $F(z_f)\in R K_S$, so $H$ contains the principal finite ideles. The open-subgroup index theorem gives $[\mathbb A_{E,f}^\times:H]<\infty$. [An open subgroup containing the totally positive principal ideles has finite index](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l74-finiteindex_idele_subgroup_of_isopen) · [Lean source · Show that the preimage contains the principal ideles](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=57#L53)

By finite Hilbert 90, for any $u\in G$ there is a $y$ such that $u/F(y)$ has finite part $1$. Hence $u/F(y)\in K_S$. It follows that $\mathbb A_{E,f}^\times/H\to G/(R K_S)$ is surjective. The source quotient is finite, so the target class group is finite. [Choose $F(y)$ with the same finite component](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean#l41-exists_divstar) · [Lean source · Map the finite quotient onto the tame-level class group](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=59#L58)

[Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=59#L52)

## Rational points of the norm-one torus

### L17 rationalU1

Pull the diagonal image $\operatorname{im}(E\to\mathbb A_E)$ back to the norm-one adelic group. It contains the identity and is closed under multiplication. The inverse of a norm-one element is its conjugate, and the diagonal embedding commutes with conjugation. Hence it is closed under inverses as well. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=18#L17)
