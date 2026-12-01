# An upper bound on the tangent dimension of first-order PEL deformations

### L19 Typeclass instance L19

Multiplication in the codomain $C$ makes $\operatorname{Hom}_k(M,C)$ a $C$-module. Use the commutative ring structure of the trivial square-zero extension, with $(a,f)(b,g)=(ab,ag+bf)$. Commutativity and associativity follow from the commutative ring axioms for $C$ and the module axioms. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source#L19)

### L21 Typeclass instance L21

By isUnit_iff_isUnit_fst, the nonunits of the square-zero extension are precisely the elements with first coordinate zero, since $k$ is a field. They are closed under addition, so IsLocalRing.of_nonunits_add applies. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=22#L21)

### L31 sqZeroMap

Send $(a,f)$ to $(\phi(a),\phi\circ f)$. This preserves zero, one and addition coordinatewise. The second coordinate of a product is $ag+bf$, whose image under $\phi$ is $\phi(a)(\phi\circ g)+\phi(b)(\phi\circ f)$. Thus multiplication is preserved as well. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=32#L31)

### L35 toSqZeroSpec

Take the spectrum map of the first projection $C\oplus\operatorname{Hom}_k(M,C)\to C$. It is compatible with the structure maps because extending $k\oplus M^\ast$ to $C\oplus\operatorname{Hom}_k(M,C)$ and then taking the first projection is the same as projecting to $k$ and then extending to $C$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=36#L35)

### L38 exists_point_lift

Using exists_isEtaleChart, take an étale coordinate chart on the smooth group scheme of $x$ around the image of the closed point under $y$. Because $C$ is local, the whole image of $\operatorname{Spec}C$ lies in this chart. Lift the coordinates along the first-summand inclusion $C\to C\oplus\operatorname{Hom}_k(M,C)$. The first projection recovers the original coordinates. The square-zero lifting property of the étale chart gives a point $Z$ whose reduction is $y$ under the base-change identification. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=42#L38)

### L46 sqZeroSpecMap

Take the spectrum of sqZeroMap $\phi$. This is a map over $\operatorname{Spec}(k\oplus M^\ast)$ because the composite of two sqZeroMap maps is the sqZeroMap of the composite algebra map. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=47#L46)

### L49 sqZeroSpecMap_point_lift

The map on the square-zero extensions commutes with the first projections, since both composites send $(a,f)$ to $\phi(a)$. Taking spectra in this square and using the base-change point identification pointEquiv gives the lifting identity from the reduction of $Z$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=52#L49)

### L54 isInfinitesimal_of_comp_eq_zero

Restrict $Z$ along the spectrum map of the first projection. By eq_zero_iff_factors_zero_section, the assumed zero composite means that the restricted point factors through the zero section, which is the condition IsInfinitesimal. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=56#L54)

### L60 tangent_bound

Let $\mathfrak p=\ker x_0.\mathrm{baseHom}$. Good reduction supplies $0\ne c\in\mathfrak p$ and $t\equiv1\bmod\mathfrak p$ with $t\mathfrak p\subseteq(c)$. It also supplies $b\in\mathbb Z$ such that $\beta-b\in\mathfrak p$ and $\beta-b$ is coprime to $a=\bar\beta-b$. The level condition is $\mathfrak N+\mathfrak p(\operatorname{char}k,a)=\mathcal O_E$. Take the logarithm $\omega$ of infinitesimal points. It is additive, commutes with base change, vanishes under reduction, and carries the action of $u\in\mathcal O_E$ to scalar multiplication by $x_0.\mathrm{baseHom}(u)$. Moreover $\omega(W)=0$ implies $aW=0$. [Logarithm of infinitesimal points](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l274-thetaobjectexists_tangent_log)

For a $\mathfrak p$-torsion point $y$ over a local $k$-algebra $C$, take a lift $Y_y$. The point $cY_y$ is infinitesimal. The difference between any two lifts is infinitesimal, and after multiplication by $c$ its logarithm vanishes because $c$ maps to zero in $k$. Thus $F_C(y)=\operatorname{snd}\omega(cY_y)\in\operatorname{Hom}_k(M,C)$ is independent of the lift. Use $Y_y+Y_z$ and $uY_y$ as lifts of the sum and scalar action to prove linearity. Use sqZeroSpecMap_point_lift and naturality of the logarithm to prove naturality in $C$. For a tangent point over $k[\varepsilon]$ reducing to zero, subtract from its lift the constant part obtained by reduction followed by inclusion. This difference still lifts the original tangent point and vanishes under the further square-zero reduction induced by $k[\varepsilon]\to k$. Its logarithm after multiplication by $c$ therefore vanishes. By the dimension lemma, with the given full level structure and special fibre, it suffices to show that these $F_C(y)$ over finite local algebras separate $M$. [Dimension bound from a family of torsion points](/proof/notes?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean#l34-finrank_le_of_placetorsion)

Suppose $l\in M$ is annihilated by every one of the linear forms. Pull $x$ back along $(u,\lambda)\mapsto u+\varepsilon\lambda(l)$ to obtain $z$, and let $z_0$ be the constant deformation of $x_0$. Both reduce to $x_0$. Using AgreeModEps.ringChar_smul_and_smul_eq_zero and Drinfeld lifting, lift multiplication by $ac$ to a group-scheme map $G$ from $z_0$ to $z$. To show it kills the kernel of multiplication by $c$, take a point $y$ of that kernel over a finite local $k[\varepsilon]$-algebra. By base change from $z_0$, view it as a point $v$ of $x_0$ with $cv=0$. Use L38 to choose a lift $Y_v$ of $v$, and pull it back along evaluation over the algebra to obtain a point $y'$ of $z$. Evaluation and the first projection agree modulo $\varepsilon$, so $y'$ and $y$ have the same reduction. Drinfeld lifting yields $G(y)=ac y'$. Since $t\mathfrak p\subseteq(c)$, the point $tv$ is $\mathfrak p$-torsion. Use $tY_v$ as its lift and $t\equiv1\bmod\mathfrak p$ to get $\operatorname{snd}\omega(cY_v)(l)=F_C(tv)(l)=0$. The first component is also zero, so naturality makes the logarithm of $cy'$ vanish, and $ac y'=0$. The lemma on factorization through an isogeny factors $G$ through multiplication by $c$ and gives $f:z_0\to z$ reducing to multiplication by $a$. [Drinfeld lifting](/proof/notes?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean#l171-drinfeld_lift) · [Factoring a lift through an isogeny](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean#l192-exists_lift_of_kills_ker)

The coprimality relation implies $a\ne0$ by evaluation in $k$. For the points tested by exists_lift_of_kills_ker, assume $f(y)=0$ and $a^2y=0$. Then $(\beta-b)ay$ is killed by the characteristic. The adjoint formula and isLinear_and_pairing_eq_of_reduction express its pairing with any point in terms of a pairing with $f(y)$, so that pairing vanishes. Rigidity gives $(\beta-b)ay=0$, and the Bézout identity gives $ay=0$. Thus $a\,\mathrm{id}$ factors through $f$, yielding a map $z\to z_0$ reducing to the identity. Factoring the identity once more yields $\nu:z_0\to z$ also reducing to the identity. It respects the linear structure and pairing. The difference of level points $z_0.\mathrm{levelPoints}(i)\,\nu-z.\mathrm{levelPoints}(i)$ is killed by $\mathfrak N$. It reduces to zero, so AgreeModEps also gives annihilation by $\mathfrak p(\operatorname{char}k,a)$. The level condition forces the difference to vanish. The base-ring structures agree, so rigidity via hr.eq_of_hom gives $z=z_0$. By the hypothesis detecting constant deformations we obtain $l=0$. The dimension lemma now gives $\operatorname{finrank}_k M\le |D.\mathrm{Index}|-1$. [Lean source](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=128#L60)
