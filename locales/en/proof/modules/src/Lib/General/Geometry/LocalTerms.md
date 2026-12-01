# Functors of points, local terms, and tangent polynomials

### L17 moduleCoeff

Use the forgetful functor to view the module values of $F$ as abelian groups, then apply `liftCoeff` to move to the universe used for cohomology. Arrows are induced by the underlying additive homomorphisms of $F$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L17)

### L19 The scalar action on the coefficient functor

The scalar action on modules gives a ring homomorphism $k\to\operatorname{End}(F)$ by multiplying the value of $F$ at every object by the scalar. Linearity makes this a natural endomorphism. Whiskering with the forgetful and universe-lifting functors gives a ring homomorphism to the endomorphisms of the coefficient functor. The composite defines the scalar action. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=20#L19)

### L23 CommAlg

Take the category of commutative $k$-algebras with the base ring and the underlying types in the specified small universe. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L23)

### L27 CommAlg.homOfRingHom

A ring homomorphism $f:A\to T$ with $f\circ(k\to A)=(k\to T)$ is a $k$-algebra homomorphism. Package $f$ with this equation to obtain a morphism in the category. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L27)

### L33 restrictAlg

For a $k'$-algebra $A$, restrict scalars along $k\to k'$ so that $k$ acts on $A$ through $k'$. Each arrow preserves the $k'$ structure map and hence the composite $k$ structure map. The same underlying maps preserve identities and composition. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=34#L33)

### L38 specAlg

View the $k$-algebra $A$ as an $R$-algebra by restriction along $R\to k$, then take $\operatorname{Spec}A$. Its structure map is induced by $R\to k\to A$. Taking spectra reverses ring homomorphisms, so this is a functor into the opposite of the category of schemes over $\operatorname{Spec}R$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=39#L38)

### L43 algPoints

Apply the universe-lifted Yoneda functor to schemes over $\operatorname{Spec}R$ and restrict its test objects along `specAlg` to spectra of $k$-algebras. The value at $A$ is the set of morphisms from $\operatorname{Spec}A$ to the chosen scheme commuting with the structure maps to $\operatorname{Spec}R$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L43)

### L47 algPointsOf

Apply `algPoints` to the specified scheme $X$ to get $A\mapsto\operatorname{Hom}_{/\operatorname{Spec}R}(\operatorname{Spec}A,X)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L47)

### L51 eq_C_of_toLaurent_eq

Apply `trunc`, the nonnegative-degree truncation of Laurent polynomials, to $P(T)=Q(T^{-1})$. The left side gives $P$. Expanding the finite sum for $Q$ on the right leaves just the constant term $c=Q(0)$, so $P=C(c)$. Substitute this and apply Laurent inversion $T\mapsto T^{-1}$ to obtain that the Laurent image of $Q$ is the same constant. The embedding into Laurent polynomials is injective, so $Q=C(c)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=53#L51)

### L58 fst_surjective_and_kerIdeal_sq

The projection $(a,m)\mapsto a$ is surjective because it has the section $a\mapsto(a,0)$. Each kernel element has the form $(0,m)$, and multiplication in the square-zero extension makes the product of any two such elements zero. Thus the square of the kernel ideal is zero. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=59#L58)

### L63 SqZeroExt.fst

Package the first projection of the trivial square-zero extension as a $k$-algebra homomorphism sending each $(a,m)$ to $a$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L63)

### L67 PointsIn

Evaluate `algPointsOf` at $A$ to get the $A$-valued points of $W$ or $X$. These are morphisms from $\operatorname{Spec}A$ to the specified scheme over $\operatorname{Spec}R$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L67)

### L71 PointsIn.map

For $\phi:A\to B$, precompose an $A$-point with $\operatorname{Spec}\phi:\operatorname{Spec}B\to\operatorname{Spec}A$ to get a $B$-point. This is the map of the point functor on $\phi$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=72#L71)

### L77 IsTangentPoly

Choose a finitely generated $k$-module $T$, a point $v$ in $W(k\oplus T^\vee)$ over $y$, and $A\in\operatorname{End}_k(T)$. For each $x\in T$, evaluating $T^\vee$ at $x$ induces a map of square-zero extensions and thus a point $f(x)$ of $W(k[\varepsilon])$. Require rank $d$ for $T$, injectivity of $x\mapsto c(f(x))$, and $u(f(x))=c(f(Ax))$ for every $x$. Finally require $P(t)=P(0)\det(1-tA)$ for each $t\in k$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=80#L77)

### L85 IsNullFamily

For each $c$, label each coincidence by the pair $(i,y)$ where $i\in\operatorname{supp}(a)$ and $y$ is a $k$-point with $c(y)=u_i(y)$. For every assignment of a $d$-dimensional tangent polynomial $P_{i,y}$ to each coincidence with $P_{i,y}(1)\ne0$ throughout, the condition requires finitely many coincidences and the equality
$$
\sum_{(i,y)} a_i\,\frac{[t^h]P_{i,y}(t)}{P_{i,y}(1)}=0 .
$$

[Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=88#L85)

### L92 CongruenceRelation

Take any field $k$ of characteristic $p$ and any $k$-point $x$ whose structure map kills every element of $\mathfrak p$. For each such $x$, consider the points $u_i\circ x\circ\operatorname{Spec}(\operatorname{Frob}_p^{a_i})$. The condition is that their formal sum with weights $m_i$ cancels, as specified by `Cancels`. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=94#L92)

### L99 IsGaloisCovering

Given an action of a finite group $\Delta$ by endomorphisms of $W$, require each endomorphism to lie over $c$, so composing with $c$ gives $c$. Require $c$ to be surjective on underlying spaces. For every field of characteristic zero, two points valued in that field with the same image in $Z$ must be related by a unique element of $\Delta$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=103#L99)
