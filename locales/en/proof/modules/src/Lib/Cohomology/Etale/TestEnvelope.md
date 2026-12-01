# Closure under equations and functorial envelopes for test rings

### L15 Envelope.IsSolution

Specify the solutions according to the equation number. Number $0$ requires $x^2=x$, $a_0\mid xa_1$, and $a_1\mid(1-x)a_0$. Number $1$ requires $a_0^j\mid a_{j+1}-x$ for every $j$. Number $m+2$ requires $\sum_{j<m}a_jx^j=0$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=17#L15)

### L21 Envelope.SolutionName

A formal name consists of an equation number and, for each coefficient, a finite number of variables, a polynomial over $B$ in those variables, and a previously constructed name for each variable. This is an inductive type, so the names can be evaluated recursively on their constituent names. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=22#L21)

### L26 Envelope.IsSolutionClosed

Require $g$ to be injective. For every equation number and every sequence of coefficients in $W$, if the equation with the mapped coefficients has a solution in $V$, require one in $g(W)$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=27#L26)

### L34 Envelope.exists_isSolutionClosed

Assign a value to each formal name by recursion. Once its constituent names have values, evaluate the coefficient polynomials along $\phi$ and choose a solution of the resulting equation if one exists. Otherwise choose an arbitrary value. Evaluate polynomials in all name variables at these values, obtaining $g$ extending $\phi$. The induced map from the quotient by its kernel into $V$ is injective.

For coefficients in the kernel quotient, choose a polynomial representative of each coefficient. Each representative uses finitely many name variables, so write it as a polynomial in those finitely many variables. Assemble these polynomials and constituent names into a new name for the equation. If the equation is solvable in $V$, the variable for the new name evaluates by definition to a solution. The class of the variable in the kernel quotient supplies the required witness. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=39#L34)

### L41 Envelope.IsSolutionClosed.map_dvd_iff

For the forward implication express $g(x)\mid g(y)$ as solvability of $g(x)z-g(y)=0$. This is the linear equation with coefficients $(-y,x)$ and number $4$. Closure supplies a solution of the form $g(w)$. Injectivity gives $xw=y$. The converse follows by applying $g$ to a divisibility witness. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=43#L41)

### L47 Envelope.IsSolutionClosed.isTest

If $V$ is the zero ring, injectivity makes $W$ the zero ring and the three test-ring conditions hold directly. Otherwise a monic polynomial of positive degree remains monic of the same degree upon mapping to $V$ and has a root in that test ring. Write $m$ for the number of coefficients including the leading coefficient and use equation number $m+2$. Closure gives a root coming from $W$, and injectivity pulls the equality back to $W$. Comparability in $V$ provides a solution of equation number $0$, and closure supplies one from $W$. Injectivity pulls back idempotence and L41 pulls back the two divisibilities. Finally reducedness passes along the injection from $V$ to $W$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=51#L47)

### L56 Envelope.exists_functorial_test

Given a family of rings $R_o$, take all candidate quotients $Q=R_o[\text{formal names}]/I$ that are test rings. For a ring $S$, let $E(S)$ be the product of these $Q$ indexed by all pairs $(Q,S\to Q)$. Let $\theta_S$ be the product of the corresponding coordinate maps. For $f:S\to S'$, select coordinates along $(Q,S'\to Q)\mapsto(Q,S\xrightarrow{f}S'\to Q)$ to define $E(f)$. Identity and composition hold coordinatewise, which also gives naturality of $\theta$. Closure of test rings under products gives that $E(S)$ is a test ring. [Products of test rings](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l38-istestpi)

For a given map $\phi:R_o\to A$ into a test ring, L34 supplies an extension and its solution-closed quotient by the kernel. By L47 this quotient is a test ring. It therefore occurs as a coordinate of $E(R_o)$ together with the map from $R_o$ to the quotient. Project to that coordinate and then embed the quotient into $A$. The resulting map $\psi$ composed with $\theta_{R_o}$ is $\phi$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=62#L56)
