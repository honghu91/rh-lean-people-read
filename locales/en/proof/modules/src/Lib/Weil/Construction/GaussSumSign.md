# Determine the sign of a Gauss sum using four-element orbits

### L11 eq_one_of_orbits

Let $X$ be a finite abelian group in which $2x=0$ has only the zero solution. Suppose $f^2(x)=-x$, the root-of-unity-valued function $F:X\to\mathbb C$ is invariant under $f$, and $F(0)=1$. Set $S=\sum_{x\in X}F(x)$ and assume $S$ is real. Let $r\equiv1\pmod4$ be an integer and take nonnegative integer exponents. If $|c|=1$ and $c r^a=S r^b$, then $c=1$. [Lean source · Hypotheses and conclusion of the orbit lemma](/?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean&view=source&end=14#L8)

From $f^2=-1$ we get $f^4=1$. An orbit of size less than $4$ has size one or two, so every point in it is fixed by $f^2$. Hence $x=-x$, which forces the point to be zero. Zero forms a singleton orbit and every other orbit has the form $\{x,f(x),-x,-f(x)\}$. Since $F$ is constant on the orbits, the sum is as follows.

$$
S=1+4A,\qquad
A=\sum_{\text{nonzero orbit }O}F(x_O).
$$

Every root of unity is an algebraic integer, so $A$ is an algebraic integer. Since $r$ is nonzero and $S$ is real, the assumed equality makes $c$ real. If $c=-1$, substituting into that equality gives the following relation.

$$
r^b A=-\frac{r^a+r^b}{4}.
$$

The left-hand side is an algebraic integer and the right-hand side is rational, so the right-hand side must be an integer. But $r^a+r^b\equiv2\pmod4$, a contradiction. Together with $|c|=1$, this leaves $c=1$. [Lean source · Group by orbits and rule out the negative sign by integrality](/?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean&view=source&end=24#L15)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean&view=source&end=24#L11)
