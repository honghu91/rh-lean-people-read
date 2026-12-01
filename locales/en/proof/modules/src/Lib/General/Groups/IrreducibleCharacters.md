# Recognizing finite-group characters and averaging in the group algebra

### L20 irreducible_criteria_of_isClassFunction

Let $f$ be a class function on the finite group $G$. The complex group algebra is a finite product of matrix algebras, with the blocks affording irreducible complex representations. Choose their dual characters $\chi_j$. For a class function $I$, the central element $\sum_g I(g)g$ acts by a scalar matrix on each block. Compare the trace of its product with $y^{-1}$ to the trace obtained from the sum. With the normalized character pairing, this gives [The normalized pairing of class functions](/proof/notes?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean#l78-classinner)

$$
\chi_j(1)\langle\chi_j,I(\,\cdot\,y)\rangle
=\langle\chi_j,I\rangle\,\chi_j(y).
$$

The trace of left multiplication in the regular representation equals the identity coefficient times $|G|$. Computing the same trace block by block gives the expansion $f=\sum_j\langle\chi_j,f\rangle\chi_j$. [Lean source · matrix blocks and character expansion](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=40#L25)

**Irreducibility.** Suppose a class function $I$ has $\langle I,f\rangle\ne0$. Assume that any character pairing nontrivially with this function and satisfying the displayed translation identity for every $y$ has integral pairing with the given class function. Expanding the nonzero pairing yields an index $j$ with both $\langle\chi_j,I\rangle\ne0$ and $\langle\chi_j,f\rangle\ne0$. The matrix-block identity puts this character in the range of the integrality assumption, so $\langle\chi_j,f\rangle$ is a nonzero integer. By orthonormality of the irreducible characters, $\langle f,f\rangle=1$ is the sum of the squared magnitudes of the coefficients. The integer must be $1$ or $-1$ and all other coefficients are zero. The hypothesis $\Re f(1)\ge0$ excludes $-1$, since every irreducible character has positive degree. Hence $f=\chi_j$. [Lean source · irreducibility criterion](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=51#L45)

**Coefficient condition and group algebra decomposition.** Suppose every character's pairing with $f$ belongs to the image of the coefficient semiring $Z$ in the complex numbers. All coefficients in the expansion are then in the image of $Z$, so $f$ is a $Z$-linear combination of characters. Set $F=\sum_g f(g)g$ and let its scalar on block $j$ be $a_j$. Suppose $x$ acts by zero on every finite-dimensional representation on which $F$ acts by zero. If $a_j=0$, applying this assumption to the representation of that block gives $x_j=0$. If $a_j\ne0$, set $u_j=a_j^{-1}I$. On the blocks with scalar zero set $u_j=0$. On every block $x_j=u_jF_jx_j$, so the semisimple decomposition gives $x=uFx$. [Lean source · coefficients and group algebra decomposition](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=44#L41)

[Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=51#L20)

### L56 IsChar.groupAlgElem_eq_zero

Let $\chi$ be the character of a finite-dimensional complex representation $\tau$ of $H$ and let $i:G\to H$ be a group homomorphism. For the finite-dimensional complex representation $\rho$ of $G$, form the average

$$
P=\frac1{|G|}\sum_{g\in G}\tau(i(g))\otimes\rho(g)
$$

This average projects onto the invariant subspace of the tensor representation. Its trace is the average of $\chi(i(g))\operatorname{tr}\rho(g)$ and vanishes by hypothesis. The trace of a projection equals its rank, so $P=0$. For any $s\in H$, compose the first tensor factor on the right with $\tau(s)$ and take its partial trace. Applying this linear operation to the identity term by term and multiplying by $|G|$ gives $\sum_g\chi(i(g)s)\rho(g)=0$. [Lean source · tensor average and partial trace](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=61#L53)

### L63 IsChar.groupAlgElem_eq_zero_iff

If $\sum_g\overline{\chi(g)}\rho(g)=0$, take traces and divide by the group order to get $\langle\chi,\operatorname{char}\rho\rangle=0$. Conversely, the complex conjugate of a character is the character of the dual representation. Apply L56 with $H=G$, $i$ the identity, and $s=1$. The vanishing pairing is precisely the hypothesis, and the conclusion is the vanishing weighted sum. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=65#L63)
