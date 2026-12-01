# Adelic reduction of rational bases and finiteness of Gram data

Let $E$ be a CM field and $d$ the number of its infinite places. Write $2_\infty$ for the idele equal to $2$ at infinity and $1$ at finite places, and put $D_x=\operatorname{diag}(2_\infty^{x_i})$. [Diagonal scaling and its determinant](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l135-dyadicdiag)

### L16 exists_eq_zero_of_zpow_mul_mem

Given a compact set $B$ of adeles, let $\mathcal C$ be the product of the closed unit box at infinity and the integral finite adeles. The rational lattice is discrete, so only finitely many rational elements lie in the compact set $\mathcal C B$. Call this finite set $F$. Choose a positive integer $N$ outside the finite set of ratios $a_1/a_2$ with $a_1,a_2\in F$ and $a_2\ne0$. For this $N$, take an integer $c$ such that $e<c$ implies $N2^e\le1$ and $2^e\le1$. If $2_\infty^{-e}a\in B$, then both $a$ and $Na$ lie in $\mathcal C B$, because $2_\infty^e$ and $N2_\infty^e$ lie in $\mathcal C$. If $a\ne0$, this gives the excluded ratio $(Na)/a=N$, so $a=0$. [Finiteness of rational lattice points in a compact set](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l119-iscovolonelatticefinite_preimage) · [Lean source · Choose an integer outside the finite set of ratios](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=24#L14)

### L28 isCompact_setOf_le_ideleAbs_det

Let $M$ be a compact set of adelic matrices and $c>0$. Consider $A\in M\cap\operatorname{GL}_n(\mathbb A_E)$ with $|\det A|_{\mathbb A}\ge c$. Choose a positive integer $N$ such that $c\,|2_\infty^N|_{\mathbb A}$ exceeds the constant in the one-dimensional Minkowski lattice point lemma. For each $A$, choose a nonzero $\xi\in E$ such that $b=\xi/(2_\infty^N\det A)$ lies in the unit box. Thus $\xi$ lies in the fixed compact set $2_\infty^N(\det M)\mathcal C$, so it has finitely many possibilities.

Since $(\det A)^{-1}=2_\infty^N b/\xi$, the inverse determinants lie in a compact set. The adjugate is a polynomial in the entries of $A$, so $A^{-1}=(\det A)^{-1}\operatorname{adj}(A)$ also lies in a fixed compact set. Embed the general linear group as the closed space of pairs $(A,A^{-1})$. The conditions $A\in M$ and $|\det A|_{\mathbb A}\ge c$ are closed in this group. Hence the subset is closed in the product of the two compact sets and is compact. [Existence of a nonzero short lattice point](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l48-exists_ne_zero_inv_mulvec_mem) · [Lean source · Control the inverse matrices by finitely many rational scalars](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=39#L26)

### L43 exists_compact_gram_entry

Let $Y$ be a rational basis for $y$ with $B=y^{-1}YD_x^{-1}\in M$ and $y^*Jy\in K$. Substituting $Y=yBD_x$ gives

$$
D_x^{-*}(Y^*JY)D_x^{-1}=B^*(y^*Jy)B .
$$

The right side ranges over a compact family of matrices as the continuous image of $M\times K$. Entry $(i,j)$ on the left is the rational Gram entry multiplied by $2_\infty^{-(x_i+x_j)}$. The finite union of the entrywise images gives a single compact set for all $i,j$. [Lean source · Expand the scaled Gram entries](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=48#L43)

### L54 exists_isCompact_profileBases

Adelic Minkowski's second theorem supplies a rational basis $Y$ for $y$ and integer exponents $x_i$, with the columns of $B=y^{-1}YD_x^{-1}$ integral at finite places and in the closed unit box at infinity. It also gives $|\det y|_{\mathbb A}2^{2d\sum_i x_i}\le C$ for a constant $C\ge1$ independent of $y$. By the product formula for the rational determinant,

$$
|\det B|_{\mathbb A}=\frac1{|\det y|_{\mathbb A}2^{2d\sum_i x_i}}\ge C^{-1}.
$$

Apply the determinant compactness lemma on this page to the closed unit box of matrices. It gives a fixed compact set containing all these $B$. If $|\det y|_{\mathbb A}\ge1$, then $2^{2d\sum_i x_i}\le C$, so the integer logarithm gives a uniform upper bound on $\sum_i x_i$. [Adelic Minkowski's second theorem](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second) · [A determinant lower bound gives compactness](#l28-iscompact_setof_le_ideleabs_det) · [Lean source · Choose the uniform compact set and bound the sum of exponents](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=61#L50)

### L66 exists_finite_gram

Suppose $y^*Jy$ lies in a given compact set $K$. Choose a reduced basis $Y$ and profile $x$ with $B=y^{-1}YD_x^{-1}$ in the uniform compact set. The scaled Gram entries lie in a fixed compact set as well. Choose a threshold $b$ so that $x_i+x_j<b$ implies $(Y^*JY)_{ij}=0$. Set $d_i=0$ if $x_i<\lfloor b/2\rfloor$ and set $d_i=1$ otherwise. Hence the Gram entry between columns with $d_i,d_j\ne1$ vanishes, including when the two columns coincide. [Compactness for reduced bases](#l54-exists_iscompact_profilebases) · [A sufficiently small rational entry must vanish](#l16-exists_eq_zero_of_zpow_mul_mem) · [Lean source · Choose the columns with zero Gram entries](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=79#L71)

Write $\Delta=\operatorname{diag}(d_i)$, $W=(Y^*J)^{-1}$ and $Z=W\Delta$. Since $D_x$ is the identity at finite places, $(W^{-1}y)_f=(Y^*Jy)_f$ equals $(B^*y^*Jy)_f$, in a fixed compact set. Also

$$
y^{-1}Z=(B^*y^*Jy)^{-1}D_x^{-*}\Delta.
$$

Every nonzero diagonal entry of $D_x^{-*}\Delta$ has the form $2_\infty^{-x_i}$ with $x_i\ge\lfloor b/2\rfloor$, so this factor lies in a fixed compact box. The other factor comes by inversion and multiplication from two compact sets of invertible matrices. Thus $y^{-1}Z$ lies in a fixed compact set as well. Finally

$$
Z^*JZ=(y^{-1}Z)^*(y^*Jy)(y^{-1}Z)
$$

This is a rational matrix in a fixed compact set, so discreteness gives only finitely many possible values. Each diagonal entry of $\Delta$ has two choices, so $(\Delta,Z^*JZ)$ ranges over a finite set. [Lean source · Control the finite components and normalized $Z$, then count the rational Gram matrices](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=83#L74)

[Lean source](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=83#L66)
