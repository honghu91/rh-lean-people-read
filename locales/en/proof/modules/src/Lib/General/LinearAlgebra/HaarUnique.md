# Determinant formulas for complex Gaussian integrals and Haar measure

Write $x^*$ for conjugate transpose. The complex vector space $\mathbb C^\iota$ has finitely many coordinates. The Lebesgue measure $\mu_\iota$ is normalized to give the standard Gaussian integral value $1$. The complex Gaussian formula with a linear term is used in constructing the Fock vacuum and Weil multiplier. [Vacuum reproducing identity](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l54-isvacuum_realvac) · [Weil cocycle](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean#l29-realaction)

### L18 Matrix.IsAccretive

A matrix $A$ is accretive if $A+A^*$ is positive definite. Equivalently, $\Re(v^*Av)>0$ for each nonzero vector $v$. [Lean source · Defining accretivity by a positive definite Hermitian part](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=18#L17)

### L21 Matrix.PosDef.isAccretive

If $A$ is positive definite, then $A=A^*$, so $A+A^*=2A$ is positive definite. [Lean source · Adding a positive definite matrix to its adjoint](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=21#L20)

### L23 Matrix.IsAccretive.det_ne_zero

Apply Ostrowski–Taussky with $\Theta=A$ and $H=A+A^*$. The hypothesis gives $\det H>0$, and $\Theta+\Theta^*-H=0$ is positive semidefinite. Thus $0<\det H\le 2^{|\iota|}|\det A|$, so $\det A\ne0$. [Ostrowski–Taussky inequality](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean source · Using the positive definite part to rule out a zero determinant](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=24#L23)

### L27 realMeasure

Define $\mu_\iota=\pi^{-|\iota|}\operatorname{vol}_{\mathbb C^\iota}$, multiplying the Lebesgue measure in each complex coordinate by $\pi^{-1}$. [Lean source · Defining the normalized measure](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=28#L26)

### L30 Haar property of the normalized measure

Lebesgue measure is additive Haar measure, and $\pi^{-|\iota|}>0$. Multiplication by a positive finite scalar preserves the additive Haar property. [Lean source · Preservation of Haar measure under rescaling](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=30#L30)

### L32 map_mulVec_haar

Let $u$ be an invertible complex matrix. Restrict scalars to $\mathbb R$. The real determinant is the field norm $|\det_{\mathbb C}u|^2$ of the complex determinant. Real linear change of variables gives $u_*\mu=|\det u|^{-2}\mu$ for any additive Haar measure $\mu$. [Lean source · Computing the Haar pushforward from the determinant after restriction of scalars](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=34#L32)

### L38 lintegral_eq_det_mul

Apply the measure identity of L32 to the lower integral of a nonnegative function $g$. It gives $\int g(uy)\,d\mu(y)=|\det u|^{-2}\int g(y)\,d\mu(y)$. Since $\det u\ne0$, multiply by the reciprocal positive finite constant to get

$$
\int g(y)\,d\mu(y)=|\det u|^2\int g(uy)\,d\mu(y).
$$

[Lean source · Changing variables in the nonnegative integral via the pushforward](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=41#L36)

### L43 star_dot_self_eq_sum

The individual dot-product terms are $\bar x_i x_i=|x_i|^2$. Hence $x^*x=\sum_i|x_i|^2$, regarding the real sum as a complex number. [Lean source · Expanding the conjugate dot product into squared moduli](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=43#L43)

### L45 star_dot_self_eq_norm_sq

The Euclidean norm $\|x\|_2$ is the square root of $\sum_i|x_i|^2$. L43 gives $x^*x=\|x\|_2^2$. [Lean source · Identifying the dot product with the squared Euclidean norm](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=46#L45)

### L48 norm_sq_le_re_star_dot

Each squared modulus is nonnegative and is bounded by their sum. Taking the maximum gives $\|x\|_\infty^2\le\|x\|_2^2=\Re(x^*x)$. [Lean source · Bounding the maximum norm by the Euclidean norm](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=49#L48)

### L54 integral_gauss

Assume $A+A^*$ is positive definite. For arbitrary $a\in\mathbb C^\iota$, the claimed identity is

$$
\int_{\mathbb C^\iota}e^{-x^*A(x-a)}\,d\mu_\iota(x)=(\det A)^{-1}.
$$

Choose invertible $B$ with $A+A^*=B^*B$. Then $(B^{-1})^* A B^{-1}=\tfrac12 I+iK$ for a Hermitian matrix $K$. Diagonalize $K$ by a unitary matrix and absorb the unitary change of basis into $B$. This gives $A=P^*\operatorname{diag}(d_i)P$ with $\Re d_i=1/2>0$ for each index. Substitute $z=Px$ and $b=Pa$. By L32, the integral is $|\det P|^{-2}$ times the product of the one-coordinate integrals. [Lean source · Factoring the positive part and diagonalizing the Hermitian imaginary part](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=63#L54)

The exponent in one coordinate is $-d|z|^2+d\bar z b$. Set $z=r+it$ to separate it into real-variable exponents $-dr^2+db\,r$ and $-dt^2-i db\,t$. Since $\Re d>0$, both real integrals converge absolutely. The one-dimensional complex Gaussian formula with a linear term gives extra exponents $(db)^2/(4d)$ and $(-i db)^2/(4d)$, whose sum is zero. Each integral has factor $\sqrt\pi/\sqrt d$, using the branch on the right half-plane that is positive on the positive real axis. Their product is $\pi/d$. Multiplying by the normalization $\pi^{-1}$ gives $1/d$.

The full integral is therefore $|\det P|^{-2}\prod_i d_i^{-1}$. Use $\det A=|\det P|^2\prod_i d_i$ to get the result. [Lean source · Multiplying the coordinate Gaussian integrals and taking the change-of-variables factor](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=69#L63)

[Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=69#L54)

### L71 norm_det_le_norm_det_of_posSemidef

Suppose $P$ and $Q-P$ are positive semidefinite. Apply Ostrowski–Taussky with $\Theta=Q$ and $H=2P$, since $Q+Q^*-2P=(Q-P)+(Q-P)^*$ is positive semidefinite. The result is $2^{|\iota|}|\det P|\le2^{|\iota|}|\det Q|$. Cancel the common factor. [Determinant inequality](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean source · Applying Ostrowski–Taussky to twice the smaller matrix](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=73#L71)

### L78 norm_det_sq_le_of_posSemidef

Assume the block matrix $\begin{pmatrix}P&A\\ A^*&Q\end{pmatrix}$ is positive semidefinite. If $Q$ is singular, take a nonzero $v\in\ker Q$. The quadratic form of the block matrix on $(0,v)$ is zero. A vector of zero quadratic form for a positive semidefinite matrix lies in its kernel, so $Av=0$ and $\det A=0$.

If $Q$ is invertible, it is positive definite. The Schur complement gives $P-AQ^{-1}A^*\ge0$. Also $AQ^{-1}A^*$ is positive semidefinite, so L71 gives $|\det(AQ^{-1}A^*)|\le|\det P|$. The left side is $|\det A|^2/|\det Q|$, giving $|\det A|^2\le|\det P||\det Q|$. [Lean source · Treating the singular case and taking determinants via the Schur complement](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=88#L75)

### L93 posSemidef_bessel

The bound $\|E\|_{\rm op}\le1$ implies $\|E^*v\|_2\le\|v\|_2$. Thus $v^*(I-EE^*)v=\|v\|_2^2-\|E^*v\|_2^2\ge0$. Substitute $v=X^*w$ to see that $X(I-EE^*)X^*$ is positive semidefinite. [Lean source · Deducing the matrix Bessel inequality from the contraction bound](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=96#L91)

### L100 measurePreserving_sigma

Let the bijection $e$ identify the disjoint union $\bigsqcup_i n_i$ of a finite family of index sets with $Y$. Relabel by $e$ and group the $(i,j)$ coordinates by the outer index $i$. For finite coordinate rectangles the pushforward is the product of the same coordinate measures. Uniqueness of the finite product measure gives measure preservation. [Lean source · Regrouping and relabeling finite product measures](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=103#L98)

### L105 measurePreserving_curry

Take the constant index family $n_i=Y$ and identify its disjoint union with $\iota\times Y$. The regrouping of L100 is $x(i,j)\mapsto(i\mapsto(j\mapsto x(i,j)))$, so this map preserves the product measure. [Lean source · Grouping product coordinates using the constant index family](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=106#L105)

### L108 measurePreserving_flip

In L100 choose the index bijection sending $(j,i)$ to $(i,j)$. It follows that swapping the two index orders preserves the product measure. [Lean source · Applying measure preservation to the exchanged indices](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=109#L108)

### L113 addHaar_eq_of_integral_eq_one

Let $\mu,\nu$ be Haar measures on a second-countable locally compact additive group and let a real function $f$ have integral $1$ for both. Uniqueness of Haar measure gives $\mu=c\nu$ for some finite $c>0$. Integration of $f$ yields $1=c\cdot1$, so $c=1$ and $\mu=\nu$. [Lean source · Using the common integral to fix the Haar scalar](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=116#L111)
