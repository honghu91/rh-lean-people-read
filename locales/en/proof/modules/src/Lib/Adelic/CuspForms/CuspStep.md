# Bounding values by oscillation near a cusp

### L19 Reduction.radicalElem

For square matrices $J,T$ over a commutative ring with involution, define
$$
\mathcal R_J(T)=I+2(T-T^*-T^*JT)J .
$$
Here $*$ denotes conjugate transpose. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source#L19)

### L26 Reduction.radicalElem_spec

Let $J=J^*$ be invertible and write $L=a^*J$ and $B=bs$. The hypotheses give $La=Ly=0$ and $ye+2BL=I$. For matrices with $LZ=0$, set
$$
R(Z)=\mathcal R_J(Za^*)=I+2ZL-2aZ^*J-2a(Z^*JZ)L .
$$
Write $D_Z=R(Z)-I$. From $La=LZ=0$ we have $D_Za=LD_Z=0$, $D_Z^2=-4a(Z^*JZ)L$, and $D_Z^3=0$. Thus the inverse is $I-D_Z+D_Z^2$. Also
$$
D_Z^*J+JD_Z=-4Ja(Z^*JZ)L,\qquad
D_Z^*JD_Z=4Ja(Z^*JZ)L.
$$
Hence $R(Z)^*JR(Z)=J$. If $Lv=Lw=0$, then $D_Zv=-2aZ^*Jv$ and thus $w^*JD_Zv=0$. This and $R(Z)a=a$ give $(R(Z),1)\in\mathrm{dilationGroup}(a)$. For $X,Y$ with $LX=LY=0$ we have $D_XD_Y=-4aX^*JYL$. Expanding the product, its quadratic terms differ from those of $R(X+Y)$ by $2a(Y^*JX-X^*JY)L$, so
$$
R(X)R(Y)=R(X+Y-aX^*JY).
$$

Now express the given $u$ in this form. Set $D=u-I$. Fixing $a$ and preserving the form give $Da=0$, $D^*Ja=0$, and $LD=0$. The dilation group condition at $v=w=y$ gives $y^*JDy=0$. Multiply $JDy$ on the left by $I=e^*y^*+2JaB^*$ and cancel $J$ to obtain $Dy=2aB^*JDy$, hence $D^*JDy=0$. Multiplying $ye+2BL=I$ on the left by $D$ and by $D^*JD$ gives
$$
D=2DBL+2aB^*JD-4aB^*JDBL,\qquad D^*JD=2D^*JDBL.
$$
Take $c=e(D-aB^*Ju)b$ and put $P=B^*JuB$. From $LD=La=0$ we get $Z=ycs=DB-aP$, so $Z^*J=B^*D^*J-P^*L$ and $Z^*JZ=B^*D^*JDB$. Substitute into $R(Z)-I$ and use $D^*J+JD+D^*JD=0$ and $D^*JD=2D^*JDBL$ to obtain
$$
R(Z)-I=2DBL+2aB^*JD
   +2a(P^*-P+B^*D^*JDB)L.
$$
By $P^*-P=B^*(D^*J-JD)B$, the expression in parentheses equals $-2B^*JDB$. The preceding expression is therefore $D$, giving $u=R(ycs)$.

Take $d=-(y\,r(c)s)^*Jyc$ and put $X=(a\,r(d)-y\,r(c))s$ and $Y=ycs$. We have $LX=LY=0$ and $X^*JY=ds$. The preceding isometry and dilation group properties apply to $x=R(X)$. The multiplication law gives
$$
xu=R\bigl((y(c-r(c))-a(d-r(d)))s\bigr).
$$
These are the two required conclusions. [The two matrix conditions for the dilation group](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l58-dilationgroup) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=38#L26)

### L44 Reduction.IsIntBounded

An adelic matrix satisfies the bound $r$ if its finite entries are in $\widehat O_E$ and its operator norm at every archimedean place is at most $r$. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=45#L44)

### L47 Reduction.IsIntBounded.star

The ring of integral finite adeles is closed under conjugation, and transposition just reorders entries. At each archimedean place the adjoint preserves operator norm, so conjugate transpose preserves the whole bound. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=48#L47)

### L50 Reduction.IsIntBounded.nsmul

For a natural number $M$, repeated addition preserves integrality at the finite places. At each archimedean place the triangle inequality bounds the resulting norm by $Mr$. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=51#L50)

### L53 Reduction.IsIntBounded.mul_and_sub

Multiplication and subtraction preserve integrality of the finite matrices. At archimedean places use $\|ab\|\le\|a\|\|b\|$ and $\|a-b\|\le\|a\|+\|b\|$, giving the bounds $rt$ for the product and $r+t$ for the difference. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=55#L53)

### L62 cuspConst

Let $f$ be the number of archimedean places, $n$ the matrix rank, and $\operatorname{rd}(E)$ the root discriminant. Define
$$
\kappa=8fn\,\operatorname{rd}(E)+48n^6f^2N+1 .
$$

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=63#L62)

### L65 one_le_cuspConst

The root discriminant is nonnegative and $f,n,N$ are natural numbers. The first two terms in L62 are therefore nonnegative, giving $\kappa\ge1$. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=66#L65)

### L78 Space.IsForm.norm_le_of_firstMinimum_lt

Let $F$ be a form of principal congruence level $K(M)$ and of a type satisfying the cusp kernel condition. Let $N\ne0$ belong to the different ideal. Put $W=V.\mathrm{move}(g)$, $H=W.x$, $\kappa=\mathrm{cuspConst}(E,n,N)$, and $\alpha=\delta/(M\kappa^2)$. By $M\ge1$, $\kappa\ge1$, and $0<\delta\le1$, we have $0<\alpha\le1$ and $0<\alpha\kappa\le1$. The first minimum is strictly below $\alpha^n$, so the moved lattice has a nonzero vector $\xi$ of length below $\alpha^n$, in particular $n\ge1$. Minkowski's second theorem gives a lattice $E$-basis $Y_j$ with lengths bounded by $2^{x_j}$. Since $|\det H|_{\mathbb A}=1$ and $f\ge1$, the determinant bound yields $(\prod_j2^{x_j})^2\le\kappa^n$. [Criterion for the truncated first minimum](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l30-le_firstminimum_iff) · [Adelic Minkowski second theorem](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second)

Sort the lengths of $\xi$ and the $n$ basis vectors as $m_0,\ldots,m_n$, and let $i^\vee=n-i$. If all $m_i m_{i^\vee}\ge\alpha\kappa$, then $(\prod_i m_i)^2\ge(\alpha\kappa)^{n+1}$. The preceding bounds give instead
$$
(\textstyle\prod_i m_i)^2
 <\alpha^{2n}\kappa^n
 \le(\alpha\kappa)^{2n}
 \le(\alpha\kappa)^{n+1},
$$
This is a contradiction. Interchange the two indices in the pair if needed to choose $i$ with $m_i\le m_{i^\vee}$ and $m_i m_{i^\vee}<\alpha\kappa$.

For each $0\le k\le n$, put the $Y_j$ among the first $k+1$ sorted vectors in their corresponding columns of $X_k$, filling the remaining columns with the vector of index $k$ with indices starting at $0$. Each column is a nonzero lattice vector of length at most $m_k$. Among the first $k+1$ vectors only the extra vector $\xi$ can be outside the chosen basis, so $\operatorname{rank}X_k\ge k$. For $m_k\le m_{i^\vee}$, each pair of columns from $X_i$ and $X_k$ has product of lengths below $1$. The lattice pairing vanishing lemma gives $X_i^*W.JX_k=0$. In particular $X_i$ is isotropic and $\operatorname{im}X_{i^\vee}\subseteq\ker(X_i^*W.J)$. The rank lower bounds and invertibility of $W.J$ imply the left dimension is at least $n-i$ and the right dimension at most $n-i$. They are equal. The kernel-image lemma then gives rational matrices $e_0,b_0$ with
$$
X_{i^\vee}e_0+2M b_0 X_i^*W.J=I;
$$
Here divide the coefficient matrix supplied by the lemma by the nonzero scalar $2M$ to obtain $b_0$. [Vanishing of the pairing of short lattice vectors](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one) · [Decomposition from the kernel inclusion](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l29-exists_mul_add_mul_eq)

Write $A_k=H^{-1}X_k$ after embedding the rational matrices diagonally in the adeles. Set $a=A_i$, $y=A_{i^\vee}$, and $J=\mathrm{stdForm}$. The identity $H^*W.JH=J$ gives $a^*Ja=a^*Jy=0$. With $e=e_0H$ and $b=H^{-1}b_0$ it gives $ye+2Mba^*J=I$. Each $A_k$ is integral at the finite places. Each of its archimedean entries has modulus at most $m_k$, so expansion in $n^2$ matrix units bounds its operator norm by $n^2m_k$. The matrix $a$ is nonzero at every archimedean place since its original columns are nonzero, the embeddings of rational elements are injective, and the local matrix of $H$ is invertible.

For any $u$ in the dilation group with second component $1$, apply rational approximation entrywise with $N$ in the different ideal. Choose the entrywise map $r$ so that each $c-r(c)$ is integral at the finite places and its archimedean entries have error at most $4f^2N$. Its operator norm is then at most $4n^2f^2N$. Apply L26 with $s=M$ to get $c,d$ and a left factor $x_0$ with
$$
x_0u=\mathcal R_J(MP),\qquad
P=(y(c-r(c))-a(d-r(d)))a^*.
$$
The factor $x_0$ is in the dilation group and in the moved rational unitary group. For the latter, conjugate by $H$ to obtain $\mathcal R_{W.J}((X_i r(d)-X_{i^\vee}r(c))M X_i^*)$, with entries in $E$. Injectivity of the embedding transfers the adelic isometry equation to $E$. This equation and the invertible Gram matrix give the inverse over $E$. [Rational approximation using the different ideal](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l116-exists_rat_near_of_mem_differentideal)

The finite part of $P$ is integral. At each archimedean place, use $m_i\le m_{i^\vee}$ and L62 to obtain
$$
\|P\|\le 8n^6 f^2N\,m_i m_{i^\vee}
 \le\frac{\delta}{6M}.
$$
The finite part of $J$ is $I$ and its archimedean operator norm is $1$. Thus
$$
x_0u-I=2M(P-P^*-MP^*JP)J .
$$
The right side is $M$ times a finite integral matrix, so $x_0u$ is integral and congruent to $I$ modulo $M$ at the finite places. Its inverse there is also integral, as the conjugate transpose of a unitary matrix. At each archimedean place the distance from $I$ is at most $4M\|P\|+2M^2\|P\|^2\le 2\delta/3+\delta^2/18\le\delta$.

Thus a rational left factor sends each $u$ into the compact set
$$
\overline{B}(1,\delta)\times K(M).
$$
Right invariance under the principal level and the assumed archimedean oscillation bound give the required oscillation bound $C$ on this compact set. Apply the vanishing cusp average to the isotropic matrix $a$ to obtain $\|F(g)\|\le C$. [Characterization of the principal congruence level](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l63-principallevel) · [Cusp averages and the oscillation bound](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l99-spaceisformnorm_le_of_dist_le) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=149#L78)
