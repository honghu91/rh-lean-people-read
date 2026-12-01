# Gaussian integrals, principal minors, and Hua's determinant integral

We begin with the real coordinates and differential operators for the Heisenberg action. Gaussian integration gives a formula for integrals of reciprocal powers. Adding one row at a time to a positive definite matrix then gives the Hua bound used in the volume estimate. [Using the Hua bound for volumes of frames at real places](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean)

## Real Heisenberg data and polynomial operators

### L24 realHeis

Write $E=\operatorname{diag}(\varepsilon)$ with $\varepsilon_i=\pm1$. Define the bicharacter by

$$
\beta(x,y)=\exp\!\left(\frac{y^*Ex-x^*Ey}{2}\right)
=\exp\!\left(i\,\Im(y^*Ex)\right).
$$

The second equality uses $E^*=E$. In each argument the exponent is additive, so $\beta$ takes sums to products. At $x=y$ the exponent is zero, and at every point it is purely imaginary, so the value always has modulus one. All operations are continuous, giving the required continuous bicharacter. [Conditions on the Heisenberg data](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l300-heisenberg) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=27#L22)

### L30 realVac

Take the Gaussian vacuum function $x\mapsto\exp(-x^*x/2)=\exp(-\|x\|_2^2/2)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=30#L29)

### L34 posProj

Put one on the diagonal at coordinates with $\varepsilon_i=1$ and zero elsewhere. This gives the projection $P_+$ onto the positive coordinates. Replacing the sign function by $-\varepsilon$ gives the projection onto the negative coordinates. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=34#L32)

### L38 holCoord

Use real-linear complex conjugation $C$ to define $\zeta=I+P_+(C-I)$. This operator conjugates the positive coordinates and fixes the others. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=38#L36)

### L40 holCoord_eq

For $\varepsilon_i=1$, the $i$th coordinate is $x_i+(\bar x_i-x_i)=\bar x_i$. For $\varepsilon_i=-1$, the projection term is zero and the coordinate is $x_i$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=41#L40)

### L45 raiseOp

In a positive coordinate the raising operator $A_a$ multiplies by $X_a$. In a negative coordinate $A_a$ is the negative partial derivative $-\partial_a$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=45#L43)

### L49 lowerOp

In a positive coordinate the lowering operator $B_a$ is the partial derivative $\partial_a$. In a negative coordinate $B_a$ multiplies by $X_a$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=49#L47)

### L53 glOp

The operator for matrix unit $(a,b)$ is $A_aB_b$, applying $B_b$ first and then $A_a$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=53#L51)

### L57 weilDeriv

For a matrix $u$, multiply each entry $u_{ab}$ by the corresponding matrix-unit operator $A_aB_b$ and sum. Taking entries and summing are complex-linear, so this gives the complex-linear map $u\mapsto\sum_{a,b}u_{ab}A_aB_b$ to the space of operators. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=57#L55)

### L61 heisDeriv

For a vector $x$ take the sum $\sum_i(x_i A_i-\overline{x_i\varepsilon_i}B_i)$. Substituting the operators for each sign gives $x_i X_i-\bar x_i\partial_i$ in positive coordinates and $\bar x_i X_i-x_i\partial_i$ in negative coordinates. The common expression is $\sum_i(\overline{\zeta_i(x)}X_i-\zeta_i(x)\partial_i)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=61#L59)

## From Gaussian integrals to reciprocal powers

### L68 HasGaussianIntegral

The measure is Gaussian-normalized for $q$ with exponent $a$ if the following holds for every $t>0$.

$$
\int e^{-t q(x)}\,dx=(\pi/t)^a.
$$

At $t=\pi$ this fixes the integral to be one. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=69#L66)

### L75 lintegral_inv_add_rpow

Assume the measure is sigma-finite with the stated Gaussian normalization. Assume $q\ge0$ is measurable, $c>0$, $s>0$, and $s>a$. For each $x$, the Gamma integral gives

$$
(c+q(x))^{-s}
=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}e^{-t(c+q(x))}\,dt.
$$

The integrand is nonnegative, so use Tonelli's theorem to integrate over $x$ first. Gaussian normalization evaluates the inner integral as $(\pi/t)^a$, giving

$$
\int (c+q(x))^{-s}\,dx
=\frac{\pi^a}{\Gamma(s)}\int_0^\infty t^{s-a-1}e^{-ct}\,dt
=\frac{\pi^a c^{a-s}\Gamma(s-a)}{\Gamma(s)}.
$$

The final evaluation uses the hypothesis $s-a>0$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=87#L73)

### L89 Gaussian normalization on the real line

The usual real Gaussian integral is $\int_{\mathbb R}e^{-t x^2}dx=\sqrt{\pi/t}$, so the exponent for $q(x)=x^2$ is $1/2$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L89)

### L91 Gaussian normalization on the complex plane

In real and imaginary coordinates, $|z|^2=(\Re z)^2+(\Im z)^2$. The two one-dimensional Gaussian integrals multiply to $\pi/t$, giving exponent one. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L91)

### L93 Gaussian normalization for a product

For $q(x)+q'(y)$ the exponential factors into a function of each variable. The product-measure integral is $(\pi/t)^a(\pi/t)^b=(\pi/t)^{a+b}$, so the exponents add. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=95#L93)

### L97 HasGaussianIntegral.pi

For the finite coordinate tuple $(x_i)_i$, exponentiating the sum of $q$ over coordinates yields a product with the same integral $\int e^{-tq}$ in each coordinate. Taking the finite product gives $(\pi/t)^{a|\iota|}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=99#L97)

### L102 pow_le_exp_log_factorial_add

Let $x\ge0$ and $v\in\mathbb R$. Set $u=xe^{-v}\ge0$. The $\ell$th term of the exponential series gives $u^\ell/\ell!\le e^u$. Multiply by $\ell!e^{\ell v}$ to get $x^\ell\le\exp(\log(\ell!)+\ell v+xe^{-v})$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=104#L101)

## Principal minors and determinants

### L111 principalMinor

For the index set $P=\{i:p(i)\}$, the principal minor is $\Delta_P(X)=\det(X_{P,P})$, restricting both rows and columns to that same set. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=111#L110)

### L114 norm_principalMinor_le_pow

View $Y=X_{P,P}$ as the compression of $X$ to the coordinate subspace. Thus $\|Y\|\le\|X\|$. Every eigenvalue of the positive semidefinite matrix $Y^*Y$ is at most $\|X\|^2$. Therefore $|\det Y|^2=\det(Y^*Y)\le\|X\|^{2|P|}$. Taking square roots gives $|\Delta_P(X)|\le\|X\|^{|P|}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=119#L113)

### L125 principalMinor_eq_det

Let $P_0$ be coordinate projection onto $P$. The $P$ rows of $I-P_0(I-X)$ agree with those of $X$, and all remaining rows agree with the identity. In order $(P,P^c)$ the matrix is block upper triangular with diagonal blocks $X_{P,P}$ and $I$. Its determinant is $\Delta_P(X)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=127#L125)

### L129 principalMinor_fromBlocks

Restrict the rows and columns of the block diagonal matrix $\operatorname{diag}(X,Y)$. The result is block diagonal with the principal blocks of $X,Y$ for their respective index sets. The determinant is the product of the two principal minors. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=131#L129)

### L133 principalMinor_blockDiagonal

For a finite block diagonal matrix, reorder the chosen indices by their original blocks. The restricted matrix is again block diagonal, and its determinant is the product of the principal minors selected from each block. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=135#L133)

### L140 jacobi_complementary_minor

Assume $X$ is invertible. By L125, $\Delta_P(X^{-1})=\det(I-P_0+P_0X^{-1})$. Multiplying the matrix inside the determinant on the right by $X$ gives $(I-P_0)X+P_0$. Its $P$ rows come from the identity and its remaining rows from $X$, so its determinant is $\Delta_{P^c}(X)$. Multiplicativity of determinants and division by $\det X$ give

$$
\Delta_P(X^{-1})=\frac{\Delta_{P^c}(X)}{\det X}.
$$

[Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=141#L137)

### L143 continuous_principalMinor

Taking the chosen principal block is continuous and linear, and the determinant is a polynomial in the entries. Their composition is continuous. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L143)

### L145 principalMinor_of_forall

If every index belongs to $P$, the principal block is the whole matrix with the same permutation of rows and columns. This preserves its determinant. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L145)

### L147 principalMinor_of_forall_not

If $P$ is empty, the determinant is of order zero and equals one. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L147)

### L149 principalMinor_one

Every principal block of the identity matrix is an identity matrix of the relevant order, so its determinant is one. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L149)

### L151 principalMinor_transpose

Transposing a principal block gives the same matrix as taking that block of the transpose. The determinant is invariant under transposition, so the principal minor is too. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L151)

### L153 principalMinor_conjTranspose

Conjugate transpose commutes with taking a principal block. Apply $\det Y^*=\overline{\det Y}$ to that block to get $\Delta_P(X^*)=\overline{\Delta_P(X)}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=154#L153)

### L158 principalMinor_mul

For $i,k\in P$, every summand of $\sum_jX_{ij}B_{jk}$ with $j\notin P$ vanishes by hypothesis. Thus $(XB)_{P,P}=X_{P,P}B_{P,P}$. Taking determinants multiplies the corresponding principal minors. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=160#L156)

### L162 principalMinor_submatrix

Simultaneously reindex rows and columns by the bijection and relabel the selected index set by its inverse image. The same permutation on rows and columns of the principal block leaves its determinant unchanged. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=163#L162)

### L167 U.principalMinor_coe_inv

For the sign matrix $E$, the identity $g^*Eg=E$ gives $g^{-1}=Eg^*E$. Since $E$ is diagonal, restricting to $P$ multiplies the principal block on the right and left by the same sign matrix. The two determinant factors multiply to one, giving $\Delta_P(g^{-1})=\Delta_P(g^*)=\overline{\Delta_P(g)}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=169#L165)

### L173 U.principalMinor_compl

Apply Jacobi's identity to $g$ and use the preceding formula for the minor of its inverse. This gives $\Delta_{P^c}(g)=\det(g)\overline{\Delta_P(g)}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=174#L171)

### L176 norm_det_le_norm_pow

Take the principal minor on all indices in L114 to get $|\det X|\le\|X\|^N$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=177#L176)

### L181 lintegral_norm_add_rpow

Assume $\Im z>0$ and $s>1/2$. Translate the real integration variable to remove $\Re z$. This converts $|z+t|^{-2s}$ to $(t^2+(\Im z)^2)^{-s}$ in the integral. Apply L75 with $a=1/2$ and $c=(\Im z)^2$ to obtain

$$
\int_{\mathbb R}|z+t|^{-2s}dt
=\sqrt\pi\,\frac{\Gamma(s-\tfrac12)}{\Gamma(s)}(\Im z)^{1-2s}.
$$

[Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=185#L179)

## Hua's determinant integral

### L192 hua_integral_le

Let $M$ be positive definite of size $k$, $S$ invertible, $c\ge0$, and $r\ge k$. For $m$ rows put $y_i=x_iS+a_i$. We estimate the integral

$$
\int c\det\!\left(M+\sum_{i=1}^m y_i^*y_i\right)^{-(m+r)}
\,dx_1\cdots dx_m
$$

The upper bound is $c\bigl(\pi^k/(k!|\det S|^2)\bigr)^m\det(M)^{-r}$. Positive definiteness makes the determinant in the entire integrand positive. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=196#L187)

Induct on $m$. With no rows there is equality. Fix one row $y=xS+a$ and put $M'=M+y^*y$, which stays positive definite. Use the induction hypothesis for the other $m-1$ rows with parameter $r+1$, keeping exponent $m+r$. After extracting constant factors it remains to bound $\int \det(M')^{-(r+1)} dx$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=200#L197)

Choose invertible $C$ with $M=C^*C$. Set $z=(xS+a)C^{-1}$ to get $M'=C^*(I+z^*z)C$. The rank-one determinant identity gives $\det(I+z^*z)=1+\|z\|^2$. The real Jacobian of the inverse complex affine change is $|\det C|^2/|\det S|^2=\det M/|\det S|^2$, so [Complex linear change of variables](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l38-lintegral_eq_det_mul)

$$
\begin{aligned}
\int \det(M')^{-(r+1)}dx
&=\frac{\det(M)^{-r}}{|\det S|^2}
\int_{\mathbb C^k}(1+\|z\|^2)^{-(r+1)}\,dz\\
&\le\frac{\det(M)^{-r}}{|\det S|^2}
\int_{\mathbb C^k}(1+\|z\|^2)^{-(k+1)}\,dz\\
&=\frac{\pi^k}{k!|\det S|^2}\det(M)^{-r}.
\end{aligned}
$$

The inequality uses $r\ge k$. The final equality takes Gaussian exponent $a=k$, $s=k+1$, and $c=1$ in L75. Multiplying the one-row factor into the induction bound gives the result. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=209#L201)

[Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=209#L192)
