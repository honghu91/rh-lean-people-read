# From highest-weight coefficients to holomorphic extension and circle averages

Write $J=\operatorname{diag}(\varepsilon)$, let $o$ order the coordinates, and let $u_\tau$ be the weights at the places. Holomorphy of a specified weight is defined by analytic extension on the matrix domain. For right multiplication by invertible upper triangular matrices $b_\tau$, the value of the extension at $(h_\tau b_\tau)_\tau$ is the original coefficient $F(h)$ times $\prod_{\tau,i}(b_{\tau,ii})^{u_{\tau,i}}$. [Definition of holomorphy of a specified weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l171-isholofweight)

The triangular transformation can be checked on the principal minor at each threshold. [Triangular multiplication for weight minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l26-iskdominantweightminors_mul_borel)

### L23 lowerMask

For a matrix $X$, keep the entries $X_{ij}$ with $o_j<o_i$ and with matching signs for the two coordinates. Replace the other entries by zero. This entrywise operation is continuous and complex-linear. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=23#L21)

### L27 lowerLiePart

Let $N$ be the strictly lower triangular part within the sign blocks of $X$ plus $c$ times its diagonal part, and define $L(X)=N-JN^*J$. Conjugate transpose is real-linear, so $L$ is a continuous real-linear map. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=28#L25)

### L30 lowerLiePart_mem_unitaryLie

Substitute $L=N-JN^*J$ and use $J^*=J$ and $J^2=I$. We have $L^*J=N^*J-JN$ and $JL=JN-N^*J$, whose sum is zero. Hence $L$ belongs to the Lie algebra of $U(J)$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=31#L30)

### L33 exists_borel_chart

Let $L$ be real-linear. Suppose $E(0)=I$, $dE_0=I$, and $E$ is strictly differentiable at $0$. Assume $E(LZ)$ is block diagonal for the prescribed sign function and $LZ$ and $Z$ have the same within-block strictly lower triangular part. Define

$$
G(Z)=E(LZ)\big(I+(I-L)Z\big).
$$

The product rule gives $G(0)=I$ and $dG_0=L+(I-L)=I$, with strict differentiability preserved. The real inverse function theorem gives a local inverse $\psi$ near the identity matrix, with $\psi(I)=0$ and $d\psi_I=I$.

If $y$ is in this neighborhood and block diagonal for the prescribed sign function, take $Z=\psi(y)$. Then $y=a b$, with $a=E(LZ)$ and $b=I+(I-L)Z$. Both factors are invertible near the identity. The equality $b=a^{-1}y$ shows that $b$ is block diagonal, and the lower-triangular hypothesis on $L$ forces the strictly lower entries of $b$ within the blocks zero. Thus $b$ is invertible and upper triangular. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=44#L33)

### L52 hasFDerivAt_of_rays

Let $D(Z)$ be a continuously varying complex-linear operator. Suppose that in every direction $Z$, the real curve $t\mapsto f(tZ)$ has derivative $D(tZ)Z$. The Banach-space fundamental theorem of calculus gives

$$
f(Z)-f(0)-D(0)Z=\int_0^1(D(tZ)-D(0))Z\,dt.
$$

The norm of the right side is at most $\|Z\|\sup_{0\le t\le1}\|D(tZ)-D(0)\|$. As $tZ$ tends to zero uniformly along the segment, the last factor tends to zero. This proves that $D(0)$ is the complex Fréchet derivative of $f$ at zero. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=56#L49)

### L58 continuous_weightMinors

The weight minors are analytic, hence continuous, at matrices with nonzero determinant. If $f$ is continuous and everywhere invertible, composing at each point makes $x\mapsto m_w(f(x))$ continuous. [Analyticity of weight minors at invertible matrices](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l42-analyticat_weightminors) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=60#L58)

### L62 kTypeNormSq_pos

On the compact group, $|m_w(k)|^2$ is continuous and nonnegative, hence integrable for Haar probability measure. It equals $1$ at the identity, so it has a strictly positive lower bound on a nonempty open neighborhood. Such a neighborhood has positive Haar measure, so the squared norm integral is strictly positive. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=64#L62)

### L66 isBorelMatrix_diagonal

The diagonal matrix $\operatorname{diag}(s^{o_i})$ is upper triangular for any ordering. Since $s$ is on the unit circle, the diagonal entries and determinant are nonzero. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=66#L66)

### L68 exists_analytic_path

If the block labels are constant, write a signed unitary element $g$ as $\exp_U X\,\exp_U Y$ and set $c(t)=\exp_U(tX)\exp_U(tY)$. If the block labels are $\varepsilon$, the block-diagonal element $g$ belongs to the maximal compact group and has a block-diagonal Lie algebra logarithm $X$. Then take $c(t)=\exp_U(tX)$. This path commutes with the sign matrix at every point. Both curves are real analytic, join $I$ to $g$, and preserve the prescribed blocks. [Compact-group logarithms and factorization by two exponentials](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l230-exists_expu_eq_maxcompactu) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=74#L68)

### L76 IsHolOfWeight.continuous

Use the upper triangular factor $I$ in the extension of the given weight. The extension is analytic at every unitary point and equals $F$ there. Restricting its continuity to the unitary group proves continuity of $F$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=78#L76)

### L80 IsHolOfWeight.apply_mul_diagTorus

Let $d=\operatorname{diag}(t_i)$ with each $t_i$ on the unit circle. This matrix $d$ is both unitary and invertible upper triangular. For $hd$, use the two factorizations $h\cdot d$ and $(hd)\cdot I$ in the extension to obtain

$$
F(hd)=\left(\prod_{\tau,i} t_i^{u_{\tau,i}}\right)F(h).
$$

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=82#L80)

### L86 isHolOfWeight_weightMinors

Let $a$ be invertible, and suppose the weights at each place are nonincreasing in order $o$ within each prescribed block. Use the matrix extension $z\mapsto\prod_\tau m_{u_\tau}(a z_\tau)$. Because $a,h_\tau,b_\tau$ are invertible, it is analytic at $z_\tau=h_\tau b_\tau$. For block-diagonal invertible upper triangular $b_\tau$, triangular multiplication of weight minors gives $m_{u_\tau}(a h_\tau b_\tau)=m_{u_\tau}(a h_\tau)\prod_i b_{\tau,ii}^{u_{\tau,i}}$. Multiplying over the places gives the required transformation. [Triangular multiplication for weight minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l26-iskdominantweightminors_mul_borel) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=89#L86)

### L91 IsBorelMatrix.exists_eq_diagonal_exp

Suppose $t\in U(J)$ is upper triangular in the injective order $o$. The inverse of $t$ is upper triangular. The formula $t^{-1}=Jt^*J$ makes it lower triangular as well. Hence the inverse and $t$ are both diagonal. The unitary condition gives modulus $1$ for each diagonal entry. Choosing a real argument $\theta_i$ gives $t_{ii}=e^{i\theta_i}$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=94#L91)

### L99 HCParam.IsKHighest.isHolOfWeight_coeffMap

At each place let $C_\tau(h)$ be a continuous coefficient map whose derivative along the real exponential curve $h\exp_U(tY)$ is given by the Lie algebra action $\rho_\tau(Y)$. Let $v_\tau$ be a highest-weight vector of weight $u_\tau$ for the within-block order $-o$. The within-block strictly upper triangular matrix units annihilate $v_\tau$, and the diagonal units act by $u_{\tau,i}$. Thus on an upper triangular direction $Z$ in these blocks, $\rho_\tau(Z)v_\tau=(\sum_i u_{\tau,i}Z_{ii})v_\tau$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=105#L96)

At a single place, express the specified block-diagonal part of the matrix as $h b$, with $h\in U(J)$ and $b$ invertible upper triangular, both block diagonal. Propose $G(hb)=\chi_u(b)C(h)v$, where $\chi_u(b)=\prod_i b_{ii}^{u_i}$. If $h b=h'b'$, then $h^{-1}h'=b(b')^{-1}$ is both unitary and upper triangular, hence by L91 is a diagonal exponential $\exp_U Y$. Along that diagonal exponential the derivative of the coefficient is the coefficient times $i\sum_i\theta_i u_i$. Solving this scalar differential equation gives $C(h\exp_U Y)v=\chi_u(\exp_U Y)C(h)v$. Multiplicativity of the triangular diagonal character makes the proposed value independent of the factorization. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=118#L106)

Near a point with decomposition $h b$, map it to $I$ by left multiplication by $h^{-1}$, right multiplication by $b^{-1}$, and taking the prescribed block-diagonal part. Apply the local inverse $\psi$ from L33 with $E=\exp$ and $L(Z)=N-JN^*J$, where $N$ is the strictly lower triangular part within the blocks. The diagonal of $L$ is zero. The local expression uses the triangular diagonal character and $Z\mapsto C(h\exp_U L(Z))v$, evaluated at $Z=\psi(\cdot)$.

Differentiating this coefficient along $tZ$, the strictly upper triangular term $-JN^*J$ annihilates $v$. The remaining action $\rho(N)v$ is complex-linear in $Z$, and its coefficient operator varies continuously. Thus L52 gives complex differentiability of the coefficient factor at $Z=0$. The diagonal character is a product of integral powers of nonzero coordinates, so it too is complex differentiable. The local inverse $\psi$ has identity derivative at $I$. This derivative is complex-linear, so the same remainder estimate gives complex differentiability. Hence $G$ is complex differentiable at every decomposable point and throughout its local decomposition neighborhood. Apply the continuous multilinear functional to the values at the places to obtain complex differentiability in the neighborhood, hence analyticity. The value at $hb$ has the required weight by construction.

[Analyticity from complex differentiability in finite dimensions](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l63-analyticat_of_eventually_differentiable) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=141#L119)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=141#L99)

### L146 eventually_exists_torus_entire_factor

For a block-diagonal matrix $x$ near the identity, use L33 with $E(Z)=I+Z$ and $L$ the strictly lower triangular projection. This gives $x=(I+N)b$, with $N$ strictly lower triangular and block diagonal and $b$ invertible upper triangular and block diagonal. Since every principal minor of $I+N$ is $1$, triangular multiplication for the weight minors gives $m_w(x)=\chi_w(b)$.

Set $d(s)=\operatorname{diag}(s^{o_i})$. For $s\ne0$ let $A(s)=d(s)(I+N)d(s)^{-1}$. Its off-diagonal entries are $s^{o_i-o_j}N_{ij}$, with strictly positive exponent at every nonzero $N_{ij}$. Thus $A(s)$ extends to a polynomial matrix at $s=0$, with $A(0)=I$. If $x$ is sufficiently close to $I$, then $N$ is small enough that $A(s)$ stays in the chosen identity neighborhood on $|s|\le1$. On $|s|=1$ the decomposition is $d(s)x=A(s)d(s)b$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=162#L143)

### L167 IsHolOfWeight.circle_mean_weightMinors

Assume the order is injective, the block labels are constant or equal to the unitary sign function, and each weight is dominant for these blocks. Let $F$ have holomorphic extension $F'$ of the given weight, and let $q$ be analytic on a neighborhood of the closed unit disk. Let $c_\tau(t)$ be the real analytic path of L68 from $I$ to the block-diagonal matrix $g_\tau$. Write $d(s)=\operatorname{diag}(s^{o_i})$ and $\chi_u(d(s))=\prod_{\tau,i}s^{o_i u_{\tau,i}}$. Here $ds$ denotes Haar probability measure on the unit circle. We prove

$$
\int_{|s|=1} F(d(s)g)\chi_u(d(s))^{-1}q(s)\,ds
=q(0)F(1)\prod_\tau m_{u_\tau}(g_\tau).
$$

First replace $g$ by $c(t)$. For $t$ near zero, L146 gives $d(s)c_\tau(t)=A_\tau(s)d(s)b_\tau$, with all $A_\tau(s)$ in the analyticity neighborhood of $F'$ on the closed disk. On the circle, right multiplication of the unitary point $d(s)c_\tau(t)$ by the upper triangular inverse $(d(s)b_\tau)^{-1}$ gives $A_\tau(s)$. The transformation law of the extension then gives

$$
F(d(s)c(t))\chi_u(d(s))^{-1}
=F'\big((A_\tau(s))_\tau\big)\prod_\tau\chi_{u_\tau}(b_\tau).
$$

Multiply the right side by $q(s)$ and take its circle average. The average of the analytic function equals its value at zero. Since $A_\tau(0)=I$ and $\chi_{u_\tau}(b_\tau)=m_{u_\tau}(c_\tau(t))$, this proves the desired equality for $t=0$ and nearby. [Unit-circle mean of an analytic function](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l161-integral_tocircle) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=189#L181)

Finally both sides are real analytic functions of $t$ on the real line. This follows on the right from analyticity of the weight minors and real analyticity of $c(t)$. On the left, near each $t$, use $F'(d(s)c(t))$. Compactness of the circle parameter lets the theorem on integration of analytic families transfer local analyticity to the circle average. A real analytic equality on an open interval extends along the connected real line, giving it at $t=1$ and hence at the desired $g$. [Integration of an analytic family over a compact parameter space](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l22-isanalyticfamilyanalyticat_integral) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=183#L172)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=189#L167)

### L191 IsHolOfWeight.integral_mul_conj_weightMinors

Integrate the continuous function $F(k)\overline{m_w(k)}$ on the maximal compact group $K$ with Haar probability measure. Insert the measure-preserving left torus action and first take the circle average. Since $m_w(d(s)k)=\chi_w(d(s))m_w(k)$, conjugation supplies the factor $\chi_w(d(s))^{-1}$. Apply L167 for one place with $q=1$. The circle average is $F(1)|m_w(k)|^2$, so the group integral is $F(1)\|m_w\|_{L^2(K)}^2$. [Measure-preserving circle averaging before group integration](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l153-integral_eq_of_circle_mean) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=197#L191)
