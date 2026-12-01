# Square exchange over a finite ring and Fourier transformation

Comparing the two theta paths gives an identity between sums against $L,L'$ for partner data. Here we make it explicit in matrix blocks and compute the group orders and Gauss sum factors contributed by adjoining a block. [How the two paths give the square relation](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square)

[Construction of partner block data](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l94-partner_block)

### L29 isForm_neg_iff_and_integral_neg

Suppose the two Hermitian spaces have opposite signs and the canonical identification $g\mapsto g^-$ matches their rational points. Under negation the compact sign subgroups and their Haar measures correspond under the same group isomorphism. Substituting the definitions of the type kernel, convolution, and level condition gives identical conditions on forms under pullback. Since the rational subgroups correspond, the quotient measures also match by pushforward. This gives the equivalence for forms and the change-of-variables formula for quotient integrals. [Lean source · Negation, type kernels, and quotient measure](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=40#L24)

### L45 thetaLarge_move

Suppose the frame for $W$ is obtained from that for $W_1$ by the rational basis change $c$ and unitary translation $k$. Because $V,V_1$ have the same signs, choose a corresponding rational basis change $c'$ and unitary translation $k'$. Change variables by $k'$ in the quotient integral for $V$. Conjugation identifies the rational subgroups and preserves their counting measures, and translation preserves Haar measure. The rational linear map $z\mapsto c'zc^{-1}$ identifies the point sets for the two kernels. On vacuum vectors it gives the same terms in the decomposition over rank-one lines. Since vacuum vectors span densely, the kernel identity follows. The remaining factor $\operatorname{rankTwist}(\nu^{-1})(\det k/\det k')$ lies on the unit circle and is independent of the data and integration variable. Thus $\theta_{\mathrm{large}}(W,V;g)$ equals this factor times $\theta_{\mathrm{large}}(W_1,V_1;kg)$. [Lean source · Change variables and check the kernels on vacuum vectors](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=62#L42)

### L69 SquareLaw

Fix a finite ring $R$ and character $\chi$. The square relation requires $L(gx)=\chi(\det g)L(x)$ and $L'(yh)=\chi(\det h)L'(y)$. For each pair of partner functions $(\Phi,\Psi)$ it also requires $\sum_y\Psi(y)L'(y)=c\sum_x\Phi(x)L(x)$. Partner functions are supported on the respective row and column blocks of invertible matrices. On the two blocks of each invertible completion their values differ by its determinant character. [Lean source · The square law](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=72#L67) · [Definition of partner data](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean#l27-ispartner)

### L76 inclusionDatum

The standard inclusion datum is the indicator of a single point. Its value is $1$ at $\binom{I}{0}$ and $0$ elsewhere. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=77#L74)

### L81 nextDatum

For a function $p$ on $n\times a$ matrices, define the extension $p^+$ by

$$
p^+\left(\begin{pmatrix}X&Y\\0&I_b\end{pmatrix}\right)
=\frac{p(-X)}{|\operatorname{Mat}_{n,b}(R)|},
$$

Set the value to zero on other matrices. The top-right block $Y$ is free, and the denominator makes the sum an average over that block. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=82#L79)

### L85 swapFirstTwo

Reorder the direct-sum indices $(a,n,b)$ as $(n,a,b)$. Reassociate to group the first two summands, swap them, and restore the original parentheses to obtain the bijection. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=86#L84)

### L89 sum_eq_sum_fromRows

Split the matrix into upper and lower blocks according to the two row index sets. Since stacking inverts the split, the sum over matrices is the double sum over row blocks. [Lean source · Reindex the sum by row blocks](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=90#L88)

### L93 sum_eq_sum_fromCols

Split the columns into left and right blocks. Since adjoining the blocks inverts the split, the matrix sum is the double sum over column blocks. [Lean source · Reindex the sum by column blocks](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=95#L92)

### L97 injective_gl_inv_mul_mul

If $f,g$ are invertible, recover the input of $Y\mapsto f^{-1}Yg$ by left multiplication by $f$ and right multiplication by $g^{-1}$. Hence the map is injective. [Lean source · Compose two injective maps](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=98#L97)

### L106 inclMatrix_inl

The standard inclusion copies the first block of coordinates into the corresponding rows and sets the other rows to zero. Its matrix is $\binom{I}{0}$. [Lean source · Entrywise matrix identity](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=106#L105)

### L111 SquareLaw.sum_eq_nextDatum

Write $I_0$ for the standard inclusion matrix of the appropriate size in each term. We prove

$$
|\mathrm{GL}_a(R)|\sum_y p(y)L'\left(\binom{y}{I_0}\right)
=c\,|\mathrm{GL}_{n+b}(R)|\sum_x p^+(x)L((I_0,x)).
$$

Expand the right side by L81, writing $x$ as $\begin{pmatrix}-y&S\\0&I_b\end{pmatrix}$ and averaging over $S$. Fix $y,S$ and set $w=\binom{-y}{0}$. After swapping the first two index blocks, the matrix $(I_0,x)$ on the left path becomes

$$
\left(w,\begin{pmatrix}I_n&S\\0&I_b\end{pmatrix}\right),
$$

The matrix on the other path becomes $\binom{I_a}{-w}$. Use partner data defined by the point function at $w$. Their supports are $(gw,g)$ and $\binom{h}{-wh}$, for $g\in\mathrm{GL}_{n+b}(R)$ and $h\in\mathrm{GL}_a(R)$. The inverse determinant characters of the data cancel the equivariance factors of $L,L'$. The partner identity then gives each group order times the value at its representative. The shear above has determinant $1$ and fixes $w$, so it can serve as the representative on the left path. Average over $S$ and sum with weight $p(y)$ to finish. [Partner block data](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l94-partner_block) · [Lean source · The shear and the two group orders](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=127#L108)

### L130 blockInlGL

On the splitting $b\oplus a$, embed the invertible matrix $g$ as $\operatorname{diag}(g,I_a)$, then reindex by the specified bijection. Block multiplication proves this is a group homomorphism. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=130#L129)

### L134 graphKernel

For $k\in\mathrm{GL}_{a+b}(R)$, let $x_k$ be the last $a$ rows of $k^{-1}$ and $y_k$ the first $b$ columns of $k$. Define $\delta_\chi(x_k,y_k)=\chi(\det k)/|\mathrm{GL}_b(R)|$ on the pairs $(x_k,y_k)$ and extend by zero off their image. [Lean source · Definition](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=135#L132)

### L137 graphKernel_invLastRows_firstCols

Suppose invertible completions $k,k'$ produce the same $x,y$. Then the first column block of $u=k^{-1}k'$ is $\binom{I}{0}$ and the last row block of $u^{-1}$ is $(0,I)$. The latter implies that the last row block of $u$ is $(0,I)$ as well. Thus $u$ is block upper triangular with identity diagonal blocks and determinant $1$, giving $\det k=\det k'$. Therefore the value specified in L134 factors through the block projection and is the value of the extended function at every such pair. [Lean source · The determinant factor depends only on the two blocks](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=139#L137)

### L142 exists_eq_of_graphKernel_ne_zero

By definition the kernel vanishes off the image of the map taking the two blocks. A nonzero value therefore has an invertible completion. [Lean source · Support of the kernel](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=143#L141)

### L147 graphKernel_equivariant

Under $(x,y)\mapsto(f^{-1}xg,g^{-1}yq)$, a pair from $k$ has completion $g^{-1}k\operatorname{diag}(q,f)$, with diagonal blocks indexed as specified. Its determinant is $\det(k)\det(q)\det(f)/\det(g)$. Thus the original kernel value is the new one times $\chi(\det g)/(\chi(\det f)\chi(\det q))$. The transformation is invertible and preserves the set outside the image of the block map, where the kernel vanishes. [Lean source · Transform the completion and take its determinant](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=153#L145)

### L155 graphKernel_mul_right

In L147 take $f=g=1$ and move the determinant character to the other side to get $\delta_\chi(x,yq)=\chi(\det q)\delta_\chi(x,y)$. [Lean source · Specialization](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=156#L155)

### L160 sum_graphKernel_mul

Fix $x=x_k$. If $\delta_\chi(x,y)\ne0$, there is a completion $k'$ with $x_{k'}=x_k$ and $y=y_{k'}$. Both $y_k,y_{k'}$ give bases for $\ker x_k$, since $k^{-1}$ and $(k')^{-1}$ identify it with the first coordinate block in the respective bases. Hence $y=y_kq$ for a unique $q\in\mathrm{GL}_b(R)$. Conversely these pairs are completed by $k\operatorname{diag}(q,I)$. If $\Psi(yq)=\chi(\det q)^{-1}\Psi(y)$, L155 makes $\delta_\chi(x_k,y_kq)\Psi(y_kq)$ constant on the orbit. Its size $|\mathrm{GL}_b(R)|$ cancels the denominator in the definition, giving $\chi(\det k)\Psi(y_k)$. [Lean source · Reindex the support orbit and cancel the characters](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=166#L158)

### L171 exists_partner_kernel

Assume the finite commutative ring satisfies Lean's `IsValuationPair` condition. Choose a representative of each right $\mathrm{GL}_b(R)$ orbit. Let $d$ take the value $|\mathrm{GL}_b(R)|$ at each representative and zero elsewhere. If $\delta_\chi(x,y)\ne0$, the matrix $y$ has a left inverse, so the right action on its orbit is free. The average of $d(yq)$ over the group is then $1$. Every nonzero $d(y)\delta_\chi(x,y)$ equals a character value $\chi(\det k)$ at a unit and is a root of unity.

For a matching pair $x=x_k,y=y_k$, assume $sy=I$. Stack $s$ over $x$ and multiply on the right by $k$. The result is block triangular with identity diagonal blocks, so the stack is invertible. If the first row block of $y$ has a left inverse, $s$ can use the first coordinates alone. The product identity with the inverse of the stack, restricted to the other coordinates, gives a left inverse of the second column block of $x$. Interchanging the blocks handles the second row block. [Lean source · Orbit averaging and left inverses of complementary blocks](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=188#L168)

A left-invertible row block of $y$ gives a left inverse for the whole matrix $y$. The completion lemma for valuation pairs gives $y=y_j$. Test with $\Psi(u)=\delta_{\chi^{-1}}(x_j,u)$ and $\Phi(x)=\sum_u\delta_\chi(x,u)\Psi(u)$. L160 gives $\Phi(x_k)=\chi(\det k)\Psi(y_k)$, and the kernel determines their supports, so these are partner functions. Apply the square relation. By L155 and right equivariance of $L'$, summing over the orbit of $y_jq$ cancels the inverse determinant characters and leaves the common factor $\chi(\det j)^{-1}$. Cancel this nonzero factor to obtain

$$
L'(y)=c\sum_x\delta_\chi(x,y)L(x).
$$

[Lean source · Apply the partner relation to the kernel test functions](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=193#L189)

[Lean source](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=193#L171)

### L202 SquareLaw.sum_fourier_eq_nextDatum

Let $n=|N|$ and $t=|T|$, and assume the additive character $\psi$ and multiplicative character $\chi$ are primitive. Define $\widehat f(\rho)=\sum_v f(v)\psi(\operatorname{tr}(\rho v))$. We prove

$$
\sum_y\widehat{\overline p}(y)L'\left(\binom y{I_0}\right)
=\gamma c\sum_x\widehat{\overline{p^+}}(x)L((I_0,x)),
\qquad
|\gamma|^2=|R|^{-t(t+2n)}.
$$

In L111 use $p$ equal to $\widehat{\overline p}$. Both group orders are $|\mathrm{GL}_{n+t}(R)|$ and cancel. Only the terms with $x_{21}=0,x_{22}=I_t$ contribute on the right, with factor $\widehat{\overline p}(-x_{11})/|R|^{nt}$.

Now expand $\widehat{\overline{p^+}}(x)$. The top-right block of the data matrix is free. Orthogonality for the primitive additive character on that block forces $x_{21}=0$ and cancels the denominator of $p^+$. The expansion is $\mathbf1_{x_{21}=0}\widehat{\overline p}(-x_{11})\psi(\operatorname{tr}(x_{22}))$.

Fix $x_{11},x_{12}$ and view $L((I_0,x))$ as a function $S(D)$ of its bottom-right $t\times t$ block $D$. The left equivariance in the square law gives $S(gD)=\chi(\det g)S(D)$. Define $\mathcal G=\sum_D\chi(\det D)\psi(\operatorname{tr}D)$. The matrix Gauss sum formula yields

$$
\overline{\mathcal G}\sum_D\psi(\operatorname{tr}D)S(D)
=|R|^{t^2}S(I_t),\qquad
|\mathcal G|^2=|R|^{t^2},
$$

The second equality is the case $S(D)=\chi(\det D)$. Taking $\gamma=\overline{\mathcal G}/|R|^{(n+t)t}$ then recovers the sum supported at $x_{22}=I_t$ from the Fourier sum and gives the required squared absolute value. [Proof of the matrix Gauss sum formula](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l73-matrix_gauss_sum) · [Lean source · Fourier expansion, orthogonality, and the Gauss sum](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=220#L199)
