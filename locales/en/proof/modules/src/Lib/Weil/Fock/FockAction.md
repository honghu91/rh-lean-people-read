# The real Weil action and the Gaussian cocycle

Write $D$ for the sign matrix, $P$ for projection onto the positive coordinates, and $Q=I-P$. Thus $D=P-Q$. Put $T(u)=P+Qu$ and $\Delta_0(u)=\overline{\det T(u)}$. [The Gaussian vacuum and the negative principal minor](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean)

### L19 realCoordSum

Let $e:\iota_1\sqcup\iota_2\to\iota$ be a sign-preserving bijection. Place the two sets of coordinates in the corresponding positions of $\iota$ to get an additive homeomorphism. Its inverse retrieves the two sets of coordinates along $e$. The squared Euclidean norm and the exponent of the bicharacter both add across the two coordinate sets. The Gaussian vacuum and bicharacter values thus factor, giving the orthogonal sum of the two real Heisenberg data. [Lean source · splitting the coordinates and vacuum along the sign-preserving bijection](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=23#L17)

### L25 unitary_smul_eq_mulVec

By definition the unitary group of the signed form acts on column vectors by left multiplication by its underlying matrix. Hence $g\cdot x=gx$. [Lean source · expanding the unitary action](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=25#L25)

### L29 realAction

By $g^*Dg=D$, the matrix $g$ preserves $\beta$. Taking determinants gives $|\det g|=1$, so the real Jacobian is $|\det g|^2=1$ and normalized Lebesgue measure is preserved. The function $\Delta_0$ is continuous and $\Delta_0(1)=1$. Since $g^{-1}=Dg^*D$, the negative block of $g^{-1}$ is the conjugate transpose of that of $g$. Thus $\Delta_0(g^{-1})=\overline{\Delta_0(g)}$. [Lean source · bicharacter and measure preservation and the multiplier at the identity and inverse](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=31#L27)

For the cocycle identity put $k=gh$. The double integral has integrand $e(hx)e(ky)\beta(x,y)e(x+y)$, which equals $\exp(-z^*Az)$ with $z=(x,y)$ and

$$
A=\begin{pmatrix}
(h^*h+I)/2 & P\\
Q & (k^*k+I)/2
\end{pmatrix}.
$$

The Hermitian part is given by $A+A^*=\operatorname{diag}(h^*h,k^*k)+\begin{pmatrix}I&I\\ I&I\end{pmatrix}$ after multiplication by two. Its first term is positive definite since $h,k$ are invertible, and the quadratic form of the second term is $|x+y|^2$. The complex Gaussian determinant formula therefore gives the integral as $(\det A)^{-1}$. The normalized measure for the two coordinate blocks is the product measure. [Gaussian integration with positive Hermitian part](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean source · the Gaussian integrand and positivity](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=51#L32)

Set $B=T(h)$, $F=T(k^{-1})k=Pk+Q$, and $C=T(g^{-1})k=Pk+Qh$. The factorization in Lean is

$$
A=
\begin{pmatrix}B&Q\\0&F\end{pmatrix}^{\!*}
\begin{pmatrix}P&-Q\\I&I\end{pmatrix}
\begin{pmatrix}I&I\\-B&-B+C\end{pmatrix}.
$$

The last two matrices on the right multiply to $\begin{pmatrix}B&P\\ I-B&F\end{pmatrix}$. Left multiplication by the conjugate transpose of the first block matrix gives off-diagonal blocks $P,Q$. The diagonal blocks are $B^*B=P+h^*Qh$ and $F^*F=Q+k^*Pk$. Preservation of $D=P-Q$ turns these into the two diagonal blocks of the stated Gaussian matrix. The determinant of the middle matrix is $\det(P+Q)=1$. Subtracting the first block column from the second in the last matrix gives determinant $\det C$. Taking determinants in the whole factorization and using $|\det k|^2=1$ yields

$$
\det A
=\overline{\det T(h)}\,\overline{\det T(k^{-1})}\,\det T(g^{-1})
=\Delta_0(h)\Delta_0(k^{-1})\Delta_0(g).
$$

Multiplying the Gaussian integral by the three multipliers gives exactly $1$, which is the trivial cocycle identity required for the representation. [Lean source · factoring the Gaussian matrix and identifying the multipliers](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=48#L39)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=51#L29)
