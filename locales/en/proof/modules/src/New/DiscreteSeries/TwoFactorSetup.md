# Phase of the two-coefficient integral and neighborhoods of the identity

### L19 HCParam.phase

For parameters $l,k$, write $\Lambda,\Lambda'$ for the diagonal matrices of their lowest compact-type weights. The linear phase on a pair $(X,Y)$ is $\operatorname{tr}(\Lambda X)-\operatorname{tr}(\Lambda'Y)$. [Lean source · Difference of weighted traces](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=20#L17)

### L24 IsSteep

Index the coordinates by $X\sqcup\{0,\ldots,M-1\}$. On $X$ the signs are positive and the lowest compact-type weight is zero. On the complementary block the signs are $(-1)^i$ and the lowest compact-type weights decrease strictly in $[-3B,-B]$. [Lean source · The zero-weight block and the steep block](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=29#L22)

### L33 subOnePair

If $j(s)=(g,g')$, put $\operatorname{subOnePair}(s)=(g-I,g'-I)$, the increments from the two identity matrices. [Lean source · The two increments](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=33#L31)

### L37 HCParam.laplaceIntegrand

Take the product of discrete-series coefficients with the phase correction $\theta(s)=\psi_l(g)\,\overline{\psi_k(g')}\exp(-\phi(s))$. The last factor removes the given phase $\phi$. [Lean source · Two coefficients and the phase factor](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=37#L35)

### L42 IsTwoFactor

In addition to the left steepness condition, the difference of weighted traces of the increments equals a purely imaginary additive function $\phi$. The ordinary traces of the increments are equal. The weights on the right are nonnegative and bounded by $3B$ whenever there is an index of opposite sign. The image of $X$ remains a positive block of weight zero. Finally, every $u\in U(X)$ is represented by one group element whose two images act by $u$ on their respective $X$ blocks and by the identity on the complements. [Lean source · Phase, traces, and a common block action](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=50#L39)

### L54 exists_unitary_sub_one_eq_inclMatrix

Let $Q$ be the coordinate inclusion of $X$ and take $g=I+Q(u-I)Q^*$. This acts by $u$ on $X$ and by the identity on the complement. The signs on $X$ are positive and $u^*u=I$, so each block preserves its signature form and $g$ is in the required signature unitary group. [Lean source · Embedding a unitary matrix on the positive block](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=57#L54)

### L59 norm_sq_add_re_trace_le

Use the Frobenius norm for these matrix estimates. Put $J=\operatorname{diag}(\epsilon)$ and $X=g-I$. The isometry condition gives $g^{-1}=Jg^*J$. The real diagonal weight matrix for $w$ commutes with $J$, so the weighted trace of the inverse is conjugate to the original weighted trace. Thus

$$
2\operatorname{Re}\operatorname{tr}(\operatorname{diag}(w)X)
=\operatorname{Re}\operatorname{tr}\bigl(\operatorname{diag}(w)(g-I)(I-g^{-1})\bigr).
$$

Since $I-g^{-1}=-JX^*J$, adding $a\|\operatorname{diag}(v)X\|^2$ gives coefficient $a v_i^2-\epsilon_i\epsilon_j w_i$ at entry $(i,j)$. For equal signs it is nonpositive by hypothesis. For opposite signs it is at most $2w_i\le2C$. Summing entrywise gives at most $2C$ times the squared norm of the opposite-sign blocks. [Lean source · Entrywise comparison using the unitary inverse](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=68#L59)

### L72 IsTwoFactor.phase_logOneAdd

Write $X_s=\operatorname{subOnePair}(s)$ and let $L$ be the difference of weighted traces. Since $X_{st}=X_s+X_t+X_sX_t$ and $\phi$ is additive, $L(X_s(1+X_t))=\phi(s)$. Increase the exponent of $X_s$ by induction. The identity $X_s(1+X_t)=(1+X_{st})-(1+X_t)$ expresses the next step as a difference of two equal values, giving $L(X_s^{i+1}(1+X_t))=0$ for $i\ge1$. Taking $t=1$ makes every weighted trace difference of powers of degree at least two vanish. [Lean source · Additivity eliminates the higher powers](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=77#L72)

Both increments have norm at most $1/2$. For $0\le r\le1$, the geometric series for $(I+rX_s)^{-1}X_s$ converges uniformly. Applying $L$ leaves only the first term $L(X_s)=\phi(s)$. Integrating shows that the weighted trace difference for the matrix logarithms is also $\phi(s)$. [Lean source · The inverse series and the matrix logarithm](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=84#L78)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=84#L72)

### L88 dsCoeff_mul_eq_of_zero_weight_block

Let $k$ act only on the positive coordinates of weight zero. Each principal minor at a weight threshold includes that entire block or excludes it. When included, left multiplication contributes $\det k$, which cancels the normalizing determinant in the weight minor. When excluded, the minor is unchanged. Thus left multiplication by $k$ preserves the weight-minor function for the lowest compact type. Since $k$ is compact and block diagonal by signs, the denominator in the Flensted–Jensen formula is preserved as well. This gives $\psi_l(kg)=\psi_l(g)$, and the zero weight gives $\Lambda(k-I)=0$. [Lean source · Invariance of the weight minors and the coefficient](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=100#L88)

Set $t=kg$ and take $a=C=1$ and $v=w=1$ in the entrywise matrix inequality. The right-hand side is twice the squared norm of the opposite-sign blocks of $t$. The ordinary unitary block diagonal matrix $k$ preserves this norm by left multiplication. Thus the same right-hand side can be computed from the opposite-sign blocks of $g$. [Lean source · Applying the trace inequality to the product](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=100#L97)

### L102 norm_dsCoeff_pow_four_le

Write $g=D+O$, with $D$ the block diagonal part on equal signs and $O$ the part on opposite signs. The diagonal blocks of the isometry equation give $D^*D=I+O^*O$. Let $\lambda_i\ge0$ be the eigenvalues of $O^*O$. Then

$$
|\det D|^2=\prod_i(1+\lambda_i)\ge1+\sum_i\lambda_i=1+\|O\|^2 .
$$

Use discrete-series decay at large gaps, $|\psi_l(g)|^2|\det D|^h\le1$. Squaring and substituting the determinant lower bound gives $|\psi_l(g)|^4\le(1+\|O\|^2)^{-h}$. [Lean source · The eigenvalue product and the isometry equation](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=114#L102) · [Coefficient decay from a large gap](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l20-norm_dscoeff_sq_mul_det_pow_le_one)

### L119 IsTwoFactor.exists_near_one

Write $j(s)=(g,g')$. Assume $B\ge1$, $0<r\le1/100$, and that the squared Frobenius norms of the two opposite-sign parts sum to at most $r^2$. Let $Q$ include the left $X$ block, let $R=I-QQ^*$, and put $c=R(g-I)$. For the entrywise inequality use left weight $-\Lambda$ and quadratic term $B\|c\|^2$, and right weight $\Lambda'$ and zero quadratic term. The purely imaginary phase makes the two weighted real traces cancel in the sum. Adding the inequalities and dividing by $B$ gives $\|c\|^2\le6r^2$. Use quadratic coefficient $-1$ and take the left weight to be the negative of the indicator of the complement to obtain $-2\operatorname{Re}\operatorname{tr}c\le\|c\|^2$. [The entrywise Frobenius norm and trace inequality](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l59-norm_sq_add_re_trace_le) · [Lean source · Canceling the weighted traces and bounding the complementary rows](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=132#L123)

**A common action on the zero-weight blocks.** Set $W=(I+c/2)^{-1}$, $N=(g-I)WQ$, and $v=WQ=Q-\frac12 RN$. Apply the increment form of $g^*Jg=J$ between $v^*$ and $v$ to get $v^*JN+N^*Jv+N^*JN=0$. Substituting $JQ=Q$ and $JR=RJ$ reduces this to

$$
Q^*N+N^*Q+N^*QQ^*N=0.
$$

Hence $u=I+N^*Q$ is unitary. The common block condition gives $s_0$ whose two components both act by $u$ on the corresponding zero-weight blocks. The preceding lemma preserves both coefficients under left multiplication by $s_0$. Also $\phi(s_0)=0$, so $\theta(s_0s)=\theta(s)$. [Lean source · Matrix inversion and the common unitary element](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=148#L133)

**Bounds on the two new increments.** Let $T,T'$ be the increments from the identity for $j(s_0s)$. The complementary rows of $T$ agree with $c$. Write $g=\left(\begin{smallmatrix}A&B_1\\ C_1&D_1\end{smallmatrix}\right)$. Then $I+Q^*N=A-B_1(D_1+I)^{-1}C_1$, with adjoint $u$, giving $\operatorname{tr}(c-T)=\operatorname{tr}((T-c)(W-I))$. By $\|W-I\|\le\|c\|$, the real part is at most $(\|T\|+\|c\|)\|c\|$. The ordinary trace condition gives $\operatorname{tr}T=\operatorname{tr}T'$. The preceding inequality bounds $\|T\|^2+2\operatorname{Re}\operatorname{tr}T$ and $\|T'\|^2+2\operatorname{Re}\operatorname{tr}T'$ separately. Using $\|c\|^2\le6r^2$ and the bounds on the opposite-sign blocks gives in both cases

$$
\|T_i\|^2\le20r^2+2\sqrt6\,r\|T\|,\qquad T_i\in\{T,T'\}.
$$

Solve the quadratic inequality first for $T$, giving $\|T\|\le10r$. Substitute this bound to get $\|T'\|\le10r$. The representative $s_0s$ has the required properties. [Lean source · Equal traces and the two Frobenius norm estimates](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=148#L141)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=148#L119)
