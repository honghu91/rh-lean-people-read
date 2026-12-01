# The Fock inner product and harmonic matrix coefficients of the oscillator representation

Put $v_P(x)=P(\zeta(x))e(x)$, let $U(x)$ be Heisenberg translation, and write $C_u(Q,P)=\langle v_Q,\omega_0(u)v_P\rangle$. The inner product is conjugate-linear in its first argument. Write $A_j=\operatorname{raiseOp}_j$ and $B_j=\operatorname{lowerOp}_j$. At a positive coordinate the operators are $X_j,\partial_j$, respectively. At a negative coordinate they are $-\partial_j,X_j$. [Infinitesimal translation of polynomial vectors](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l54-exists_hasderivat_realheisop) · [Definitions of the raising and lowering operators](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l45-raiseop "Starts at the first subsection for these definitions or lemmas")

### L19 exists_enorm_le_mul_weightedNorm_of_sub

Fix a natural number $N$, a real number $t\ge0$, and a continuous linear functional $\ell$. For $t<1$, assume that for every vector $v$ and every real $B$, if $|\ell(v)-\ell(U(y)v)|\le B$ for all $\|y\|_\infty\le t$, then $|\ell(v)|\le B$. Let $M_N$ be the weighted moment of order $N$. To show $|\ell(v)|\le C_N\|\ell\|t^N M_N(v)$, the vacuum reconstruction lemma reduces the task to bounding

$$
F(z)=\frac{|\ell(U(z)e)|}{(1+\|z\|_\infty)^N}
$$

by $C_N\|\ell\|t^N$. We already have the upper bound $\|\ell\|\|e\|_1$ for $F$. [Bounding a functional by its values on vacuum translates](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l44-norm_le_weightednorm) · [Lean source · Normalized values on vacuum translates](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=29#L17)

Set $a(y,w)=e-\beta(w,\mathbf1)^2U(y)e$. Its $L^1$ norm tends to zero as $(y,w)\to(0,0)$. The bound on the growth of moments under translation keeps $M_{2N}(a(y,w))$ bounded near the origin. Cauchy–Schwarz gives $M_N(a)^2\le M_0(a)M_{2N}(a)$. Choose an integer $n>0$ such that $M_N(a(y,w))\le1/2$ whenever $\|y\|_\infty,\|w\|_\infty\le 1/n$.

If $t<1/[n(1+\|z\|_\infty)]$, every $\|y\|_\infty\le t$ satisfies the preceding bound when $w=y\cdot\bar z$ is the coordinatewise product. This $w$ gives $\beta(w,\mathbf1)=\beta(y,z)$. The Heisenberg commutation law yields

$$
U(z)e-U(y)U(z)e=U(z)a(y,y\cdot\bar z).
$$

If $M\ge0$ bounds $F$ above, the reconstruction bound and the moment growth estimate give $|\ell(U(z)a)|\le M M_N(U(z)a)\le (M/2)(1+\|z\|_\infty)^N$. Apply the small-translation hypothesis to $v=U(z)e$ to get $F(z)\le M/2$. [Cauchy–Schwarz for nonnegative integrals](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l46-sq_lintegral_le) · [Lean source · Moment bound for the difference vector](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=39#L22)

If $t\ge1/[n(1+\|z\|_\infty)]$, the operator-norm estimate directly gives $F(z)\le\|e\|_1 n^N\|\ell\|t^N$. Thus any upper bound $M$ can be replaced by $\max(M/2,\|e\|_1 n^N\|\ell\|t^N)$. Apply this to the finite supremum of the values of the function. If the supremum is positive, it exceeds half of itself and must be bounded by the second entry of the maximum. The zero case is immediate. This gives the desired bound with $C_N=\|e\|_1 n^N$. [Uniform bound from the halving inequality](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l169-le_of_halving) · [Lean source · Combining the two ranges of the translation scale](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=29#L26)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=39#L19)

### L41 realWeil_vacVector_zero

The Weil vacuum normalization gives $\overline{\Delta_0(u)}(\omega_0(u)e)(0)=1$. Since $\overline{\Delta_0(u)}=\det u_{--}$, we obtain $(\omega_0(u)e)(0)=(\det u_{--})^{-1}$. [Vacuum normalization of the Weil multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem) · [Lean source · The negative-block determinant](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=42#L41)

### L46 fockMatrixCoeff

For $u$, $Q$, and $P$, define the matrix coefficient $C_u(Q,P)=\langle v_Q,\omega_0(u)v_P\rangle$. It is conjugate-linear in $Q$ and linear in $P$. [Lean source · Matrix coefficients between polynomial vectors](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=46#L44)

### L48 fockMatrixCoeff_raiseOp_lowerOp

Take real-parameter translations in the direction $v=c e_j$. Weil covariance and Heisenberg invariance of the inner product give

$$
\left\langle v_Q,\omega_0(u)U(tv)v_P\right\rangle
=\left\langle U(-tuv)v_Q,\omega_0(u)v_P\right\rangle .
$$

Differentiate both sides at $0$ using the infinitesimal translation $D(v)=\sum_i(v_i A_i-\overline{v_i}\varepsilon_i B_i)$. Conjugate-linearity in the first argument on the right gives

$$
\begin{aligned}
c\,C_u(Q,A_jP)-\bar c\,\varepsilon_j C_u(Q,B_jP)
={}&c\sum_i u_{ij}\varepsilon_i C_u(B_iQ,P)\\
&-\bar c\sum_i\overline{u_{ij}}C_u(A_iQ,P).
\end{aligned}
$$

Substitute $c=1$ and $c=i$. Adding and subtracting the resulting equations after dividing the latter by the imaginary unit separates the coefficients of $c$ and $\bar c$. We obtain

$$
\begin{aligned}
C_u(Q,A_jP)&=\sum_i u_{ij}\varepsilon_i C_u(B_iQ,P),\\
\varepsilon_j C_u(Q,B_jP)&=\sum_i\overline{u_{ij}}C_u(A_iQ,P).
\end{aligned}
$$

[Lean source · Differentiation and separation of the two operator identities](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=56#L48)

### L58 realInner_X_mul

At $u=1$, the form $C_1$ is the model inner product. For a positive coordinate, substitute $A_i=X_i,B_i=\partial_i$ in L48. For a negative coordinate, use $A_i=-\partial_i,B_i=X_i$ and cancel the two negative signs. Both cases give $C_1(Q,X_iP)=C_1(\partial_iQ,P)$. Taking conjugates gives $\langle v_{X_iP},v_Q\rangle=\langle v_P,v_{\partial_iQ}\rangle$. [Lean source · Multiplication by a variable is adjoint to differentiation](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=60#L58)

### L64 realInner_polyVector

The vacuum reproducing identity gives $\langle e,v_Q\rangle=Q(0)$. For a constant polynomial $c$ this gives $\langle v_c,v_Q\rangle=\bar cQ(0)$. By L58, multiplication by $X_i$ in the first argument becomes differentiation by $\partial_i$ in the second. Iterate on each monomial and sum by sesquilinearity to obtain the Fischer inner product

$$
\langle v_P,v_Q\rangle=(\overline P(\partial)Q)(0).
$$

Here $\overline P$ conjugates the coefficients alone. [Multiplication and differentiation in the Fischer pairing](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l169-fockpairing_monomial "Starts at the first subsection for these definitions or lemmas") · [Lean source · Identifying the model inner product by induction](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=67#L62)

### L70 denseRange_polyVector

Each vacuum translate $U(z)e$ has finite moments of all orders, by the finiteness for the vacuum and the moment growth estimate for translation. Weighted approximation by polynomial vectors gives convergence at order zero, namely in the $L^1$ norm. The closed span of polynomial vectors therefore contains all $U(z)e$. The continuous quotient map by this closed span vanishes on all vacuum translates, so it is zero by the lemma that these translates determine a continuous operator. Hence the polynomial vectors are dense. [Simultaneous polynomial approximation in every weighted moment](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l89-exists_tendsto_weightednorm) · [Vacuum translates determine continuous operators](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l208-heisenbergisvacuumhom_ext) · [Lean source · The quotient by the closed polynomial span](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=75#L69)

### L80 complexLinearPart

Partition $u=\begin{pmatrix}a&b\\ c&d\end{pmatrix}$ into positive and negative coordinates. Put $L_u=P_+uP_++P_-\bar uP_-$, with $\bar u$ denoting entrywise conjugation. Thus $L_u$ is block diagonal with positive block $a$ and negative block $\bar d$. [Lean source · The two sign projections](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=81#L78)

### L86 Invertibility of the complex-linear block

The right side of the real Weil cocycle identity is $1$, so the multiplier $\Delta_0(u)=\overline{\det d}$ is nonzero. The complementary principal-minor identity and the unitary inverse formula give $\det a=(\det u)\overline{\det d}$. Thus the determinant of the positive block is also nonzero. In particular $\det L_u=\det a\cdot\overline{\det d}\ne0$, giving an inverse for $L_u$. [Complementary principal minors of a unitary matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l173-uprincipalminor_compl) · [Lean source · Nonvanishing of the two block determinants](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=90#L86)

### L92 harmonic_induction

Let $S$ be a complex subspace of polynomials containing $1$. Suppose $X_jP\in S$ whenever $P\in S$ and every $\partial_i$ with $r(i,j)$ kills that polynomial. Given $\partial_i\partial_jP=0$ for every related pair, split $P$ into homogeneous components. Each still satisfies the condition since the second derivative lowers each nonzero homogeneous term by exactly two degrees.

Induct on the homogeneous degree. The constant terms belong to the space by $1\in S$. Take degree $m>0$. Each $\partial_jP$ satisfies the harmonic condition since the partial derivatives commute, and has lower degree, so belongs to $S$ by induction. For each $i$ with $r(i,j)$ it is killed by $\partial_i$. Thus $X_j\partial_jP\in S$. Euler's identity $\sum_j X_j\partial_jP=mP$ and $m\ne0$ give $P\in S$. Sum the homogeneous components to conclude. [Lean source · Induction on homogeneous degree](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=99#L92)

### L105 fockMatrixCoeff_X_mul

Suppose $u_{ik}=0$ whenever $d_i\ne d_k$. Fix $j$ and set $I_j=\{i:d_i=d_j,\ \varepsilon_i=\varepsilon_j\}$. Also suppose each $\partial_k$ with the same label and sign opposite to that of $j$ kills $Q$. Write $\ell_k=C_u(X_kQ,P)$ and $r_i=C_u(Q,\partial_iP)$. Apply L48 at $i\in I_j$. For $\varepsilon_j=1$, use the second identity. The opposite-sign terms with $A_kQ=-\partial_kQ$ vanish, leaving $r_i=\sum_{k\in I_j}\bar u_{ki}\ell_k$. For $\varepsilon_j=-1$, use the first identity. The opposite-sign terms with $B_kQ=\partial_kQ$ vanish and the two negative signs cancel, leaving $r_i=\sum_{k\in I_j}u_{ki}\ell_k$.

These are the equations of $r=L_u^*\ell$ on the block $I_j$, since the positive block of $L_u$ comes from $u$ and the negative block comes from $\bar u$. The matrix $L_u$ is block diagonal by label and sign, so its inverse has the same block structure. With $A=L_u^{-1}$ this yields

$$
C_u(X_jQ,P)=\sum_i\overline{A_{ij}}\,C_u(Q,\partial_iP).
$$

[Lean source · Solving within the label and sign block](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=112#L101)

### L121 fockMatrixCoeff_eq_realInner

Retain the label-block hypothesis of L105. Let $\mathcal K$ be the space of polynomials killed by each $\partial_i\partial_j$ with the same label and opposite signs. Write $D=\det u_{--}$ and $A=L_u^{-1}$, and use $S_A$ for the substitution $X_j\mapsto\sum_i A_{ij}X_i$. We prove for all $P,Q\in\mathcal K$ that

$$
C_u(Q,P)=D^{-1}\langle v_{S_A Q},v_P\rangle .
$$

First fix $Q=1$. The vacuum coefficient L41 gives the value at $P=1$. In the multiplication step of L92, suppose all the same-label opposite-sign derivatives vanish on $P$. Unitarity gives $C_u(1,X_jP)=\overline{C_{u^{-1}}(X_jP,1)}$. The inverse preserves the label blocks. Apply L105 to $u^{-1}$. Its right side vanishes since $\partial_i1=0$. The target inner product also vanishes because $\langle e,v_{X_jP}\rangle=(X_jP)(0)=0$. By L92 this proves the formula for $Q=1$ and all $P\in\mathcal K$. [Lean source · The vacuum case and induction in the second argument](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=128#L121)

Now apply L92 to $Q$, with the induction hypothesis quantified over all $P\in\mathcal K$. By L105, $C_u(X_jQ,P)$ becomes $\sum_i\overline{A_{ij}}C_u(Q,\partial_i P)$. Each $\partial_i P$ still belongs to $\mathcal K$, so use the induction hypothesis in each term. By L58, moving each $\partial_i$ to the first argument changes it to $X_i$. Conjugate-linearity in that argument makes the sum $D^{-1}\langle v_{(\sum_i A_{ij}X_i)S_A Q},v_P\rangle$, which is the target expression for $X_jQ$. The two inductions prove the formula. [Lean source · Induction in the first argument](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=130#L125)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=130#L121)
