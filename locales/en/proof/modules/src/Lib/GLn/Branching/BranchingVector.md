# Norms on the Weyl lattice and denominators of branching vectors

Write $b_i^\kappa$ for the standard minor basis of shape $\kappa$, $e_\kappa(y)=(b_i^\kappa(y))_i$ for its evaluation vector on the matrix tuple $y$, and $G_\kappa$ for the integral Gram matrix. The polynomial $\mathrm{toPoly}_\kappa(\xi)$ associated to a vector $\xi$ has column coordinates $G_\kappa\xi$ in the standard basis. The kernel $K_\kappa(z,y)$ takes the leading minor of the corresponding block of $y^{\mathsf T}z$ for each column height and multiplies these minors with powers given by the number of columns. [The kernel and evaluation vector](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l91-topoly_weyleval)

### L23 weylNormSq

Define $\|\xi\|_\kappa^2=\Re(\xi^*G_\kappa\xi)$ on the complex coordinate space, with $\xi^*$ denoting conjugate transpose and $G_\kappa$ mapped from integer to complex entries. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=23#L19)

### L25 weylNormSq_nonneg

The integral Gram matrix is positive definite over the complex numbers, so its quadratic form is real and nonnegative. Taking the real part gives $\|\xi\|_\kappa^2\ge 0$. [Positive definiteness of the Gram matrix](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=26#L25)

### L28 weylNormSq_smul

For $t\in\mathbb C$, substitute $t\xi$ into the quadratic form. Factoring out $\bar t$ on the left and $t$ on the right gives the real factor $|t|^2$. It can be moved outside the real part, giving $\|t\xi\|_\kappa^2=|t|^2\|\xi\|_\kappa^2$. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=29#L28)

### L31 weylNormSq_comp_smul

Let $\sigma:\mathbb C\to\mathbb C$ preserve multiplication. The coordinate identity $\sigma(t\xi_i)=\sigma(t)\sigma(\xi_i)$ lets us apply scalar homogeneity to $\sigma(t)$ and $\sigma\circ\xi$. This gives $\|\sigma\circ(t\xi)\|_\kappa^2=|\sigma(t)|^2\|\sigma\circ\xi\|_\kappa^2$. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=32#L31)

### L36 PolyRep.analyticOnNhd_evalMat

Each matrix entry is a continuous complex-linear functional of the matrix. Evaluating the polynomial $P$ on these functionals requires only finitely many sums and products, so the resulting function is entire on the complex matrix space. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=37#L36)

### L41 PolyRep.zariski_dense_unitary

Suppose the complex polynomial $P$ vanishes on every tuple of unitary matrices. For any matrix tuple $X$, write $X=A+iB$, where $A=(X+X^*)/2$ and $B=(X-X^*)/(2i)$ are tuples of Hermitian matrices. Consider the entire function

$$
F(s)=P\!\left(\exp\big(i(-sA+B)\big)\right),\qquad s\in\mathbb C.
$$

For real $s$, the expression in the matrix exponential is skew-Hermitian, so the exponential is unitary and $F(s)=0$. The one-variable identity theorem gives $F(i)=0$. Since $i(-iA+B)=X$, this shows $P(\exp X)=0$ for every $X$. The derivative of the matrix exponential at zero is the identity. Its surjectivity makes the exponential locally open, so $P$ vanishes near the identity matrix. The holomorphic identity theorem makes $P$ zero throughout the matrix space. [Vanishing via a surjective derivative](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l30-eq_zero_of_submersion) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=47#L39)

### L49 PolyRep.posDef_cauchy_schwarz

If the complex matrix $M$ is positive definite, then $\langle x,y\rangle_M=x^*My$ is an inner product. Applying Cauchy–Schwarz in it and squaring gives $|x^*My|^2\le\Re(y^*My)\Re(x^*Mx)$. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=52#L49)

### L54 PolyRep.coe_weylNormSq

Positive definiteness makes $\xi^*G_\kappa\xi$ a nonnegative real number. Its imaginary part vanishes, so including $\|\xi\|_\kappa^2$ into the complex numbers recovers the quadratic form. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=55#L54)

### L57 PolyRep.star_weylEval

Each product of standard minors has integer coefficients. Complex conjugation fixes those coefficients and preserves addition and multiplication, so $\overline{e_\kappa(y)}=e_\kappa(\bar y)$. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=58#L57)

### L62 PolyRep.weylNormSq_weylEval_permArray

Let $P$ be the tuple of permutation matrices for any row numbering. Its entries and hence its evaluation vector are real. The Gram formula gives $\|e_\kappa(P)\|_\kappa^2=K_\kappa(P,P)$. Each component has $P^{\mathsf T}P=I$, so every relevant leading minor is $1$ and the squared norm is $1$. [Kernel at permutation matrices](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l59-polyrepeval_weylkernel_permarray) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=64#L60)

### L69 PolyRep.exists_toPoly_eq_hookNumber_smul

Let $R$ be a commutative ring and $u$ a semi-invariant polynomial of shape $\kappa$. Write $u=\sum_i c_i b_i^\kappa$ and let $F_\kappa=(\langle b_i^\kappa,b_j^\kappa\rangle_{\mathrm F})_{ij}$ be the integral Fischer pairing matrix. Map it into $R$ and set $\zeta=F_\kappa c$. The identity $G_\kappa F_\kappa=H_\kappa I$ gives $G_\kappa\zeta=H_\kappa c$, so $\mathrm{toPoly}_\kappa(\zeta)=H_\kappa u$. Here $H_\kappa$ is the hook number. [Gram matrix and Fischer pairing](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l162-weylgram_mul_fockpairing) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=72#L66)

Let row $(p,q)$ of the matrix $C$ contain the integer coordinates of $b_p^\kappa b_q^{\kappa'}$ in the standard basis $b_k^{\kappa+\kappa'}$. Shapes add under multiplication of semi-invariants, giving the required expansion. Over any commutative ring, use the images of these integer coordinates. [Definition of the multiplication matrix](#l82-polyrepcomulmatrix)

### L82 PolyRep.comulMatrix

Rows are indexed by pairs $(p,q)$ of basis indices and columns by indices $k$ of weight $\kappa+\kappa'$. Over $\mathbb Z$, multiply basis polynomial $p$ of weight $\kappa$ by basis polynomial $q$ of weight $\kappa'$. The product belongs to weight $\kappa+\kappa'$, which by `span_nablaBasis` is the image of the basis combination map. Its chosen inverse gives the integer coefficient at $k$, which is mapped into $R$. Injectivity of the combination map makes these coordinates unique. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=83#L82)

### L88 PolyRep.cm_mulVec_weylEval

Evaluate the coordinate expansion of each product at $y$, obtaining $(C e_{\kappa+\kappa'}(y))_{p,q}=b_p^\kappa(y)b_q^{\kappa'}(y)$. Thus $C e_{\kappa+\kappa'}(y)=e_\kappa(y)\otimes e_{\kappa'}(y)$. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=92#L85)

### L99 PolyRep.vecMul_comulMatrix_eq_iff

Let $R$ be an infinite integral domain. For standard basis coordinate columns $a,b$, the coordinate column of the product of the two polynomials is $C^{\mathsf T}(a\otimes b)$. A column $x$ equals this column exactly when the polynomial specified by $x$ equals that product. Lean uses row vectors. L88 gives equality of evaluations at every point, and polynomial extensionality over an infinite domain together with linear independence of the basis gives the equivalence. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=102#L96)

### L109 PolyRep.comulMatrix_isometry_and_equivariant

Let $R$ be an infinite integral domain and $g$ a tuple of square matrices of the given ranks. Compute $C^{\mathsf T}(G_\kappa\otimes G_{\kappa'})C$ first on the evaluation vector $e_{\kappa+\kappa'}(y)$. The rightmost $C$ splits it into the two evaluation vectors. Applying their Gram matrices gives the standard coordinates of the kernels $K_\kappa(\cdot,y)$ and $K_{\kappa'}(\cdot,y)$. The leftmost $C^{\mathsf T}$ multiplies those kernels. The exponents on identical minors add, giving precisely $K_{\kappa+\kappa'}(\cdot,y)$. This proves the isometry identity on evaluation vectors.

The Schur matrix of the given shape sends $e_\kappa(y)$ to $e_\kappa(gy)$. Applying $C$ and then acting on the factors therefore agrees on every evaluation vector with acting at shape $\kappa+\kappa'$ and then applying $C$. Linear maps are determined by all their values on evaluation vectors, so

$$
C^{\mathsf T}(G_\kappa\otimes G_{\kappa'})C=G_{\kappa+\kappa'},\qquad
(S_\kappa(g)\otimes S_{\kappa'}(g))C=C S_{\kappa+\kappa'}(g).
$$

[Extensionality on evaluation vectors](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l32-polyrepext_weyleval) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=115#L104)

### L119 PolyRep.hasLeftInv_comulMatrix

For each standard basis product of shape $\kappa+\kappa'$, split its columns at each height in each block into the prescribed counts for shapes $\kappa$ and $\kappa'$. The two factors are integer semi-invariants and hence have integral standard coordinates. Applying $C^{\mathsf T}$ to the tensor of their coordinate columns gives the unit coordinate column of the original basis product. These integral preimages give the columns of a right inverse of $C^{\mathsf T}$. Transposing gives an integral left inverse of $C$. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=122#L117)

### L127 weylNormSq_le_mul_of_toPoly_eq

Suppose $\mathrm{toPoly}_{\kappa+\kappa'}(\zeta)=\mathrm{toPoly}_\kappa(\xi)\mathrm{toPoly}_{\kappa'}(\eta)$. Put $M=G_\kappa\otimes G_{\kappa'}$ and $v=\xi\otimes\eta$. Comparison of the standard basis coordinates gives $G_{\kappa+\kappa'}\zeta=C^{\mathsf T}Mv$. As $C$ has real integral entries, $C^*=C^{\mathsf T}$. Thus $\|\zeta\|_{\kappa+\kappa'}^2=(C\zeta)^*Mv$. The isometry identity gives $(C\zeta)^*M(C\zeta)=\|\zeta\|_{\kappa+\kappa'}^2$, and the tensor pairing gives $v^*Mv=\|\xi\|_\kappa^2\|\eta\|_{\kappa'}^2$. Cauchy–Schwarz yields

$$
\|\zeta\|_{\kappa+\kappa'}^4
\le \|\zeta\|_{\kappa+\kappa'}^2\|\xi\|_\kappa^2\|\eta\|_{\kappa'}^2.
$$

If the squared norm on the left is positive, cancel it. If it is zero, the desired inequality follows from nonnegativity of the right side. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=134#L124)

### L149 PolyRep.newRowOrder

For each block, the equivalence $\iota:n\sqcup\{*\}\simeq N$ identifies the original rows and the added row. Give the added row position $i$ and fill the remaining positions in the original fixed order. Deleting position $i$ leaves the original numbering, so the construction gives a bijection. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=151#L147)

### L155 PolyRep.branchVector

Let $P_{\mathrm{first}}$ and $P_{\mathrm{last}}$ be the permutation tuples putting the added row first and last, respectively. The branching polynomial is $K_\gamma(\cdot,P_{\mathrm{first}})K_\kappa(\cdot,P_{\mathrm{last}})$. Both factors use the same block matrix variables. [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=156#L153)

### L158 PolyRep.rowSubst_branchVector

In each block $\tau$, let $s_\tau$ scale the added row and fix the others. The added row comes first in the first kernel, so every positive-height minor there contains it. The factor from scaling is $s_\tau^{\lambda_\tau^\gamma(0)}$, with $\lambda_\tau^\gamma(j)=\sum_{j<h<|N_\tau|}\gamma_\tau(h)$. The added row comes last in the second kernel and all relevant heights are below $|N_\tau|$, so the second kernel is unchanged. Taking the product over blocks gives the stated character. [Row weights of permutation-matrix kernels](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l73-polyreprowsubst_weylkernel_permarray) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=162#L158)

### L168 PolyRep.exists_smul_weylKernel_mul_eq_toPoly

Let $p$ be the fixed row numbering and let $f$ be a numbering with $p_\tau(a)\le f_\tau(a)+1$. Assume $\kappa'_\tau(h)=0$ for $h<q$ and $\kappa_0=\gamma+\kappa'$ on the relevant heights $0<h<|n_\tau|$. Write $P_f,P_p$ for the corresponding permutation tuples. We seek a positive integer $c$ and integral vector $\eta$ such that

$$
\mathrm{toPoly}_{\kappa_0}(\eta)
=c\,K_\gamma(\cdot,P_f)K_{\kappa'}(\cdot,P_p),
\qquad
c\le (L^L)^3\quad\text{if}\quad
\sum_\tau\sum_{q\le h<|n_\tau|}h\kappa_{0,\tau}(h)\le L.
$$

**Separate the short and tall columns.** Set $\beta_\tau(h)=\gamma_\tau(h)$ for $0<h<\min(q,|n_\tau|)$ and zero otherwise, and put $\alpha=\kappa_0-\beta$. The kernel product factors as $K_\beta(\cdot,P_f)Q$, where $Q$ is the product of tall-column minors of shape $\alpha$. Take $c=H_\alpha$. Its positivity and bound follow from the hook number lemma since the total box count of $\alpha$ comes from the tall columns. L69 first gives an integral vector $\zeta$ with $\mathrm{toPoly}_{\kappa_0}(\zeta)=H_{\kappa_0}K_\beta Q$. [Hook number bound](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l112-hooknumber_le) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=182#L168)

**Identify the short-column tensor factor.** Put $C=C_{\beta,\alpha}$. Fix a block $\tau$ and row $a$, and scale that row by $2$. The row degree of the product is $w_a=\lambda_\tau^\gamma(f_\tau(a))+\lambda_\tau^{\kappa'}(p_\tau(a))$. Equivariance and injectivity of $\mathrm{toPoly}$ give eigenvalue $2^{w_a}$ on $\zeta$. By equivariance of $C$, each nonzero coordinate $(i,j)$ of $C\zeta$ corresponds to two tableaux whose degrees at this row sum to $w_a$.

If $\lambda_\tau^\beta(f_\tau(a))>0$, then $f_\tau(a)\le q-2$ and thus $p_\tau(a)\le q-1$. Both positions are below all tall-column heights, giving $w_a=\lambda_\tau^\beta(f_\tau(a))+\lambda_\tau^\alpha(0)$. A tableau uses each row at most once per column, so the tall-column coordinate $j$ has degree at most $\lambda_\tau^\alpha(0)$ there. The short-column coordinate $i$ therefore has degree at least $\lambda_\tau^\beta(f_\tau(a))$. The bound also holds when its right side is zero.

Fix $j$ and let $v_j$ be the short-column slice of $C\zeta$. The linear functional $\phi_j(b)=\langle\mathrm{toPoly}_\beta(v_j),b\rangle_{\mathrm F}$ takes the value $H_\beta(v_j)_i$ on $b_i^\beta$. The row weight condition and the basis evaluation lemma give $\phi_j(b_i^\beta)=\phi_j(K_\beta)e_\beta(P_f)_i$. The kernel $K_\beta$ has an integral basis expansion, so $\phi_j(K_\beta)$ is divisible by $H_\beta$. Cancel $H_\beta>0$ to obtain $C\zeta=e_\beta(P_f)\otimes a$, where $a$ is an integral column. [Row degree bound](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l31-sum_tableauweight_le) · [Evaluation lemma for the standard basis](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l65-map_nablabasis_eq_mul_weyleval) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=194#L183)

**Use an integral left inverse to cancel the extra hook number.** Isometry of $C$ and coordinate multiplication give $\mathrm{toPoly}_{\kappa_0}(\zeta)=K_\beta\,\mathrm{toPoly}_\alpha(a)$. Since $K_\beta(P_f)=1$, cancel the nonzero $K_\beta$ in the integral polynomial ring to obtain $\mathrm{toPoly}_\alpha(a)=H_{\kappa_0}Q$. Fischer pairing with each tall-column basis element $b_j^\alpha$ gives $H_\alpha a_j=H_{\kappa_0}u_j$, where $u_j=\langle Q,b_j^\alpha\rangle_{\mathrm F}\in\mathbb Z$. Thus $H_\alpha C\zeta=H_{\kappa_0}(e_\beta(P_f)\otimes u)$. With an integral left inverse $D$ of $C$, set $\eta=D(e_\beta(P_f)\otimes u)$ to get $H_\alpha\zeta=H_{\kappa_0}\eta$. Apply $\mathrm{toPoly}_{\kappa_0}$ and cancel $H_{\kappa_0}>0$ to obtain the result. [Reading coordinates from the Fischer pairing](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l135-fockpairing_topoly_nablabasis) · [Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=201#L195)

[Lean source](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=201#L168)
