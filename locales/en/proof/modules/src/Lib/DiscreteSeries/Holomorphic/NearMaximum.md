# A first-minimum bound near the maximum of a rapidly decreasing holomorphic form

### L27 exists_near_max

Let $F$ be a nonzero rapidly decreasing automorphic form of purely imaginary integral level $\varsigma$ at the finite places. At every archimedean embedding $w$, assume $0<\operatorname{Im}\Phi_w(\varsigma)\le c$. Order positive coordinates before negative ones. Each coordinate of the holomorphic weight $u_w$ has absolute value at most $B$, and any positive-block weight plus $1$ is at most any negative-block weight. Assume $B\ge2,c\ge1$. We seek a point $z$ with $0<|F(z)|$ and $|F|\le2|F(z)|$ everywhere, such that whenever $|F(g)|\ge|F(z)|$, the lattice moved by $g$ has first minimum at least $(Bc)^{-1/2}$. [Lean source · Hypotheses and explicit bound for the first minimum](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=31#L22)

**Factor the complex rank-one perturbation.** Fix an archimedean place, put $S=\operatorname{diag}(\varepsilon_j)$ and $M=I-tvv^*S$, and assume $v^*Sv=0$. Suppose $y>1$, $0<\eta\le1/2$, and $1-\operatorname{Re}(t)\|v\|^2=y-\eta$. We want $M=h b$ with $h^*S h=S$ and with $b$ invertible upper triangular for the order $o$. Put

$$
\tau=2\operatorname{Re}(t),\quad x_j=\varepsilon_j|v_j|^2,\quad
p(a)=1-\tau\sum_{o_j<a}x_j,\qquad
L_j=\log p(o_j+1)-\log p(o_j).
$$

Because the positive signs come first and $\sum_j x_j=0$, each partial sum lies between $0$ and $\|v\|^2/2$. Thus $p(a)\ge\min(1,y-\eta)>0$. Set $r_j=e^{-L_j/2}/p(o_j)$ and $\beta_j=\varepsilon_j\bar v_j r_j$. Take the upper triangular matrix $C$ with diagonal entries $r_jp(o_j)$ and entries $C_{ij}=\tau v_i\beta_j$ when $o_i<o_j$. The diagonal entries are nonzero. The $j$th component of $v^*SC$ is $\beta_j(\tau\sum_{o_i<o_j}x_i+p(o_j))=\beta_j$, giving $v^*SC=\beta$. [Lean source · Positive pivots and the triangular matrix](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=97#L80)

Isotropy gives $M^*SM=S-\tau Svv^*S$, hence $C^*M^*SMC=C^*S(C-\tau v\beta)$. The strictly upper triangular part of the matrix in parentheses is zero, so the right-hand side has zero entries at $o_i<o_j$. The diagonal entries are $\varepsilon_j r_j^2p(o_j)p(o_j+1)=\varepsilon_j$. Hermitian symmetry determines the other entries. This makes $h=MC$ unitary for $S$ and gives $b=C^{-1}$. [Lean source · Hermitian form after the triangular correction](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=118#L110)

**Bound the weight of the triangular factor.** The diagonal moduli of $b$ are $e^{L_j/2}$, so $\log|\operatorname{diagChar}(u_w,b)|=\tfrac12\sum_j u_{w,j}L_j$. Telescoping in the chosen order gives $\sum_jL_j=0$ and $\sum_{\varepsilon_j=1}L_j=\log(y-\eta)$. When $\tau\le0$, we have $L_j\ge0$ on the positive block and $L_j\le0$ on the negative block. The weight gap of at least $1$ between the blocks and the zero total give $\sum_j u_{w,j}L_j\le-\log(y-\eta)$. If there is only one block, then $v=0$ and every $L_j=0$, so the same inequality holds. When $\tau>0$, the signs reverse and $|u_{w,j}|\le B$ gives $\sum_j u_{w,j}L_j\le-2B\log(y-\eta)$. Since $y-\eta>1/2$, we have $\log y-\log(y-\eta)\le2\eta$. Both cases give

$$
|\operatorname{diagChar}(u_w,b)|\le e^{2B\eta}/\sqrt y.
$$

[Lean source · Diagonal character estimate using the signs and the weight bound](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=109#L98)

**A short vector gives a periodic holomorphic curve.** Let $M_F=\sup_g|F(g)|$. Rapid decrease and $F\ne0$ make this supremum finite and positive. Choose $z$ with $|F(z)|>M_F/2$. Suppose $|F(g)|\ge|F(z)|$ and the first minimum is smaller than $(Bc)^{-1/2}$. Since this threshold is at most $1$, there is a nonzero vector $v$ in the moved lattice with $\|v\|_{\rm arch}^2<1/(Bc)$. Two lattice vectors whose norms have product below $1$ have zero integral Hermitian pairing. Apply this to $v$ and itself to obtain isotropy. Let $Y$ be the associated adelic vector. Consider the transformation

$$
t_\varsigma=I-\varsigma\,YY^*S
$$

It preserves the Hermitian form by $\bar\varsigma=-\varsigma$ and isotropy. Conjugation by $g$ puts the transformation in the rational automorphy group. At the finite places the integrality of the lattice puts its component in the level-$\varsigma$ subgroup. Left automorphy and right level invariance imply that $F(g(h,1))$ is invariant under left multiplication of the archimedean variable $h$ by $(t_\varsigma)_\infty$. [Lean source · Isotropic vector from the first minimum and level invariance](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=52#L36) · [Pairing vanishes when the product of norms is below $1$](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one)

On the upper half-plane take the matrix curve

$$
X_w(\zeta)=I-\Phi_w(\varsigma)(\zeta-i)Y_wY_w^*S,\qquad
a_w=\|Y_w\|^2\operatorname{Im}\Phi_w(\varsigma).
$$

Each $a_w>0$ because a nonzero lattice vector stays nonzero under a field embedding and an invertible matrix. Also $\sum_w a_w\le c\|v\|_{\rm arch}^2<1/B$. At $\zeta$ take $\eta=a_w\le1/2$ and $y=1+a_w\operatorname{Im}\zeta>1$. Since $\Phi_w(\varsigma)$ is purely imaginary, the real-part condition for the perturbation reads $1-\operatorname{Re}(\Phi_w(\varsigma)(\zeta-i))\|Y_w\|^2=y-\eta$. The triangular factorization therefore applies. The holomorphic weight condition gives an extension $\phi$ that is analytic at each such tuple and satisfies $\phi(X(\zeta))=(\prod_w\operatorname{diagChar}(u_w,b_w))F(g(h,1))$ when $X_w(\zeta)=h_w b_w$. Thus $\zeta\mapsto\phi(X(\zeta))$ is holomorphic and satisfies

$$
|\phi(X(\zeta))|
\le M_F\prod_w\frac{e^{2Ba_w}}{\sqrt{1+a_w\operatorname{Im}\zeta}}
\le e^2M_F.
$$

As $\operatorname{Im}\zeta\to\infty$, the first bound tends to zero. Since $(Y_wY_w^*S)^2=0$, we have $X_w(\zeta+1)=(t_\varsigma)_wX_w(\zeta)$. Keep the factor $b_w$ and multiply $h_w$ on the left by the archimedean component. The invariance just proved makes $\phi(X(\zeta))$ periodic with period $1$. [Lean source · Matrix curve, holomorphic extension, and uniform bound](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=67#L53) · [Lean source · Periodicity from the rank-one square-zero matrix](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=79#L76)

**Apply the Schwarz lemma on the disk.** Put $q=e^{2\pi i\zeta}$. The periodic function descends to a holomorphic function on the punctured unit disk. Its bound and its limit at the cusp give an extension with value zero at $q=0$. The Schwarz lemma bounds its modulus by $e^2M_F|q|$. At $\zeta=i$ we have $X(i)=I$, so $|F(g)|\le e^{2-2\pi}M_F<M_F/2$, contradicting the choice of $g$. Thus every point at or above the chosen near-maximum value satisfies the bound for the first minimum. [Lean source · Extension to the centre and Schwarz lemma at $q(i)$](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=75#L62)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=118#L27)
