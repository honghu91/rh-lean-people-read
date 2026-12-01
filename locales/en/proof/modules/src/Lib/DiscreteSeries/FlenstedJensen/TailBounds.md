# Lipschitz bounds for a discrete-series coefficient and Haar tail integrals

Let the matrix size be $N\ge1$, and suppose the parameter $\ell$ satisfies the large gap condition and $|\ell_i|\le L$. Write $\psi$ for the lowest $K$-type coefficient, $d$ for the formal degree, and $\beta=N+L+1$. Use the operator norm for matrices. The lower bound for $\psi$ near the identity will give bounds for the volume of norm balls and the tail integral. [Proof · Tail integral from growth of norm balls](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le)

### L18 norm_dsCoeff_sub_le

For $x,g$ in the unitary group of the diagonal form, set $A=g-I$. If $\|A\|\ge1$, use $|\psi|\le1$ to get $|\psi(xg)-\psi(x)|\le2\le100\beta^5\|A\|$. Now suppose $\|A\|<1$. For $0\le t\le1$ take

$$
B_t=I+\frac{1-t}{2}A,\qquad
C_t=\left(I+\frac{1+t}{2}A\right)B_t^{-1}=I+tAB_t^{-1}.
$$

The matrix $B_t$ is invertible and $\|B_t^{-1}\|\le2$ by the geometric inverse series. From $g^*Jg=J$ we get $A^*J+JA=-A^*JA$, so $(I+sA)^*J(I+sA)=J+(s^2-s)A^*JA$. With $s=(1\pm t)/2$, the numerator and denominator have the same Gram matrix. Hence $C_t$ preserves $J$ and connects $I$ to $g$. [Lean source · Construct the connecting path in the unitary group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=30#L16)

Differentiate $C_t=I+tAB_t^{-1}$ to get

$$
C_t'=AB_t^{-1}+\frac{t}{2}AB_t^{-1}AB_t^{-1}.
$$

It follows that $\|C_t'\|\le4\|A\|$. Also $\|C_t^{-1}\|=\|C_t\|\le3$, so the right-derivative factor $X_t=C_t^{-1}C_t'$ has norm at most $12\|A\|$. The coefficient's generating vector has norm one. The first-order filtration bound shows that applying $X_t$ to it gives a vector of norm at most $(N+1)^4(L+N+1)\|X_t\|$. Evaluation of the coefficient is bounded by the vector norm, so the derivative of the coefficient along $xC_t$ has absolute value at most $12\beta^5\|A\|$. Integrating over $[0,1]$ gives the claimed upper bound $100\beta^5\|g-I\|$. [Filtration bound for a first right derivative](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l68-hcparamiskhighestnorm_apply_le_of_mem_filtration) · [Lemma · Norm of the generator and bound for coefficient evaluation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l164-isunitarycasimirge_dsaction) · [Lean source · Bound the inverse, path derivative, and coefficient derivative](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=42#L31)

[Lean source · proof](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=42#L18)

### L44 half_le_norm_dsCoeff

Suppose $\beta'\ge N+L+1$ and $\|g-I\|\le(200(\beta')^5)^{-1}$. Apply the preceding bound with $x=I$ to get $|\psi(g)-1|\le100(N+L+1)^5/(200(\beta')^5)\le1/2$. The reverse triangle inequality gives $|\psi(g)|\ge1/2$. [Lean source · The value at the identity and the Lipschitz bound](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=47#L44)

### L49 measure_ball_le_integral_dsCoeff

Let $j:S\to U(\operatorname{diag}\varepsilon)$ be a group homomorphism, let $\nu$ be right invariant, and suppose $|\psi(j(s))|^2$ is integrable. Set $D=200\beta^5$. The lower bound gives $4|\psi(j(s))|^2\ge1$ on $\|j(s)-I\|\le1/D$. Hence this small ball has measure at most $\int_S4|\psi(j(s))|^2d\nu(s)$. For $R\ge1$, apply the norm-ball covering lemma with $K=2000\beta^6R^2\ge3DR^2$ to get

$$
\nu\{s:\|j(s)\|\le R\}
\le (2000\beta^6R^2)^{2N^2}\int_S4|\psi(j(s))|^2\,d\nu(s).
$$

[Lower bound by one-half near the identity](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l44-half_le_norm_dscoeff) · [Proof · Cover the norm ball with translates of a small neighborhood](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering) · [Lean source · Control the measure of the small ball by the square integral](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=55#L49)

### L59 integral_tail_le

Apply the preceding result to the unitary group and its identity homomorphism. The positive formal degree $d$ is the reciprocal of the coefficient's square integral, so $\int |\psi|^2=1/d$. Thus for $u(g)=\|g\|\ge1$ we get

$$
\operatorname{vol}\{u\le R\}\le (2000\beta^6 R^2)^{2N^2}\frac{4}{d}.
$$

For the integer $c>8N^2$ one has $c/(c-4N^2)\le2$. Apply the layer-cake integral to $u^{-c}$ and use the sublevel-set volume bound. Multiplying by $d\,2^c$ yields

$$
\int d\left(\frac2{\|g\|}\right)^c\,dg
\le 8(2000\beta^6)^{2N^2}2^c .
$$

Thus the decay function is integrable with the indicated explicit bound. [Definition of the formal degree](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l118-hcparamformaldegree) · [Positivity of the formal degree](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l104-formaldegree_pos) · [Proof · Integrate a polynomial bound on sublevel-set volumes](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l97-integral_rpow_neg_le_of_layers) · [Lean source · Normalize by the formal degree and apply layer-cake integration](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=66#L57)
