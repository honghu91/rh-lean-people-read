# Euler's addition formula for the CM formal parameter

### L19 CMLattice.multiPhiRing

Let $Y$ be the Taylor series of $\phi$. For each $i$, substitute the linear form $\sum_x\mu_{i,x}z_x$ into $Y$ to obtain a series $Y_i$ with zero constant term. Map the coefficients from the valuation ring of $\mathbb C_p$ to $\mathbb C_p$, then substitute $Y_i$ for the $i$th variable. The vanishing constant terms make the substitutions well-defined. The multivariate subring in the definition is the image of this ring homomorphism. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean&view=source&end=20#L19)

### L23 CMLattice.subst_mem_multiPhiRing

Choose a univariate series $g$ over the valuation ring with $v=g(Y)$. Regard $g$ as a multivariate series in the $i$th variable alone. Its coefficients are still in the valuation ring and the substitution of L19 gives $g(Y_i)$. Compatibility with coefficient maps and associativity of substitution identify this with the series obtained by substituting the same linear form into $v$. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean&view=source&end=25#L23)

### L29 CMLattice.translatedWpDeriv_add_mem_multiPhiRing

Let $X_i,Y_i$ be the series for the two translated Weierstrass coordinates at $z_i$, put $a=\iota_p(a_1)$, and set $m=X_0X_1$. By L23, `taylorVia_translatedWp_mem_phiSeriesRing`, and the parameter's generator property, $X_i,Y_i$ belong to the target ring. Since $|a|\le1$, the constant series $a$ also belongs to it. The target ring is local as an image of the power series ring over the valuation ring. The constant term of $m$ is zero, so the constant term homomorphism shows it is a nonunit. Thus `IsLocalRing.isUnit_one_sub_self_of_mem_nonunits` gives $u=(1-m)^{-1}$ in the same ring. [Substitution of univariate series along linear forms](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean#l23-cmlatticesubst_mem_multiphiring) · [Integrality of the translated first coordinate](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l293-cmlatticetaylorvia_translatedwp_mem_phiseriesring) · [The series generator property](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l290-cmlatticeisseriesgenerator_translatedwpderiv)

Define
$$
\begin{aligned}
F={}&(1+mu)^2\bigl((1+m)(Y_0+Y_1)-aY_0Y_1\bigr)\\
 &+u^3\bigl((3+m)(X_0+X_1)+a^2m\bigr)
       \bigl(X_0Y_1+X_1Y_0+am\bigr).
\end{aligned}
$$
Closure under the ring operations gives membership of $F$ in the target ring. To identify it as a formal series, put $D=\partial_{z_0}-\partial_{z_1}$. The derivative formulas give $DX_i=(-1)^i(2Y_i+aX_i)$ and $DY_i=(-1)^i(1+3X_i^2-aY_i)$. Differentiating $u(1-m)=1$ gives $Du=u^2Dm$. Apply the product rule to $DF$, substitute these derivative identities, and reduce using the two curve equations $Y_i^2+aX_iY_i=X_i^3+X_i$ and $u(1-m)=1$. The result is $DF=0$. The operator $D$ also annihilates $Y$ after substitution of $z_0+z_1$. On setting $z_0=0$, both $X_0,Y_0$ vanish, so $F$ and the substituted series both evaluate to $Y_1$. [The Taylor-series equation of the curve](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l81-cmlatticetaylorvia_curve_eq) · [Derivative of the first coordinate](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l86-cmlatticederivative_taylorvia_translatedwp) · [Derivative of the second coordinate](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l91-cmlatticederivative_taylorvia_translatedwpderiv)

Two series with the same image under $D$ and the same restriction at $z_0=0$ are equal by induction on the exponent of $z_0$. If their coefficients agree through exponent $r$, compare the coefficients at that exponent in the equality for $D$. The $\partial_{z_1}$ contributions already agree, so the $\partial_{z_0}$ terms give $r+1$ times the difference at exponent $r+1$ equal to zero. The coefficient field has characteristic zero, so the coefficients agree there as well. Hence $F=Y(z_0+z_1)$, and the desired series belongs to the ring. [Lean source](/?file=src%2FLib%2FCM%2FLocalHeight%2FEulerAdditionFormula.lean&view=source&end=50#L29)
