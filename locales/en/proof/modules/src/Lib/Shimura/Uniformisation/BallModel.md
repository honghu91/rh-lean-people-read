# The PEL ball model, period maps, and linear action at fixed points

### L25 ballPeriod

The first period coordinate is $(e^{-1}q)^{\mathsf T}Hw_{v_0}$. The next is $q_1(e\overline{w_{v_0}})_2-(e\overline{w_{v_0}})_1q'$, and the component at $v\ne v_0$ is $q_1w_v$. Bilinearity of the dot product, complex linearity of $e$ and real linearity of conjugation show that the formula is complex-linear in $q$ and real-linear in $w$. Assemble the linear map with mk₂'. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=29#L25)

### L33 positiveBall

By definition, $b$ belongs to the positive domain when $x=e^{-1}(1,b)$ satisfies $\operatorname{Re}(x^{\mathsf T}H\bar x)>0$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source#L33)

### L37 formReflection

Define $J_u$ to act by $w\mapsto 2h(u,w)u/h(u,u)-w$, where $h(u,w)=\bar u^{\mathsf T}Hw$. If the denominator is nonzero, the action is $+1$ on $u$ and $-1$ on the kernel of $h(u,-)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source#L37)

### L41 exists_eq_formReflection

By IsReflection, write $J=u r^{\mathsf T}-1$ with $r^{\mathsf T}u=2$. Thus $u\ne0$ and $Ju=u$. Positive definiteness of $HJ$ gives $h(u,u)=\bar u^{\mathsf T}HJu>0$. Hermitian symmetry of the forms gives $h(u,Jw)=h(Ju,w)=h(u,w)$. Substituting $Jw=u(r^{\mathsf T}w)-w$ and dividing by $h(u,u)$ gives $r^{\mathsf T}w=2h(u,w)/h(u,u)$, hence $J=J_u$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=45#L41)

### L50 exists_analyticFamily_positiveBall

Assume the positive domain is connected, the given signed frame has form $H$ at the distinguished place, and $H$ is negative definite on the hyperplane $(e\\bar y)_1=0$. The strict inequality defining the domain comes from a continuous function, so the domain is open. Nonemptiness lets us choose $r(b)$ in it for each parameter $b$, taking $r(b)=b$ on the domain. Write $b'=r(b)$, $x=e^{-1}(1,b')$, $u=\\bar x$ and $a=x^{\\mathsf T}Hu>0$. Let $P_b$ be ballPeriod at $(1,b')$, and $J_b$ the reflection in $u$.

Set $s(w)=(e\overline{w_{v_0}})_1$, $h_b(w)=x^{\mathsf T}Hw_{v_0}$ and $H_v=\Phi_v(\beta)$. To construct $B_b(P_bw,p)$, take the following contribution at $v_0$.
$$
2\pi\operatorname{Im}\Phi_{v_0}(\xi)\,
\bigl(s(w)p_1-e^{-1}(0,p')^{\mathsf T}Hw_{v_0}\bigr),
$$
At $v\ne v_0$ take $2\pi\operatorname{Im}\Phi_v(\xi)\,\overline{w_v}^{\mathsf T}H_vp_v$, then sum over the places. Each term is real-linear in $w$ and complex-linear in $p$. At $p=P_b w$ the real part at the distinguished place, after removing the positive factor, is
$$
|s(w)|^2 a-
(w_{v_0}-\overline{s(w)}u)^*H(w_{v_0}-\overline{s(w)}u).
$$
Expansion gives this expression using $e^{-1}(0,p')=\overline{w_{v_0}}-s(w)x$. The conjugate of the remainder vector has first coordinate zero under $e$. If the remainder is nonzero, the subtracted term is strictly negative by hypothesis. If the remainder is zero and $w_{v_0}\ne0$, then $s(w)\ne0$. Thus the contribution at the distinguished place is strictly positive when $w_{v_0}\ne0$. At other places, positive definiteness of the frame gives strict positivity when $w_v\ne0$. Hence the sum is strictly positive for $w\ne0$. This makes $P_b$ injective, and equal real dimensions give a real-linear isomorphism $Q_b$.

At the distinguished place $h_b(J_bw)=h_b(w)$ and the second coordinate uses the projection $e_2-b'e_1$ that kills $x$. Thus the action by $iJ_b$ there and by $i$ elsewhere becomes multiplication by $i$ under $Q_b$. This proves IsPeriodMap. Use the inverse of $Q_b$ to define $B_b$ by the displayed formula. At $p=Q_by$, the distinguished contribution after removing the positive factor is $s(w)h_b(y)+s(y)h_b(w)-\overline{y_{v_0}}^{\mathsf T}Hw_{v_0}$. The first two terms are symmetric in $w,y$. Hermitian symmetry gives symmetry of the real part for the remaining term and the other places, and the antisymmetric difference divided by $2\pi i$ is polarisationForm. The positive diagonal calculation gives Riemann positivity by isPosRiemann_of_re_pos. The rank-one reflection formula satisfies IsReflection. The period coordinates give the integer action by $\Phi_{v_0}(c)$ in the first coordinate, by its conjugate in the second, and by $\Phi_v(c)$ at the other places. Substituting this action in $B_b$ gives adjoint $\bar c$ for $c$ and the equivalence with the standard action.

On the positive domain, $Q_b w$ locally agrees with the complex-linear period formula in $(1,b)$, so it is holomorphic. Suppose the period derivative in direction $d$ is complex-linear in the $Q_b$ coordinates. Take $w$ with only the distinguished component nonzero, equal to $u$. Then $J_bu=u$ and $s(w)=1$. The second coordinate of the derivative in direction $d$ is $-d$ on $w$ and $id$ on $iw$. Complex linearity requires the latter to be $-id$, so $d=0$. Finally $\beta$ is fixed, and the original formula for $B_b(Q_b w,p)$ is independent of $b$. This gives the analytic family. The condition $r(b)=b$ gives its reflection and period formulas on the domain. [Riemann positivity from positivity on the diagonal](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l128-isposriemann_of_re_pos) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=94#L50)

### L99 exists_ball_chart

The linear functional $y\mapsto a^{-1}y^{\mathsf T}Hu$ takes value $1$ at $\bar u$. Use $c\mapsto c\bar u$ as a right inverse to get a direct sum decomposition, and identify the kernel with BallBase by dimension. This gives $e$ and the two coordinate identities. With $x=e^{-1}(1,b)$ we have $(x-\bar u)^{\mathsf T}Hu=0$. For $0\le t\le1$, $e^{-1}(1,tb)=\bar u+t(x-\bar u)$ and Hermitian symmetry removes the cross terms. Its Hermitian value is $(1-t^2)a+t^2x^{\mathsf T}H\bar x$, which is strictly positive when $b$ lies in the positive domain. Hence the domain is star-convex at $0$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=108#L99)

### L112 exists_roots_eq_erase

The conditions $Y(1,0)=(\nu,0)$ and vanishing of the first coordinate of $Y(0,w)$ give $Y=\nu\oplus N$, where $N$ is the matrix of the restriction to the second factor. By charpoly_prodMap, $\chi_Y=(X-\nu)\chi_N$. Both factors are nonzero. The roots_mul formula adds one copy of $\nu$ to the roots of $\chi_N$ to obtain those of $\chi_Y$. Erasing one copy recovers the former multiset. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=116#L112)

### L120 AnalyticFamily.ballPoint

Use the family's fixed frame and its reflection at $b=p_1$. Take the marked vector of index $i$ to be $Q_b^{-1}((p_2)_i)+P_i$. The signed frame property isSignedFrameFor of $(f.\mathrm{torus}\,b)$ provides the required frame condition at this point. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=122#L120)

### L126 AnalyticFamily.heckeTranslate

For $\gamma\in\mathrm{GU}^+$ take the positive rational similitude factor $c$ with its integral finite adelic unit condition. Change the frame to $g\gamma$ and multiply both $\beta$ and $B$ by $c$. The new frame condition follows by isFrameFor.mul_iff, and the Riemann form and polarisationForm scale by the same factor. Since $c>0$, positivity on the diagonal and Riemann positivity are preserved. The reflection, periods and analytic domain give the same analytic and derivative properties. The adjoint identity is compatible with scaling, and the same equivalence with the standard action applies. The original constancy identity for the form gives the new one after multiplication by $c$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=134#L126)

### L139 exists_ball_family

Take the frame form $\beta$ from $o$ and write $H=\Phi_{v_0}(\beta)$. By L41 its reflection is the reflection in an $H$-positive line $\mathbb C u_0$. Choose $e$ by L99, so $e(\bar u_0)=(1,0)$. The reflection acts as $-1$ on the hyperplane $(e\bar y)_1=0$. Positive definiteness of $HJ_0$ therefore makes $H$ strictly negative on that hyperplane. The positive domain contains $0$ and is connected by star-convexity. L50 gives a family $f$, and the period formula and choice of coordinates give $f.\mathrm{ballPoint}(o.P,0)=o$. For any point with the same frame, conj_eq_smul at similitude factor $1$ gives the same $\beta$. By L41 its reflection is again the reflection in an $H$-positive line. The first coordinate of a conjugate direction vector is nonzero, since otherwise it would lie in the negative definite hyperplane. Normalize the first coordinate to $1$ to get $b$ in the positive domain. Applying $Q_b$ to the marked vectors gives the required parameters.

Now take the hypothesized level isomorphism $z$ at the origin. Put $Z_v=\Phi_v(z)$ and let $\mu$ be the specified eigenvalue. The level and GU similitude conditions give $z^*\beta z=c\beta$ by similitude_and_root_norm, with $r\bar r=c$ for each eigenvalue $r$ in every CM component. The reflection at the origin is the specified eigenreflection and the characteristic polynomial is separable, so $Z_{v_0}u_0=\mu u_0$. The Hermitian similitude identity makes $\bar Z_{v_0}$ preserve the first coordinate line and its coordinate complement in $e$ coordinates. L112 writes it as $\bar\mu\oplus N$, with the eigenvalues of $N$ the conjugates of the other eigenvalues of $Z_{v_0}$. Use $\bar\mu^{-1}N$ on ball coordinates and $G(\alpha_i)$ on marked coordinates, with
$$
G(a)=(\Phi_{v_0}(a)\mu)\oplus(\overline{\Phi_{v_0}(a)}N)
\oplus\bigoplus_{v\ne v_0}\Phi_v(a)Z_v.
$$
Together these define $K$. The positive domain is open and contains $0$, so near $0$ both $b$ and $b'=(Kq)_1$ belong to it. Substituting $Z_{v_0}^*HZ_{v_0}=cH$ and $c=\mu\bar\mu$ in the period formulas gives $Q_{b'}(azw)=G(a)Q_b(w)$ componentwise, where $azw$ denotes the rational action at each place. With $a=1$, IsPeriodMap.ratConj_eq gives conjugacy of the reflections. With $a=\alpha_i$ it transforms the homogeneous part of the marked vectors by $K$, and the remaining difference is precisely the frame lattice condition at the origin. The level condition is the original one. Hence the same $z$ gives a level isomorphism throughout the neighborhood.

Expand localTerm and divide the Lagrange factor by its value at zero. Its factors become $1-t\bar r/\bar\mu$, since $\mu t-r=-r(1-t\bar r/\bar\mu)$. This is the determinant factor from the ball block. For each marked coordinate, IsLieRoot selects $\mu$ at the distinguished place, all roots except $\bar\mu$ at its conjugate, and the roots corresponding to the CM type at the other places. Hence the factors involving $t$ multiply to $\det(1-tG(\alpha_i))$. The other factors are their values at $t=0$. Combine all blocks by det_prodMap and det_one_sub_smul_eq_prod_roots to get the asserted identity for localTerm. [Similitude factor and root norms for the level isomorphism](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l275-issignedframeforsimilitude_and_root_norm) · [Conjugacy of reflections from period maps](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean#l37-isperiodmapratconj_eq) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=199#L139)
