# Growth of theta kernels, theta lifts, and exchange of integrals

Let $K$ be theta kernel data for the dual pair $S,T$, with product group representation $\omega_K$ and continuous linear functional $\theta_K$. Put $\Theta_\phi(g,h)=\theta_K(\omega_K(g,h)\phi)$. Use the quotient measure on each rational automorphic quotient. [Proof notes · Rationally invariant functional and action for the dual pair](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l88-pairthetaker)

The moderate growth bound on the operator norm is obtained by dilating a short isotropic lattice vector at the infinite places and then taking a rational representative. [Proof · Height bound after rational translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height)

### L22 Space.lift

For a datum $\phi$, lift the source function $y$ to the target function

$$
\operatorname{Lift}_K(\phi,y)(h)
=\int_{[S]}\Theta_\phi(g,h)y(g)\,dg .
$$

L88 proves that the integrand is integrable when the source function decays rapidly. [Lean source · Define the theta lift on the source automorphic quotient](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=22#L20)

### L27 Space.ModerateWeight

Moderate weight data from one adelic space to another consist of a continuous function $M$ and a continuous map $j$. Require $M$ to have moderate growth and a constant $C$ with $\operatorname{ht}(j(g))\le C\,\operatorname{ht}(g)$. [Lean source · Define the weight and height control](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=29#L24)

### L35 lift_mul_right

By $\omega_K(g,hk)=\omega_K(g,h)\omega_K(1,k)$, the kernel at $hk$ equals the kernel at $h$ with datum $\omega_K(1,k)\phi$. Integration over the source variable gives the right translation identity on the target. [Lean source · Transfer right translation on the target to the kernel datum](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=35#L34)

### L41 ThetaKernel.swap

Exchange the input groups by setting $\omega_{K^{\rm swap}}(h,g)=\omega_K(g,h)$ and keep $\theta_K$. The exchange is a product group isomorphism that interchanges the two rational invariance conditions and preserves continuity, giving the reverse kernel. [Lean source · Exchange the group action and keep the theta functional](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=42#L39)

### L45 ThetaKernel.theta_rat_mul

If $\gamma\in S(E)$ then $\omega_K(\gamma g,h)=\omega_K(\gamma,1)\omega_K(g,h)$. Rational left invariance of the theta functional gives $\Theta_\phi(\gamma g,h)=\Theta_\phi(g,h)$. [Lean source · Use rational invariance to remove the source left factor](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=46#L44)

### L49 ThetaKernel.isAutomorphic

Fix a target point $h$. The kernel is continuous and left rationally invariant by L45. Suppose every $\omega_K((1,k),1)$ for the open subgroup $L$ of the finite source group fixes $\phi$. Right multiplication of $g$ by $(1,k)$ moves that operator onto the datum and leaves the kernel value unchanged. Thus the kernel is continuous, left rationally invariant and invariant under an open subgroup on the right, as required for source automorphy. [Lean source · Prove automorphy using an open stabilizer of the datum](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=50#L48)

### L56 ThetaKernel.moderate_growth

The operator norm bound after rational translation shows that for all sufficiently large exponents $A$, every target point $h$ has a rational left translate by some $\delta$ with $\|\omega_K(1,\delta h)\|\le 2^A\operatorname{ht}_T(h)^A$. Apply the same bound to the swapped kernel. For a source point $g$, choose a rational $\gamma$ with $\|\omega_K(\gamma g,1)\|\le 2^A\operatorname{ht}_S(g)^A$. Take one $A$ large enough for both bounds.

Since $\theta_K$ is rationally invariant in both variables, evaluate the kernel at $(\gamma g,\delta h)$. Factor the operator according to the two group components and bound the norm of the composition by the product of norms. Boundedness of $\theta_K$ gives

$$
|\Theta_\phi(g,h)|
\le 2^{2A}\|\theta_K\|\|\phi\|(\operatorname{ht}_S(g)\operatorname{ht}_T(h))^A.
$$

[Lemma · Height bound after rational translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height) · [Lean source · Choose both rational translations and multiply their bounds](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=62#L52)

### L64 ThetaKernel.isModerate

With $\phi,h$ fixed, the target height factor in L56 and $\|\phi\|$ are constants. The remaining power of the source height gives moderate growth of $g\mapsto\Theta_\phi(g,h)$. [Lean source · Extract the source growth bound](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=65#L64)

### L71 ThetaKernel.fixesLeft_lift

If $\delta\in T(E)$, then $\Theta_\phi(g,\delta h)=\Theta_\phi(g,h)$ by rational invariance of $\theta_K$ on the target side. The two lift integrands agree for each $g$, so the lift is left rationally invariant on the target. [Lean source · Remove the rational target factor inside the integral](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=71#L71)

### L73 ThetaKernel.lift_equivariant

Suppose $y$ is automorphic and write $y_k(g)=y(gk)$ for right translation on the source. The datum $\omega_K(k,l)\phi$ in the right-hand side gives the kernel $\Theta_\phi(gk,hl)$, and therefore the integrand $\Theta_\phi(gk,hl)y(gk)$. This is a right translate of one function on the source quotient. Right invariance of the quotient measure gives

$$
\operatorname{Lift}_K(\phi,y)(hl)
=\operatorname{Lift}_K(\omega_K(k,l)\phi,y_k)(h).
$$

[Right translation under the quotient integral](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l141-spaceintegral_comp_mul_right) · [Lean source · Identify the joint right translation and change variables on the source quotient](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=75#L73)

### L77 ThetaKernel.lift_omega_left

In L73 use target right factor $1$, source right factor $k^{-1}$, and datum $\omega_K(k,1)\phi$. The representation property cancels the two inverse operators, giving $\operatorname{Lift}_K(\omega_K(k,1)\phi,y)=\operatorname{Lift}_K(\phi,y_{k^{-1}})$. [Lean source · Use inverse source translation to transfer the source action on the datum](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=78#L77)

### L84 ThetaKernel.exists_norm_theta_mul_le

Take growth exponent $A$ from L56. The source function $y$ decays rapidly, so $|y(g)|\operatorname{ht}_S(g)^A$ is uniformly bounded over all $g$. Combining this with the kernel bound gives a constant $C$ with $|\Theta_\phi(g,h)y(g)|\le C\|\phi\|\operatorname{ht}_T(h)^A$. [Lean source · Absorb source height growth by rapid decay](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=86#L84)

### L88 ThetaKernel.integrable_theta_mul

Fix $\phi,h$. The kernel has moderate growth on the source. Its product with $y$ is still rapidly decaying, because the decay bound for $y$ can absorb the kernel's growth exponent at every order. Both factors are continuous, so the product is a continuous rapidly decaying function and is integrable for the source quotient measure. [Lemma · Integrability of continuous rapidly decaying functions](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l54-spaceisrapidintegrable) · [Lean source · Combine kernel growth with source decay](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=89#L88)

### L93 ThetaKernel.liftBilin

For each source point the kernel is linear in the datum $\phi$, and the integrand is also linear in the source function $y$. By L88 all the terms in the linearity identities are integrable. Linearity of the integral at each target point therefore gives a bilinear map from data and rapidly decaying functions to target functions. [Lean source · Use integrability to prove linearity in both variables](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=96#L91)

### L100 ThetaKernel.exists_clm_lift

Fix $y,h$ and consider the bounded functional $y(g)\,\theta_K\circ\omega_K(g,h)$ at source point $g$. For each vector $\phi$, its value is integrable as a function of $g$ by L88. The strong operator integral yields a continuous linear functional $L_h$. Its value at $\phi$ is the lift integral $\operatorname{Lift}_K(\phi,y)(h)$. [Proof · Evaluation of a strong operator integral on a vector](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean source · Realize the lift as a continuous functional](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=102#L98)

### L107 ThetaKernel.integrable_prod_weightFn

Suppose $F$ is rapidly decaying on $U$ and $w=(M,j)$ is moderate weight data with target $T$. For fixed $\phi$, L84 and the height control give

$$
|\Theta_\phi(g,j(u))y(g)|\le C\|\phi\|\operatorname{ht}_T(j(u))^A
\le C'\|\phi\|\operatorname{ht}_U(u)^A .
$$

Since $M$ has moderate growth, $M(u)F(u)$ is rapidly decaying. Multiplying by $\operatorname{ht}_U(u)^A$ still gives a uniform bound. Thus $M(u)F(u)\Theta_\phi(g,j(u))y(g)$ is continuous, measurable and bounded, hence integrable for the product of the two finite-volume quotient measures. [Lean source · Bound the joint integrand by height control and rapid decay](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=112#L104)

### L117 ThetaKernel.integral_lift_eq_integral_descent

Suppose $y,y'$ both decay rapidly. In L107 take $U=T$, $M=1$ and $j$ the identity. Then $y'(h)\Theta_\phi(g,h)y(g)$ is integrable for the product quotient measure. After applying Fubini, the integral taken first over $h$ is the lift of $y'$ with the swapped kernel. This gives

$$
\int_{[T]}y'(h)\operatorname{Lift}_K(\phi,y)(h)\,dh
=\int_{[S]}y(g)\operatorname{Lift}_{K^{\rm swap}}(\phi,y')(g)\,dg .
$$

[Lean source · Exchange the lift integrals by Fubini after proving integrability](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=120#L114)
