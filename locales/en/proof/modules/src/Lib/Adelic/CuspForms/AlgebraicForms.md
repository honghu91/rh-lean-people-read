# Scalar forms, algebraic forms, and class integrals for definite unitary groups

Let $V$ be the standard positive definite space, with compact archimedean group $G_\infty$ and standard finite integral level $K_f$. For weight $(\kappa,e)$ write $\rho$ for the conjugate Weyl representation at infinity and $v^+$ for the highest vector of parameter $l$. Taking the highest-vector coefficient gives a scalar form. Averaging over the compact group recovers the algebraic form. [Weyl matrix coefficients and Schur orthogonality](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l94-schur_orthogonality)

The dimension factor in reconstruction equals the product of the formal degrees at the infinite places. [Formal degrees and dimension](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l71-ishcparamprod_formaldegree)

### L17 isStd_signedSpace

When all signs are $1$, the frame of the standard signed space is the identity in each coordinate. The signs are positive and the frame is $I$, as required for the standard space. [Lean source · Expanding the diagonal frame of the signed standard space](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source#L17)

### L21 Space.algFormCoeff_algFormRep

Let $g=(x,g_f)$. Under right translation of the algebraic form by $a$, its finite value becomes $\phi(g_fa)$, while the infinite coefficient still uses the action of $x^{-1}$. This is right multiplication of the original coefficient's argument by $(1,a)$. [Lean source · Comparing the values before and after finite translation](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=22#L21)

### L28 Space.integral_eq_classIntegral_of_isLevel

Let $F$ be automorphic and $K\le K_f$ a given open level. Set $\bar F(g_f)=\int_{G_\infty}F(x,g_f)\,dx$. Intersect a finite adelic open subgroup fixing $F$ with $K$. This gives an open level $J\le K$ also fixing $\bar F$. Apply the class-sum decomposition of the definite quotient at $J$ to get

$$
\int_{[G]}F=\frac{\operatorname{classSum}_{\Gamma_f,J}(\bar F)}{[K_f:J]}.
$$

The class sum weights each double coset by the reciprocal order of its finite stabilizer. The corresponding class integral normalized by $\operatorname{vol}(K)=1$ divides the same class sum by $[K:J]$. Since $[K_f:J]=[K_f:K][K:J]$, the original quotient integral is that class integral times $[K_f:K]^{-1}$. [Lean source · Taking a common smooth level and comparing the volume indices](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=34#L26) · [Class-sum decomposition of the definite quotient](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l29-spaceintegral_quotmeasure_eq_classsum)

### L42 Space.isAutomorphic_algFormCoeff

The algebraic form $\phi$ has open right stabilizer, so $\phi(g_f)$ is locally constant. Thus $\ell(\rho(x^{-1})\phi(g_f))$ is continuous and retains that finite open level. At a rational point $\gamma$, the algebraic form satisfies $\phi(\gamma_f g_f)=\rho(\gamma_\infty)\phi(g_f)$. The identity $(\gamma_\infty x)^{-1}=x^{-1}\gamma_\infty^{-1}$ makes the transformed infinite action cancel $\rho(\gamma_\infty)$. Hence the coefficient is left invariant by rational points. [Lean source · Smoothness and rational equivariance give automorphy](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=47#L39)

### L49 Space.star_ofAlgForm

Conjugate $\langle v^+,\rho(x^{-1})\phi(g_f)\rangle$ by interchanging the Gram pairing arguments. Then use Gram invariance under $\rho(x)$ to obtain

$$
\overline{F_\phi(x,g_f)}=\langle\phi(g_f),\rho(x)v^+\rangle.
$$

[Lean source · Conjugate symmetry and Gram invariance under the compact group](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=51#L49)

### L58 Space.integral_mul_eq_classIntegral

Suppose $\Phi(x,g_f)=L_{g_f}(\rho(x)v^+)$ is automorphic and $l$ gives the required Harish–Chandra weight. The product $\Phi F_\phi$ is automorphic, so L28 applies. For fixed $g_f$, use Schur orthogonality in the archimedean average with $a=c=v^+$, $b=\phi(g_f)$, and $f=L_{g_f}$. Since $\langle v^+,v^+\rangle=1$, the average is $D^{-1}L_{g_f}(\phi(g_f))$, where $D$ is the dimension of the weight space. The full integral is therefore

$$
\frac{1}{D[K_f:K]}\,
\operatorname{classIntegral}_{\Gamma_f,K}
\bigl(g_f\mapsto L_{g_f}(\phi(g_f))\bigr).
$$

[Lean source · Separating the archimedean average and applying Schur orthogonality](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=62#L55)

### L64 Space.isForm_ofAlgForm

The coefficient $F_\phi$ is automorphic by L42 and hence bounded on the compact definite quotient. The parameter condition gives the type kernel

$$
e_l(z)=D\,\langle v^+,\rho(z)v^+\rangle,
$$

Here the product of the formal degrees is $D$ and the conjugate discrete-series coefficient is the highest-vector coefficient. Right convolution at $(x,g_f)$ uses $\rho((xz)^{-1})=\rho(z^{-1})\rho(x^{-1})$ and becomes

$$
D\int_{G_\infty}\langle v^+,\rho(z)v^+\rangle
\,\langle v^+,\rho(z^{-1})\rho(x^{-1})\phi(g_f)\rangle\,dz.
$$

Schur orthogonality and $\|v^+\|^2=1$ give $F_\phi(x,g_f)$. Automorphy, boundedness, and invariance under the type-kernel convolution give the required form. [Lean source · Computing convolution with the highest-vector coefficient and the formal degree](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=67#L64) · [Formulas for the type coefficient and the formal degree](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l61-ishcparamgramform_conjweylrep_eq_dscoeff "Starts at the first subsection for these definitions or lemmas")

### L71 Space.toAlgForm

By L64 the highest-vector coefficient is a linear map from algebraic to scalar forms. If the coefficient function vanishes, then for each $g_f$ the pairing $\langle v^+,\rho(x^{-1})\phi(g_f)\rangle$ is zero for all $x$. The compact group orbit of the highest vector spans the weight space. Nondegeneracy of the Gram form gives $\phi(g_f)=0$, so the map is injective.

Conversely, for a scalar form $F$ of the given type define

$$
\phi_F(g_f)=D\int_{G_\infty}F(x,g_f)\,\rho(x)v^+\,dx.
$$

Integration preserves the finite right level of $F$. For rational $\gamma$, we have $F(x,\gamma_f g_f)=F(\gamma_\infty^{-1}x,g_f)$. Change variables by $x=\gamma_\infty z$ and factor out $\rho(\gamma_\infty)$. This gives $\phi_F(\gamma_f g_f)=\rho(\gamma_\infty)\phi_F(g_f)$, so $\phi_F$ is algebraic. [Lean source · Proving injectivity by cyclicity and constructing the integral preimage](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=80#L69) · [Cyclicity of the highest vector](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l32-highestvector_cyclic)

Take the highest-vector coefficient of $\phi_F$ and substitute $xt$ for $z$ in the integral to get

$$
\langle v^+,\rho(x^{-1})\phi_F(g_f)\rangle
=D\int_{G_\infty}F(xt,g_f)\langle v^+,\rho(t)v^+\rangle\,dt
=(R(e_l)F)(x,g_f).
$$

The type condition makes the last term equal to $F$. Thus the original map is surjective, and its linear inverse is $\operatorname{toAlgForm}$. [Lean source · Verifying the preimage by type-kernel convolution](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=85#L80)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=85#L71)

### L87 Space.ofAlgForm_toAlgForm

The linear isomorphism of L71 is defined as the inverse of the highest-vector coefficient map. Taking that coefficient after converting $F$ to its algebraic form therefore recovers $F$. [Lean source · Applying the inverse identity of the linear isomorphism](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source#L87)

### L91 Space.toAlgForm_formRep

By L21 the highest-vector coefficient commutes with finite right translation. Since the coefficient map is bijective, its inverse also commutes with right translation. Thus either order gives the same translated algebraic form. [Lean source · Transporting right translation through the linear isomorphism](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=93#L89)

### L99 Space.algFormEquiv

By L91, for each $k\in K$ the equivariant isomorphism and its inverse carry fixed vectors of $k$ to fixed vectors of $k$. Impose this for all $k\in K$ to restrict the isomorphism to the two $K$-fixed spaces. [Lean source · Restricting the representation isomorphism to the level spaces](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=100#L97)

### L105 isSphericalWith_toAlgForm_iff

Sphericity requires invariance under the local compact subgroup and action of the Hecke polynomial by the given polynomial. Equivariance in L91 and injectivity of the isomorphism transfer invariance in both directions. Each local Hecke term is a finite linear combination of coset actions, so equivariance also transfers the polynomial eigenvalue condition. Thus the algebraic form and the original scalar form have equivalent spherical conditions at $w$. [Lean source · Transporting compact invariance and the Hecke polynomial](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=108#L102)
