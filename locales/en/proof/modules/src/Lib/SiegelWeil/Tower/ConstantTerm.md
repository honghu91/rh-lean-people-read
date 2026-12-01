# Constant terms along isotropic lines and orbit unfolding

Let $A:W'\leadsto W$ be an isotropic-line splitting of the source and $X:V'\leadsto V$ an isotropic-line splitting of the target. Write $n_A(y,z)$ for the source unipotent element defined by $\operatorname{lineRadical}$. Averaging over the center retains the isotropic vectors. Separate the zero vector and group the nonzero vectors by the lines they span. The rational unitary group acts transitively on the isotropic lines. [Proof of the mixed coefficient for two lines](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l165-lineterm)

### L20 radicalMeasure

For the column parameter $y$, take invariant probability measure on $\mathbb A_E^{\dim W}/E^{\dim W}$. For the central parameter $z$, take invariant probability measure on $\mathbb A_E/E$. Their product is $\operatorname{radicalMeasure}$, the measure for the constant term along $n_A(y,z)$. [Lean source · Product of the two quotient measures](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=20#L18)

### L24 constTermAt

Fix a rational target column $x$ and the original data $f$. If $x^*J_Vx=0$, average the mixed theta term indexed by $x$ at $n_A(y,0)$ in $y$ over the rational quotient in the column parameter. If $x^*J_Vx\ne0$, set the contribution to zero. This quantity is the contribution of $x$ to the constant term in both parameters, as shown below. [Mixed theta term indexed by a rational column](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l80-spacesplittingthetaterm) · [Lean source · Definition for isotropic and anisotropic columns](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=25#L22)

### L31 constTermAt_eq_integral

Write the rational target column $x$ in standard coordinates $\tilde x=x_V^{-1}x$. The formula for the action of the source radical expresses the mixed term at $n_A(y,z)$ as the term at $z=0$ times a central character. The line coordinates send the central parameter to $2z$, canceling the original factor $1/2$. Since $\tilde x^*\varepsilon_V\tilde x=x^*J_Vx$, the character is $\psi(\operatorname{tr}(z\,x^*J_Vx))$. Its mean on the central quotient is $1$ if $x^*J_Vx=0$ and $0$ otherwise. Thus averaging first in the center and then in $y$ gives $\operatorname{constTermAt}(x,f)$ for every pair of characters $a,b$. [Unipotent action in the source splitting](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l332-spacesplittingsourceterm_radicalelt) · [Lean source · Character orthogonality in the center](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=36#L31)

### L38 hasSum_constTermAt

At a fixed unipotent element, the theta kernel is the sum of the mixed terms over all rational columns. The radical action expresses each term as a Heisenberg translate multiplied by a character of absolute value $1$. As the translate is isometric, the absolute value of its theta evaluation is bounded by the norm of the original mixed term times $\|\Theta\|$, uniformly in the radical parameters. The norms of the original mixed terms are summable. Dominated convergence on the probability space therefore allows integration term by term. Applying L31 gives the constant term of the kernel as the sum $\sum_x\operatorname{constTermAt}(x,f)$. [Summable bound on the mixed terms](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Lean source · Dominated convergence for the mixed terms](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=45#L38)

### L47 constTermAt_zero

At $x=0$ the central character is $1$ and the remaining Heisenberg shift in the complementary space along $y$ is zero. The integrand is the constant $\Theta(A.\operatorname{sourceTerm}(0)f)$. Probability averaging preserves its value, giving the zero-vector contribution. [Lean source · The source mixed term at the zero vector](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=47#L47)

### L51 constTermAt_smul_k

Let $\xi\in E^\times$ and take the target column $x=\xi k_X$. It is isotropic, so only the average in $y$ is needed. First form the source mixed term at $\xi k_{X,\mathbb A}$. In the formula for the radical action, the remaining translation is along the isotropic frame induced by the target splitting, with coordinates $y\mapsto\operatorname{vec}(\xi y^*)$. Since $\xi\ne0$, this is an isomorphism of adelic additive groups carrying the rational lattice onto the rational lattice. Its inverse uses conjugate transpose and multiplication by $\xi^{-1}$.

Change variables from $y$ to these coordinates. This turns the quotient average into the zero term for the target Hom splitting, since the isomorphism of quotient groups preserves normalized Haar measure. Evaluation of the theta functional on the resulting lower-dimensional data gives $\Theta(\operatorname{lineTerm}_{\rm true}(\xi)f)$. [The zero term as a quotient average along an isotropic frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l560-spacesplittingzeroterm_apply) · [Lean source · Change of variables by conjugate transpose and a nonzero scalar](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=59#L51)

### L64 integral_thetaIntegral_lineRadical

Assume the kernel satisfies $\operatorname{IsTargetBounded}$. This gives a polynomial bound in the source height that is uniform in the target point. Fix a source point $g$. Compact representatives for the rational quotient of the source radical allow every $n_A(q)g$ to be moved into a common compact set by left multiplication by a rational unipotent element. Invariance of the kernel under these elements and the uniform height bound on the compact set give a constant bound on the product of the two quotient spaces. Their measures are finite, so Fubini interchanges target integration with the constant-term average.

The representation identity replaces the kernel at $n_A(q)g$ with the kernel at $n_A(q)$ with data $\omega_{a,b}(g,h)f$. By L38 the average is the sum of the column contributions, giving

$$
\int \operatorname{ThetaInt}(n_A(q)g)\,dq
=\int_{[U(V)]}\sum_x
 \operatorname{constTermAt}\bigl(x,\omega_{a,b}(g,h)f\bigr)\,dh .
$$

[Compact representatives for the rational quotient of the radical](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l145-exists_iscompact_rat_mul_radicalelt_mem) · [Lean source · Fubini and moving the group action into the data](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=70#L61)

### L77 exists_unfold_constant_term

Fix $F(h)=\omega_{a,b}(g,h)f$ and assume that $\operatorname{constTermAt}(0,F(h))$ vanishes for every $h$. Let $H=U(V')$, let $\ell_0=Ek_X$, let $N$ be the radical attached to this target line, and let $K$ be the target maximal compact subgroup. We express the constant-term integral on $[H]$ as an integral in $E^\times\backslash\mathbb A_E^\times$, $[U(V)]$, and $K$.

**Grouping nonzero columns by their lines.** For a rational line $\ell$, let $k_\ell(h)$ be the sum of the contributions from the nonzero vectors $x$ spanning $\ell$. Absolute summability of the mixed terms justifies grouping over these fibers. A line contributes only if it is isotropic. Rational equivariance on the target gives $k_{\gamma\ell}(\gamma h)=k_\ell(h)$. Witt extension sends each isotropic line to $\ell_0$ because the frames have the same zero Gram form. Thus there is one contributing orbit. Let $\Gamma_{\ell_0}$ be the stabilizer of the line in the rational unitary group. Orbit unfolding identifies the integral of the whole orbit sum with the integral of $k_{\ell_0}$ over $\Gamma_{\ell_0}\backslash H(\mathbb A)$. By L51,

$$
k_{\ell_0}(h)=\sum_{\xi\in E^\times}
 \Theta\bigl(\operatorname{lineTerm}_{\rm true}(\xi)F(h)\bigr).
$$

[Covariance of theta terms under a rational change of frame](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l91-spacesplittingthetaterm_ratembed_mul) · [Lean source · Grouping by lines and identifying the Witt orbit](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=158#L135)

**Removing the target unipotent coordinate.** Each $n\in N$ fixes $k_X$, so replacing $h$ by $nh$ leaves the parameter $\xi k_X$ of the source mixed term unchanged. The formula for the target zero term transfers the remaining action of $n$ to the complementary space. The element acts trivially on the isotropic frame and on the complementary quotient. Its determinant factor is therefore $1$, and its action on the complementary space is the identity. Hence $k_{\ell_0}$ is left $N$-invariant. The rational stabilizer $\Gamma_{\ell_0}$ is parabolic, and each element factors into rational unipotent and Levi elements. The rational part of the Levi is $E^\times\times U(V)(E)$. The rational radical is cocompact in $N$, as required by the quotient integration formula. [Lean source · The stabilizer of the line and its rational Levi subgroup](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=128#L117) · [Lean source · Unipotent invariance from the two zero-term calculations](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=155#L148)

**Computing the measure factor in Iwasawa coordinates.** Write the target Levi element as $m(\alpha,h_0)=\operatorname{lineLevi}_X(\alpha,h_0)$. It acts on $k_X$ by multiplication by $\alpha^{-1}$. In coordinates $(c,b)$ on $N$, take $b$ self-adjoint. Left multiplication translates $c$ and translates $b$ by a quantity depending on $c$, so the product of the coordinate measures is Haar on $N$. Levi conjugation acts by

$$
(c,b)\longmapsto
 \bigl(h_0c\,\bar\alpha^{-1},\ \alpha^{-1}b\bar\alpha^{-1}\bigr).
$$

In the column coordinates, the determinant of $h_0$ has norm $1$. Right multiplication by $\bar\alpha^{-1}$ pushes the measure forward with factor $|\alpha|_{\mathbb A}^{\dim V}$. On the one-dimensional self-adjoint center the pushforward factor is $|\alpha|_{\mathbb A}$. Multiplying gives $|\alpha|_{\mathbb A}^{\dim V+1}$. [Measure change on adelic matrix columns](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l90-volume_map_mul_mul_adele) · [Measure change on the self-adjoint center](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l132-map_conjugate_selfadjoint) · [Lean source · Haar measure on the radical and the Levi factor](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=116#L89)

Iwasawa decomposition gives $H(\mathbb A)=N\,m(\mathbb A_E^\times,U(V)(\mathbb A))\,K$. The two Levi quotient measures unfold to the original Haar measures along the principal ideles and the rational unitary group. Assume that

$$
(\alpha,h_0,k)\longmapsto
|\alpha|_{\mathbb A}^{\dim V+1}
\sum_{\xi\in E^\times}\Theta\left(\operatorname{lineTerm}_{\rm true}(\xi)
 F\bigl(m(\alpha,h_0)k\bigr)\right)
$$

is integrable for the product measure. The Iwasawa quotient formula first gives integrability of $k_{\ell_0}$ on the stabilizer quotient. It also expresses that integral as a nonzero real constant times the integral of the displayed function. Using this integrability in the orbit unfolding gives the claimed formula for the original constant term. The constant depends only on the splitting and the measure normalizations and is independent of the characters, data, and source point. [Quotient integration in Iwasawa coordinates](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean#l53-integral_orbitmeasure_iwasawa) · [Lean source · Using the two Levi quotient measures in the orbit integral](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=151#L128)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=158#L77)
