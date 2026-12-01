# The constant term of the large-side theta lift and Hecke L-values

Let $A:W'\leadsto W$ and $X:V'\leadsto V$ each split off a hyperbolic plane along an isotropic line, with both splittings adapted. Orbit unfolding expresses the constant term as an idèle integral. Local Gauss sums and Tate integrals separate the finite factors, and the remaining archimedean integral supplies real data on the smaller spaces. [Proof · Orbit unfolding along an isotropic line](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l77-exists_unfold_constant_term)

### L24 lValueProd

Write $Q_S=\prod_{w\in S}\mathrm Nw$. Let $L^S$ be the partial Hecke $L$-function with the Euler factors at $S\cup\bar S$ removed. For a nonnegative integer $e$, put

$$
P(e)=Q_S^{e^2}\prod_{j=1}^{e}|L^S(j,\nu)|^2 .
$$

At $e=0$ the product is empty, giving $P(0)=1$. [Lean source · The product of L-values in the constant-term ratio](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=25#L23)

### L29 lValueProdInt

For an integer $e$ define $\Pi(e)=P(\max(e,0))/P(\max(-e,0))$. Thus for $e\ge0$ it equals $P(e)$, and for $e<0$ it equals the reciprocal of $P(-e)$. The set and character $S,\nu$ come from the specified split tame character. [Lean source · Extension to integer indices](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=29#L27)

### L31 lValueProdInt_pos

The residue field sizes are positive. The split tame character has positive archimedean weights, so its partial Hecke $L$-function is nonzero at every positive integer $j$. All squared moduli are positive, as are the finite products in the numerator and denominator. Hence $\Pi(e)>0$. [Nonvanishing of L-values for characters of positive weight](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l68-autcharhasweightl_ne_zero) · [Lean source · Positivity of each factor](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=33#L31)

### L39 rankTwist_eq_mul_of_splitting

Let $b$ be the width of the isotropic frame split off. From $\dim W'=\dim W+2b$ get $\lfloor\dim W'/2\rfloor=\lfloor\dim W/2\rfloor+b$. Substituting into $\operatorname{rankTwist}(\nu,W')=\nu\upsilon_{U(1)}^{\lfloor\dim W'/2\rfloor}$ gives the extra factor $\upsilon_{U(1)}^b$. [Lean source · Substituting the dimension formula into the character exponent](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=40#L39)

### L45 pairWeil_stdRowDatum_eq_self

Let $k$ be an integral finite unitary element on the target side. The finite data use the standard row function $\Phi_s$ for a fixed integral row matrix $s$. The local action sends $\Phi_s$ to $Y\mapsto\Phi_s(k^{-1}Y)$. The stacked square matrix is left-multiplied by $1\oplus k^{-1}$, which is integral with integral inverse. This preserves invertibility over the integral ring. On its support $\Phi_s$ is the inverse determinant character, so the substitution supplies a factor $\chi(\det k)$. The character in the Weil action is $\nu(\det k)^{-1}\upsilon_{U(1)}(\det k)^{\lfloor\dim W/2\rfloor}$. On the integral group $\nu(\det k)$ equals $\chi(\det k)$ and $\upsilon_{U(1)}(\det k)=1$. The factors cancel and the complete datum for $\Phi_s$ is fixed. [Proof · Action of the integral finite group on local data](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean#l66-readsatpairweil_localdatum_of_mem_kf) · [Comparing the determinant characters on the integral group](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean#l36-splittamecharnu_det_of_mem_kf) · [Lean source · Cancellation of the twist with the row-data factor](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=52#L42)

### L56 Local compactness of the maximal compact subgroup

The maximal compact subgroup used for integration is a compact topological space. Its local compactness instance supplies the Haar measure. [Lean source · Local compactness instance for the maximal compact subgroup](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=56#L56)

### L63 exists_constant_term_thetaLarge

Let $n=\dim W$ be even, let $r=\dim V$, and put $e=r-n/2$. The source Levi element is specified by $(u,g)$ with $u=1$ or $r=n$. Use rapidly decreasing real data $v'$ on the larger spaces and the standard finite row data from the integral matrix $sI'_A$. The constant term along $A$ is to be written as

$$
\gamma_{\mathrm{ct}}\,
\operatorname{ThetaLarge}_{W,V}\!\left(
 \int_{K\times \mathbb A_{E,\infty}^{\times}}
    \operatorname{coneIntegrand}_{\beta,z_*}(v'),\
 \operatorname{stdRowDatum}(s)
\right)(g)
$$

We also prove $\gamma_{\mathrm{ct}}\ne0$ and $|\gamma_{\mathrm{ct}}|^2\Pi(e)=C\Pi(e+1)$. Here $\beta$ and $z_*\ge1$ depend on the ranks, and $C$ is independent of the chosen split tame character. [Lean source · Conditions on the data, source point, and proportionality factor](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=74#L58)

**Vanishing of the zero-vector term.** Standard row functions have right-invertible support. Rapid decrease of the real datum gives uniform bounds on the kernel in the target variable, permitting interchange of the target theta integral and the source constant-term mean. Move the Weil action of the source Levi and target point past the source mixed term at parameter zero. The transformed parameter is still zero. The finite slice there requires $Y K_A=0$ for the variable row matrix $Y$. The fixed row satisfies $(s I'_A)K_A=0$ as the complementary coordinate of the adapted frame kills the isotropic frame. Hence the stacked square matrix kills the nonzero column frame $K_A$, which has a left inverse. Such a matrix lies outside the invertible support of the standard row function. The zero term vanishes, so the orbit unfolding sums over $\xi\in E^\times$. [Proof · Interchanging the integrals and unfolding into rational columns](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l64-integral_thetaintegral_lineradical) · [Formula for the finite slice at parameter zero](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l127-readsatsourceterm_localdatum) · [Lean source · Vanishing of the standard row function in the zero term](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=106#L98)

**The two mixed models give the same Mellin family.** Write $\alpha$ for the idèle coordinate of the target Levi, and let $\Theta_0$ be the orbit-unfolding integrand with weight $|\alpha|_{\mathbb A}^{r+1}$. Introduce

$$
\Theta_\sigma=\Theta_0\,|\alpha u|_{\mathbb A}^{\sigma},
\qquad
\tau_{\rm true}(z)=z-1-e,\qquad \tau_{\rm false}(z)=-z-e.
$$

The finite maximal compact subgroup fixes the standard data by L45, and the archimedean compact factor acts on the real Weil vector. The two-line Poisson identity allows either $\beta$ in the same family $\Theta_\sigma$. The Levi formulas for the zero terms change the parameter to $\xi(\alpha u)$, or to $\xi\overline{\alpha u}^{-1}$ for $\beta=\mathrm{false}$. The rank twist and evenness of $n$ make the remaining character $\nu^{\rm bc}(\alpha u)$. Multiplying the unipotent measure factor by the Levi zero-term factor gives exponent $e+1+\sigma$ of $|\alpha u|$ in the true branch, and $e+\sigma$ in the false branch. Substitute $\sigma=\tau_\beta(z)$ and take $j_\beta(x)=x$ or $\bar x^{-1}$, respectively. Both cases give $|j_\beta(\alpha u)|_{\mathbb A}^{z}$. The base-change character takes the same value after $j_\beta$. [Proof · The Levi scalar for the two zero terms](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l174-lineterm_pairweil_levi) · [Proof · Poisson identity for the two models](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l194-tsum_lineterm) · [Lean source · Moving the compact finite and Levi actions onto the data](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=119#L108)

**Separating the finite Tate integral and the archimedean slice.** The local line-term identity gives a constant $\ell_\beta\in\mathbb C^\times$ and a Gauss factor $\gamma_0$ with $|\gamma_0|^2=Q_S^{-1}$. After normalizing the line parameter, the finite part involves

$$
F_p(a)=
\begin{cases}
\chi(a_S)^{-1}\chi((\bar a)_S p),
 &a_w\in\mathcal O_w\ (w\notin S\cup\bar S),\qquad a_S,(\bar a)_S p\in\prod_{w\in S}\mathcal O_w^\times,\\
0,&\text{otherwise}.
\end{cases}
$$

The original parameter $p$ is the tuple of uniformizers at $S$. Take a finite idèle $c$ supported at $\bar S$ whose conjugate has this tuple at $S$. Then $F_p(a)=F_1(ac)$ and $|c^{-1}|_f=Q_S$. With $b=\operatorname{scaleIdele}$ put $B=\operatorname{finIncl}(c^{-1})b$. The change of variables combines $\xi$ and $\alpha$ into $\xi\,j_\beta(\alpha u) B^{-1}$. The absolute value and character of a principal idèle are both $1$, so summing over $E^\times$ unfolds the quotient into the full idèle integral. Choose the finite multiplicative Haar measure $\rho_\beta$ so that the change by $j_\beta$ and the decomposition into archimedean and finite factors give product measure. [Proof · Gauss factor and real slice of the isotropic line term](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean#l20-exists_lineterm_localdatum) · [Constructing a finite idèle from the conjugate uniformizers](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l160-exists_idele_star_eq_unif) · [Lean source · Unfolding the principal idèles and changing variables](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=151#L130)

After this substitution the finite integral has integrand $F_1(a_f)\nu^{\rm bc}_f(a_f)|a_f|_f^z$. Its support lies among integral idèles that are units at $S\cup\bar S$. On all integral units $F_1\nu^{\rm bc}_f=1$. For $z>1$ the finite Tate identity gives $\eta_\beta L^S(z,\nu)$, where $\eta_\beta$ is the positive $\rho_\beta$-volume of the finite integral unit group. The archimedean integrand is the real slice times the archimedean weight and $|a_\infty|^z$, giving $\operatorname{coneIntegrand}_{\beta,z}$. Its weighted moments have integrable bounds. Right-invertible support of the standard row function bounds the smaller kernel uniformly in the target variable, so the target integral and the cone integral interchange. Let $\mathcal T_{\beta,z}$ be the smaller theta integral with this cone-integral datum. Combining the factors gives, for $z>1$,

$$
\int\Theta_{\tau_\beta(z)}
=\ell_\beta\gamma_0\,\nu^{\rm bc}(B)|B|_{\mathbb A}^{z}\,
 \eta_\beta L^S(z,\nu)\,\mathcal T_{\beta,z}.
$$

[Lemma · Euler product of the finite Tate integral](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l59-isheckeoftypetate_integral) · [Proof · Integrability and weighted moment bounds for the real cone integral](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l37-integrable_coneintegrand) · [Lean source · Joint integrability of the target and cone variables](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=136#L120)

**Returning to the constant term and computing the ratio.** If $e\ge0$, choose $\beta=\mathrm{true}$ and $z_*=e+1$. If $e<0$, choose $\beta=\mathrm{false}$ and $z_*=-e$. Both choices give $\tau_\beta(z_*)=0$. Take $z_1>z_*$. The true and false polarizations then give integrable Mellin parameters of positive and negative signs, bracketing $0$. The Mellin strip lemma gives integrability of $\Theta_0$ and continuity of the integral in the parameter. The $L$-value and the cone integral on the right are continuous on the relevant interval with $z\ge1$. The factorization thus extends to the boundary $z_*=1$. Substitute $\Theta_0$ into the orbit unfolding and pass the bounded Weil functional through the real cone integral. [Proof · Integrability and continuity of a Mellin integral on a closed interval](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l111-mellin_analytic_on_strip) · [Lean source · Controlling the two ends of the interval and taking the boundary value](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=162#L152)

This gives $\gamma_{\mathrm{ct}}=c_1\ell_\beta\gamma_0\,\nu^{\rm bc}(B)|B|_{\mathbb A}^{z_*}\eta_\beta L^S(z_*,\nu)$, where $c_1\ne0$ is the measure constant of the orbit integral. All factors are nonzero and the character has unit modulus. Using $|B|_{\mathbb A}=Q_S|b|_{\mathbb A}$ and $|\gamma_0|^2=Q_S^{-1}$ gives

$$
|\gamma_{\mathrm{ct}}|^2
=|c_1\ell_\beta\eta_\beta|^2|b|_{\mathbb A}^{2z_*}\,
 Q_S^{2z_*-1}|L^S(z_*,\nu)|^2.
$$

The product of the final factors is $\Pi(e+1)/\Pi(e)$. For $e\ge0$ take the ratio of successive products $P(e+1)/P(e)$, whose exponent difference is $2e+1$. For $e=-z_*<0$, the reciprocal products give the ratio $P(z_*)/P(z_*-1)$ with exponent difference $2z_*-1$. The remaining squared-modulus factor is independent of the tame character and gives the desired $C$. [Lean source · Computing the ratio using the normalized Gauss sum and adjacent L-value products](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=165#L160)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=165#L63)
