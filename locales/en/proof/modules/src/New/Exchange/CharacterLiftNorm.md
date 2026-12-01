# Inner products, injectivity, and norms of auxiliary theta lifts

Write $O$ for the auxiliary pair, $\theta$ for its map in the reverse direction, and $u$ for the auxiliary lift in the target. Write $S_0$ for the chosen places and $Q$ for the twist places. The finite local data, the Petersson inner product, and the class-sum inner product for algebraic forms use Lean's normalizations.

The sharpness condition determines the support of the level indicator. Summing the vacuum coefficients at the places outside the chosen set and the twist support gives the rank-one local Euler factors. [Proof · Sharpness of the level indicator](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l451-issharp_moddatum) · [Proof · Rank-one local Euler factor](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l485-exists_hassum_vacuumcoeff_at_place)

## From the adjoint to an explicit lift

### L36 AuxPair.adjoint_theta_eq_formLift

Let $l$ fit the parameters of the auxiliary pair. Given $y$, suppose the algebraic form $z$ satisfies $\langle z,\Xi\rangle=\langle y,\theta\Xi\rangle_{\rm Pet}$ for every $\Xi$. Use the associated Weil arrow and the Fock datum of the target highest-weight vector. Construct the candidate in the Petersson space of forms and view it as an algebraic form by the standard-model equivalence. Convert the algebraic inner product to Petersson and apply the adjoint identity for the arrow. The kernel exchange formula for $\theta$ identifies the adjoint datum and gives the pairing $\langle y,\theta\Xi\rangle_{\rm Pet}$. Equivariance of the arrow and the right transformation law of the highest-weight vector give the candidate's required level. Its pairing with every $\Xi$ equals that of $z$, so nondegeneracy makes the two equal. [Lean source · The Weil arrow, adjoint identity, and highest-weight vector](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=44#L33)

### L49 AuxPair.lift_auxDatum_eq_lift_modDatum

Let $y$ be automorphic, rapidly decreasing, and fixed at the chosen principal level. The auxiliary datum sums translates of the basic indicator datum over $A\in\prod_{w\in Q}\mathrm{GL}_r(k_w)$. Every finite lift of the prescribed $A$ used here has trivial reduction at the chosen places and therefore fixes $y$. Equivariance transfers the translation from the datum to $y$, so all terms indexed by $A$ give the same lift. By linearity in the datum the sum is the lift of the indicator multiplied by $\prod_{w\in Q}|\mathrm{GL}_r(k_w)|$, which can also be included as a factor in the datum. [Lean source · Expand the auxiliary datum and apply level invariance](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=56#L46)

### L62 AuxPair.levelIndicator_support_and_normSq

Set $\gamma=\prod_{w\in Q}|\mathrm{GL}_r(k_w)|$ and $F=\gamma\,\mathbf1_{\rm level}$. The Chinese remainder theorem splits a residue-ring matrix into local matrices. At a chosen place, the entire matrix is fixed to the standard column inclusion. At a twist place, the designated $r$ rows form an identity block, and each of the remaining $n-r$ rows has $r$ free entries. Thus the designated $r$ rows on the support give the identity and the support has cardinality $\prod_{w\in Q}q_w^{(n-r)r}$. The value is $|F|^2=\gamma^2$ there and zero elsewhere, yielding

$$
\sum_y|F(y)|^2=\gamma^2\prod_{w\in Q}q_w^{(n-r)r}.
$$

[Lean source · Split by place and count the matrices](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=75#L58)

## Auxiliary lifts of good forms

### L79 AuxPair.gramFactor

Let $K'$ be the level group for the auxiliary pair, $\gamma$ the product of the orders of the finite general linear groups at the twist places, and $R=\mathcal O_E/MQ$. The common factor in the Gram formula is

$$
\frac{[K_0:K'\cap K_0]\,\gamma^2\,(\prod_{w\in Q}Nw)^{t r}}{|\mathrm{GL}_r(R)|},
$$

Here $r$ is the source rank and $t$ is the rank difference of the auxiliary pair. [Lean source · Level and group-order factors in the Gram formula](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=80#L77)

### L84 Data.rallisTerm

For two forms $y',y$ of principal level, use the auxiliary character in the coset term $\rho(\gamma)\langle y',R(\gamma)y\rangle$. Impose integrality outside the support of the modulus $\mathfrak m=MQ$ and its conjugate. Divide by the matrix count $|\mathcal O_E/\mathfrak m|^{(\#Y_1)(\#\mathrm{RowIndex})}$ to get the summand of the Rallis expansion. [Lean source · Coset pairing and normalization](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=86#L82)

### L91 Data.exists_isSphericalWith_iota

Fix Hecke eigendata $p$ in the starting space and take the trivial twist. The initial spherical Hecke polynomial is determined by $p$. At each split place $w$ outside the chosen level, the subsequent data at $w$ are vacuum data and both lift characters are unramified at the relevant places. Apply spherical Hecke transfer at each step. The new polynomial is the known local factor times the old polynomial at a scaled variable, so the old eigendata determine it uniformly on the eigenspace. Induction to step $m$ gives polynomials $F_w$ that work for every $y$ in the starting eigenspace. [Lean source · Apply spherical transfer from the initial step](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=101#L88) · [Hecke-polynomial transfer](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l115-issphericalwith_formlift)

### L105 Data.inner_auxLift

The existence lemma gives a linear map $T$ realizing $\Xi\mapsto\theta\Xi$ at the required level. The lift `auxLift` is its adjoint. Thus for $y,\Xi$ one has $\langle \mathrm{auxLift}\,y,\Xi\rangle=\langle y,T\Xi\rangle$. Substitute $\theta\Xi$ for $T\Xi$ to obtain the Petersson inner product on the right. [Lean source · The adjoint definition and the value of the theta map](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=106#L103)

### L113 Data.auxLift_injective_and_hasSum_inner

**Proposition.** For fixed step $j$, there is a twist-independent $A\ne0$ such that for every tame twist $\vartheta$ the auxiliary lift $\theta_j^*$ is injective and satisfies

$$
\langle\theta_j^*x,\theta_j^*y\rangle
= A\,\delta_\vartheta\sum_\gamma R_j(x,y;\gamma).
$$

Here $\delta_\vartheta$ is `gramFactor`, $R_j$ is `rallisTerm`, and the sum converges.

**The kernel datum satisfies the Rallis hypotheses.** By the adjoint identification, $\theta_j^*$ is the explicit lift with highest-weight Fock datum. Since $y$ is fixed by the chosen principal level, replace the auxiliary datum by the level indicator times $\gamma$. On its support the designated rows form the identity block, and the squared norm was computed above, giving the sharp datum required by the Rallis formula. The reduction kernel lies in the stabilizing level of the source form, giving the required invariance. [Lean source · Identify the lift and check sharpness and level invariance](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=129#L119)

In the convergent range, the Rallis theorem gives injectivity of the explicit lift and expresses its Petersson inner product as a finite-place normalization times a convergent Hecke sum. Converting to the algebraic class-sum inner product contributes the weight-space dimension to the twist-independent constant $C$, giving $A=C\cdot\dim(\text{Weyl weight space})\ne0$. The remaining level index, sum of squared indicator values, and residue-field matrix group order give $\delta_\vartheta$, with normalized summands $R_j$. Thus the same constant $A$ works for every twist. [Proof of the Rallis formula in the convergent range](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l250-rallis_inner_product_euler) · [Lean source · The Rallis theorem](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=266#L250) · [Lean source · Injectivity, conversion of inner products, and the summands](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=132#L113)

### L137 Data.lifts_auxLift

Let $y$ be a Hecke eigenform on $W_j$ and let $w$ be split with both conjugate places outside the chosen level and twist support. The adjoint identification realizes $\theta_j^*y$ as the explicit lift for the matched arrow. The datum is vacuum at $w$ and the lift characters are unramified, so spherical Hecke transfer applies. Let $r,n$ be the source and target ranks, $\alpha,\beta$ the corresponding Frobenius values, and $P_w$ the source polynomial. The target polynomial is

$$
\left(\prod_{a=0}^{n-r-1}(1-q_w^a\alpha X)\right)
P_w(q_w^{\,n-r}\alpha\beta^{-1}X).
$$

Sphericity and the polynomial identity persist under the algebraic-form equivalence, giving `AuxPair.Lifts`. [Lean source · Identify the explicit lift and check the unramified conditions](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=143#L134) · [Polynomial of the spherical lift](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l115-issphericalwith_formlift)

### L147 Data.auxLift_injective

Take the injectivity conclusion of `auxLift_injective_and_hasSum_inner`. The lemma constructs a common constant for every twist, so specialize directly to $\vartheta$. [Injectivity and inner-product formula for the auxiliary lift](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l113-dataauxlift_injective_and_hassum_inner) · [Lean source · Extract the injectivity conclusion](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=148#L145)

### L152 Data.auxLift_principalRep

Write $\rho_s,\tau_s$ for the actions of the finite group at the chosen places on the source and target. Both preserve their inner products, and descent satisfies $\theta(\tau_s\Xi)=\rho_s\theta(\Xi)$. Adjointness gives

$$
\langle u(\rho_s y),\tau_s\Xi\rangle
=\langle \rho_s y,\rho_s\theta(\Xi)\rangle
=\langle u(y),\Xi\rangle
=\langle\tau_s u(y),\tau_s\Xi\rangle .
$$

Because $\tau_s$ is surjective, the test vector runs over the target. Nondegeneracy gives $u(\rho_s y)=\tau_s u(y)$. [Lean source · Adjointness, equivariance of descent, and invariant inner products](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=158#L150)

## The norm of the lift from U(1)

### L174 LValueData.auxPair_lifts_trivialLift

Use the class sum of the kernel at the chosen level to lift the constant rank-one form. Translation in the rank-one variable preserves the class sum, giving the equivariance required for spherical transfer. At a split place outside $S_0\cup Q$ and its conjugate, the auxiliary datum is vacuum and the two characters are unramified. Apply transfer with source polynomial $1-X$ for the rank-one constant system. For target rank $n$ this yields

$$
\prod_{a=0}^{n-2}(1-q_w^a\alpha X)
\bigl(1-q_w^{n-1}\alpha\beta^{-1}X\bigr).
$$

Thus the rank-one lift is spherical with the claimed polynomial. [Lean source · Class-sum equivariance and the constant eigensystem](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=184#L169)

### L191 LValueData.inner_trivialLift_self_eq_L

Let $n=2k\ge4$ and $u=X.\mathrm{trivialLift}$. Write $S=S_0\cup Q$, and let $Z_{\rm real}(k)$ be the Euler product formed from `realZetaCoeff`. We prove

$$
\|u\|^2=C\left(\prod_{w\in S_0}(q_w-1)\right)
(\text{hook constant})\,(\text{dimension of the weight space})\,
L^S(k,\mu^{-1})\left(\prod_{w\in Q}q_w\right)^{n-1},
$$

Here $C=\mathrm{vol}(I_n)\mathrm{vol}(I_1)/Z_{\rm real}(k)$ uses the two automorphic quotient volumes in Lean. [Lean source · The norm formula and its constant](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=195#L186)

**Identify local factors in the convergent range.** Apply the Rallis inner-product formula to the rank-one constant form. The source is automorphic and rapidly decreasing, and the level indicator meets the sharpness condition checked above. Since $k>1$ and both kinds of Euler coefficients have absolute values at most $1$, the partial Euler product for $\mu^{-1}$ and the product $Z_{\rm real}$ converge absolutely. For each finite set of places $R$, truncate at $S\cup\bar S\cup R\cup\bar R$. Normalize the Rallis partial integral by the quotient of the truncated partial $L$-product by the truncation of $Z_{\rm real}$. Adjoining a new $w,\bar w$ supplies a vacuum local integral that cancels the ratio of the new Euler factors. A self-conjugate place enters only once. The normalized expression is therefore equal to its value at $S\cup\bar S$. Passing to the limit gives the global product $L^S(k,\mu^{-1})/Z_{\rm real}(k)$ times the finite normalization at the chosen and twist places. [Lean source · Sharp datum, Euler convergence, and induction on truncations](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=230#L196)

**Compute the remaining local and archimedean normalizations.** At a chosen place, the stabilizer of a line has index $(q_w^n-1)/(q_w-1)$, while the stabilizer of a specified nonzero vector on it has index $q_w^n-1$. The ratio in the indicator and class-sum expansion is $q_w-1$. At a twist place the rank-one inclusion leaves $n-1$ free coordinates, giving $q_w^{n-1}$. The unit-group count cancels against the factor converting the auxiliary datum to the indicator datum. At the complex places the highest-weight Fock pairing supplies the hook constant. Converting the Petersson inner product back to the class-sum inner product gives the dimension factor. Converting the automorphic integral of the kernel to its class sum gives precisely $u$. Both quotient volumes are positive. The Euler product $Z_{\rm real}(k)$ is the exponential of a convergent logarithmic series, so it is nonzero. Hence $C\ne0$. Multiplying the factors proves the formula. [Lean source · Indices of line and vector stabilizers](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=201#L196) · [Lean source · Fock pairing and class-sum normalization](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=252#L231)

[Lean source](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=252#L191)
