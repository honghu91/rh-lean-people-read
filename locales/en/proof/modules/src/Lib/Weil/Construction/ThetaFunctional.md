# From the finite Weil cocycle to the theta functional

## Normalizing the finite multiplier

### L21 stdLattice.finProjAction

A finite-adelic unitary matrix preserves the Hermitian pairing on finite-adelic vectors and hence the Heisenberg character. The finite idèle absolute value of its determinant is $1$, so the matrix change of variables also preserves lattice measure. Use the finite multiplier $\Delta_f(g)$, which is constant on right cosets of the standard compact open subgroup. It takes value $1$ at the identity, and its value at an inverse is the complex conjugate. Multiplying the vacuum integral by the three corresponding multiplier factors gives the cocycle, which together with the matrix action and the multiplier forms the required data. [Haar measure under finite-adelic matrix change of variables](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l66-map_mulvec_haar_finadele) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=28#L18)

### L33 stdLattice.exists_gauss_sum_finProjAction

Put $K=\widehat{\mathcal O}_E^{\,n}$ and let $\tau$ be the finite trace-one element. For finite unitary elements $g,s$, the double vacuum integral in the cocycle is supported on

$$
M=\{(x,y):sx\in K,\ (gs)y\in K,\ x+y\in K\}.
$$

This is a compact module over the integral finite adeles. Each vacuum function is given by its semicharacter on the support. Since $s,gs$ preserve the pairing, the first two semicharacters become those of $x,y$. The semicharacter addition law and the fact that its square is $1$ on the integral lattice make the full integrand on $M$ equal to $\psi_0(\bar\tau\,y^*x)$. [Addition law for the semicharacter](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l51-stdlatticesemichar_add) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=57#L37)

Set $H=M\cap(K\times K)$ and $Q=M/H$. The subgroup $H$ is open and $M$ is compact, so $Q$ is finite. The character is invariant under translations by $H$. For $(a,b)\in H$, the change in $y^*x$ is $y^*a+b^*x+b^*a$. The first term equals $(x+y)^*a-(sx)^*(sa)$ and the second equals $b^*(x+y)-((gs)b)^*((gs)y)$. These differences and the third term are integral. Hence representatives define $\gamma(q)=\bar\tau y^*x$ with a well-defined character value. Multiplying by an integral scalar $t$ multiplies the pairing by $\bar t t$, giving $\psi_0(\gamma(tq))=\psi_0(\bar t t\,\gamma(q))$. If $ts^{-1}$ is integral entrywise, then $tx=(ts^{-1})(sx)$ is integral, and $ty=t(x+y)-tx$ is also integral. This gives $tq=0$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=64#L54)

The integral therefore equals $\operatorname{vol}(H)\sum_{q\in Q}\psi_0(\gamma(q))$. Also,

$$
H=(K\cap s^{-1}K)\times(K\cap(gs)^{-1}K),
$$

Its volume is $|\Delta_f(s)|^{-2}|\Delta_f(gs)|^{-2}$. Substituting this into the cocycle and using $\Delta_f(a^{-1})=\overline{\Delta_f(a)}$ gives

$$
c(g,s)\Delta_f(s^{-1})\Delta_f(gs)
=\Delta_f(g)\sum_{q\in Q}\psi_0(\gamma(q)).
$$

[Volume of the intersection with the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l156-latticemeasure_inter_eq_glmultiplier) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=48#L41)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=64#L33)

### L69 stdLattice.finProjAction_cocycle_eq_one_of_mem

If $s$ is in the standard compact open group, then $s^{-1}$ is integral. With $t=1$ in the Gauss-sum formula, $Q$ is the zero module. At $t=0$ the scalar relation gives $\psi_0(\gamma(0))=1$, so the Gauss sum is $1$. We also have $\Delta_f(s^{-1})=1$ and right invariance under this translation gives $\Delta_f(gs)=\Delta_f(g)$. Cancel the nonzero $\Delta_f(g)$ to get $c(g,s)=1$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=75#L69)

### L80 stdLattice.mem_cocycleRadical

Put $R=\{s:c(g,s)=1\ \forall g\}$. This is a subgroup, and L69 puts the standard compact open group in $R$. A finite-adelic group element is integral at all but finitely many places. The generation lemma by local supports reduces the proof to elements $s$ supported on a pair $\{w,\bar w\}$. If $w\ne\bar w$, choose a local saturating basis matrix $A$ with $A$ and $s_w^{-1}A$ integral. Let $a$ be the unitary element obtained by embedding $A^{-1}$ at the split place $w$. The component of $a^{-1}$ at $w$ is $A$, and that of $(as)^{-1}$ at $w$ is $s_w^{-1}A$, so both are integral there. Proving $a$ and $as$ belong to $R$ gives $s\in R$ by the subgroup property. Thus at a split place we may assume $s^{-1}$ integral at $w$. [The cocycle radical is a subgroup](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l61-heisenbergisvacuumcocycleradical) · [Generation by locally supported elements and the compact open subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l114-gfmem_of_kf_le_of_supportedon_le) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=86#L77)

The normalization $c(g,1)=1$ gives preservation of the model inner product by the Weil operators. Applying the triple-operator identity to the unit vacuum gives $|c(g,s)|=1$ for every $g$. Factor $g$ into a part supported on $\{w,\bar w\}$ and a part that is the identity there. The latter commutes with $s$. The multiplier product rule for disjoint supports cancels its multiplier from both sides of the Gauss identity. Now take $t=e_{\{\bar w\}^c}$. The support condition and the split-place reduction make $t s^{-1}$ integral. Thus $t$ kills $Q$, so every $q$ satisfies $q=(1-t)q$. [Cocycle identity for three Weil operators](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l33-heisenbergisvacuumweilop_triple) · [Preservation of the model inner product by Weil operators](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l52-heisenbergisvacuummodelinner_weilop) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=97#L87)

If $w\ne\bar w$, then $\overline{1-t}(1-t)=0$. The scalar identity for the Gauss character makes each $\psi_0(\gamma(q))$ equal to $1$, so the Gauss sum is a positive integer. At a split place the phase of the multiplier is the conjugate of the character of the local determinant. These character factors cancel multiplicatively in the Gauss identity, leaving positive real factors. Thus $c(g,s)$ is positive real, and its modulus is $1$. It equals $1$. [The finite multiplier at a split support](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l195-finmultiplier_eq_of_supportedon) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=102#L98)

If $w=\bar w$, write $q_w=r^2$ with $r\equiv3\pmod4$. Here the splitting character takes value $-1$ on a uniformizer, so all local multipliers in the Gauss identity are nonnegative integral powers of $(-r)$. The element $t$, supported away from $w$, kills $Q$. Since the residue characteristic at $w$ is odd, the integral adele with value $2$ at $w$ and $1$ elsewhere is a unit. It acts on $Q$ as multiplication by $2$, so $Q$ has no two-torsion. Choose an integral element $i$ with $i^2=-1$ and $\bar i i=1$. Multiplication by $i$ gives a map $f$ with $f^2(q)=-q$ preserving the Gauss character values. These values are roots of unity and the value at zero is $1$. Choose an integral-adelic unit $u$ with $\bar u u=-1$. Multiplication by $u$ permutes $Q$ and conjugates the character values, so the Gauss sum is real. Since $-r\equiv1\pmod4$, the Gauss identity now satisfies the four-element orbit sign lemma, giving $c(g,s)=1$. This completes the local cases and proves that the finite cocycle is identically $1$. [Residue-field size at a conjugation-invariant place](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean#l23-stablyunramexists_sq_eq_q_of_inert) · [Local multiplier as a power of the uniformizer factor](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l146-glmultiplier_eq_pow_of_local) · [Sign of the Gauss sum from four-element orbits](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean#l11-eq_one_of_orbits) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=116#L103)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=116#L80)

### L120 finAction

Retain the finite matrix action and finite multiplier. Inserting the identity value $1$ of the cocycle gives a finite action with trivial cocycle, from which one obtains the Weil representation. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=121#L118)

### L129 weilMultiplier

At each infinite place take the conjugate of the principal minor on the negative coordinates. Multiplying these values by the finite multiplier gives the adelic multiplier $\Delta(g)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=129#L127)

### L135 vacuumMeasure

Push the product of the real vacuum measure and the finite lattice measure along the adelic coordinate isomorphism. As the isomorphism is additive, the resulting adelic vacuum measure is Haar measure. [Decomposing the adelic Heisenberg coordinates](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l254-adelicsum) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=136#L133)

### L138 isVacuum_vacuumFn

Under the adelic orthogonal sum, $\mathrm{vacuumFn}$ is the product of the real and finite vacua. The orthogonal sum construction therefore makes it the vacuum for the pushforward measure. [Product of vacua under orthogonal sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l76-heisenbergorthogonalsumisvacuum) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=139#L138)

### L146 Matrix action of the adelic unitary group

Identify group elements with their adelic unitary matrices and act by matrix multiplication on vectors. The identity matrix fixes vectors, matrix multiplication composes the actions, and matrix action distributes over vector addition. This gives the additive group action. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source#L146)

### L148 smul_eq_mat_mulVec

At $g,x$, the inherited action multiplies $x$ by the matrix underlying $g$. The two expressions thus agree pointwise. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source#L148)

### L150 Continuity of the adelic matrix action

Taking the underlying matrix of a group element is continuous. Its vector action is given by finite coordinate sums and products, so the action is jointly continuous in the element and the vector. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source#L150)

### L158 adelicAction

In the adelic orthogonal sum coordinates, the action separates into the real-block unitary action and the finite-adelic unitary action. Both preserve their respective characters and measures, so the full action preserves the full character and vacuum measure. The multiplier is the product of the real and finite multipliers. It is continuous, has value $1$ at the identity, and takes conjugate values at inverses.

Move the double vacuum integral for the full cocycle to the product of real and finite coordinates. The action, vacuum, and character split, making the integrand a product of the real and finite factors. The integral is thus the product of the two cocycle integrals. Including each of their three multiplier factors gives $1$ in both the real and the finite formulas. The full adelic cocycle is therefore trivial. [Real and finite parts of the adelic matrix action](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l267-mat_mulvec_adelicsum) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=168#L154)

## Rational translations, Fourier coefficients, and the theta functional

### L177 Space.ratVectors

For the space $V=(J,X)$, embed a rational vector $v$ coordinatewise into the adeles and then multiply it on the left by $X^{-1}$. The image of this additive map is the rational-point subgroup $\Lambda_V$ in standard coordinates. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=177#L175)

### L180 Space.mem_ratVectors_iff

The condition $y$ belongs to $\Lambda_V$ means that some rational $v$ satisfies $y=X^{-1}v$. Multiplying by $X$ shows that it is equivalent to $Xy$ belonging to the diagonal lattice of rational points. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=181#L179)

### L183 Compact quotient by the rational points of the space

The linear homeomorphism $v\mapsto X^{-1}v$ sends the diagonal rational lattice to $\Lambda_V$. It therefore induces a homeomorphism of the two additive adelic quotients. The quotient by the diagonal rational lattice is compact, so $\mathbb A_E^n/\Lambda_V$ is compact. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=185#L183)

### L189 Space.beta_vecAtPoint_eq_one

For two rational vectors, changing coordinates by $X^{-1}$ identifies their standard-form pairing with the original rational-form pairing. The argument of the Heisenberg character is therefore the adelic image of a rational element. The global additive character is trivial on diagonal rational elements, so the bicharacter is $1$. [The global character is trivial on diagonally embedded rational elements](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l62-psi_toadele) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=190#L189)

### L194 Space.IsRatInvariant

A bounded functional $\ell$ is rationally invariant when every $\gamma\in\Lambda_V$ and every model vector $v$ satisfy $\ell(\varrho(\gamma)v)=\ell(v)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=194#L192)

### L198 Space.IsThetaFunctional

A theta functional is rationally invariant. It also requires the squared modulus of the coefficient of the vacuum $e$ $x\mapsto\theta(\varrho(x)e)$ to have mean $1$ for Haar probability measure on the compact quotient $\mathbb A_E^n/\Lambda_V$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=199#L196)

### L206 Space.isDualFamily_beta_sq

For a rational vector $\xi$ define $\chi_\xi(x)=\beta(x,X^{-1}\xi)^2$. This is a continuous unitary character in $x$ and converts addition of $\xi$ into multiplication of characters. Since the bicharacter is $1$ on pairs of rational points, the character is periodic under $\Lambda_V$. Its argument for the global additive character is $j\,\xi^*J Xx$.

Suppose every $\chi_\xi(x)$ equals $1$. Because $j$ is nonzero and $J$ is invertible over the number field, varying the rational parameter allows each coordinate of $Xx$ to be tested against every rational scalar. The annihilator of the diagonally embedded number field under the global character pairing is the number field itself. Thus $Xx$ is a diagonal rational vector, so $x\in\Lambda_V$. Conversely, for fixed $\xi$, if the character is $1$ for all $x$, nondegeneracy of the adelic additive pairing gives $j\,\xi^*J=0$, and therefore $\xi=0$. This gives the dual character family separating points of the quotient. [Annihilator of rational points and global nondegeneracy](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l74-mem_ratadeles_of_psi) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=217#L206)

### L219 Space.summable_modelInner

In the Wiener summation bound take $W_1=W$, the identity map for the direction, and $T(v)=\langle f',v\rangle$. Use the vacuum $e$, whose value at zero is nonzero. The reproducing identity gives $\big|\langle f',\varrho(z+x)e\rangle\big|=|f'(z+x)|$. Since $f'$ is integrable, this verifies the hypothesis of the summation bound. Use parameter map $\xi\mapsto X^{-1}\xi$. Only finitely many rational points map into any compact set. The resulting bound shows $\sum_{\xi\in E^n}|\langle f',\varrho(X^{-1}\xi)f\rangle|$ is finite. [Wiener summation bound](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l37-heisenbergisvacuumwiener_bound) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=223#L219)

### L229 Space.IsRatInvariant.isContPeriodic

For rationally invariant functionals $\ell,\ell'$, consider

$$
F_{f,f'}(x)=\ell(\varrho(x)f)\overline{\ell'(\varrho(x)f')}.
$$

This function is continuous. When translating $x$ by a rational vector, apply Heisenberg multiplication and rational invariance inside each functional. The same unit-modulus phase occurs in both factors and taking the complex conjugate in the second makes the phases cancel. Thus $F_{f,f'}$ is a continuous function on the quotient. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=231#L227)

### L235 Space.IsRatInvariant.quotMean_eq

The quotient mean of $F_{f,f'}$ is a sesquilinear form in $(f',f)$. Each integrand is continuous on the compact quotient and therefore integrable. Applying any $\varrho(y)$ to both $f,f'$ translates $x$ in the integrand, since the common Heisenberg phase cancels under conjugation. Translation invariance of the Haar mean makes the form Heisenberg invariant. Uniqueness of the invariant integral form makes it $c\langle f',f\rangle$, where $c$ is the mean for two vacuum inputs. [Uniqueness of a Heisenberg-invariant integral form](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=238#L233)

### L240 Space.IsRatInvariant.hasSum_modelInner

Use $\chi_\xi(x)=\beta(x,X^{-1}\xi)^2$ as the dual characters. By rational invariance of $\ell$, replacing $f$ by $\varrho(X^{-1}\xi)f$ multiplies $F_{f,f'}(x)$ by $\chi_\xi(x)$. Indeed, moving the rational translation to the left of $\varrho(x)$ gives the commutator factor $\beta(x,X^{-1}\xi)^2$, after which $\ell$ removes that translation. The Fourier coefficient in the convention $\operatorname{mean}(\chi_\xi F_{f,f'})$ is therefore $c\langle f',\varrho(X^{-1}\xi)f\rangle$ by the preceding result.

These coefficients are absolutely summable. Apply Fourier inversion at $x=0$, where every character equals $1$, to obtain

$$
\sum_{\xi\in E^n}c\langle f',\varrho(X^{-1}\xi)f\rangle
=\ell(f)\overline{\ell'(f')}.
$$

[Fourier inversion for absolutely summable coefficients](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=244#L240)

### L253 Space.exists_isThetaFunctional

For a rationally invariant functional $\ell$, use $\ell$ on both sides of the vacuum product. Its mean $c$ is nonnegative. If $c=0$, the preceding summation formula gives $|\ell(f)|^2=0$ for every $f$, so $\ell=0$. If $c>0$, dividing by $\sqrt c$ normalizes it to a theta functional. It therefore suffices to construct a nonzero rationally invariant functional. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=258#L248)

For a fixed model vector $u$, put

$$
\Lambda_u(f)=\sum_{\xi\in E^n}\langle u,\varrho(X^{-1}\xi)f\rangle .
$$

For every $f$ this sum converges absolutely. The finite partial sums are bounded linear functionals and are pointwise bounded by absolute convergence. The uniform boundedness principle makes their pointwise limit a bounded linear functional. For a rational translation applied to $f$, the Heisenberg character of two rational points is $1$. The translation simply reindexes $\xi$, so $\Lambda_u$ is rationally invariant. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=264#L259)

To find a nonzero $\Lambda_u$, put $u_a=\varrho(-a)e$. Apply $\varrho(a)$ to both entries of the inner product to get

$$
\Lambda_{u_a}(u_a)=\sum_{\xi\in E^n}
\chi_\xi(a)\langle e,\varrho(X^{-1}\xi)e\rangle .
$$

The coefficients are absolutely summable, so take the quotient mean termwise. The character for nonzero $\xi$ has mean zero, and the constant term is $\langle e,e\rangle=1$. The total mean is $1$, so some $a$ has nonzero value. Choose this functional and normalize it to a theta functional. [Character averaging leaves only the zero term](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l50-isdualfamilytsum_coeff_eq_quotmean) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=264#L261)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=264#L253)

### L270 Space.IsThetaFunctional.exists_eq_apply_smul

Let $\theta$ be normalized by the vacuum mean. It is nonzero, so take $u$ with $\theta(u)=1$. For a rationally invariant functional $\ell$, apply the Fourier summation formula with $f'=u$ and with second functional $\theta$. The value $\ell(f)$ equals the mixed vacuum mean $c$ times $\sum_\xi\langle u,\varrho(X^{-1}\xi)f\rangle$. Using $\theta$ for both functionals makes the factor $1$, so the same sum equals $\theta(f)$. Thus $\ell(f)=c\theta(f)$. Taking $f=u$ gives $c=\ell(u)$ and hence $\ell=\ell(u)\theta$. [Lean source · Comparing the same rational series and evaluating at $u$](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=273#L270)

### L277 Space.IsThetaFunctional.eq_smul

With the common choice of $u$ above, set $c=\ell(u)$. The preceding identity gives $\ell=c\theta$, so all rationally invariant functionals lie on the same complex line. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=278#L275)

### L280 Space.IsThetaFunctional.injective_apply_heisOp

If two data have the same theta values after every Heisenberg translation, let $f$ be their difference. Then $\theta(\varrho(x)f)=0$ for all $x$. Use the quotient-mean inner product formula with $\theta$ for both functionals and inputs $f,f$. Vacuum normalization gives proportionality factor $1$, so $\langle f,f\rangle$ equals the mean of the zero function. Positive definiteness of the model inner product gives $f=0$. Thus the translated evaluations separate the original data. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=282#L280)
