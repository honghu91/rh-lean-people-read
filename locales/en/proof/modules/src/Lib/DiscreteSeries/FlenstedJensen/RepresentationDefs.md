# Parameters, coefficients, and derived actions for unitary discrete series

Let $J$ be the Hermitian form matrix, $\varepsilon_i\in\{1,-1\}$ the coordinate signs, and $J_\varepsilon=\operatorname{diag}(\varepsilon_i)$. Write $N$ for the number of coordinates and $l=2\lambda$ for the doubled Harish-Chandra parameter.

## The group, roots, and the lowest K-type

### L22 unitaryLie

The real Lie algebra of the unitary group consists of complex matrices satisfying $X^*J+JX=0$. The condition is closed under addition and real scalar multiplication because the adjoint is real-linear, so it gives a real subspace. [Lean source · The real subspace given by a linear equation](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=23#L21)

### L27 expU

If $X^*J=-JX$, the power series gives $\exp(X^*)J=J\exp(-X)$. With $\exp(X)^*=\exp(X^*)$ this yields $\exp(X)^*J\exp(X)=J$. The exponential is invertible with inverse $\exp(-X)$, so gives a unitary group element. [Lean source · Preservation of the form via the exponential identity](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=29#L26)

### L33 weightMinors

For integer weight $l$ and each integer threshold $t$, take the principal minor of $g$ on $\{i:l_i\ge t\}$. For $t\le0$ divide this factor by $\det g$. On invertible matrices, sufficiently low thresholds give the full determinant and it cancels the denominator. Sufficiently high thresholds give the empty minor $1$. Only finitely many factors contribute, defining the weighted principal-minor product $m_l(g)$. [Lean source · Multiplying principal minors at the weight thresholds](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=33#L31)

### L36 gapThreshold

Given a nonnegative integer $A$, define the required parameter gap as $500N^3+A$. [Lean source · The numerical threshold](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=36#L35)

### L40 twoRho

For a relation $r$, coordinate $i$ counts indices $j$ satisfying $r(i,j)$ and $l_j<l_i$, then subtracts the count satisfying $r(i,j)$ and $l_i<l_j$. The full relation $r$ gives the positive root sum $2\rho$, and the same-sign relation gives the compact positive root sum $2\rho_c$. [Lean source · Counting positive and negative contributions in parameter order](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=40#L38)

### L44 paramAddRho

Take $\lfloor(l_i+2\rho_i)/2\rfloor$ at each coordinate. The discrete-series parity condition makes the numerator even, so this gives $\mu=\lambda+\rho$. [Lean source · Adding the positive half-sum of roots to the parameter](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=44#L42)

### L48 weylDimensionPoly

For each ordered pair satisfying $l_j<l_i$ take the difference $(l_i-l_j)/2$. Multiply the differences and divide by $\prod_{j=0}^{N-1}j!$ to obtain the Weyl polynomial in the chosen normalization. [Lean source · Root difference product and factorial denominator](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=49#L46)

### L53 maxCompactU

Take $U(J_\varepsilon)\cap U(I)$, the matrices preserving both the signature form and the standard positive definite inner product. For any such matrix $k$, $k^*k=I$ makes $k^*J_\varepsilon k=J_\varepsilon$ equivalent to commuting with $J_\varepsilon$. Thus the group consists of unitary matrices on the two signature blocks. [Lean source · The standard unitary subgroup of the indefinite unitary group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=53#L51)

### L55 Compactness of the compact unitary subgroup

The standard unitary group is compact. Preservation of the signature form is a closed matrix condition, so the intersection is a closed subspace of the standard unitary group and is compact. [Lean source · Compactness of the closed subspace](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=56#L55)

### L59 haarK

On the compact group $K$ choose Haar measure normalized to give the whole group measure $1$. [Lean source · Normalizing Haar measure on the entire group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=59#L58)

### L63 entryMask

Filter matrix entries by the relation $r$. Keep $g_{ij}$ if $r(i,j)$ and use zero otherwise. The operation is complex-linear entrywise, so it is continuous on the finite-dimensional matrix space. [Lean source · Keeping the specified matrix entries](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=64#L61)

### L68 blockDiagPart

For the relation $\varepsilon_i=\varepsilon_j$ the two same-sign blocks remain and the cross-sign blocks vanish. [Lean source · The matrix projection to same-sign blocks](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=68#L66)

### L72 HCParam

For signature $\varepsilon$ a parameter is an integer coordinate vector. It represents the doubled parameter $2\lambda$ and can also be used as an integer weight. [Lean source · The underlying type of the parameter](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=72#L70)

### L75 toHCParam

View the given integer vector as a parameter for the specified signature, keeping its coordinates. [Lean source · Equipping an integer vector with the specified signature](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=75#L74)

### L79 HCParam.compactForm

Keep the integer vector and take all signs positive, corresponding to compact group $U(N)$. [Lean source · Using the same weight for the compact group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=79#L77)

### L83 HCParam.kTypeNormSq

Define $c_l=\int_K|m_l(k)|^2\,dk$, the squared norm of the weighted minor for Haar probability on the compact group. [Lean source · The squared norm on the compact group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=83#L81)

### L87 HCParam.HasGap

The gap condition requires distinct coordinates of $l$ and even $l_i+N-1$, so each $\lambda_i$ is in $(N-1)/2+\mathbb Z$. For opposite signs require $|l_i-l_j|\ge2h$, or equivalently $|\lambda_i-\lambda_j|\ge h$. [Lean source · Regularity, parity, and the noncompact root gap](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=90#L85)

### L93 HCParam.HasLargeGap

Specialize the preceding $h$ to $500N^3+A$. [Lean source · Substituting the large-gap threshold](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=93#L92)

### L97 HCParam.lowestKType

Subtract the compact positive root sum $2\rho_c$ coordinatewise from $\mu=\lambda+\rho$. This gives the lowest $K$-type weight $\Lambda=\lambda+\rho-2\rho_c$. [Lean source · Taking the positive root sum for same-sign pairs](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=98#L95)

### L102 HCParam.casimirValue

With the doubled parameter and root-sum normalization, take $\frac14\sum_i(l_i^2-(2\rho_i)^2)=\|\lambda\|^2-\|\rho\|^2$ as the Casimir eigenvalue. [Lean source · Difference of the squared norms of the parameter and half-sum of roots](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=102#L100)

## The coefficient integral

### L106 HCParam.flenstedJensen

For matrices $g,z$ define the normalized integral

$$
\mathcal J_\lambda(g,z)=
\frac{1}{c_\Lambda}\int_K
\frac{m_\Lambda(gk)\overline{m_\Lambda(k)}}{m_{-\mu}(k^*zk)}\,dk ,
$$

Here $\Lambda$ is the lowest $K$-type weight, $\mu=\lambda+\rho$, and $c_\Lambda$ is the squared norm of the weighted principal minor. [Lean source · Integrand and normalization of the Flensted–Jensen integral](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=108#L104)

### L112 HCParam.dsCoeff

Let $a_g$ be the same-sign block part of $g$. The discrete-series coefficient is $\psi_\lambda(g)=\mathcal J_\lambda(a_g,a_g^{-1}g)$. [Lean source · Taking the block diagonal part and the remaining factor as integral arguments](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=113#L110)

### L118 HCParam.formalDegree

For the specified Haar measure on the indefinite unitary group, define formal degree by the reciprocal squared coefficient integral $(\int |\psi_\lambda(g)|^2\,dg)^{-1}$. [Lean source · The reciprocal of the squared coefficient integral](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=118#L117)

### L122 HCParam.dsKernel

Multiply the conjugate coefficient by the formal degree to define the kernel $e_\lambda(g)=\deg_\lambda\,\overline{\psi_\lambda(g)}$. [Lean source · Product of the conjugate coefficient and formal degree](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=122#L120)

## Signatures, triangular weights, and holomorphic extension

### L127 negCount

Take the cardinality of coordinates with sign $-1$. [Lean source · Counting the negative-sign fiber](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=127#L126)

### L129 negCount_neg_add

An integer unit is $1$ or $-1$. Negation turns exactly the positive coordinates into negative coordinates, so the two negative counts sum to the number of coordinates. [Lean source · Complementary sign fibers](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=130#L129)

### L132 negCount_sumElim

For the concatenated signatures, the negative-sign fiber is the disjoint union of the original negative-sign fibers and their cardinalities add. [Lean source · The bijection of the negative-sign fiber with the disjoint union](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=133#L132)

### L135 negCount_one_and_neg_one

The negative fiber is empty for all positive signs and the full index set for all negative signs, giving cardinalities zero and the size of the index set. [Lean source · The fibers of the two constant signatures](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=136#L135)

### L138 exists_equiv_of_card_neg

Equal total coordinate counts and equal negative counts imply equal positive counts. Take a bijection of positive fibers and a bijection of negative fibers and combine them. The resulting index bijection preserves signs. [Lean source · Combining bijections of the sign fibers](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=140#L138)

### L144 diagChar

On the diagonal of $b$ take $\prod_i b_{ii}^{w_i}$, with integer exponents $w_i$. This is the diagonal character in the triangular transformation law. [Lean source · The product of powers of diagonal entries](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=144#L142)

### L148 IsBorelMatrix

Require $b$ to be block upper triangular in the order $o$ with $\det b\ne0$. If $o_j<o_i$, the entry $b_{ij}$ must be zero. [Lean source · Block triangularity and nonzero determinant](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=148#L146)

### L151 IsKDominant

For two indices of the same sign, require $w_i\ge w_j$ when $o_i<o_j$. Thus the dominance condition compares weights inside each compact signature block. [Lean source · Comparing weights in the same-sign order](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=151#L150)

### L155 IsPosFirstOrder

Require distinct values of $o$, with every positive-sign coordinate preceding each negative-sign coordinate. [Lean source · Distinct order values and positive signs first](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=155#L153)

### L159 HasHolGap

For each positive index $i$ and negative index $j$ require $w_j-w_i\ge\gamma$. This is a uniform directed gap from the positive weights to the negative weights. [Lean source · The weight gap across the signs](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=159#L157)

### L163 blockDiagAlg

Take the complex matrices commuting with $J_\varepsilon$. The commutation condition forces opposite-sign entries to vanish and allows arbitrary same-sign blocks. This is the block diagonal subalgebra. [Lean source · The block diagonal algebra as a centralizer](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=163#L161)

### L171 IsHolOfWeight

Let $F$ be defined on a product of indefinite unitary groups. Require an extension $F'$ to complex matrix variables. When $h_\tau$ are unitary elements and $b_\tau$ are invertible matrices triangular for $o$, and both commute with the specified signature matrix $J_{\varepsilon'}$, require $F'$ to be holomorphic at $(h_\tau b_\tau)_\tau$ and to satisfy

$$
F'((h_\tau b_\tau)_\tau)=F(h)\prod_\tau
\operatorname{diagChar}_{u_\tau}(b_\tau).
$$

By default $\varepsilon'$ has all signs positive. [Lean source · Analyticity and covariance under right triangular multiplication](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=174#L169)

### L178 holMinors

Take $c_i=2\sum_j|o_j|$ if $\varepsilon_i=1$ and $c_i=0$ otherwise. Divide the weighted principal-minor product for $o+c$ by that for $c$ to define $\operatorname{holMinors}$. [Lean source · Using the same positive-block shift in numerator and denominator](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=179#L176)

### L183 holMinorsPi

At coordinate $\tau$ use weight $u_\tau$ and unitary element $h_\tau$, and multiply the resulting $\operatorname{holMinors}$ values. [Lean source · Taking the product over the finite coordinate set](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=183#L181)

### L187 diagTorus

Place the unit-circle values $t_i$ on the diagonal. Every $t_i$ is a unit with $t_i\bar t_i=1$, so the matrix is invertible and preserves $J_\varepsilon$, defining a torus element of the unitary group. [Lean source · Checking invertibility and unitarity coordinatewise](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=188#L185)

## Lie algebra actions and the Casimir

### L192 GlModule

A module for $\mathfrak{gl}_N(\mathbb C)$ is a complex-linear map $\rho$ from matrices to linear endomorphisms satisfying $\rho([X,Y])=[\rho(X),\rho(Y)]$. [Lean source · Preservation of commutators by the action](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=194#L190)

### L201 IsUnitaryRep

For a group action $\pi$ and continuous sesquilinear form $B$, require continuous vector orbits, invariance of $B$ under $\pi$, conjugate symmetry, and positive definiteness. Require also a constant $C$ with the operator norm bound $\|\pi(g)\|\le C\|g\|^A$. [Lean source · Strong continuity, unitary form, and growth bound](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=206#L199)

### L208 Function coercion for Lie algebra modules

Use the structure's action map $\rho$ as its evaluation function, so applying the module structure to a matrix returns the associated linear endomorphism. [Lean source · Reading the action map from the module structure](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source#L208)

### L212 GlModule.E

Write $\rho(E_{ab})$ for the action of the matrix unit with $1$ only at entry $(a,b)$. [Lean source · Evaluating the action on a matrix unit](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=212#L210)

### L216 GlModule.restrictTo

If $P$ is stable under every $\rho(X)$, define $\rho_P(X)$ as restriction to $P$. Addition, scalar multiplication, and composition agree with those in the ambient space, so the original linearity and commutator identities hold on $P$. [Lean source · Restricting the action to an invariant subspace](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=217#L214)

### L221 IsDerivedAction

Given a linear map $\iota$ from the module, require for every real Lie algebra element $Y$ and vector $v$ that the derivative of $\pi(\exp(tY))\iota(v)$ at $t=0$ be $\iota(\rho(Y)v)$. [Lean source · Defining the derived action through the one-parameter subgroup](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=221#L219)

### L225 GlModule.IsCompactPrimitive

When $a,b$ have the same sign and $l_b<l_a$, the compact raising operator is $\rho(E_{ab})$. A vector is compact primitive if all these operators annihilate it. [Lean source · Vanishing under the raising operators for compact positive roots](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=225#L223)

### L229 HCParam.IsKHighest

In addition to the compact primitive condition, require that each diagonal operator $\rho(E_{aa})$ act on the vector by multiplication by $\nu_a$. This gives a $K$-highest vector of weight $\nu$. [Lean source · The diagonal and compact raising-operator conditions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=229#L227)

### L233 HCParam.rootCone

The root cone consists of integer vectors $\beta$ for which every integer ordering vector $o$ satisfying $l_j<l_i\Rightarrow o_i<o_j$ also satisfies $\sum_i o_i\beta_i\le0$. [Lean source · The half-space condition for every compatible ordering vector](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=233#L231)

### L237 GlModule.IsCoeffMap

A family of linear maps $c(g)$ satisfies the coefficient map condition if for every $g,Y,v,t$, the derivative of $t\mapsto c(g\exp(tY))v$ is $c(g\exp(tY))\rho(Y)v$. This identifies differentiation along the group direction with the algebra action on the module. [Lean source · Differentiation along right multiplication by a one-parameter group](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=238#L235)

### L242 GlModule.casimir

For the ordered pairs $(a,b)$ selected by relation $r$, sum $\rho(E_{ab})\rho(E_{ba})$ to get the corresponding Casimir operator. [Lean source · Summing compositions of matrix unit actions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source&end=242#L240)

### L244 GlModule.casimirK

In the Casimir sum keep only matrix unit pairs with $\varepsilon_a=\varepsilon_b$ to get the compact Casimir. [Lean source · Restricting the sum to same-sign blocks](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean&view=source#L244)
