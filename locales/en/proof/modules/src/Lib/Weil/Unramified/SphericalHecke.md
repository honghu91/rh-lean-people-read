# Spherical Hecke operators, joint spectrum, and level representations at split places

Let $E$ be a CM number field, $G_f$ the finite adelic unitary group, and $K_0$ its standard integral subgroup. Write $\bar w$ for the conjugate of $w$. At a split pair $w,\bar w$, the unitary condition determines either component from the other. The action on that pair can be expressed by $\operatorname{GL}_N(E_w)$. [Local embedding at a split place](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit)

### L22 maxCompactAt

Define $K(w)=K_0\cap G_f[\{w,\bar w\}]$, where the second subgroup consists of elements with all components outside the pair equal to $1$. At split places this is the image of $\operatorname{GL}_N(\mathcal O_w)$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=22#L20)

### L26 heckeSplit

At split $w$, restrict $\pi$ to $\operatorname{GL}_N(E_w)$ by $\operatorname{atSplit}_w$. For $0\le j\le N$, $T_{w,j}$ is the Hecke operator of the basic double coset $\operatorname{GL}_N(\mathcal O_w)\operatorname{diag}(\varpi_w I_j,I_{N-j})\operatorname{GL}_N(\mathcal O_w)$. On spherical vectors it is the sum of the actions of $\pi$ at the corresponding coset representatives. For $j>N$ the basic double coset is empty and the operator is zero. [Basic local Hecke operator](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l137-heckegl) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=26#L24)

### L30 sphericalAt

Take the subspace of the representation fixed pointwise by $K(w)$. Its vectors are spherical at $w$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=30#L28)

### L35 FinPlace.IsSplit.star

The split condition is $w\ne\bar w$. Conjugation is a bijection of order two, so conjugating gives another unequal pair. Hence $\bar w$ is split. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source#L35)

### L37 Gf.supportedOn_star

Support at one place allows that place and its conjugate. Replacing $w$ by $\bar w$ just exchanges the pair, giving the same support subgroup. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source#L37)

### L41 levelSpace_le_sphericalAt

If neither $w,\bar w$ belongs to the finite set $S$, every element of $K(w)$ has components $1$ on $S$. Thus $K(w)\subseteq K_0\cap\operatorname{trivialOn}(S)$, and any vector fixed by the latter is fixed by $K(w)$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=42#L39)

### L44 mem_sphericalAt_iff

The split embedding has image the subgroup supported at $w,\bar w$. It maps the local integral group onto the intersection with $K_0$. Thus sphericity at $w$ is equivalent to invariance under $\operatorname{GL}_N(\mathcal O_w)$ in the restricted representation. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=45#L44)

### L47 map_heckeSplit

Let $L$ be semilinear for $\sigma$ and satisfy $L(\pi(g)v)=\pi'(g)L(v)$ on the given $v$ for each $g$ supported on $w,\bar w$. Expand the Hecke sum over cosets. The map $L$ preserves sums, and the indicator weights $0,1$ are fixed by $\sigma$. Moving $L$ through the terms gives $L(T_{w,j}v)=T'_{w,j}L(v)$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=49#L47)

### L51 heckeSplit_comm_of_trivialOn

If $g$ is trivial at $w,\bar w$, componentwise multiplication makes it commute with every element supported on the pair. Thus $\pi(g)$ obeys the intertwining condition of the preceding lemma for all coset representatives. It commutes with $T_{w,j}$. [Commutation of elements with disjoint support](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l82-gfcommute_supportedon_trivialon) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=53#L51)

### L60 heckeSplit_star

Let $v$ be spherical at $w$. The two split embeddings have the same support subgroup. Passing from local matrices at $\bar w$ to matrices at $w$ applies field conjugation and inverse transpose. This carries one local integral group to the other, identifying the fixed-vector conditions. Field conjugation preserves the uniformizer valuation of the diagonal entries, and transpose preserves the basic double coset. Inverse transpose therefore sends it to the inverse basic double coset. Transport the coset sum to obtain

$$
T_{\bar w,j}v
=T_{1_{D_{w,j}}(\,\cdot\,^{-1})}v
$$

This equality uses the local representation through $w$. [Transport of the Hecke sum on fixed vectors](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l72-heckefun_comp) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=66#L57)

### L68 heckeSplit_dual

If $i+j=N$, the uniformizer scalar $\varpi_w I_N$ sends $D_{w,i}^{-1}$ to $D_{w,j}$. In the diagonal representative it replaces the $i$ entries $\varpi_w^{-1}$ by $1$ and the other $j$ entries by $\varpi_w$, after which the diagonal entries can be permuted. By the conjugate-place identity and local duality, $\pi(\operatorname{atSplit}_w(\varpi_w I_N))T_{\bar w,i}v=T_{w,j}v$. [Local formula for complementary double cosets](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l190-heckegl_dual) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=70#L68)

### L72 heckeSplit_comm_of_atPlace_mem

Suppose $g_w\in\operatorname{GL}_N(\mathcal O_w)$. Write $g=g_0\operatorname{atSplit}_w(g_w)$ with $g_0$ trivial on this pair of places. The local integral factor fixes the spherical vector $v$ and also $T_{w,j}v$, since the indicator is bi-invariant. The action of $g_0$ commutes with $T_{w,j}$. Together these give $T_{w,j}\pi(g)v=\pi(g)T_{w,j}v$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=75#L72)

### L80 heckeSplit_adjoint

Let $B$ be an invariant pairing of the representations, semilinear for $\sigma$ in the first variable, with both inputs spherical at $w$. Adjointness of the local Hecke sum moves the double coset from the first argument to the second and inverts it. The weights $0,1$ are fixed by $\sigma$. The conjugate-place identity identifies the resulting operator with $T'_{\bar w,j}$, so

$$
B(T_{w,j}v,v')=B(v,T'_{\bar w,j}v').
$$

[Adjointness of local double-coset sums](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l131-isbiinvariantheckefun_adjoint) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=83#L77)

### L87 heckeSplit_mem_levelSpace

Let $v$ be spherical at $w$ and transform by $\chi$ under $K\subseteq K_0$. Each $g\in K$ has an integral local component at $w$. Apply L72 on $v$ to get $\pi(g)T_{w,j}v=T_{w,j}\pi(g)v=\chi(g)T_{w,j}v$. This preserves the level and its character. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=89#L85)

### L93 heckeSplit_comm

Suppose $v$ is spherical at the split places $w,u$. If $u$ differs from both $w,\bar w$, the two operators are sums of representatives supported on disjoint pairs and commute termwise. If $u=w$, use commutativity of the spherical Hecke algebra of $\operatorname{GL}_N(E_w)$. If $u=\bar w$, the second operator becomes an inverse double-coset operator on the same local group. It is still spherical Hecke and preserves the local fixed space, so the same commutativity applies. In all three cases $T_{w,i}T_{u,j}v=T_{u,j}T_{w,i}v$. [Commutativity of bi-invariant local Hecke functions](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l147-isbiinvariantheckefun_comm) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=99#L91)

### L106 IsUnitary.le_span_hecke_eigenvectors

Let $U$ be a finite-dimensional complex subspace spherical at a conjugation-stable set of split places and preserved by all the $T_{w,j}$ there. For the invariant positive definite pairing, the restrictions to $U$ commute and $A=T_{w,j}|_U$ has adjoint $A^*=T_{\bar w,j}|_U$ in the same family. Suppose the span of joint eigenvectors in $U$ is proper. Applying the common generalized eigenspace lemma to the commuting adjoints gives eigenvalues $c$ whose joint generalized eigenspace is not contained in this span. [Choosing a joint generalized eigenspace outside a given subspace](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l97-exists_eigenvector_of_commute) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=113#L103)

For $x$ in that space, if $(A^*-c)^m x=0$, induct on $m$ to obtain $(A-\bar c)x=0$. For exponent zero we have $x=0$. In the successor case apply induction to $(A^*-c)x$ and use commutativity of $A$ and $A^*$ to get

$$
\|(A-\bar c)x\|_B^2
=B(x,(A^*-c)(A-\bar c)x)
=B(x,(A-\bar c)(A^*-c)x)=0 .
$$

Positive definiteness gives the desired equality. It holds for each $A$, so all vectors of the joint generalized eigenspace are joint eigenvectors, a contradiction. Hence the joint eigenvectors span $U$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=116#L113)

[Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=116#L106)

### L120 Weight

A weight $\kappa$ has two parts. At each infinite place $v$, $\kappa_1(v,h)$ counts columns of height $h$ in the Young diagram and $\kappa_2(v)$ is the integral exponent of the determinant. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=120#L118)

### L124 heckePoly

Given $q,N$ and scalars $t_j$ in a commutative ring, define the Hecke polynomial by

$$
P(X)=\sum_{j=0}^N(-1)^j q^{\binom{j}{2}}t_j X^{N-j}.
$$

The $j$th input determines the coefficient of degree $N-j$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=125#L122)

### L131 HasHeckePolyAt

In the right regular representation of the finite adelic group, require $f$ to be spherical at split $w$ and scalars $t_j$ to satisfy $T_{w,j}f=t_jf$ for every $j$. The polynomial formed from $q_w,N,t_j$ by the preceding definition must equal the chosen $P$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=133#L129)

### L137 IsEigenform

Require $f\ne0$. Outside a finite set, every $w$ of prime residue-field cardinality $q_w$ must be split and have the prescribed Hecke polynomial $P(w)$ on $f$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=138#L135)

### L142 IsSphericalOff

For a finite set of places $S$, require $f\ne0$, fixed by $K_0\cap\operatorname{trivialOn}(S)$, and with Hecke polynomial $P(w)$ at every split place with $w,\bar w\notin S$. These conditions give the nonzero vector, its global level, and its local eigensystem outside the level. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=143#L140)

### L147 HasLabel

At split $w$, require $f$ to be fixed by the kernel of reduction on the local integral group, so that the action on such vectors factors through the residue group $\operatorname{GL}_N(k_w)$. Then require the group-algebra element $\sum_x\overline{\Xi(x)}\,x$ to act nontrivially on $f$. Use an integral lift for each residue element. Kernel invariance makes the action independent of the lift. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=149#L145)

### L153 jumps

For a complex embedding $\sigma$, let $v$ be its infinite place. Number the indices by $1\le j\le N$ and put $\lambda_j=\kappa_2(v)+\sum_{j\le h<N}\kappa_1(v,h)$. The multiset has $N$ elements, with the $j$th given by

$$
\begin{cases}
j-1-\lambda_j,& \sigma=\Phi_v,\\
\lambda_j+N-j,& \sigma\ne\Phi_v.
\end{cases}
$$

Lean uses indices starting at $0$. It first computes the second possible value $u$, and the first is $N-1-u$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=155#L151)

### L162 heckePolyEval

For a sequence $t_i$ in a complex vector space and a complex scalar $X$, take the vector-valued sum $\sum_{i=0}^N(-X)^i q_w^{\binom{i}{2}}t_i$. The powers increase from the constant term, reversing the order in L124. [Lean source · Weighting the vector terms by $(-X)^i$](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=163#L160)

### L170 heckePolyOp

Use the endomorphisms $T_{w,i}$ as $t_i$ in the preceding sum to obtain $H_w(X)=\sum_{i=0}^N(-X)^i q_w^{\binom{i}{2}}T_{w,i}$. Each substitution of $X$ gives a linear operator. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=170#L168)

### L174 IsSphericalWith

Require that $y$ be spherical at $w$ and that $H_w(X)y=p(X)y$ for every $X\in\mathbb C$. The eigenvalue function $p$ thus applies to the whole operator polynomial. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=174#L172)

### L182 levelSpace_levelOf_apply

Let the level subgroup be the preimage of a finite subgroup $H$ and the level character be pulled back from $\chi$. If $k\in K_0$ reduces to $x\in H$, then $k$ belongs to that level and its pulled-back character value is $\chi(x)$. Evaluating on a level vector $v$ gives $\pi(k)v=\chi(x)v$. [Definition of the level from reduction](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l117-levelof) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=183#L182)

### L189 liftResidue

Take a finite family of distinct places such that none of their conjugates is in the family. For a residue matrix family $s=(s_i)$, choose a standard integral element $\tilde s$ supported on these places and their conjugates, with reduction $s_i$ at each $w_i$. Local integral lifts and the disjoint supports of the split embeddings give existence. [Surjectivity of reduction with prescribed support](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l154-exists_reducefamily_eq) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=189#L187)

### L191 liftResidue_mem_supportedOn

The chosen $\tilde s$ is the supported integral lift given by the existence theorem. Its first condition says that $\tilde s$ is $1$ away from the places and their conjugates. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source#L191)

### L196 reduceFamily_liftResidue

The second condition of the existence theorem gives $\operatorname{reduceFamily}(\tilde s)_i=s_i$ at each coordinate. Thus reduction after the chosen lift is the identity. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=196#L193)

### L198 apply_liftResidue_eq

If another $k\in K_0$ also reduces to $s$, then $k^{-1}\tilde s$ reduces to the identity. The level-character formula gives $\pi(k^{-1}\tilde s)v=\chi(1)v=v$. Applying $\pi(k)$ gives $\pi(\tilde s)v=\pi(k)v$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=200#L198)

### L205 levelRep

Let $\phi$ be a homomorphism from a group $S$ into the residue matrix group, with image normalizing $H$ and preserving $\chi$. Act by $s$ on level vectors via $\pi(\widetilde{\phi(s)})$. When a level element $g$ reduces to $x\in H$, moving the action of $g$ past $\widetilde{\phi(s)}$ gives the conjugate $\widetilde{\phi(s)}^{-1}g\widetilde{\phi(s)}$. Its reduction is $\phi(s)^{-1}x\phi(s)$ with the same character $\chi(x)$. Thus the action preserves the level space. The lift for the identity reduces to $1$. The product of two lifts has the same reduction as the lift of the product. Equality of actions for equal reductions gives the identity and multiplication laws. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=210#L203)

### L220 isSphericalWith_of_heckeSplit

Let $y$ be spherical and suppose $T_{w,i}y=t_i y$ for every index. Expand $H_w(X)y$ and substitute the eigenvalue identities. Factoring out $y$ gives $\big(\sum_i(-X)^i q_w^{\binom{i}{2}}t_i\big)y$, so $\operatorname{heckePolyEval}(t)$ is the required eigenvalue function. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=221#L220)

### L223 IsSphericalWith.smul

Spherical vectors form a subspace, so $ay$ remains spherical. Complex linearity of $H_w(X)$ and commutation of the scalars $a$ and $p(X)$ give $H_w(X)(ay)=p(X)(ay)$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=224#L223)

### L226 map_heckePolyOp

Let the semilinear map $L$ intertwine all actions with support at $w,\bar w$ on the given $y$. It intertwines every $T_{w,i}$. Apply $\sigma$ to the scalar coefficients of the polynomial. The integer $q_w$ and the negative sign are fixed and $X$ maps to $\sigma(X)$. Summing gives $L(H_w(X)y)=H'_w(\sigma(X))L(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=227#L226)

### L232 heckePolyOp_adjoint

Let $y,z$ be spherical at $w$ with an invariant pairing $B$ semilinear for $\sigma$ in the first argument. Coefficientwise Hecke adjointness for $H_w(X)$ gives $T'_{\bar w,i}$ and applies $\sigma$ to the scalars. Since $q_w=q_{\bar w}$, the sum is exactly $B(y,H'_{\bar w}(\sigma(X))z)$. [Adjoints at the conjugate place](#l80-heckesplit_adjoint) · [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=235#L229)

### L240 sum_coeff_invOfUnit_smul_eq

Suppose $Q(0)=1$ and for every $U\in\mathbb C$ the vector-valued equality $\sum_{i\in t}U^i b_i=Q(U)\sum_{i\in s}U^i a_i$ holds. Apply any complex-linear functional $\ell$. As the complex numbers are infinite, this gives an identity of scalar polynomials. In the complex formal power series ring, $Q$ has constant term $1$ and can be inverted. Extract the coefficient for $r\in s$ to get

$$
\ell(a_r)=\sum_{i\in t}[X^r](Q^{-1}X^i)\ell(b_i).
$$

The coefficients are read through the structure map from the coefficient ring to the complex numbers. Complex-linear functionals separate vectors, so the equality persists after removing $\ell$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=246#L237)

### L248 heckeSplit_mem_of_heckePolyOp

Suppose the subspace of endomorphisms $M$ contains every $H_w(X)$. Passing to the quotient makes the vector-valued polynomial $H_w(X)$ zero for all arguments. Apply the coefficient result with $Q=1$. For $j\le N$, it makes the coefficient $(-1)^j q_w^{\binom{j}{2}}T_{w,j}$ zero in the quotient. The scalar is nonzero, so $T_{w,j}\in M$. For $j>N$ the basic double coset is empty, and the zero operator also belongs to $M$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=251#L248)

### L255 exists_heckeSplit_eq_smul

Fix an eigenvalue function $p$ and let $Y$ be the set of vectors satisfying $\operatorname{IsSphericalWith}(p)$. Consider all linear operators that agree on $Y$ with one scalar times the identity. Restriction of operators to functions $Y\to W$ is linear, and these operators form the preimage of the span of the inclusion function, of dimension at most one. Every $H_w(X)$ lies in it with scalar $p(X)$. By L248 every $T_{w,i}$ also belongs to it. Choose a scalar $t_i$ for each $i$ to get $T_{w,i}y=t_i y$ simultaneously for all $y\in Y$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=258#L253)
