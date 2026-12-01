# Forms, Hecke operators, and twist families for bounding lift denominators

## Hecke adjoints and test forms

### L19 LevelPlaces.LevelForm.innerAt_heckePolyOnForms

For a complex field automorphism $\sigma$, write $\langle\, ,\,\rangle_\sigma$ for the corresponding class sum pairing. Assume $w$ is split, with both $w$ and its conjugate $\overline w$ outside the level. For the translation-invariant pairing, the adjoint of the spherical double coset operator $T_{w,i}$ is $T_{\overline w,i}$. The Hecke polynomial operator is the sum of these operators with coefficients $(-X)^i q^{\binom i2}$. Moving coefficients across the pairing applies $\sigma^{-1}\overline{\sigma(\,\cdot\,)}$ to them, and $q$ is an integer. Thus

$$
\langle H_w(X)x,y\rangle_\sigma
=\langle x,H_{\overline w}(\sigma^{-1}(\overline{\sigma(X)}))y\rangle_\sigma.
$$

[Lean source · Applying the translation-invariant pairing to the Hecke adjoint](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=24#L16) · [General spherical adjoint formula](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l232-heckepolyop_adjoint)

### L35 AuxPair.groupAlgAction

Extend the finite group representation $g\mapsto\pi(g)$ at the chosen places linearly to the group algebra. Then $a=\sum_g a_g[g]$ acts on target forms by $\sum_g a_g\pi(g)$. [Lean source · Group algebra action](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=35#L33)

### L39 AuxPair.IsTested

Fix a group algebra element $e_0$ and a subspace $Z$. For each allowed split place $w$ outside the level use the Hecke test value $X_w=O.\mathrm{testValue}(w)$. A form $y$ passes the test if it is orthogonal to $\operatorname{im}(e_0)\cap\ker H_w(X_w)\cap Z$. The allowed places exclude the chosen places, the twist places, and their conjugates. [Lean source · Orthogonality test](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=40#L37)

### L44 AuxPair.IsTestForm

A test form $\Xi$ for the rank-one argument is integral at every complex field embedding above $\ell$. It also satisfies the preceding orthogonality test for the idempotent $e_0$ with label $X-1$ at each chosen place and for $Z=\ker\theta$. [Lean source · Rank-one test forms](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=45#L42)

### L50 DenominatorLe

Let $\dim_{\mathbb C} Z=d$ and let $r$ be the rank of the source. Take two arbitrary families of $d$ forms. The left family $y_a$ is integral at every embedding above $\ell$. The right family $y'_b$ is integral at the specified embedding $\iota$ and passes the orthogonality test for $e_0$ and $Z^\perp$. The subspace has denominator parameter at most $\beta$ if every such pair of families satisfies

$$
\left|\iota\left(\det(\langle y_a,\operatorname{pr}_Z y'_b\rangle)_{a,b}\right)\right|_\ell
\le \exp(dr\beta).
$$

[Lean source · Local absolute value of the determinant of projected pairings](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=53#L47)

### L59 AuxPair.isOfFinOrder_prod_psi_det

For each $g_i$, the determinant lies in the unit group of a finite residue field and its image under $\psi_i$ has finite order. A finite product of such complex numbers has finite order, so $\prod_i\psi_i(\det g_i)$ is a root of unity. [Lean source · Multiplying elements of finite order](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=61#L59)

### L66 AuxPair.innerAt_formAction

The finite group element $g$ acts by adelic translation and a scalar given by a determinant character. Translation preserves the smooth pairing. The scalar is a root of unity, so its image under any $\sigma$ has modulus $1$. Together these facts give $\langle gx,gy\rangle_\sigma=\langle x,y\rangle_\sigma$. [Translation invariance of the smooth pairing](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean#l58-smoothpairing_formtranslation) · [Lean source · Translation invariance and cancellation of the root of unity](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=70#L63)

### L72 AuxPair.range_groupAlgAction_mem_invtSubmodule

If $F$ commutes with the action of every group element, it also commutes with every group algebra operator $A$, a finite linear combination of those actions. For $y=Ax$ we have $Fy=AFx$, so $\operatorname{im}A$ is stable under $F$. [Lean source · Commuting term by term in the group algebra](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=74#L72)

### L78 AuxPair.heckePolyOnForms_comm

Expand $H_w(X)H_u(Y)$ as a double sum of compositions of spherical Hecke operators. Both places are outside the level, so the forms are spherical there and the basic operators commute pairwise on them. The scalar coefficients commute as well. Exchanging the order of summation yields $H_u(Y)H_w(X)$. The operators preserve the original form space, so their restrictions commute. [Commutation of the basic split Hecke operators](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l93-heckesplit_comm) · [Lean source · Commuting the basic operators and exchanging the sums](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=82#L76)

### L86 AuxPair.innerAt_groupAlgAction

The central projection $e_0$ is a sum of idempotents defined by characters of the finite group. For any $\sigma$, applying $\sigma$ to the coefficient at the inverse group element gives the conjugate of the image of the original coefficient. Invariance of $\langle\, ,\,\rangle_\sigma$ under the group action moves each group element to the other side of the pairing. Hence $\langle e_0x,y\rangle_\sigma=\langle x,e_0y\rangle_\sigma$. [Self-adjointness of a central projection for an invariant pairing](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean#l14-iscentralprojself_adjoint) · [Lean source · Self-adjointness for the unitary action](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=88#L84)

### L96 AuxPair.normSqAt_starProjection_le

Let $e$ be the central projection and set $H=H_w(X_w)$. Assume $Z'\subseteq\operatorname{im}e\cap\ker H$. The adjoint formula and Hecke commutation imply that, for every $\sigma$, the operator $H$ commutes with its adjoint $H^{\dagger_\sigma}$ for the pairing associated to $\sigma$. If $Hz=0$, then

$$
\|H^{\dagger_\sigma}z\|_\sigma^2
=\operatorname{Re}\sigma(\langle z,HH^{\dagger_\sigma}z\rangle_\sigma)
=\operatorname{Re}\sigma(\langle z,H^{\dagger_\sigma}Hz\rangle_\sigma)=0.
$$

The reverse implication is the same, so the adjoint has the same kernel as $H$. Since $e$ is self-adjoint, $K=\ker e+\operatorname{im}H$ is orthogonal to $\operatorname{im}e\cap\ker H$ for every $\sigma$. In the usual inner product, the orthogonal complement of $\ker e$ is $\operatorname{im}e$, and that of $\operatorname{im}H$ is the kernel of the adjoint of $H$. Thus $K^\perp=\operatorname{im}e\cap\ker H$. [Lean source · Adjoints and equality of the kernels](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=108#L96)

The test gives $y\perp K^\perp\cap(Z')^\perp$. The level space is finite-dimensional, so taking the orthogonal complement gives $y=z+x$ with $z\in Z'$ and $x\in K$. The subspace $K$ is orthogonal to $Z'$ for each $\sigma$. Thus $z$ is the usual orthogonal projection and $\|y\|_\sigma^2=\|z\|_\sigma^2+\|x\|_\sigma^2$ for every $\sigma$. The second term is nonnegative, which proves the bound. [Finite-dimensionality of the level space](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l134-levelplaces%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l134) · [Lean source · Decomposition and addition of the conjugate squared norms](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=112#L99)

[Lean source](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=112#L96)

## The Hecke algebra away from the level

### L117 Data.IsSplitOffLevel

The place $w$ is split, and $w,\overline w$ both lie outside the set of chosen places above the specified primes. [Lean source · Split places outside the level](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=117#L116)

### L122 Data.heckeAlgebra

An element is a family of linear operators on the principal-level forms for the various spaces $V$, all realized by a single element of the adelic group algebra. The algebra uses group elements with component $1$ at the chosen places. Realization respects addition, multiplication, and scalar multiplication. The operator families therefore form a $\mathbb C$-subalgebra. [Lean source · Common realization and the subalgebra conditions](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=127#L119)

### L131 Data.heckeOperator

At $x=(w,j)$ with $w$ split and outside the level, restrict $T_{w,j}$ to each space of principal-level forms. Its spherical double coset is supported at the places $w,\overline w$ outside the level. The same group algebra element from the regular representation realizes each operator and preserves the principal level. At other places take the zero family. [Lean source · The global operator family from the local double coset](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=136#L129)

### L140 Data.eigenPart

For the system $p$, intersect the eigenspaces of eigenvalue $p(w,j)$ at all indices $(w,j)$. These are precisely the principal-level forms satisfying $T_xy=p(x)y$ simultaneously, with $T_x$ from the preceding family. [Lean source · Simultaneous eigenspace](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=140#L138)

### L145 Data.isSphericalWith_of_mem_eigenPart

At a place outside the level, the maximal compact subgroup lies in the principal level, so principal-level forms are spherical there. If $y$ belongs to the $p$-part, each basic spherical operator acts on $y$ by $p(w,j)$. Substituting into the Hecke polynomial shows that it acts on $y$ by the scalar $\sum_j(-X)^jq^{\binom j2}p(w,j)$. [Lean source · Containment of levels and substitution of the eigenvalues](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=148#L142)

### L152 Data.occurringLabels

At a chosen place $x$, a primitive label $c$ occurs in the system $p$ if its degree is $\#D.\mathrm{RowIndex}$ and its label idempotent acting at that place alone has nonzero image on the $p$-eigenspace. [Lean source · Nonzero action of a label idempotent](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=153#L150)

### L155 Data.dvd_card_resField_sub_one

At a chosen place $x$, splitting identifies its residue field size $q$ with the corresponding prime $g_i$. The parameter congruence gives $M_\omega^2\mid g_i-1$. Since $3\mid N_0$, we have $9\mid M_\omega^2$ and hence $9\mid q-1$. The lower bound on the chosen prime also gives $M_\omega+1<q$. [Lean source · Residue field size, congruence, and scale](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=158#L155)

### L162 Data.exists_hecke_proj_eigenPart

Fix a target system $q$ and a finite set of systems to kill. Start with the identity. When adding a system $d\ne q$, choose an index $x$ for which $d(x)\ne q(x)$, and multiply the current operator $B$ by

$$
\frac{d(x)I-T_x}{d(x)-q(x)}.
$$

The factor acts as the identity on the $q$-part, as zero on the $d$-part, and by a scalar on each other part. Thus the parts already killed still map to zero. If the added system is $q$, keep the previous operator. The construction takes place in the common Hecke algebra, so a single operator works for all $V$. [Lean source · Induction over the finite set of systems](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=167#L160)

### L169 Data.commute_heckeAlgebra_principalRep

The common Hecke realization uses translations that are trivial at the chosen places. The finite group action at those places is realized by lifts supported there. The two types of translation commute term by term. Summing with the two sets of group algebra coefficients gives commutation of the operators. [Lean source · Commutation from the support conditions](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=173#L169)

### L177 Data.heckeOnGood

The good forms are the image of the good-label projection $e_0$. Every Hecke element commutes with $e_0$ and preserves its image, so it restricts to an operator on the good forms. Restriction respects identity and composition, giving the monoid homomorphism. [Lean source · Restricting the operators to the good forms](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=179#L175)

### L181 Data.principalRep_mem_eigenPart

Suppose $T_xy=p(x)y$, and let $A$ be any group algebra operator at the chosen places. Commutation gives $T_x(Ay)=A(T_xy)=p(x)Ay$. This holds for every $x$, so $Ay$ remains in the $p$-eigenspace. [Lean source · Preserving the eigenvalue for each operator](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=183#L181)

### L187 Data.finite_eigenPart

The simultaneous eigenspaces of distinct systems form an independent family. In a vanishing sum of vectors from finitely many distinct systems, choose any system $q$ as the target in L162. Its operator extracts the vector in the $q$-part, which must therefore vanish. The intersections with $N$ remain independent. A finite-dimensional space has at most its dimension many nonzero independent subspaces, so only finitely many systems occur in $N$. [Lean source · Finiteness of nonzero independent subspaces](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=188#L185)

### L192 Data.iSup_eigenPart

On the finite-dimensional space of principal-level forms, the spherical operators at split places outside the level commute. Their adjoints are in the same family because the conjugate places are also split and outside the level. The spherical spectral decomposition for a unitary representation gives simultaneous eigenvectors spanning the space. Each gives a system $p$. Extend that system by zero at the remaining indices, where the corresponding operators vanish. The vector belongs to $\operatorname{eigenPart}(p)$, so the sum of these eigenspaces is the whole space. [Spherical spectral decomposition for a unitary representation](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l106-isunitaryle_span_hecke_eigenvectors) · [Lean source · Spherical spectral decomposition and extending the systems](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=197#L190)

## Theta descent and fit twists

### L205 AuxPair.theta_mul_eq_theta_formAction

Let $k$ stabilize the standard lattice in the source, with reduction $s$ at the chosen places. Express $\theta$ as a lift with the two sides of the Weil kernel exchanged. Kernel equivariance moves the translation at the source point $gk$ to the target form in the integrand. The formula for the finite Weil representation on the standard lattice makes this action depend only on $s$. Its determinant character factor is exactly the factor in $\operatorname{formAction}$. Substituting into the sum and combining the character factors gives $(\theta\Xi)(gk)=(\theta(s\Xi))(g)$. [Lean source · Exchanging the Weil kernel and moving the translation inside](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=212#L203)

### L216 Data.exists_theta_to_principalForms

When $j$ is a lift index, compatibility of the parameters and the kernel lift formula give $\theta_j\Xi$ the automorphic type required for $W_j$. An element of the principal level reduces to $1$. Setting $s=1$ in the preceding equivariance formula gives principal-level invariance. Thus the codomain of $\theta_j$ can be restricted to the principal-level forms on $W_j$. If $j$ is outside the lift index set, the condition on the values is vacuous and the zero map suffices. [Lean source · Automorphic type and principal-level invariance](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=222#L214) · [Equivariance at the principal level](#l205-auxpairtheta_mul_eq_theta_formaction)

### L226 Data.auxLift

Fix the preceding map $\theta_j$ and take its adjoint $\theta_j^*$ for the form space inner products. It sends principal-level forms on $W_j$ to target forms for the auxiliary pair. [Lean source · The adjoint lift](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=227#L224)

### L231 Data.RankOneIndex

Index the target of rank $2z$ by a disjoint union of four blocks of sizes $12,4,4,2z-20$. The last size uses truncated subtraction of natural numbers. For $z\ge10$, the sizes sum to $2z$. [Lean source · Four blocks of target indices](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=231#L229)

### L237 Data.goodLift

Include the good forms on $W_j$ in the principal-level form space and then apply $\theta_j^*$. The image of this restriction consists of the auxiliary lifts of the good forms. [Lean source · Restricting the adjoint lift to good forms](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=237#L235)

### L241 Data.Pair.IsRamified

A pair is ramified if its tame character components $\psi_w$ are nontrivial exactly at the chosen places. [Lean source · Ramified pairs](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=241#L239)

### L245 Data.Pair.IsRankOne

A rank-one pair at step $j$ has the lift rank given by the target index set $\operatorname{RankOneIndex}(z)$ and satisfies $D.m<z\le D.r$. The index $j$ is a lift index, and the tame part of the character is $\omega^j$. If its weight at infinity is $-c_v$, require $D.w_j(v)+D.r-D.t\le c_v\le D.w_j(v)$. [Lean source · The rank-one index, tame character, and weight bounds](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=247#L243)

### L250 Data.B₀

The denominator budget is $B_0=D.\mathrm{budget}/(D.mD.k)$, where $D.\mathrm{budget}=D.fD.a(\log D.b)^3$. [Lean source · Budget per lift and direction](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=250#L249) · [Total budget](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l143-databudget)

### L256 Data.IsFitFamily

At each $\ell$-adic embedding $\iota$, choose a twist $\vartheta_\iota$ admitting the required powers, with level norm coprime to $\ell$. For each lift step $j$, choose local denominator parameters $\gamma_\ell$ whose sum over any finite set of primes is at most $B_0$. At each $\iota$, the parameter for that prime is the $\operatorname{DenominatorLe}$ bound at the twist $\vartheta_\iota^j$ both for the image of the good lift and for every rank-one lift line at step $j$. Use the good-label idempotent $e_0$ for the good lift and the idempotent with label $X-1$ at every chosen place for the rank-one lines. Finally, for every ramified pair and every sign $s$, the family of inverse ratios of twisted $L$-values has height at most $D.x^{999}$. [Lean source · The three conditions on a fit twist family](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=263#L252) · [Construction of a fit twist family](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean#l24-exists_isfitfamily)
