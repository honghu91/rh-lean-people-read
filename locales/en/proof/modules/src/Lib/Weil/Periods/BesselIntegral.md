# Integration on the Bessel quotient and averaging in unipotent directions

We use matrices in rational coordinates to describe Heisenberg translations in $\operatorname{Hom}(V,V')$. The Bessel subgroup $B_Y$ decomposes into its grade-raising unipotent subgroup and the definite block $U(X)$. We first prove that the rational Bessel points are cocompact in $B_Y$ and then separate an average in the selected row variables from the Bessel integral. [Projection from the Bessel subgroup to the definite block](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l108-gradingexists_besselgroup_proj)

In the unfolding of a theta period, cocompactness gives a uniform absolute-sum bound for the matrix constant term. [One unfolding step for the theta period](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean#l359-gradingintegral_besselgroup_unfold)

## Weil action on the Hom space

### L20 Space.homAtPoint

Let $x,x'$ be the adelic frames for $V,V'$. A map represented by $W$ in rational coordinates has matrix $(x')^{-1}Wx$ in these frames. Vectorize this matrix to obtain a point of the Hom space. The change of coordinates is additive. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=21#L18)

### L26 Space.homBicharacter

Use L20 to convert the matrices $A,B$ from rational coordinates to the Hom frame and evaluate the Heisenberg bicharacter of that space at the two resulting vectors. Denote its value by $\beta(A,B)$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=27#L24)

### L31 Space.twistedPairWeil

Use the source and target index types to choose the characters $\alpha_\iota,\alpha_{\iota'}$. At $(g,h)$ the twisted Weil representation multiplies the underlying action on the Hom space by $\alpha_\iota(\det h)\alpha_{\iota'}(\det g)^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=31#L29) · [Definition of the Weil representation of the dual pair](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l296-pairweil)

### L33 Space.homBicharacter_eq

In rational matrix coordinates the Hermitian pairing on the Hom space is $\operatorname{tr}(J^{-1}B^*J'A)=\operatorname{tr}(B^\sharp A)$. Indeed, the Gram operator of the Hom space in frame coordinates is the appropriate Kronecker product of the form operators on the two factors. Expanding gives a matrix trace. The frame identities for $x^*Jx$ and $(x')^*J'x'$, together with cyclicity of the trace, cancel the frame matrices. Substituting into the Heisenberg bicharacter gives

$$
\beta(A,B)=\psi_E\!\left(\frac{j}{2}\operatorname{tr}(B^\sharp A)\right).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=35#L33)

### L37 Space.finCoord_homAtPoint

Project the matrix of L20 entrywise to the finite adeles to get $(x'_f)^{-1}W_f x_f$. The finite Weil coordinate also uses the scalar $\alpha_{\mathrm{Weil}}^{-1}$ specified in the datum. Multiply by this scalar and vectorize. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=39#L37)

### L43 Space.homHeisOp

For a matrix $W$ in rational coordinates, take its Hom-frame coordinates and apply the Heisenberg operator $\varrho$ associated with that point. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=43#L41)

### L48 Space.IsThetaLift

For each archimedean polynomial $P$ and coefficient functional $\ell$ on the source, require a coefficient functional $\ell'$ on the target that works simultaneously for the parameter $o$, finite datum $\Phi$, source automorphic form $\phi$, and target group element $h$. Write $F_{P,\Phi}$ for the integrated Schwartz vector formed from the archimedean vector and the finite datum. The required identity is

$$
\int_{[U(V)]}\theta\bigl(\omega_{\alpha_o}(g,h)F_{P,\Phi}\bigr)\,
\operatorname{coeff}_{\ell}(\phi,g)\,dg
=\operatorname{coeff}_{\ell'}(k_o(\Phi,\phi),h).
$$

Here the source and target are the corresponding standard definite spaces, and the coefficients use the indicated evaluations of automorphic forms. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=51#L45)

## Cocompactness of the rational Bessel points

### L64 Grading.isCocompact_ratBessel

Let $p:B_Y\to U(X)(\mathbb A)$ be the projection to the definite block. The rational quotient of the definite unitary group is compact. Choose a rational point $\delta$ of that block so that $\delta p(g)$ lies in a fixed compact set $D$. Its block inclusion is a rational Bessel point. Thus

$$
\operatorname{incl}_X(\delta)\,g
=n\,\operatorname{incl}_X(a),\qquad a\in D,
$$

where $n$ lies in the grade-raising unipotent subgroup. It remains to place a rational left translate of $n$ in a fixed compact set. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=72#L62) · [Compactness of the rational quotient in the definite case](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l156-spaceexists_iscompact_of_definite)

Let $M$ be the matrix of $n^{-1}$ in rational coordinates and choose a compact set $A$ satisfying $\mathbb A_E=E+A$. Construct a rational matrix $R$, block unitriangular for the grading, so that all entries of $MR$ lie in $A\cup\{0,1\}$. For each column, choose $R_{ik}$ in increasing order of the row grade. Only entries whose row grade strictly exceeds their column grade can be chosen freely. On the other entries, take the identity matrix. At a free entry,

$$
(MR)_{ik}=R_{ik}+\sum_{\lambda(l)<\lambda(i)}(M-I)_{il}R_{lk}.
$$

At a free entry the sum is already determined by the lower rows. Choose $R_{ik}\in E$ to move the result into $A$. At any other entry, each row contributing to the sum has grade strictly below the column grade, so its entry in that column is zero. Only the identity entry remains. The unitriangular condition makes $R$ invertible. This gives a bounded-frame witness in the rational unitriangular subgroup. The bounded-frame compactness theorem for that subgroup gives a rational unitary element $\beta$ whose difference from the identity still strictly raises grades and such that $\beta n$ belongs to a fixed compact set $K$. Hence $\beta\operatorname{incl}_X(\delta)g$ belongs to $K\operatorname{incl}_X(D)$. Intersecting with the closed subgroup $B_Y$ gives the required compact set of representatives. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=84#L68) · [Bounded-frame compactness theorem](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l132-spaceexists_iscompact_of_bounded_frame)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=84#L64)

### L91 Grading.exists_eichlerMap

Suppose that $x$ is supported in grades greater than $\max(0,k)$ and that $y$ is supported in grade $-k$. The Gram matrix pairs only opposite grades, so $\langle x,x\rangle=0$ and $\langle y,x\rangle=0$. Set $\eta=\langle y,y\rangle/2$, so $\eta+\bar\eta=\langle y,y\rangle$. These are the hypotheses under which the Eichler transformation

$$
v\longmapsto v+\langle y,v\rangle x-\langle x,v\rangle(y+\eta x)
$$

preserves the form. The first correction sends grade $k$ to grades strictly greater than $k$. The second correction starts from input grades below $-\max(0,k)$ and lands in grade $-k$ or in the support of $x$, strictly raising the grade in both cases. The matrix therefore represents an element of the unipotent subgroup in rational coordinates. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=97#L88) · [Preservation of the form by the Eichler transformation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l26-eichlermap_mulvec "Starts at the first subsection for these definitions or lemmas")

### L101 Grading.besselMeasure

Choose a Haar measure on $B_Y$ and use a cutoff function for the rational Bessel points to obtain the quotient integral. Write $\mu_B$ for its measure. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=101#L99)

### L103 Grading.isFiniteMeasure_besselMeasure

By L64 the rational Bessel points are cocompact in $B_Y$. The quotient measure for a cocompact discrete subgroup is finite, so $\mu_B$ is finite. [Finiteness of the quotient measure for a cocompact discrete subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l197-isfinitemeasure_quotmeasure_of_cocompact) · [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=104#L103)

### L106 Right invariance of Haar measure on the Bessel subgroup

The rational Bessel points form a discrete subgroup with finite covolume by L103. A locally compact group with a discrete subgroup of finite covolume is unimodular. Its left Haar measure is therefore also right invariant. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=107#L106) · [Finite covolume implies unimodularity](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l179-ismulrightinvariant_of_finite_covolume)

## Passing the periodic row average to the definite quotient

### L112 Grading.integral_besselMeasure_eq_of_mean

Choose distinct grade-one string rows $v_i$ and put $R(n)_{i,x}=c(M_n-I)_{v_i,x}$, where $x$ ranges over the definite block. Suppose $\phi$ is continuous on the unitary group and left invariant under the rational Bessel points. For each definite-block parameter $a$, suppose there is a continuous function $f_a$ periodic under rational row vectors, such that $\phi(n\,\operatorname{incl}_X(a))=f_a(R(n))$ for unipotent elements. Assume its quotient average $M(a)$ is continuous and left invariant under rational points of the definite block.

A product of two strictly grade-raising matrices raises the grade by at least two. The cross term in the product therefore vanishes in the entries from the definite block $X$ to grade one. Thus $R(n_1n_2)=R(n_1)+R(n_2)$. For a row vector $b$, construct $u_b$ by L91. Take $x$ to be the indicator of the grade-one string vectors and take $y$ to have the corresponding coordinates $c^{-1}\bar b$ in $X$. There is at most one grade-one string index, so injectivity of the row indexing makes the prescribed coordinates unambiguous. The Eichler formula gives $R(u_b)=b$. Consequently $R(nu_b)=R(n)+b$, and $b\mapsto u_b$ is continuous. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=129#L118)

Put $F=\phi-M\circ p$ and $H=p^{-1}(\Gamma_X)$, where $\Gamma_X$ is the rational point group of the definite block. The subgroup $H$ is closed and contains the rational Bessel points, which remain cocompact in $H$. Haar measure on $H$ is therefore right invariant. For $r=n_r\operatorname{incl}_X(p(r))\in B_Y$, take $j(r,b)=u_b n_r^{-1}\in H$. If $s\in H$, its definite component $p(s)$ is rational. Write $sj(r,b)r$ as $su_b\operatorname{incl}_X(p(r))$ and use the left invariance of $F$ to remove the left factor $\operatorname{incl}_X(p(s))$. The remaining unipotent factor is $\tilde n_s u_b$, where $\tilde n_s=\operatorname{incl}_X(p(s))^{-1}s$. Thus

$$
F(sj(r,b)r)
= f_{p(r)}(R(\tilde n_s)+b)-M(p(r)).
$$

Average over $b$ in the additive quotient with its normalized measure. Translation invariance makes the average of the first term $M(p(r))$, and the difference has mean zero. Right multiplication by $j(r,b)$ preserves Haar measure on $H$. These properties give $\int_{[B_Y]} F=0$ by the vanishing lemma for quotient integrals. Pushing the Haar quotient integral forward along the continuous surjection $p$ now gives a fixed real factor $\kappa$ with

$$
\int_{[B_Y]}\phi\,d\mu_B
=\kappa\int_{[U(X)]} M(a)\,da.
$$

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=144#L130) · [Vanishing of the quotient integral from a zero average](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l148-integral_quotmeasure_eq_zero_of_mean) · [Pushforward of the quotient integral](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l28-exists_integral_quotmeasure_push)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=144#L112)
