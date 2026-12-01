# Pushforwards of Haar measure, relative indices, and determinants

For compact open lattices, the ratio of Haar volumes can be expressed by two relative indices. For matrices over a valuation pair, Smith normal form then reduces the volume ratio to the scalar modulus of the determinant.

### L19 measure_le_of_div_mem

If $E$ is nonempty, choose a point and apply the hypothesis to obtain $g$ such that $zg^{-1}\in K$ for all $z\in E$. Thus $E\subseteq Kg$. Right invariance gives $\zeta(Kg)=\zeta(K)$, and monotonicity yields $\zeta(E)\le\zeta(K)$. For empty $E$ the left side is zero. [Lean source · Containment in a right translate](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=22#L19)

### L27 map_restrict_haar_eq

Let $\pi:Z\to G$ be a measurable homomorphism, with $\mu$ bi-invariant on $Z$ and $\eta$ left-invariant on $G$. Both measures are countable sums of finite measures. Suppose $O\subseteq Z$ is measurable and each $b\in G$ has a lift $g_b$. Left and right multiplication by $g_b$ both preserve $O$. The corresponding changes of variables in the restricted measure show that the pushforward $\lambda=\pi_*(\mu|_O)$ is bi-invariant. For measurable $K$, put $C=\pi^{-1}(K)\cap O$. Then $\lambda(K)=\mu(C)$. [Lean source · Invariance of the restricted pushforward by lifting translations](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=35#L24)

For nonnegative measurable $f$, consider

$$
\int_x\int_b 1_K(xb)f(b^{-1})\,d\eta(b)\,d\lambda(x).
$$

Integrating first over $x$ and using right invariance of $\lambda$ gives $\lambda(K)\int f\,d\eta^{\rm inv}$. If we integrate over $b$ first, the substitution $t=xb$ and left invariance of $\eta$ give $\int_K f(t^{-1}x)d\eta(t)$. Now integrate over $x$ and use left invariance of $\lambda$. The result is $\eta(K)\int f\,d\lambda$. This proves $\eta(K)\lambda=\mu(C)\eta^{\rm inv}$. The right-hand measure is left invariant because it equals a scalar multiple of a left-invariant measure. [Lean source · Interchanging nonnegative integrals to compare the measures](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=38#L36)

[Lean source](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=38#L27)

### L43 inv_distribHaarChar_eq_relIndex_div

Let $L$ be a compact open additive subgroup, $K=gL$, and $C=L\cap K$. The subgroup $C$ is compact and open, has finite index in $L,K$, and has finite positive Haar measure. Translation invariance on the cosets gives $\mu(L)=[L:C]\mu(C)$ and $\mu(K)=[K:C]\mu(C)$. If $g$ scales volume by $d$, then $\mu(K)=d\mu(L)$. Taking the ratio and canceling the intersection volume gives $d^{-1}=[L:C]/[K:C]$. [Lean source · Expressing the relative indices by the intersection volume](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=49#L40)

### L57 map_haar_eq_smul_of_semiconj

Let $e:B\to A$ be a topological additive-group isomorphism with $e\phi=\psi e$. The pushforward $e_*\mu$ is Haar measure on $A$, hence proportional to $\nu$. If $\psi_*\nu=c\nu$, then $\psi_*(e_*\mu)=c(e_*\mu)$ as well. Push back by $e^{-1}$ and apply the semiconjugacy identity to obtain $\phi_*\mu=c\mu$. [Lean source · Comparing Haar measures on one group and transporting back](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=60#L54)

### L62 map_smul_eq_inv_distribHaarChar_smul

If $x\mapsto ax$ multiplies the volume of sets by $d$, its pushforward evaluated on a set $B$ is $\nu(a^{-1}B)=d^{-1}\nu(B)$. Thus $\nu.map(a\cdot)=d^{-1}\nu$, where $d=\mathrm{distribHaarChar}(a)$. [Lean source · Computing the pushforward using the inverse action](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=64#L62)

### L66 Continuity of the matrix group action on vectors

Each coordinate of $A x$ is a finite sum of products of matrix entries and vector entries. Matrix coordinate projections, ring addition, and ring multiplication are continuous, so $(A,x)\mapsto Ax$ is continuous. [Lean source · Expanding the action into continuous operations](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source#L66)

### L68 Continuity of the action of a fixed matrix

For fixed $A$, the map $x\mapsto(A,x)$ is continuous. Composing with the jointly continuous matrix action shows that $x\mapsto Ax$ is continuous. [Lean source · Restricting the jointly continuous action](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source#L68)

### L72 genIndex

For a scalar unit $a$, define $[a]$ as the reciprocal of its Haar-volume scaling factor. On nonunits, define the generalized index to be zero. The scaling factor is multiplicative on units. In a commutative ring, a product is a unit only if both factors are units, so the definition gives a multiplicative character on the entire ring. [Lean source · Extending the inverse modulus from units to a multiplicative character](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=73#L70)

### L75 genIndex_eq_inv_distribHaarChar

For a unit $a$, the definition of the generalized index gives $[a]=\mathrm{distribHaarChar}(a)^{-1}$. [Lean source · Definition on units](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=76#L75)

### L78 genIndex_pos

The continuous automorphism given by a unit sends a nonzero Haar measure to another Haar measure, so the modulus is strictly positive. Its reciprocal $[a]$ is therefore strictly positive. [Lean source · Positivity of the generalized index from the Haar modulus](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source#L78)

### L85 genIndex_eq_card

Suppose $O$ is compact and open, and that $a\in O$ is invertible in the ambient ring. Then $aO\subseteq O$ is another compact open subgroup. Use $L=O$ and $K=aO$ in the relative-index formula. The intersection is $aO$, so $[a]=[O:aO]$. Since $aO$ is the principal ideal in $O$ generated by $a$, this is the cardinality of $O/(a)$. [Lean source · Relative index of an integral scalar from lattice containment](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=90#L83)

### L92 genIndex_det_eq_one

If $V$ and $V^{-1}$ are integral, $\det V$ and $\det(V^{-1})$ both lie in $O$ and are inverse to each other. Thus $\det V$ generates the unit ideal, the preceding quotient has one element, and $[\det V]=1$. [Lean source · Determinant of an integral invertible change of basis](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=93#L92)

### L98 distribHaarChar_GL_eq_det

First consider an integral invertible matrix $V$. It preserves the compact open lattice $O^n$, so its Haar modulus on the vector space is one. By L92, $[\det V]$ is also one. For an arbitrary invertible matrix $A$, Smith normal form for the valuation pair gives the following factorization. [Smith normal form over a valuation pair](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l23-isvaluationpairsmith_normal_form)

$$
A=U\operatorname{diag}(d_1,\ldots,d_n)V,\qquad U,V\in\mathrm{GL}_n(O).
$$

Since $\det A$, $\det U$, and $\det V$ are units, every $d_i$ is a unit of the ambient ring. The diagonal matrix multiplies each coordinate by $d_i$, so its pushforward factor for product Haar measure is $\prod_i[d_i]$. The two integral invertible factors have pushforward factor one and preserve the generalized index of the determinant. Thus the pushforward factor for the whole matrix equals $[\det A]$, the reciprocal of the vector-space Haar modulus. [Lean source · Computing with integral invertible factors and Smith diagonal entries](/?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean&view=source&end=111#L95)
