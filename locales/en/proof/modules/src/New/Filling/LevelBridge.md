# Lattice coordinates, Bessel characters, and the principal congruence level

Write $J_{\rm rat}$ for the Gram matrix in the rational frame and $B$ for the lattice basis. The lattice Gram matrix is $J=B^* J_{\rm rat} B$. Let $\mathcal U$ be the unipotent subgroup and $\mathcal H$ the subgroup acting on $X_0$ and fixing the rest of the frame. Set $\mathcal O=\widehat{\mathcal O}_E$. [The lattice basis and coordinate change](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l192-fillinglatbasis "Starts at the first subsection for these definitions or lemmas")

## Groups and congruence classes in the two frames

### L29 map_splitGram_latMiddle

The lattice Gram matrix uses entries $0,1$ on the hyperbolic pairs and a middle block with entries from $0,\pm1,-N$. Ring homomorphisms preserve these integers and the block layout. Thus entrywise mapping of the Gram matrix commutes with forming it over the target ring. [Lean source · Map the lattice Gram matrix entrywise](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=30#L29)

### L32 Membership.mem.map_mem_unitriangularOn

The triangular condition requires specified entries to equal those of the identity matrix. A ring homomorphism preserves $0$ and $1$, hence also these conditions after entrywise mapping. [Lean source · Preserve the triangular conditions entrywise](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=33#L32)

### L35 Hermitian nondegeneracy of the rational frame

The hyperbolic blocks are $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ and the middle block is $\operatorname{diag}(I,-N)$. All are Hermitian. The hyperbolic block has determinant $-1$ and the middle block has determinant $-N\ne0$, so the full Gram matrix is Hermitian and invertible. [Lean source · Invertibility of the rational Gram matrix](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L35)

### L39 toLatBasis_mem_besselU

The lattice basis change fixes $e_a,e_a^*$ at every hyperbolic stage and is invertible on the middle part. Thus $B$ and $B^{-1}$ preserve the flag defining $\mathcal U$. Conjugation preserves triangularity relative to the flag and leaves identity diagonal blocks intact. Applying this to $B,B^{-1}$ gives both directions. [Lean source · Conjugate in both directions along the flag](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=41#L39)

### L43 ratToFin_mem_besselU

To place a rational element in the finite frame, apply $E\hookrightarrow\mathbb A_{E,f}$ entrywise and then use the lattice basis. The injection preserves and reflects the specified $0,1$ entries, and the preceding result identifies the unipotent conditions before and after changing basis. [Lean source · Carry unipotence through the injection and the lattice basis change](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=44#L43)

### L46 inclHFin_mem_besselH

The block embedding of a unitary matrix on $X_0$ fixes the hyperbolic basis and $z$. The lattice basis change fixes those vectors too, so the matrix in lattice coordinates belongs to $\mathcal H$. [Lean source · The embedding fixes the frame vectors](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L46)

### L48 range_inclHFin

The preceding result contains the image in $\mathcal H$. Conversely, express a matrix from $\mathcal H$ in the rational frame. It fixes the hyperbolic pairs and $z$. Since it is unitary it preserves their orthogonal complement $X_0$. Restriction to $X_0$ gives a standard unitary matrix. Embedding its restriction and returning to lattice coordinates recovers the original matrix. [Recover the degree-zero block from a frame-fixing unitary matrix](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean#l26-exists_tobesselh_eq) · [Lean source · Identify the image with $\mathcal H$](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=50#L48)

### L52 ratToFin_toBesselH

For an embedded rational unitary matrix on $X_0$, only the $X_0$ block changes when taking the finite adelic image. The identity blocks are preserved. Thus one may take the finite adelic image first, then embed and change to lattice coordinates. [Lean source · Compare the two orders block by block](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=53#L52)

### L57 classBasis

The column vectors of $B$ form the standard lattice basis. Applying the class representative $h_c^{\rm rat}$ to each column gives the basis matrix $B_c=h_c^{\rm rat} B$ of the translated lattice $h_c^{\rm rat}\Lambda_0$. [Lean source · Definition of a class lattice basis](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=57#L55)

### L59 coe_termPosition

Let $h_c^{\rm rat}$ be the block embedding of the class representative in the rational frame and let $B_c=h_c^{\rm rat} B$. Its matrix in the lattice basis is $h_c^{\rm lat}=B^{-1}h_c^{\rm rat}B$. Substituting this into the position matrix yields

$$
(h_c^{\rm lat})^{-1}(B^{-1}\gamma_f B)h_{c'}^{\rm lat}
=B_c^{-1}\gamma_f B_{c'}.
$$

Thus the position matrix is the rational transformation from $c'$ to $c$ expressed between the corresponding class lattice bases. [Lean source · Class lattice bases and the position matrix](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=60#L55)

### L62 Membership.mem.termPosition_mem_besselU

If $\gamma\in\mathcal U$, it remains in $\mathcal U$ in the finite lattice basis. When the two classes agree, the position matrix conjugates this image by $h_c^{\rm lat}$. Since $\mathcal H$ normalizes $\mathcal U$ and $h_c^{\rm lat}$ lies in $\mathcal H$, the position matrix lies in $\mathcal U$. [The Bessel subgroup normalizes the unipotent group](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l43-bessels_le_normalizer_besselu) · [Lean source · Preserve the unipotent condition for equal classes](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=64#L62)

### L66 termsOver.mul

Suppose $k=B_c^{-1}\gamma_f B_{c'}$ and $l=B_{c'}^{-1}\delta_f B_{c''}$ are lattice stabilizers with reductions $s,t$, respectively. The intermediate $B_{c'}$ cancels, so the position matrix of $\gamma\delta$ is $kl$. It lies in the stabilizer and reduces to $st$. [Lean source · Multiply the position matrices](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=67#L66)

### L69 termsOver.inv

The inverse of $B_c^{-1}\gamma_f B_{c'}$ is $B_{c'}^{-1}(\gamma^{-1})_f B_c$. The lattice stabilizer is closed under inverses and reduction respects them. Thus $\gamma^{-1}$ goes from $c$ to $c'$ with reduction $s^{-1}$. [Lean source · Exchange the classes and invert the position matrix](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L69)

## Reduction and the archimedean phase

### L71 simpleRootSum_adelicToFin

The simple-root sum uses entries at $(e_a,e_{a+1})$ and the final entry $(e_{o-1},z)$. In $B^{-1}u_f B$, the factor $B^{-1}$ preserves every coordinate row $e_a$ and $B$ preserves the basis columns $e_{a+1},z$. Thus those entries agree with the corresponding entries of $u_f$, and their sum is the finite component of the adelic simple-root sum. [Lean source · Check the ordinary root entries and the final one](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=75#L71)

### L77 simpleRootSum_ratToAdelic

Passing from rational matrices to adeles applies a ring homomorphism to each entry. The simple-root sum is a finite sum of selected entries, so it equals the adelic image of the rational simple-root sum. [Lean source · Ring homomorphisms preserve the sum of root coordinates](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=78#L77)

### L80 norm_selfDualChar

The character $\psi_f$ takes values on the unit circle. Multiplying the input by $-\varpi^{-1}$ before applying it therefore still gives absolute value $1$. [Lean source · Modulus of the self-dual additive character](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L80)

### L82 Membership.mem.ratToInf_mem_unitriangularOn

The archimedean map first applies the embedding and then conjugates by a diagonal matrix of nonzero frame scales. Prescribed zero entries stay zero, and the two scales on prescribed identity diagonal entries cancel. This preserves the triangular conditions. [Lean source · Triangularity is preserved in archimedean coordinates](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=83#L82)

### L88 besselFn_adelicToInf_mul

Take $u\in\mathcal U(\mathbb A_E)$, let $\sigma(u)$ be its simple-root sum and put $z=-\sigma(u)/(g\varpi)$. At place $v$, the ratio of successive frame scales is $\kappa_v^{-1}$. Since $\kappa_v=g\Phi_v(\varpi)/(2\pi i)$, the simple-root sum in these coordinates is $-2\pi i z_v$. Local Bessel equivariance gives the factor $\mathrm{wave}(c)=\exp(c-\bar c)$. The product of the archimedean phases is therefore $\exp(-4\pi i\sum_v\Re z_v)$. [Lean source · Compute the root coordinates in the archimedean frame](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=96#L91) · [Definition of the local phase](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l39-wave)

The finite frame preserves the finite simple-root sum, so the finite unipotent character of $u$ is $\psi_f(z_f)$. The global additive character $\psi(z)$ is the archimedean phase times $\psi_f(z_f)$. Left multiplying the global Bessel vector by $u_\infty$ therefore gives

$$
W(u_\infty y)
=\frac{\psi(z)}{\chi_{\mathcal U}(u_f)}W(y).
$$

[Archimedean and finite factors of the global additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l32-stdaddchar) · [Lean source · Multiply the local equivariance formulas](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=96#L85)

### L98 besselFn_ratToInf_mul

For rational $\gamma\in\mathcal U(E)$, the point $z=-\sigma(\gamma)/(g\varpi)$ is diagonal rational, so the global additive character has value $1$. Substituting into the preceding formula gives $\chi_{\mathcal U}(\gamma_f)^{-1}$ as the factor for left translation by $\gamma_\infty$. [The global character is trivial on rational points](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l32-stdaddchar "Starts at the first subsection for these definitions or lemmas") · [Lean source · Rational unipotent translation of the Bessel function](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=100#L98)

## The principal level from reduction at chosen places

### L108 isUnimodular_latMiddle

The special two-dimensional block in degree zero is $\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}$, of determinant $-1$. The other blocks are identity or hyperbolic. All blocks and their inverses are integral, so the lattice Hermitian matrix is unimodular. [Definition of the special block](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l17-latmiddlegram) · [Lean source · Unimodularity of the lattice basis](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=109#L108)

### L111 Hermitian nondegeneracy of the lattice Gram matrix

Apply the preceding result over the full coefficient ring. The Gram matrix is Hermitian and unimodular and therefore invertible over that ring, giving the required instance. [Lean source · Obtain an invertible Hermitian matrix from unimodularity](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=112#L111)

### L114 transpose_splitGram

The lattice Gram matrix is Hermitian, and every entry is a conjugation-fixed integer. Thus its conjugate transpose equals its transpose, yielding $J^{\mathsf T}=J$. [Lean source · Use Hermitian symmetry on fixed coefficients](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=115#L114)

### L119 idOrInvAdjoint

Write $J$ for the lattice Gram matrix. Inverse transpose $s\mapsto s^{-\mathsf T}$ is an involutive automorphism since $(st)^{-\mathsf T}=s^{-\mathsf T}t^{-\mathsf T}$. Composing with conjugation by $J^{-1}$ gives $s\mapsto J^{-1}s^{-\mathsf T}J$. Take this automorphism for the true label and the identity for false. [Lean source · The two finite general linear group automorphisms](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=120#L117)

### L125 reduceAboveG

At a chosen place $w$ above an auxiliary prime, use $\mathrm{red}_w$ for a false label and $r\mapsto \mathrm{red}_w(\bar r)$ for true. Conjugation preserves the integral ring, so both are ring homomorphisms to the same residue field. [Lean source · Direct and conjugate reduction](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=126#L122)

### L130 intGL_map_reduceAboveG

Suppose $k\in K$ has reduction $s$. From $\bar k^{\mathsf T}Jk=J$ and $J^{\mathsf T}=J$ obtain $\bar k=J^{-1}k^{-\mathsf T}J$. The matrices $k,k^{-1},J,J^{-1}$ are integral, so reduction at a chosen finite place $w$ gives

$$
\mathrm{red}_w(\bar k)=J_w^{-1}s^{-\mathsf T}J_w .
$$

Direct reduction is $s$. The Boolean label selects the two cases. [Lean source · The unitary formula for conjugate reduction](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=136#L117)

### L138 gIdele_val

Regard the positive integer $g$ as a field unit and take its finite adelic image $g_{\mathbb A}$. Its underlying finite adele is the diagonal element $g$. [Lean source · The idèle of $g$](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L138)

### L140 gIdele_mem

The positive integer $g$ is integral at every finite place. Thus its finite adele belongs to $\mathcal O$. [Lean source · The adele of $g$ is integral](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L140)

### L142 forall_selfDualChar_mul_eq_one_iff

For the standard finite character $\psi_f$, the dual of the integral ring is the inverse different. In other words, the pairing of $y$ with every integral adele equals $1$ exactly when $dy$ is integral for every $d$ in the different. Put $y=-a/\varpi$. The different is generated by $\varpi$, so this says $-ra$ is integral for every integral $r$. Taking $r=1$ gives integrality of $a$, and closure under multiplication proves the converse. Thus the integral ring is self-dual for the scaled character. [Dual ideal for the standard finite character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_%CF%88f_mul_eq_one) · [Lean source · Scale by the generator of the different](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=145#L142)

### L147 selfDualChar_eq_one_of_mem

For integral $x$, self-duality says the character pairing with every integral element is $1$. Taking the other argument equal to $1$ gives the character value $1$ at $x$. [Lean source · Evaluate the pairing at the integral element one](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=148#L147)

### L150 inv_gIdele_smul_mem_iff

For $r\in\mathcal O$, the condition $g^{-1}r\in\mathcal O$ is equivalent to $g\mid r$. The chosen-place condition identifies this with zero reduction of both $r$ and $\bar r$ at every chosen residue field. The Boolean label runs over both reductions, so this is equivalent to all $\mathrm{reduceAboveG}$ annihilating $r$. [Lean source · Read divisibility from the chosen reductions](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=152#L150)

### L154 principalLevel_eq_unitaryLevel

Suppose all direct reductions of $k$ are the identity. The conjugate reduction formula gives identity for the conjugate reductions too. Every entry of $k-I$ therefore vanishes under both reductions, so $g^{-1}(k-I)$ is integral entrywise by the preceding result. Thus $k$ is in the unitary level modulo $g$. Conversely, if $k$ belongs to the unitary level modulo $g$, then $g^{-1}(k-I)$ is integral, so all direct reductions are identity and $k$ lies in the reduction kernel. The two subgroups coincide. [Lean source · Prove both inclusions between the reduction kernel and principal level](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=157#L154)
