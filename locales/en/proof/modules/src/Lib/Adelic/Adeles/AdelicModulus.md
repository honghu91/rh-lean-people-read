# Adelic absolute values, generalized indices, and matrix change of variables

Write $R=\widehat{\mathcal O}_E$ for the integral finite adeles and $q_w$ for the residue field cardinality at a finite place $w$. The generalized index $[a]$ for an invertible scalar is the multiplier on Haar measure pushed forward by $x\mapsto ax$. [Idele modulus and conjugation invariance](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean)

The finite adelic change of variables applies to any additive Haar measure. For a totally imaginary number field, the full adelic Haar normalization used here gives covolume one to the diagonal lattice. [Fundamental domain of the diagonal lattice and volume of the integral finite part](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean)

### L17 v_uniformizer_inv_mul_le_one_iff

For a local uniformizer $\varpi_w$ the multiplicative valuation has exponent $-1$. Consequently $v(\varpi_w^{-1}y)\le1$ is equivalent to $v(y)\le v(\varpi_w)$. By discreteness, $v(\varpi_w)$ is the largest nonzero value below one. Thus this is equivalent to $v(y)<1$, including when $y=0$. [Lean source · Comparing successive exponents in the discrete valuation](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=18#L17)

### L20 norm_locField_eq_q_zpow

For $x\ne0$ write $m=\log v(x)\in\mathbb Z$, where the logarithm is the integer exponent of the multiplicative valuation. The local absolute value evaluates this exponent at $q_w$, so $|x|_w=q_w^m$. [Lean source · Unfolding the normalized local norm and the valuation exponent](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=21#L20)

### L23 eq_norm_inv_of_uniformizer

Suppose a multiplicative map $\chi$ takes value $q_w$ on all elements of valuation exponent $-1$. For any nonzero $x$ write $m=\log v(x)$. Then $x\varpi_w^{m+1}$ has exponent $-1$, giving $\chi(x)q_w^{m+1}=q_w$. Cancel $q_w^{m+1}$ to obtain $\chi(x)=q_w^{-m}=|x|_w^{-1}$. [Lean source · Moving an arbitrary valuation to exponent $-1$ by a uniformizer power](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=25#L23)

### L27 isValuationPair_Ohat

Take any finite adeles $a,b$. Compare $v(a_w)$ and $v(b_w)$ at each place, and let $e$ be the idempotent for the places with $v(a_w)\le v(b_w)$. The element $c=(1-e)a+eb$ chooses the coordinate of larger valuation at each place. Thus $a_w,b_w$ are integral multiples of $c_w$. When $c_w=0$ both coordinates are zero and the multipliers may be zero. Assemble the integral multipliers into elements of $R$ to get $Ra+Rb\subseteq Rc$. The reverse inclusion follows from $c\in Ra+Rb$. This is the generator required for a valuation pair. [Lean source · Selecting a placewise idempotent and using local valuation divisibility](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=28#L27)

### L30 Conjugation stability of the integral finite adeles

CM conjugation sends the integer ring at $w$ to the integer ring at the conjugate place. It therefore preserves integrality at all finite places, giving conjugation stability of $R$. [Lean source · Obtaining stability from the placewise integrality condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source#L30)

### L34 finIdeleAbs

Extend the finite idele by inserting ones at infinity and take its full idele modulus. All infinite factors are one, so this is the product of the finite-place absolute values. [Lean source · Taking the modulus of the embedded finite idele](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=34#L32)

### L38 finIdeleAbs_principalIdele

A principal finite idele has the local image of the same field element at each place. Reindex the finite places by prime ideals. The product of normalized local absolute values is the inverse absolute field norm, so $|x_f|_f=|\operatorname{Nm}_{E/\mathbb Q}(x)|^{-1}$. [Lean source · Reindexing finite places and using the norm formula](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=40#L36)

### L42 finIdeleAbs_locIdele

For the idele with component $x$ at $w$ and one at every other finite place, only the factor at $w$ can differ from one. The modulus is therefore $|x|_w$. [Lean source · Reducing the finite product to the designated component](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=43#L42)

### L48 genIndex_eq_inv_finIdeleAbs

If a finite idele is a unit at every place, it sends $R$ bijectively to itself, so its generalized index and its finite absolute value are both one. For a local idele $a$ with valuation exponent $-1$ at $w$, the lattice $aR$ has its component in the maximal ideal at $w$ and arbitrary integral components elsewhere. Thus $R/aR$ is the residue field at $w$, and $[a]=q_w$. Apply the uniformizer lemma to the local multiplicative index map to get $[a]=|a|_f^{-1}$ for all local ideles. [Generalized index of an integral scalar as a quotient cardinality](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l85-genindex_eq_card) · [Lean source · Identifying the uniformizer quotient by the residue map](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=59#L53)

The subgroup on which the two multiplicative maps agree contains the open subgroup of everywhere-unit ideles. It is therefore closed. It also contains the ideles supported at each single place, which generate the entire finite idele group as a closed subgroup. The equality holds on the whole group. Equivalently, factor a finite idele at its finitely many nonunit components and leave an everywhere-unit factor. [Generating finite ideles by single-place factors](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l84-mem_of_locidele_mem) · [Lean source · Extending the local index identity to all finite ideles](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=52#L45)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=59#L48)

### L61 genIndex_eq_inv_norm

In a local field an element of valuation exponent $-1$ generates the maximal ideal of the integer ring, so its generalized index is the residue field cardinality $q_w$. The uniformizer lemma gives $[x]=|x|_w^{-1}$ for every nonzero local element. [Lean source · Computing the maximal-ideal quotient and extending to all valuations](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=64#L61)

### L66 map_mulVec_haar_finAdele

Let $A$ be an invertible finite adelic matrix. The Haar determinant formula for a valuation pair makes the pushforward multiplier for multiplication by $A$ the generalized index $[\det A]$. Substitute the finite-absolute-value formula to obtain

$$
(x\mapsto Ax)_*\mu=|\det A|_f^{-1}\mu .
$$

[Haar modulus of a matrix equals that of its determinant over a valuation pair](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l98-distribhaarchar_gl_eq_det) · [Lean source · Computing the pushforward factor from the determinant index](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=69#L66)

### L73 volume_map_mulVec_adele

Rearrange coordinates by an additive group isomorphism to split adelic vectors into complex archimedean vectors and finite adelic vectors. Matrix multiplication acts separately on the two factors. The real determinant of a complex matrix $A_v$ is $|\det A_v|^2$, so the archimedean pushforward multiplier is $\prod_v|\det A_v|^{-2}$. The finite part has multiplier $|\det A_f|_f^{-1}$ by the preceding result. Multiply the factors and transport the product back to the original coordinates to obtain

$$
(x\mapsto Ax)_*\operatorname{vol}=|\det A|_{\mathbb A}^{-1}\operatorname{vol}.
$$

[Lean source · Separating the archimedean and finite determinant factors](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=83#L71)

### L85 det_star

Transposition preserves determinants, and entrywise conjugation commutes with the polynomial determinant formula. Thus $\det(A^*)=\overline{\det A}$, including the corresponding identity for the unit-valued determinant. [Lean source · Moving conjugate transpose through the determinant](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source#L85)

### L90 volume_map_mul_mul_adele

If $b$ is an invertible one-by-one matrix, right multiplication by $b$ multiplies every entry of the column vector by the same scalar $\det b$. Thus $x\mapsto Axb$ is left multiplication by $(\det b)A$, which has determinant $(\det b)^n\det A$. The adelic change of variables gives pushforward multiplier $|(\det b)^n\det A|_{\mathbb A}^{-1}$. [Lean source · Vectorizing the two-sided multiplication and taking its determinant](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=94#L87)
