# The standard string map, adjoints, and the Bessel subgroup decomposition

Let $V,V'$ be graded Hermitian spaces with strings of lengths $s,s'$ and definite blocks $X,X'$. Write $\lambda,\lambda'$ for the grades. The standard map $T$ and the shift matrix provide the base point and character in the period unfolding. The adjoint formula extends the column conditions for the Bessel subgroup to the full matrix. [Definitions of the graded Hermitian spaces and Bessel subgroup](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l32-grading)

## The standard map and character

### L19 Grading.stringReversal

Write $a^\vee$ for the reversal of the basis indices. It fixes every index of $X$ and sends the string index $a$ to $s-1-a$. It is an involution and identifies the index paired with each basis vector by the Gram matrix. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=19#L17)

### L23 Grading.stringMap

The map $T$ vanishes on $X$. A source string vector $e_a$ maps to $Te_a=t_ae'_a$ if the target has a string vector $e'_a$ of the same index, and to zero otherwise. For odd $s$, the coefficients $t_a$ in positive, zero, and negative grades $\lambda(e_a)$ are $1,-Nc,c$, respectively. For even $s$, the coefficient is $c$ in positive grade and $1$ in negative grade. These coefficients lie in $E$ and are then embedded in the adeles. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=24#L21)

### L28 Grading.AgreesWithT

The condition is $W_{ba}=T_{ba}$ at the entries for which $\lambda(a)>0$ and $\lambda'(b)<\lambda(a)$. This specifies the lower-grade outputs of the positive-grade columns. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=29#L26)

### L33 Grading.mapDegree

For the matrix coordinate from the source index $a$ to the target index $b$, assign the target the weight $d$ and define the degree to be $d(b)-\lambda(a)$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=33#L31)

### L37 Grading.nonnegMaps

Take the rational matrices $W$ whose negative-degree entries all vanish. Addition and negation preserve those zero entries, so they form an additive subgroup of the rational matrices. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=38#L35)

### L42 Grading.shift

The shift $S_Y$ vanishes on $X$ and on the final string vector. It sends any other $e_b$ to a multiple of $e_{b+1}$. The multiplier is normally $c$, becomes $-Nc$ when the source grade is $0$, and becomes $-Nc^2$ when the source grade is $1$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=43#L40)

### L48 Grading.IsGeneric

Require $P$ to be continuous and left invariant under rational Bessel points. For a unipotent element $u$ such that $M_u-I$ raises grades by at least two, also require

$$
P(ug)=\psi_E\!\left(\frac{j}{2}\operatorname{tr}(S_Y M_u)\right)P(g),
$$

where $M_u$ is the matrix of $u$ in rational coordinates and $\psi_E$ is the standard adelic additive character. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=52#L45)

## Hermitian adjoints of graded matrices

### L63 Space.formAdjoint

For $W:V\to V'$, the Hermitian adjoint in rational coordinates is $W^\sharp=J^{-1}W^*J'$. Here $W^*$ is conjugate transpose and $J,J'$ are viewed as adelic matrices. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=64#L61)

### L69 Space.formAdjoint_formAdjoint

Apply the adjoint in the reverse direction to $J^{-1}W^*J'$ and use $J^*=J$ and $(J')^*=J'$. The result is $(J')^{-1}J' W J^{-1}J=W$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=70#L69)

### L72 Space.formAdjoint_ratCoordMatrix_mul

If $A$ is the rational-coordinate matrix of a unitary element on $V$, then $A^*J=JA^{-1}$. For $W:V'\to V$, take conjugate transposes in reverse order and use this identity to obtain $(AW)^\sharp=W^\sharp A^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=73#L72)

### L76 Grading.gradeOf_stringReversal

The grade is zero on $X$, where the reversal fixes the indices. On the string, substituting $a^\vee=s-1-a$ gives $s-1-2a^\vee=-(s-1-2a)$. Reversal therefore negates every grade. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=77#L76)

### L79 Grading.map_gradedGram_mul_apply

After applying the ring map to the Gram matrix, the only possible nonzero in row $i$ is still in column $i^\vee$. Thus left multiplication uses just the $i^\vee$ summand at $(i,p)$, with coefficient the image of the corresponding Gram entry. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=82#L79)

### L84 Grading.vecMul_J_apply

In the product of a row vector with $J$ on the right, only position $a^\vee$ contributes to position $a$. Thus $(yJ)_a=y_{a^\vee}J_{a^\vee,a}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=86#L84)

### L88 Grading.J_inv_eq_gradedGram

The matrix $J$ combines the reversal permutation with nonzero pairing coefficients. The reversal is an involution and the coefficients at paired positions coincide. Inverting the pairing coefficients therefore gives the inverse matrix. The coefficient $1$ stays fixed and $-N$ becomes $-N^{-1}$, so the parameter of the Gram matrix becomes $N^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=89#L88)

### L91 Grading.formAdjoint_apply

The left and right factors in $J^{-1}W^*J'$ each select one reversed index. Hence

$$
W^\sharp_{ab}
=(J^{-1})_{a,a^\vee}\,\overline{W_{b^\vee,a^\vee}}\,J'_{b^\vee,b}.
$$

Both pairing coefficients are units. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=94#L91)

## The Bessel subgroup and the definite block

### L96 Grading.mem_besselGroup_iff

Write $M$ for the matrix of $g$ in rational coordinates. The defining Bessel condition makes the entries of $M-I$ in nonnegative-grade string columns vanish in rows of at most the column grade. Consider any entry $(i,k)$ with $\lambda(i)\le\lambda(k)$ and at least one string index. The condition applies directly if $k$ is a nonnegative-grade string index. In the other cases, $i$ must be a nonpositive-grade string index. [Column condition defining the Bessel subgroup](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l117-gradingmem_besselgroup_iff_sub_one)

In the second case, consider the reversed entry $(k^\vee,i^\vee)$ of the inverse $g^{-1}$. The column $i^\vee$ is a nonnegative-grade string index, and the row grade $-\lambda(k)$ is at most its column grade $-\lambda(i)$. Since $g^{-1}$ belongs to the Bessel subgroup, this entry of $M^{-1}-I$ vanishes. The identity $(M^{-1}-I)^\sharp=M-I$ and L91 now give zero in the original entry. The converse follows by restricting the full entry condition to the columns used in the definition. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=102#L96)

### L104 Grading.hasDegreeGe_zero_of_mem_besselGroup

When the target grade is strictly below the source grade, the two indices cannot both belong to the grade-zero $X$ block. By L96 the entry equals the corresponding identity entry, which is zero because the indices differ. Thus the matrix of a Bessel group element has degree at least zero. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=106#L104)

### L108 Grading.exists_besselGroup_proj

For $g\in B_Y$, take $p(g)$ to be the $X\to X$ block of its rational-coordinate matrix. By L96 and L104 the matrix does not lower grades, and all equal-grade entries involving string indices agree with $I$. In a product, intermediate indices for the definite block must have grade zero. Any grade-zero string index contributes zero to the product because its cross entries with $X$ vanish, leaving only intermediate indices in $X$. Hence $p$ is multiplicative.

The images of two $X$ basis vectors have components only in the $X$ block and in positive grades. Positive grades pair only with negative grades, so these components make no contribution to the pairing. Form preservation by $g$ gives $p(g)^*p(g)=I$, hence $p(g)\in U(X)$. Taking a matrix block is continuous, and the matrix realizes the topology of the unitary group, so $p$ is continuous.

Right multiplication of $g$ by the embedded $p(g)^{-1}$ makes its $X$ block the identity. The other equal-grade entries were already those of the identity, so the difference of this product from $I$ strictly raises grades. The composition of $p$ with the inclusion of $U(X)$ is the identity, making the unipotent subgroup precisely the kernel of $p$. For a rational $g$, the extracted block is rational entrywise, so the projection is a rational point. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=118#L108)

### L122 Grading.exists_unipotent_mul_inclX

Using the projection of L108, put $a=p(g)$ and $u=g\,\operatorname{incl}_X(a)^{-1}$. The projection properties place $u$ in the unipotent subgroup, and the definition gives $g=u\operatorname{incl}_X(a)$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=123#L120)

## Finite-adelic components

### L128 Space.ratCoordMatrixFin

For a finite-adelic element $g_f$, the matrix in finite rational coordinates is $x_f g_f x_f^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=128#L127)

### L130 Space.ratCoordMatrix_eq

Expand the rational-coordinate isomorphism. The underlying matrix is $xgx^{-1}$, where $g$ is represented by its standard adelic matrix. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source#L130)

### L132 Space.ratCoordMatrixFin_snd

Projection to the finite component is a ring homomorphism. It preserves matrix products and the inverse of an invertible matrix. Applying it to $xgx^{-1}$ gives $x_f g_f x_f^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=133#L132)

### L135 Space.ratCoordMatrix_inr

For an element $(1,g_f)$ with only a finite component, the archimedean conjugation $x_\infty I x_\infty^{-1}$ gives $I$. By L132 the finite part is $x_f g_f x_f^{-1}$, so its rational-coordinate matrix pairs $I$ with the finite matrix entrywise. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=137#L135)

### L141 Space.gram_xFin

Project the frame identity $x^*Jx=J_{\mathrm{std}}$ entrywise to finite adeles. Projection commutes with multiplication and conjugate transpose, and the finite part of $J_{\mathrm{std}}$ is $I$. Thus $x_f^*Jx_f=I$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=142#L139)

### L151 Grading.besselFin

Pull back the Bessel subgroup along $g_f\mapsto(1,g_f)$ to obtain its subgroup of finite components. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=151#L149)

### L156 Grading.inclXFin

Adjoin the archimedean identity to a finite-adelic point of $U(X)$, apply $\operatorname{incl}_X$, and take the finite component. All three operations preserve multiplication, giving the finite-adelic inclusion homomorphism. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=156#L154)

### L161 Grading.ratCoordMatrixFin_inclXFin

The inclusion of the definite block has a block diagonal matrix in rational coordinates. Projecting to the finite components gives the same block pattern, with $h$ on the definite block and the identity on the string. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=162#L161)

### L164 Grading.inclX_inr

Embed $(1,h)$ by the definite-block inclusion. The archimedean part remains $I$, and the finite part is $\operatorname{incl}_{X,f}(h)$ by definition. The two rational-coordinate matrices agree entrywise, so the elements agree. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=165#L164)

### L169 Grading.snd_mem_besselFin

The Bessel condition fixes specified entries to their identity values. Projecting a Bessel element $g$ to finite adeles preserves the conditions. Taking the archimedean component to be $I$ also satisfies them, giving $g_f\in B_{Y,f}$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source#L169)

### L171 Closedness of the finite-adelic Bessel subgroup

The adelic Bessel subgroup is closed. The map $g_f\mapsto(1,g_f)$ is continuous, making its preimage $B_{Y,f}$ closed. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean&view=source&end=172#L171)
