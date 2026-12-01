# Congruence-weighted counting and real-place frame volume

The padded frame matrix compares relative lattice indices at finite places and controls the volume ratios in the Schur weights at infinite places. Write $o=\varrho$, $n=o+1$, and $k=\dim X_0$, and use the frame $F=(e_0,\ldots,e_{o-1},z)$. [Frames, levels, and padded matrices](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l318-fillingpaddedleading)

The real-place volume estimate first bounds a determinant by its Hermitian part, then integrates the successive rank-one updates from the rows of a matrix. [Ostrowski–Taussky inequality](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Hua's determinant integral](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l192-hua_integral_le)

## Integral columns and congruences at finite places

### L20 Filling.tsum_inv_index_pow_le_of_congr

Let $R=\widehat{\mathcal O}_E$, take an integral idele $c$, and write $d=[R:cR]$. Let $B$ be the index set, each $Y(a)$ an integral matrix with $h$ rows and $t+s$ columns, and $m$ a primitive integral matrix of size $(t+s)\times t$. Put $M_a=Y(a)mR^t$. Assume $cR^h\subseteq K$ and $[M_a:M_a\cap K]\mid n(a)$. Assume any nonempty subset of $B$ on which the corresponding columns of all $Y(a)$ agree modulo $K$ has at most $x$ elements. Sum below over $B$, taking inverse weight zero for zero with a positive exponent, and taking the zeroth power to be one. For $l\ge t$ we have

$$
\sum_a \big(n(a)^l\big)^{-1}\le d^{h(h+s)}x.
$$

Complete $m$ to the first $t$ columns of an integrally invertible matrix $U$. Then $Y(a)U=(Y(a)m,V_a)$ where $V_a$ has $s$ columns. Integral Hermite reduction of $(Y(a)m)^{\mathsf T}$ gives $h$ integral vectors $u_{a,1},\ldots,u_{a,h}$ generating $M_a$. Partition the indices $a$ by the residues modulo $cR^h$ of these $h$ generators and the $s$ columns of $V_a$. Since $[R^h:cR^h]=d^h$, there are at most $d^{h(h+s)}$ classes. [Hermite reduction for a valuation pair](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l58-isvaluationpairhermite) · [Lean source · Grouping by the integral generators and remaining columns](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=36#L20)

Fix one class $D$ and set $M=\sum_{a\in D}M_a$. The generators of each $M_a$ have the same residues modulo $K$, so their images in $R^h/(R^h\cap K)$ all coincide with the image of $M$. Put $b_D=[M:M\cap K]$, a finite positive integer with $b_D\mid n(a)$. Partition again by the residues of the $t$ columns of $Y(a)m$ in $M/(M\cap K)$. This gives at most $b_D^t$ classes. Within each new class the first $t$ columns of $Y(a)U$ agree modulo $K$ and the remaining $s$ modulo $cR^h$. Thus all columns agree modulo $K$, and multiplication on the right by the integral matrix $U^{-1}$ gives the same property for $Y(a)$. Each new class has at most $x$ indices and every weight is at most $b_D^{-l}$. Hence the weight of the original class is at most $b_D^{t-l}x\le x$. Multiply by the first bound on the number of classes. [Summing nonnegative weights by congruence classes](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l276-fillingtsum_le_of_colouring) · [Lean source · Bounding the weights by a common lattice index and grouping a second time](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=48#L37)

[Lean source](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=48#L20)

### L55 Filling.HasLevel.middle_shared_vector_le

Suppose $\gamma$ has level $j$ and put $Y=P_j(Z(\gamma))$. Take $y=\gamma F Y^{-1}\mathbf e_b$ where $b$ satisfies $b\ge j$ or $b=o$. If $b\ge j$, the shared frame vector lemma gives $y\in\operatorname{span}(F)$, so the dual isotropic and $X_0$ coordinates vanish. If $b<j$ and $b=o$, then $j=n$ and $Y=Z(\gamma)$, so $Z(\gamma)Y^{-1}\mathbf e_o=\mathbf e_o$. The norm identity for the middle block again makes the dual isotropic coordinates vanish and gives at each infinite place

$$
N\sum_{a\in X_0}|\Phi_v(y_a)|^2
=1-N^2|\Phi_v((Y^{-1})_{oo})|^2\le1 .
$$

Now $N\ge5$ gives $5\sum_{a\in X_0}|\Phi_v(y_a)|^2\le1$. [Shared vectors and columns of the inverse matrix](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l413-fillinghaslevelexists_shared_frame_vector) · [Norm identity for the middle components](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l215-fillingnorm_sq_middle_part_eq) · [Lean source · The two types of column indices](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=61#L55)

### L63 Filling.col_eq_zero_of_norm_lt_one

Let the rational column $\ell$ lie in the $X_0$ lattice of class $c$, meaning $C_{c,X_0}\ell_f$ is integral. The class coordinate map identifies the Hermitian form on this lattice with the standard form on the original coordinates. Thus the finite-place images of $\ell^*\ell$ equal the self-pairing of an integral column, and $\ell^*\ell$ is an algebraic integer. At each infinite place its image is $\sum_a|\Phi_v(\ell_a)|^2<1$. If it were nonzero, its absolute field norm would be a positive integer, whereas the product of all embedding absolute values is less than one. Hence $\ell^*\ell=0$, and positive definiteness gives $\ell=0$. [Gram identity for the $X_0$ class coordinates](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l98-fillinggram_classcoordx₀) · [An algebraic integer of size below one at all infinite places vanishes](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l18-eq_zero_of_norm_%CF%86) · [Lean source · Applying the norm criterion to the column's self-pairing](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=68#L63)

### L70 Filling.IsLabelledTerm.eq_of_frameImage_eq

Let $p=(c',\gamma)$ and $p'=(c'',\gamma')$ be the selected representatives with the same left class $c$, level, and label $t$. Let $u,u'\in\mathcal U_c^0(g)$ with $u\gamma F=u'\gamma'F$. These left translations preserve their finite reductions. Let the resulting finite relative positions be $K,K'$. They have the same frame image in the class lattice coordinates, so $(K')^{-1}K$ fixes the frame. It belongs to the integral Bessel subgroup, hence the two reductions have the same coset in $G_{\rm res}/\overline{\mathcal S}$. Their components in $\overline{\mathcal S}$ are both $t$, so the full reductions coincide. Apply the frame uniqueness lemma for equal reductions. It gives $c'=c''$, and $u\gamma$ and $u'\gamma'$ differ by a right factor from $\mathcal U_{c'}^0(g)$. The original terms are representatives of the same double coset, hence $p=p'$. [Class and right unipotent uniqueness from equal reductions and frame images](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l309-fillingtermsovereq_and_mem_classunip₀) · [Lean source · Comparing the Bessel coset and label, then the double-coset representatives](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=81#L70)

### L87 Filling.HasLevel.exists_frameImage_toRows₂_eq_add

Let $\gamma,\gamma'$ have the same level $j$ and the same $Z=Z(\gamma)=Z(\gamma')$. Put $Y=P_j(Z)$ and $t=g^{-1}Y^{-1}$. Let $\xi$ consist of selected isotropic rows of $Z$, including each row with index $a<\min(j,o)$. The common $Z$ implies equal $z$ and dual isotropic coordinates for the two frame images. Write $x$ for the difference of their $X_0$ coordinates and $C=C_{c,X_0}$. The hypothesis places the conjugate columns of the finite middle-block difference in the sum of the integral column lattice of $g$ times $\xi_f^*$ and the inverse image of the integral lattice under $t_f^*$. Extracting its coefficients row by row gives an integral matrix $\Lambda$ with $(Cx_f-g\Lambda \xi_f)t_f$ integral. [Lean source · Expressing the two finite remainders as rowwise integrality conditions](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=102#L87)

First make $C$ primitive by choosing $a$ such that $Ca$ is primitive and an integral left inverse $P$ with $P Ca=I$. With coefficients $aP\Lambda$, the matrix $CaP\Lambda$ is integral. The matrix $(Cx_f-gCaP\Lambda\xi_f)t_f$ is the earlier integral matrix multiplied on the left by $CaP$, since $CaPC=C$. Both integrality conditions are open in the finite adelic parameter. Density of rational matrices among finite adelic matrices gives rational coefficients $\mu$ meeting both conditions. Thus $C\mu_f$ and $C L_f$ are integral, where $L=(x-g\mu\xi)t$. [A primitive matrix has an integral left inverse](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l68-exists_preimagelattice_eq_collattice) · [Lean source · Choosing the rational approximation inside both open integrality conditions](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=111#L103)

If $b\ge j$ or $b=o$, the frame column is orthogonal to the original isotropic space, so $\xi Y^{-1}\mathbf e_b=0$. Column $b$ of $L$ is then the difference of two controlled $X_0$ columns divided by $g$. At each infinite place the two norms are at most $1/\sqrt5$. Since $g\ge1$, the squared norm after subtraction and division by $g$ is at most $4/(5g^2)<1$. The column lies in the lattice of class $c$, so it vanishes. Thus only the columns of $L$ with $a<\min(j,o)$ contribute, and the corresponding rows of $Y$ are included in $\xi$. Let $L_{\rm sel}$ select the columns of $L$ in the order of the selected rows of $\xi$, giving $LY=L_{\rm sel}\xi$. Rearrange $L=(x-g\mu\xi)g^{-1}Y^{-1}$ to get $x=g(\mu+L_{\rm sel})\xi$, with $C(\mu+L_{\rm sel})_f$ integral. [Bounds for middle coordinates of shared frame columns](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l55-fillinghaslevelmiddle_shared_vector_le) · [An integral column of norm less than one vanishes](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l63-fillingcol_eq_zero_of_norm_lt_one) · [Lean source · Eliminating the other columns by their infinite-place bounds and obtaining the exact translation](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=122#L112)

[Lean source](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=122#L87)

## Real-place volume and an integrable bound

### L131 frameVolume

In the normalized real-place form $J_1$, put $V_-=(1-J_1)F$. Its columns $e_a-e_a^*$ and $2z$ span a maximal negative definite subspace. Define

$$
\Delta(y)=|\det(V_-^* y^{-1}F)|.
$$

This is the volume weight obtained from the Euclidean pairings of the inverse-translated frame with the negative basis. [Lean source · Determinant of the pairing between the negative basis and the translated frame](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=131#L129)

### L135 frameX₀Part

Let $F_0$ be the standard columns of the positive definite subspace $X_0$. Then $\mathrm{frameX}_0(y)=F_0^*yF$ gives the coordinates of the columns of $yF$ in the $X_0$ directions. [Lean source · The $X_0$ coordinates of the frame image](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=135#L133)

### L138 frameVolume_pos

If $V_-^*y^{-1}Fx=0$, then $w=y^{-1}Fx$ lies in the Euclidean orthogonal complement of the negative subspace, which is the positive eigenspace of $J_1$. Every nonzero vector there has positive self-pairing for $J_1$. Yet by unitarity of $y$ and the Gram matrix of the frame, $w^*J_1w=(Fx)^*J_1(Fx)=-|x_o|^2\le0$. Hence $w=0$, and invertibility of $y$ and the left inverse of $F$ give $x=0$. The pairing matrix is therefore invertible, so $\Delta(y)>0$. [Lean source · Excluding a nonzero kernel vector by the positive and negative self-pairing conditions](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=144#L137)

### L154 frameVolume_mul_left

For $u\in\mathcal U^0$ one has $u^{-1}F=F$, so $(uy)^{-1}F=y^{-1}F$. Substituting in the volume gives $\Delta(uy)=\Delta(y)$. [Lean source · The frame stabilizer preserves the volume](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=156#L152)

### L158 continuous_frameVolume

Inversion on the group, matrix multiplication, the determinant, and the complex absolute value are continuous. Their composition gives continuity of $\Delta$. [Lean source · Composition of continuous maps](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source#L158)

### L164 exists_kernel_frameVolume_le

Suppose $\mathrm{besselSize}(y)\le\theta$ and the leading principal block $z_j$ of order $j$ in $Z$ is invertible. Let $E_j$ be the inclusion matrix of the first $j$ frame coordinates, with $I=FE_j$. For a given column embedding $e:\sigma\hookrightarrow\{0,\ldots,j-1\}$, let $E_e$ be its inclusion matrix and put $s=|\sigma|$. Fix an invertible matrix $R$ and a matrix $V$. The hypotheses are $Z(\gamma)=Z$, normal form at $j$, and the following affine constraint.

$$
F_0^*\gamma I=V+A R E_e^* z_j
$$

For these $\gamma$, we seek a uniform bound on the volume weight $(\Delta(y)/\Delta(\gamma^{-1}y))^{k+n}$ in terms of the matrix parameter $A$. [Lean source · The given leading block and affine variation on $X_0$](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=171#L160)

Use the Bessel size representative lemma to choose $\omega\in\mathcal U$ with $\|\omega y\|\le\theta$, so $\theta>0$. The frame matrix of $\omega$ is upper unitriangular. Let $T$ be its leading block of order $j$ multiplied by $\theta$, giving $\det T=\theta^j$. Ordering the selected rows and columns in the original order makes $E_e^*TE_e$ upper triangular with all diagonal entries $\theta$, so $\det(E_e^*TE_e)=\theta^s$. Define [Norm-bounded representative from Bessel size](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le)

$$
B=(V_-^*y^{-1}F)^{-1}V_-^*y^{-1},\qquad
t=\gamma I z_j^{-1},\qquad p=ZE_j z_j^{-1}.
$$

Then $BF=I_n$, $F^*J_1t=p$, and $E_j^*p=I_j$. Also $\Delta(\gamma^{-1}y)/\Delta(y)=|\det(B\gamma F)|$. Put $M=Bt z_j-E_j$. For $b<j$, one has $B\gamma F\mathbf e_b=(I_n+Mp^*)\mathbf e_b$. For $b\ge j$, normal form gives $\gamma FY_b=FX_b$, with both vectors zero in coordinates above $b$ and $|(X_b)_b|=(Y_b)_b=1$. In this case the first $j$ columns are isotropic frame columns, so $p^*X_b=t^*J_1\gamma FY_b=0$ and $B\gamma FY_b=(I_n+Mp^*)X_b$. Both triangular change-of-basis matrices have determinant of absolute value one. Therefore

$$
|\det(B\gamma F)|=|\det(I_n+Mp^*)|
=|\det(I_j+p^*M)|=|\det(p^*Bt z_j)|.
$$

[Lean source · Reducing the determinant to the leading block by the normal form](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=212#L172)

Put $C=Tp^*B$, $\Theta=-CtT^*$, $Y=J_1tT^*-C^*$, and $W=F_0^*Y$. From $F^*Y=0$ we get $Y^*J_1Y=W^*W$. Write $\eta=z^*I z_j^{-1}T^*$, with $z$ the unit last frame vector. Expanding $Y^*J_1Y$ gives

$$
\Theta+\Theta^*-(I_j+W^*W)=\eta^*\eta+(Cy)(Cy)^*-I_j.
$$

Here $t^*J_1t$ comes from the negative last term of $I^*J_1I$, and $C J_1 C^*=-(Cy)(Cy)^*$ since the rows of $By$ come from the negative subspace. Put $Q_0=\theta^{-1}(\omega y)^{-1}I$. Since $\|\omega y\|\le\theta$ and inversion in the unitary group preserves the operator norm, $\|Q_0\|\le1$. We also have $Q_0 T=y^{-1}I$, hence $(Cy)Q_0=I_j$. Bessel's matrix inequality gives $(Cy)(Cy)^*\succeq I_j$. Thus the right side is positive semidefinite, and the Ostrowski–Taussky inequality gives

$$
\det(I_j+W^*W)\le 2^j|\det\Theta|.
$$

[Bessel's matrix inequality](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l93-possemidef_bessel) · [Ostrowski–Taussky determinant inequality](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean source · Expanding the Hermitian part and obtaining positivity from a bounded right inverse](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=233#L213)

Put $S_0=R E_e^* T^* E_e$ and $c_0=(V z_j^{-1}T^*-F_0^*C^*)E_e$. The affine assumption gives $G:=W E_e=A S_0+c_0$. The column isometry $E_e$ gives $WW^*\succeq GG^*$, hence $\det(I+G^*G)\le\det(I+W^*W)$ by determinant monotonicity and the rectangular determinant identity. Also $|\det\Theta|=\theta^{2j}|\det(B\gamma F)|/|\det z_j|$. Combining these facts with the preceding determinant inequality, we can take the measurable kernel

$$
K(A)=\left(\frac{(2\theta^2)^j}{|\det z_j|}\right)^{k+n}
\det(I_s+G^*G)^{-(k+n)} .
$$

Since $|\det S_0|=\theta^s|\det R|$ and $s\le n$, apply the Hua integral bound for the $k$ complex matrix rows to obtain

$$
\int K(A)\,dA
\le\left(\frac{(2\theta^2)^j}{|\det z_j|}\right)^{k+n}
\left(\frac{\pi^s}{s!\,\theta^{2s}|\det R|^2}\right)^k .
$$

[Determinant monotonicity for positive semidefinite matrices](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l71-norm_det_le_norm_det_of_possemidef) · [Hua's determinant integral bound](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l192-hua_integral_le) · [Lean source · Constructing the kernel and applying the Hua integral](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=191#L186) · [Lean source · Comparing the Gram determinants after selecting columns](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=235#L234)

[Lean source](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=235#L164)

### L237 frameX₀Part_unipotentOf_inv_mul

Write $u=\mathrm{unipotentOf}(q)$. Block multiplication shows that $u^{-1}$ adds $q_1^*$ times the dual isotropic coordinates of a vector to its $X_0$ coordinates. For $\gamma F$, the dual isotropic coordinates are the first $o$ rows of $Z(\gamma)$. Hence

$$
\mathrm{frameX}_0(u^{-1}\gamma)=\mathrm{frameX}_0(\gamma)+q_1^*\mathrm{xRows}(Z(\gamma)).
$$

[Lean source · Expanding the middle coordinates after inverse unipotent multiplication](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=239#L237)
