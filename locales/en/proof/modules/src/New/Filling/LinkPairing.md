# Link discriminants and a bound for pairs of links

Let $X$ be spanned by the isotropic frame vectors $e_0,\ldots,e_{o-1}$, and put $F=(e_0,\ldots,e_{o-1},z)$, where $z$ has self-pairing $-N$ and $n=o+1$. Write $J$ for the ambient Hermitian form and $T=\operatorname{diag}(1,\ldots,1,-N)$ for its restriction to the middle space $X_0\oplus Ez$. The link $\Lambda_\gamma$ consists of pairs of middle coordinates obtained from a vector in both $X^\perp$ and $(\gamma X)^\perp$ and from its image under $\gamma^{-1}$. Put $H=T\oplus(-T)$, $L=\mathrm{zFormPair}(T)$, and $Q=\frac12(T\oplus T)+N^{-1}L^*L$. Each link equals its orthogonal complement for $H$. The form $Q$ is positive definite at every infinite place. [Proof · Link construction and its orthogonal complement](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Proof · The positive definite form on the link](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l106-fillinglinkmetric_posdef)

Write $[a]$ for the generalized index of a finite idèle $a$. For a nonzero scalar $a$ of the number field, $[a_f]=|\operatorname{Nm}_{E/\mathbb Q}(a)|$, in particular $[N]=N^{2f}$. For a matrix $v$ of columns over the number field and an invertible finite-adelic change of basis $e$, put $\Delta(v,e)=|\operatorname{Nm}(\det(v^*Qv))|[\det e]^2$. Write $D=\mathrm{minorNorm}(j,\gamma)>0$ for the absolute field norm of the leading principal minor of order $j$ of $Z(\gamma)=F^*J\gamma F$, with the extra division by $N^{2f}$ at the top level $j=n$. [Lemma · Generalized index of a principal idèle](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l22-genindex_algebramap "Starts at the first subsection for these definitions or lemmas") · [Proof · The squared discriminant of a link lattice](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l64-fillinglinkdiscsq) · [Proof · Normalizing the norm of the leading minor](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l361-fillingminornorm)

The Jacobi identity used to construct the integral lifts comes from two block eliminations of the same bordered matrix. [Proof · Discriminant of the orthogonal complement of a finite-adelic lattice](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l76-fillingjacobi_perp_discriminant)

## The bordered Gram determinant and integral lifts

### L25 Filling.HasLevel.abs_norm_bordered_det

Suppose $\gamma$ has level $j$. Put $m=\min(j,o)$ and choose the columns

$$
P=(e_a:\ a<o;\ \gamma e_a:\ a<m;\ e_a^*:\ m\le a<o;\ z,\gamma z).
$$

In $P^*JP$ add $N$ to the diagonal at the dual columns $e_a^*$ and at $z,\gamma z$, and call the resulting matrix $\mathcal M$. Reorder its two groups of columns, with $F$ first and with the second group consisting of $\gamma e_a$ or $e_a^*$ in frame order followed by $\gamma z$. The first self-Gram block is zero because the added $N$ cancels the entry $-N$ for $z$. The block $A$ pairing the second group with the first is obtained from $Z(\gamma^{-1})$ by retaining rows of index below $j$, filling the others with the corresponding identity rows, then replacing the last row by the last row of $Z(\gamma^{-1})$. Swapping the two column blocks of $\mathcal M$ makes it block triangular with diagonal blocks $A$ and $A^*$. The sign of the swap disappears in the absolute field norm, giving $[\det\mathcal M_f]=|\operatorname{Nm}(\det A)|^2$. [Proof · Completing the leading minor with identity rows](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l318-fillingpaddedleading) · [Lean source · Reorder the Gram blocks and factor the determinant](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=41#L25)

For $j=n$ we have $A=Z(\gamma^{-1})$, so the top-level normalization gives $|\operatorname{Nm}(\det A)|=N^{2f}D$. For $j\le o$ put $B=P_j(Z(\gamma^{-1}))$ for the matrix before the last-row replacement. Linearity of the determinant in the last row gives

$$
\det A=\det B\cdot (Z(\gamma^{-1})B^{-1})_{oo}.
$$

Put $y=B^{-1}\mathbf e_o$, so $y_o=1$. The shared-frame lemma provides $Fw=\gamma^{-1}Fy$. Taking self-pairings gives $w_o\bar w_o=1$. Pairing with $F$ gives $Z(\gamma^{-1})y=-Nw_o\mathbf e_o$, so the last-row replacement multiplies the absolute field norm of the determinant by $N^{2f}$. Since $|\operatorname{Nm}(\det B)|=D$, both cases give $[\det\mathcal M_f]=(N^{2f}D)^2$. [Proof · A shared frame vector from a column of the inverse](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l413-fillinghaslevelexists_shared_frame_vector) · [Proof · The two self-pairings of a shared frame vector](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l201-fillingstar_mul_last_eq_of_frameimage_eq) · [Lean source · Compute the cross-block determinant at each level](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=50#L42)

[Lean source](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=50#L25)

### L55 Filling.exists_lifts_linkDiscSq_le

Suppose $\gamma$ has level $j$ and its finite relative position $K=h_c^{-1}\gamma_f h_{c'}$ belongs to the standard integral stabilizer. Put $I(K)=\mathrm{xRowsIndex}(j,K)$ and $J_s(K)=\mathrm{saturationIndex}(K)$. Given a basis matrix $v$ for $\Lambda_\gamma$, we seek an invertible finite-adelic basis change $e$ for which $v_f e$ admits integral lifts and $\Delta(v,e)(I(K)I(K^{-1})J_s(K))^2\le D^2$.

Put $s=(e_a^*:m\le a<o)$, $p=(z,\gamma z)$, and $h=o-m$. First choose a matrix $U=(U_s,U_v)$ over the number field with columns orthogonal to both $X$ and $\gamma X$ and with

$$
s^*JU=(I_h,0),\qquad \mathrm{linkMatrix}(\gamma)U=(0,v).
$$

Start with arbitrary lifts of the columns of $v$ and zero columns for the first group. Adjust the coefficients along $e_a$ for $a\ge m$ by adding shared frame vectors. For $m<o$ the normal form of the inverse allows us to prescribe these coefficients and set the $z$ coefficient to $0$. The corresponding $z$ coefficient on the other side also vanishes, since the two have equal squared norm. Thus each adjustment has $z$ coordinate zero in both frames, lies in both isotropic frame spans, and has zero link coordinates. The resulting columns realize the two displayed equations, which give a left inverse of $U$ because $v$ has full column rank. [Proof · Prescribing the trailing coefficients of a shared frame vector](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l38-fillingexists_frameimage_eq_of_isnormalform) · [Lean source · Construct the two groups of orthogonal lifts](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=73#L55)

In the lattice coordinates of class $c$, use the upper block triangular change of basis $\begin{pmatrix}a&z_0\\0&e\end{pmatrix}$ to make the columns of $U_f$ primitive. The new columns are all integral and the link coordinates of the second group give $v_f e$. Let $F_j=(e_a:a<o;\gamma e_a:a<m)$ and let $i_F$ be the index of the integral column lattice generated by $F_j$ in its saturation, in class coordinates. The columns of $F_j$ and the newly chosen primitive columns are orthogonal, and their column counts add to the ambient dimension $k+2o+1$. Apply the Jacobi discriminant identity for the orthogonal complement of $F_j$, with auxiliary columns $(s,p)$. For $B=(s,p)^*JU$ we have

$$
U^*JU+N^{-1}B^*B=
\begin{pmatrix}N^{-1}I_h&0\\0&v^*Qv\end{pmatrix}.
$$

Here $U^*JU$ is the average of the two middle-coordinate pairings, $p^*JU$ is the value of $L$ on the link coordinates, and $s^*JU$ is fixed by construction. After the triangular basis change, the generalized index of the corrected Gram determinant is $[N]^{-h}[\det a]^2\Delta(v,e)$. The Jacobi identity multiplies this by $i_F^2[N]^{h+2}$ and equates the result to $[N]^2D^2$ by the bordered determinant computation. Cancel $[N]^2$ to get

$$
\Delta(v,e)([\det a]i_F)^2=D^2.
$$

[Lemma · Primitive columns by a triangular basis change](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l60-exists_isprimitivematrix_mul_fromblocks) · [Lemma · Jacobi discriminant identity for an orthogonal complement](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l76-fillingjacobi_perp_discriminant) · [Proof · The link pairing and the Gram matrix of lifts](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l125-fillinggram_linkmatrix_mul) · [Lean source · Substitute the primitive lattice basis and correction blocks](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=94#L74) · [Lean source · Expand the corrected Gram matrix in blocks](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=122#L118)

It remains to bound the two indices. The trailing $X$ coordinates of $U_s$ are the identity matrix, so reading those coordinates from the primitive columns shows that $a$ is integral and $[\det a]$ is its integral column index. The columns of $U_s$ are shared isotropic frame vectors, so they pair to zero with $\gamma F$. Thus the trailing columns of the conjugate transpose of $Z(K)$ are linear combinations of the leading columns, with coefficients given by the leading $X$ coordinates of $-U_s$. Sending each standard basis vector to its trailing column generates the quotient of the full column lattice by the leading one. Since $U_s a$ is integral in the class lattice, the columns generated by $a$ map into the leading column lattice. Hence $I(K)$ divides $[\det a]$. [Proof · Frame pairing for orthogonal lifts](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l425-fillingxrows_conjtranspose_mul_eq) · [Lemma · Relative-index divisibility under a lattice map](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l31-fillingsubmoduleindex_dvd_of_le "Starts at the first subsection for these definitions or lemmas") · [Lean source · Bound $I(K)$ by the index of the first group of primitive columns](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=104#L95)

Pair the full isotropic frame $(e_a,\gamma e_a)_{a<o}$ with $F$ in class coordinates. The resulting map sends its integral column lattice onto the lattice generated by the conjugates of the first $o$ rows of $Z(K^{-1})$, and the lattice from $F_j$ onto the corresponding leading sublattice. The index of the lattice from $F_j$ in the full frame lattice is therefore divisible by $I(K^{-1})$. The entire frame is orthogonal to the primitive lift columns, so the orthogonal-complement assertion of the Jacobi lemma shows that the frame spans the same finite-adelic space as $F_j$. Multiplying the two relative indices then gives $I(K^{-1})J_s(K)$ dividing $i_F$. The two indices on the right of the divisibilities are positive. Consequently $w=I(K)I(K^{-1})J_s(K)>0$ and $w\le[\det a]i_F$. Substitute this into the discriminant identity to obtain $\Delta(v,e)w^2\le D^2$. [Proof · Leading-row index and saturation index](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l341-fillingxrowsindex) · [Lean source · Compare the two indices inside the saturation of the full frame](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=117#L105)

[Lean source](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=122#L55)

### L130 Filling.HasIntegralLifts.exists_isIntMatrix

Suppose the link matrix $M$ admits integral lifts. Thus there are columns $t$ over the number field orthogonal to $X,\gamma X$ and a finite-adelic coefficient matrix $w$ such that $M=(\mathrm{linkMatrix}(\gamma)t)_f w$ and $n=C_c t_f w$ is integral in the class-$c$ lattice coordinates, where $C_c=\mathrm{classCoord}(c)$. Use this matrix $n$. The change to class coordinates preserves the Gram pairing and takes the two frames to the standard frame and its translate by the relative position $K$. Thus $n$ is orthogonal to the corresponding isotropic frames. The form $L$ on the link reads off pairings with $z,\gamma z$, so in lattice coordinates the pairings of $n$ with $z,Kz$ are $L_fM$. If the first middle-coordinate block of $M$ is $(p,0)$, the $X_0$ block of the class change of basis gives $n$ the corresponding middle coordinates $C_{c,X_0}p$. [Proof · The Gram pairing in class coordinates](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l102-fillingclasscoord_gram) · [Proof · Pairing with the two last frame vectors gives the value of $L$](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l72-fillingframepair_last_eq_zformpair_mul) · [Lean source · Take the integral lift matrix in class coordinates](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=138#L130)

### L151 Filling.HasIntegralLifts.exists_orthogonal_split

Suppose $m^*Qy=0$ and that $(m\mid y)_f f$ admits integral lifts for an invertible finite-adelic $f$. Apply triangular primitivization to $f^{-1}$ to obtain

$$
B=\begin{pmatrix}a&z_0\\0&v\end{pmatrix}
\quad\text{such that}\quad f^{-1}B\in\mathrm{GL}(\widehat{\mathcal O}).
$$

Multiply the existing integral lifts on the right by this integral invertible matrix. Their two groups of link coordinates are $m_f a$ and $m_f z_0+y_f v$. Since $m$ and $y$ are orthogonal for $Q$, the Gram determinants satisfy $\det((m\mid y)^*Q(m\mid y))=\det(m^*Qm)\det(y^*Qy)$. Also $[\det f]=[\det B]=[\det a][\det v]$, since an integral invertible basis change has index $1$. These identities give $\Delta(m,a)\Delta(y,v)=\Delta((m\mid y),f)$. [Lean source · Use a basis change preserving the first column space to split the squared discriminant](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=162#L146)

## The last coordinates and cross-pairings of links

### L167 Filling.HasLevel.exists_mem_link_termDisc_eq

We seek a column $(a-z,u z)$ of $\Lambda_\gamma$ satisfying

$$
\mathfrak g(\gamma)=D_j\overline{D_j}(1-u\bar u),
$$

Here $D_j$ is the unnormalized leading minor. At the top level set $x=(N/\det Z)\operatorname{adj}(Z)\mathbf e_o$, so $Zx=N\mathbf e_o$ and $x_o=ND_o/D_n$. The vector $\gamma Fx$ is orthogonal to both isotropic frames. Its middle parts are $a-z$ and $x_o z$, so take $u=x_o$. Substitution into $\mathfrak g=|D_n|^2-N^2|D_o|^2$ gives the identity, with absolute squares here denoting a scalar times its conjugate. At a lower level the normal form of the inverse gives a shared vector $Fw=\gamma Fx$ with $w_o=-1$. Here $a=0$ and $u=x_o$, so unitarity gives $u\bar u=1$. Since $\mathfrak g=0$ at a lower level, the same identity follows. [Proof · Read off the middle coordinates from the frame pairings](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l215-fillingnorm_sq_middle_part_eq) · [Lean source · Construct the two last coordinates with an adjugate or a shared vector](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=179#L165)

### L181 Filling.one_le_xRowsIndex_and_saturationIndex

Apply the integral lift discriminant bound to any basis of $\Lambda_\gamma$. It gives $I(K)I(K^{-1})J_s(K)\ne0$. All three factors are natural numbers, so each is at least $1$. The denominator of the class gauge is $I(K)I(K^{-1})>0$, and its numerator is at least $N^f D>0$. Thus the class gauge is strictly positive. [Lean source · Positivity of each index from the nonzero product](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=184#L181)

### L193 Filling.minorNorm_sq_le_linkDiscSq_mul

Suppose $\gamma$ is a term in an agreeing residue class whose fixed-vector primes have norm product at least $x$. Let the $r$ columns of $y$ lie in $\Lambda_\gamma$ and let $Ly$ have full column rank. Suppose $w$ admits integral lifts and $L_fw=(Ly)_f v$ for an invertible finite-adelic $v$. Put $\Omega_\gamma=\prod_v|\Phi_v(\mathfrak g(\gamma))|$ and $B_\gamma=\max(\Omega_\gamma,N^f D)$. Assume also that $i=0$ implies $\dim(\Lambda_\gamma\cap\ker L)+r=\dim\Lambda_\gamma$. We prove $r\le1+(j-o)_+$ and, with $x'=x$ if $j=n$ and $i=0$ and with $x'=1$ otherwise, we show

$$
(x' D)^2\le \Delta(y,v)B_\gamma^2.
$$

Apply the last-coordinate construction to $\gamma$ and $\gamma^{-1}$. Swap the two components of the column for the inverse to obtain a pair of columns $\epsilon=((a-z,u z),(u' z,a'-z))$ in $\Lambda_\gamma$. Their cross-pairing for $H$ is zero, so $u'=\bar u$. For any column matrix $y_0$ in the link, the $T$-pairings calculated on its two components against the corresponding components of the test columns agree. Substituting in $Q$ shows that pairing against $\epsilon$ gives the value of $L$:

$$
\epsilon^*Qy_0=Ly_0,\qquad
L\epsilon=N\begin{pmatrix}1&-\bar u\\-u&1\end{pmatrix}.
$$

At a lower level $u\bar u=1$, so $L\epsilon$ has rank $1$. By positive definiteness of $Q$, the rank of $\epsilon$ equals the rank of $\epsilon^*Q\epsilon=L\epsilon$. Consequently $Ly=\epsilon^*Qy$ has rank at most $1$. At the top level $\mathfrak g\ne0$, so $L\epsilon$ is invertible and $L$ has rank $2$ on the link. At the top level with $i=0$, the dimension assumption and rank–nullity give $r=2$. [Lean source · Construct the test columns and compute their last-coordinate pairings](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=215#L193) · [Lean source · Use a nonzero minor and the number of columns to bound the rank](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=229#L216)

Choose a nonzero $r$-row minor of $Ly$ and the corresponding columns $\epsilon_J$ of $\epsilon$. Then $(\epsilon_J)^*Qy$ is invertible, and its finite-adelic determinant remains invertible after right multiplication by $v$. The integral lifting condition makes this adelic matrix integral, so its determinant index is at least $1$. If $j=n$ and $i=0$, this is the full two-row pairing of the integral lift with $z,Kz$, and the lift is orthogonal to both isotropic frames. Agreement of the residue and the lower bound $x$ for the product of the fixed-vector prime norms give determinant index at least $x$. Apply the Gram determinant inequality to $\epsilon_J,y$ to obtain

$$
(x')^2\le |\operatorname{Nm}(\det(\epsilon_J^*Q\epsilon_J))|\,\Delta(y,v).
$$

When $r=0$ or $1$, the first factor on the right is $1$ or $N^{2f}$, respectively, both bounded by $(B_\gamma/D)^2$. When $r=2$, it is the absolute field norm of $\det(L\epsilon)=N^2(1-u\bar u)$. Multiply the absolute values at the infinite places and square, using $D=|\operatorname{Nm}(D_n)|/N^{2f}$, to obtain $(\Omega_\gamma/D)^2$. This is again bounded by $(B_\gamma/D)^2$, giving the discriminant bound. [Proof · Fixed-vector primes bound the index of the pairing determinant below](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l158-fillingle_genindex_det_of_fixesnormatleast) · [Proof · Gram determinant inequality](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l45-fillingliouville_gram) · [Lean source · Use a nonzero minor and evaluate the test discriminant at each rank](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=232#L216)

[Lean source](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=232#L193)

### L239 Filling.exists_link_split_le_classGauge

Put $A=\Lambda_\gamma\cap\Lambda_{\gamma'}$ and $A_0=A\cap\ker L$, and let $V$ be the projection of $A_0$ to its first $X_0$ coordinates. Since the last $z$ coordinates both vanish, isotropy of the link for $H$ makes the two $X_0$ norms equal, so the projection $A_0\to V$ is injective. For a basis matrix $m_0$ of $A_0$ with first $X_0$ component $p$, the same pairing identity gives $m_0^*Qm_0=p^*p$. Extend $m_0$ by a basis of its orthogonal complement for $Q$ in $A$, giving $m=(m_0,u)$. Then extend by an orthogonal complement $y$ in $\Lambda_\gamma$ to give the basis $(m,y)$. For the column count $i$ of $y$ we have $i=k+1-\dim A$, and $i=0$ implies $A=\Lambda_\gamma$. The matrix $Lu$ has a left inverse because the kernel of $L$ inside $A$ is exactly $A_0$. The preceding bound on $r=\#\mathrm{cols}(u)$ and the equality $k+1=\dim V+r+i$ give

$$
k\le\dim V+i+(j-o)_+ .
$$

[Proof · Extend a basis of a nondegenerate subspace by its orthogonal complement](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l33-fillingexists_basis_extend_ker) · [Lean source · Extend bases through the last-coordinate kernel and the intersection](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=269#L239)

Use the integral lifting lemma to choose $(m,y)_f e$ with $\Delta((m,y),e)(I(K)I(K^{-1})J_s(K))^2\le D^2$. Split first between $m$ and $y$, then split $m$ into $m_0$ and $u$. This produces an integral lift for $m_f z+y_f v$ and factors the total discriminant as $\Delta(m_0,a)\Delta(u,a_u)\Delta(y,v)$. The lifted second group of the inner split differs from the corresponding basis change of the complementary columns by a combination of the columns of the first group. Those columns lie in the kernel of the last-coordinate map, so the last-coordinate condition of the preceding lemma holds. When $i=0$ the columns of $u$ complete $\Lambda_\gamma\cap\ker L$ to a basis of $\Lambda_\gamma$, as the dimension condition requires. The lemma gives $\Delta(u,a_u)\ge (x'D/B_\gamma)^2$. [Lean source · Split twice and apply the last-coordinate bound to the second group](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=269#L254)

The lift of the first group $m_0$ is integral in class coordinates and has middle $X_0$ component $C_{c,X_0}p_f a$. Orthogonality to the two isotropic frames and vanishing of the two $z$ coordinates imply that pairing with $KF$ gives an integral $X$ coefficient times the conjugates of the first $o$ rows of $Z(K)$. It therefore lies in the integral column lattice generated by those rows after conjugate transpose. The sublattice discriminant and relative-index lemma gives $d>0$, $I_\gamma\ge1$, and

$$
(d I_\gamma)^2\le\Delta(m_0,a),
$$

Here $d=\mathrm{latticeDisc}(c,V)$ and $I_\gamma=\mathrm{frameValueIndex}(c,K,1,V)$. Substitute the two lower bounds into the total discriminant estimate and cancel $D^2$ to get

$$
\bigl(d I_\gamma J_s(K)\,x'\bigr)^2\Delta(y,v)
\le \left(\frac{B_\gamma}{I(K)I(K^{-1})}\right)^2 .
$$

The expression in parentheses on the left is the pair invariant $P_\gamma$ times $x'$. The right side is the square of the class gauge $G_\gamma$. [Proof · Upper bound for the sublattice discriminant times the relative index](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l64-fillingsublatticedisc_mul_index_sq_le) · [Lean source · Bound the first group's discriminant and substitute into the total bound](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=278#L270)

[Lean source](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=278#L239)

### L284 Filling.pairInvariant_mul_le

Suppose $\gamma,\gamma'$ both have level $j$ and lie over the same residue class $(c,s,c')$, with $s$ agreeing and satisfying the fixed-vector norm product condition. Applying the preceding lemma in both orders gives complementary bases $y,y'$ to the common link $A$. Both have $i=k+1-\dim A$ columns. If $i=0$, the links coincide. Suppose $y^*Hy' t=0$. Then $y't$ is orthogonal to every column of $y$ and to $A$ because $A$ lies in $\Lambda_{\gamma'}$. Hence it is orthogonal to all of $\Lambda_\gamma$. Each link equals its own orthogonal complement, so $y't\in\Lambda_\gamma$. It also belongs to $\Lambda_{\gamma'}$, hence to $A$. Since the second set of columns is a complementary basis, $t=0$. This proves invertibility of $y^*Hy'$. [Proof · Each link equals its own orthogonal complement](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Lean source · Match codimensions and show that the pairing of the complements is nondegenerate](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=304#L284)

Integral lifting gives finite-adelic columns $m_f z+y_f v$ and $m_f' z'+y'_f v'$, where $m,m'$ have columns in $A$. The restriction of $H$ to either link is zero, so the cross-pairing of these matrices equals $v^*(y^*Hy')_f v'$. The link pairing formula writes this as the pairing of the lifts by $J(1-\gamma(\gamma')^{-1})$. In lattice coordinates the relative positions $K,K'$ have the same reduction. The entries of $1-K(K')^{-1}$ are therefore divisible by the level $g$. The cross-pairing divided by $g$ is integral because the lifts and lattice form are integral. Its determinant is an idèle, and its generalized index is at least $1$. [Proof · Compute the cross-pairing from lifts on both sides](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l125-fillinggram_linkmatrix_mul) · [Lean source · The common residue makes the cross-pairing divisible by $g$](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=313#L305)

Set $R=Q^{-1}H$. Comparing diagonal entries gives $QR=H$ and $R^*QR=4Q$. Apply the Gram determinant inequality to $g^{-1}y$ and $Ry'$. Their self-Gram matrices scale by $g^{-2}$ and $4$, respectively. Taking field norms of the determinants of order $i$ gives

$$
1\le (2/g)^{4if}\Delta(y,v)\Delta(y',v').
$$

Multiply the upper bounds for the two complement discriminants and use this lower bound to eliminate $\Delta(y,v)\Delta(y',v')$. Taking the nonnegative square root gives

$$
P_\gamma P_{\gamma'}(x')^2\le (2/g)^{2if}G_\gamma G_{\gamma'} .
$$

Here $x'=x$ if $j=n$ and $i=0$, and $1$ otherwise. The construction of the complements already gives the dimension bound $k\le\dim V+i+(j-o)_+$. [Lean source · Obtain the level factor in each complementary direction from the Gram inequality and combine the bounds](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=315#L292)

[Lean source](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=315#L284)
