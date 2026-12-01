# Weighted counting and amplitudes of near terms in a link block

Put $o=\varrho$, $n=o+1$, $k=\dim X_0$, and let $f$ be the number of archimedean places and $\tau=b^{kf/4}$. Write $p=(c',\gamma)$ for a term with fixed left class $c$, and $K_p=h_c^{-1}\gamma_f h_{c'}$ for its relative position. A retained representative is the chosen representative in a frame-fixing double coset, with nearness at infinity. We bound the weights from lattice discriminants and relative indices and then the amplitude of a link block. [Proof · Near terms, levels, and weights](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l371-fillingisnearrep)

The open-cell bound for top-level amplitudes uses a section, a compact integration domain, and a mean-square bound for the full Bessel kernel. [Proof · Local Bessel estimate in the open cell](/proof/notes?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean)

Averaging over column classes uses class integration with stabilizer weights and its change-of-level formula. [Proof · Class integrals and right translation](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l165-classintegral_sum)

## Discriminants and counting integral frames

### L21 Filling.sum_latticeDisc_inv_le

Fix a nonnegative integer $s$. For each column class $c$, let $F(c)$ sum $\mathrm{latticeDisc}(c,T)^{-(k+1)}$ over subspaces $T\subset X_0$ of codimension $s$. Let $K_{\rm lat}$ be the subgroup of the standard compact open group $K_f$ fixing the full lattice, and put $\mathcal A=K_f/K_{\rm lat}$. For a fixed finite unitary point $u$, estimate $\sum_{\phi\in\mathcal A}F([u\phi])$. To write $u\phi$ in the chosen class representative, multiply by a rational unitary point on the left and a column-level element on the right. The latter lies in $K_{\rm lat}$, so choose an integral unitary representative $y_\phi$ of the coset $\phi$. Apply the rational unitary change to the subspace as well, preserving codimension and Gram pairings. [Lean source · Choose compatible class and coset representatives](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=34#L21)

For the resulting fixed $T$, let $d_u(T)$ be the discriminant of the intersection of $T$ with $u\widehat{\mathcal O}^k$. Let $r_\phi$ be the row of $y_\phi^{-1}$ at the prescribed coordinate and $i_\phi(T)$ the relative index of its value lattice modulo $\bar\pi\widehat{\mathcal O}$, where $\bar\pi$ is the finite idèle in the data. The middle-lattice basis change says the class lattice imposes divisibility of this row's values by $\bar\pi$. The sublattice discriminant bound then bounds the original class discriminant below by $d_u(T)i_\phi(T)$. [Proof · Divisibility in the prescribed row](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l34-isintmatrix_middlebasechange_mul) · [Proof · Discriminant times relative index](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l64-fillingsublatticedisc_mul_index_sq_le) · [Lean source · Transfer the class discriminant to the lattice of $u$](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=64#L53)

Apply the congruence count to $r_\phi$, with output dimension one, input lattice codimension $s$, and exponent $k+1$. If two rows $r_\phi$ are congruent modulo $\bar\pi$, right multiplying by one representative $y_\phi$ shows that the quotient of the representatives has the identity in its prescribed row modulo $\bar\pi$. The lattice stabilizer criterion puts the representatives in the same coset. Thus each congruence class occurs at most once. Also $[\bar\pi]=N^f$ by $\bar\pi\pi=N$ and invariance of the generalized index under conjugation. Hence $\sum_\phi i_\phi(T)^{-(k+1)}\le N^{f(s+1)}$. Multiply by $d_u(T)^{-(k+1)}$, sum over $T$, and use the inverse discriminant sum bound for the standard lattice to obtain

$$
\sum_{\phi\in\mathcal A} F([u\phi])
\le N^{f(s+1)}(200fk\,\mathrm{rd}_E)^{fs(k+1)}.
$$

[Proof · Row congruence characterizes the lattice stabilizer](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l57-inclhfin_mem_latstabilizer) · [Proof · Weighted count in congruence classes](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l20-fillingtsum_inv_index_pow_le_of_congr) · [Proof · Sum of inverse discriminant powers on a standard lattice](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l65-fillingtsum_sublatticedisc_inv_le) · [Lean source · Interchange the sums and insert the index](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=52#L34)

Admissibility gives $|\mathcal A|\ge(N^k/b)^f$. Divide by the coset count and use $N\le b^{60n}$ and $(200fk\,\mathrm{rd}_E)^{1000}\le b$ to bound the average by

$$
N^{-kf}b^{f[1+60n(s+1)+s(k+1)/1000]}
\le N^{-kf}\tau^{s+1}.
$$

The last step uses $k\ge2000n$. This holds for every $u$. Integrate in $u$ over the classes. Right translation preserves class integration, so averaging over $\phi$ has the same integral as the original function. The column-level stabilizers are trivial, and normalization turns the class integral into the ordinary finite class sum. Thus $\sum_cF(c)\le \#\{c\}N^{-kf}\tau^{s+1}$. [Right translation of the class integral](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l165-classintegral_sum) · [Proof · The column-level class sum is an ordinary finite sum](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l74-classsum_eq_sum) · [Lean source · Transfer the coset average to all column classes](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=75#L65)

[Lean source](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=75#L21)

### L93 Filling.HasLevel.norm_shared_vector_lt

Let $\gamma$ be near at level $j$, put $Y=P_j(Z(\gamma))$, and let $b_0\ge j$ be a frame index. The common-vector lemma gives $Fw=\gamma FY^{-1}\mathbf e_{b_0}$. If $u\in\mathcal U^0$, it fixes $Fw$, giving $(u\gamma)F\operatorname{adj}(Y)\mathbf e_{b_0}=(\det Y)Fw$. We bound the $a$th isotropic coordinate on the right. [Proof · An inverse column of the completed matrix gives a common vector](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l413-fillinghaslevelexists_shared_frame_vector) · [Lean source · Use the common vector to remove the left unipotent element](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=98#L93)

At an archimedean place take $y$ and $\gamma_\infty^{-1}y$ in the frame box. Choose a Bessel unipotent $\omega$ so that $A=\omega y$ has operator norm at most $b^{6n+2}$. Let $d_a$ be the frame scales. At each of the two boxed points $z$, take the frame rows of $A z^{-1}F$ and scale entries by $d_{\rm row}/d_{\rm col}$, obtaining $G_1,G_2$. Since $Ay^{-1}=\omega$ is upper unitriangular on the frame, $\det G_1=1$. Apply the same linear change to the common-vector identity, obtaining $G_1\Phi_v(w)=G_2\Phi_v(Y^{-1}\mathbf e_{b_0})$. Hence the pair $(\Phi_v(w),\Phi_v(Y^{-1}\mathbf e_{b_0}))$ solves the system

$$
\begin{pmatrix}G_1&-G_2\\0&\Phi_v(Y)\end{pmatrix}
\binom{\Phi_v(w)}{\Phi_v(Y^{-1}\mathbf e_{b_0})}
=\binom{0}{\mathbf e_{b_0}}.
$$

By Cramer's rule, $\Phi_v((\det Y)w_a)$ is the determinant of this matrix of size $2n$ with the appropriate column replaced by the right-hand side. [Lean source · Form the two-frame linear system and replace one column](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=118#L98)

The frame norms at both boxed points are at most $b^{2n^2}$ and the scale ratios at most $b^{23o}$. Together with the bound on $A$, this gives entries of $G_1,G_2$ of absolute value at most $b^{5n^2}$. The same bound applies to $\Phi_v(Y)$ and the replacement column. Hence the matrix norm is at most $(2n)^2 b^{5n^2}\le b^{5n^2+4}$, giving determinant at most $b^{10n^3+8n}$ in absolute value. From $o\ge10^5$, $2\le b$, and $q_0\ge b^{10}$, twice this bound is strictly less than $q_0^{n^4}$. [Lean source · Bound the determinant from the entries and compare with the power of $q_0$](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=125#L119)

[Lean source](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=125#L93)

### L130 Filling.tsum_invPowWeight_le_of_codim_le

Fix left class $c$, level $j$, and label $t$. Let $A$ be the set of retained near terms there. Let $T\subset X_0$ have codimension $l$ at most $s$, and suppose $\mathrm{frameValueIndex}(c,K_p,g,T)\mid n(K_p)$ for every $p\in A$. We bound $\sum_{p\in A}n(K_p)^{-k}$. Group by rational frame matrix $Z$. The $n^2$ entries of $Z$ are algebraic integers bounded at every archimedean place by $b^{5n^2}$ in absolute value, giving at most $(1+2b^{5n^2})^{2n^2f}$ matrices. [Proof · Count bounded integral matrices by separated points](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l287-fillingencard_integral_le) · [Lean source · Group by the rational frame matrix](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=143#L127)

Fix $Z$ and put $Y=P_j(Z)$, $M=q_0^{n^4}$, and $d=Mg\det(YY^*)$. The element $d$ is a nonzero algebraic integer. Use the weighted congruence count on the conjugate transpose of the middle frame matrix in the relative position. The input consists of primitive integral basis columns for $T$. Pairing takes place in the middle space of dimension $k+1$, and the output column has $n$ entries. Thus the input complementary dimension is $l+1$. The congruence module is the sum of the full row lattice scaled by $g$ and the integral preimage under $(g^{-1}Y^{-1})_f^*$. It contains $d\widehat{\mathcal O}^{\,n}$, since the adjugate identity leaves integral coefficients from $M\det Y$ or its conjugate. It also contains the row lattice scaled by $g$ defining the frame-value index. Thus the index needed in the count divides $n(K_p)$. The weighted sum is bounded by the congruence factor $[d]^{n(n+l+1)}$ times the maximal fiber size. [Proof · Weighted counting modulo a congruence module](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l20-fillingtsum_inv_index_pow_le_of_congr) · [Lean source · Construct $d$ and check the input lattice and index](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=162#L144) · [Lean source · The module contains the integral lattice scaled by $d$](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=215#L213)

Fix a reference term in a congruence fiber. The middle-frame translation lemma makes the lower rows differ from its rows by $g\ell$ times the full isotropic rows, with columns of $\ell$ integral in the class lattice. An integral frame-fixing Eichler transformation on the left cancels this difference for each term. The frames then agree below the first $o$ rows. Group further by those first $o$ rows modulo $d$ in the finite class coordinates. This gives at most $[d]^{on}$ groups. [Proof · Congruent middle rows give an integral lattice translation](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l87-fillinghaslevelexists_frameimage_torows₂_eq_add) · [Proof · Construct the integral Eichler transformation](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l227-fillingexists_mem_classunip) · [Lean source · Align the lower rows and reduce the remaining rows](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=179#L164)

Compare two entries in one group. The difference of the top rows after alignment is $\xi=dX$ with rational integral matrix $X$. Let $P$ be the first $o$ rows of $Z$. Both frames have the same self-Gram matrix and only their top rows differ, giving $\xi^*P+P^*\xi=0$. Since $d$ is fixed by conjugation, $X^*P+P^*X=0$. For each $b_0\ge j$, the earlier bound makes every entry of $\xi\operatorname{adj}(Y)\mathbf e_{b_0}$ strictly smaller than $M$ in absolute value at every archimedean place. It equals $M$ times the integral column $g\det(YY^*)X\operatorname{adj}(Y)\mathbf e_{b_0}$. The small-norm criterion for algebraic integers gives $X\operatorname{adj}(Y)\mathbf e_{b_0}=0$. [Lean source · From the Gram equality obtain a skew-Hermitian relation and annihilate the higher adjugate columns](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=196#L180)

Let $\alpha$ be the first $o$ columns of $\operatorname{adj}(Y)$, and set $U=X\alpha$ and $D=\det Y$. Put

$$
\sigma=M\bigl(\bar D U-DU^*-(P\alpha)^*U\bigr).
$$

From $X^*P=-P^*X$ one gets $U^*P=-(P\alpha)^*X$, and $(P\alpha)^*U$ is skew-Hermitian. Hence $\sigma$ is integral and skew-Hermitian. At $j=n$, $P\alpha=DI_o$ and the first and third terms cancel, giving $\sigma P=M D\bar D X$. If $j\le o$, the preceding annihilation gives $UP=X\operatorname{adj}(Y)Y=DX$. The second and third terms then cancel, again giving $\sigma P=M D\bar D X$. Thus $g\sigma P=\xi$. Use the central integral unipotent transformation to add this to the top rows and identify the two frames. The equal labels then give equal terms by frame uniqueness. Each group has at most one element. [Proof · The frame and label determine the retained term](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l70-fillingislabelledtermeq_of_frameimage_eq) · [Lean source · Construct $\sigma$ and recover the top-row difference at each level](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=210#L197)

Since $|\Phi_v(D)|^2\le b^{11n^3}$, $g\le b^{23}$, and $q_0\le b^{11}$, we have $[d]\le b^{100 n^4 f}$. The two congruence counts contribute exponent $n(n+l+1)+on=n(2n+l)\le2n^2(l+1)$. Multiply by the number of possible $Z$ and use $l\le s$ to get

$$
\sum_{p\in A}n(K_p)^{-k}\le b^{2000 n^6(s+1)f}.
$$

[Proof · Principal minor bounds for near terms](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l302-fillingisnearnorm_map_leadingminor_le) · [Lean source · Insert the generalized index of $d$ and both counts](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=154#L147) · [Lean source · Combine the exponents](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=212#L211)

[Lean source](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=215#L130)

### L222 Filling.submoduleIndex_gIdele_smul

Suppose integral modules $N_0\subseteq M_0$ have $[M_0:N_0]\ge1$. Since $g$ is integral, $gN_0\subseteq gM_0\subseteq M_0$ and $gN_0\subseteq N_0\subseteq M_0$. Multiplication by $g$ is invertible on adeles, so $[gM_0:gN_0]=[M_0:N_0]$. Compute $[M_0:gN_0]$ along both chains and cancel the nonzero factor $[M_0:N_0]$ to get $[M_0:gM_0]=[N_0:gN_0]$. [Lean source · Compare the two chains of relative indices](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=226#L221)

## Sum of pair weights

### L232 Filling.sum_pairWeight_le

Fix level $j$ and write $m=\min(j,o)$. Group nonzero pair weights by left class $c$, common reduced Bessel label $t$, and common link projection $T\subset X_0$, with $i=\operatorname{codim}T$. In each group fix the first term $\gamma$ and vary the second $\gamma'$ in the same residue class. The common weight factor is $M_i^{-1}\mathrm{latticeDisc}(c,T)^{-(k+1)}$. The terms contribute inverse $k$th powers of the following two indices

$$
n_1=[\widehat{\mathcal O}^{\,m}:g\widehat{\mathcal O}^{\,m}]\,
\mathrm{frameValueIndex}(c,K_\gamma,1,T),
\qquad n_2=\mathrm{saturationIndex}(K_{\gamma'}).
$$

[Proof · Factors in the pair weight](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l380-fillingtermweight) · [Lean source · Reindex the nonnegative sum by codimension, label, and common link](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=242#L230)

For the first term let $A$ be the full isotropic row lattice, $A_j$ its first $m$ rows, and $V_T$ the frame-value lattice from $T$. Since $g A\subseteq A$,

$$
[V_T:V_T\cap gA]=[V_T:V_T\cap A]\,[V_T\cap A:V_T\cap gA].
$$

The second factor divides $[A:gA]$. The leading row lattice has finite nonzero index in the full row lattice, so the scaling identity gives $[A:gA]=[A_j:gA_j]$. The lattice $A_j$ is generated by $m$ columns, making $[A_j:gA_j]$ divide $[\widehat{\mathcal O}^{\,m}:g\widehat{\mathcal O}^{\,m}]$. Thus the frame-value index at $g$ divides $n_1$ and the inverse-power sum bound of codimension $i$ applies to the first term. [Proof · The row and saturation indices are nonzero](/proof/notes?file=src%2FNew%2FFilling%2FLinkPairing.lean#l181-fillingone_le_xrowsindex_and_saturationindex) · [Lean source · Multiply or compare the three relative indices](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=250#L245)

Fix $\gamma$. Take $T_0\subseteq T$ orthogonal to the columns of $\gamma F$ in $X_0$, so $\operatorname{codim}T_0\le i+n$. Regard $t_0\in T_0$ as a vector with only $X_0$ coordinates in the full space. Since $\gamma^{-1}t_0$ is orthogonal to $F$, its middle component $t_1$ lies in $X_0$, giving $(t_0,t_1)\in\Lambda_\gamma$. Since $T$ comes from the common link projection, it also gives $(t_0,t_1')\in\Lambda_\gamma\cap\Lambda_{\gamma'}$ with $t_1'\in X_0$. Their difference $(0,t_1-t_1')$ lies in $\Lambda_\gamma$ and is isotropic. Positive definiteness of $X_0$ gives $t_1'=t_1$. Lift this pair for $\Lambda_{\gamma'}$ by choosing $t_0+x$ with $x\in X$ so that $(\gamma')^{-1}(t_0+x)$ differs from $\gamma^{-1}t_0$ by a vector in $X$. Thus

$$
(\gamma'\gamma^{-1}-1)t_0\in X+\gamma'X.
$$

[Lean source · Identify the second coordinate by positive definiteness and lift the common link](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=281#L251)

In the class lattice let $K,K'$ be the two positions of the common residue. Then $K'K^{-1}-1$ is divisible by $g$. For each column $p_0$ from $T_0$ in the class lattice, the vector $-g^{-1}(K'K^{-1}-1)p_0$ is integral and lies in the saturation of $(X+K'X)$ by the preceding relation. Applying $g(K'F)^*J_{\rm lat}$ gives $(K'F)^*J_{\rm lat}p_0$, since the other term is $(KF)^*J_{\rm lat}p_0=0$. Under this same map, the integral frame columns generating $X+K'X$ land in the isotropic row lattice scaled by $g$. Thus the image of the quotient of saturation by the frame-column lattice contains the relative quotient of frame values from $T_0$. Therefore $\mathrm{frameValueIndex}(c,K',g,T_0)\mid n_2$, and the inverse-power sum bound with codimension at most $i+n$ applies. [Proof · Compare relative indices under a lattice map](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l31-fillingsubmoduleindex_dvd_of_le) · [Lean source · Use the common reduction to construct integral columns in the saturation](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=292#L256)

The two inverse-power sums give at most $b^{2000n^6(2i+n+2)f}\le\tau^{i+1}$, using $2000n^6(2i+n+2)\le10^5n^9(i+1)$. The inverse discriminant sum over $T$ and $c$ is at most $\#\{c\}N^{-kf}\tau^{i+1}$. Multiply by the number $|\overline{\mathcal S}|$ of labels and divide by $M_i=|\overline{\mathcal S}|\#\{c\}N^{-kf}(2\tau^2)^i$. The weight sum for codimension $i$ is at most $2^{-i}\tau^2$. Sum over $i\ge0$ to get $2\tau^2$. [Lean source · Combine the inverse-power and discriminant sums in a geometric series](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=297#L293)

[Lean source](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=297#L232)

## The amplitude of a link block

### L304 Filling.enorm_amplitudeSum_le_classSize_top

Suppose each term in a stable set $T$ has $\mathfrak g(\gamma)\ne0$. It is at the top level and $Z(\gamma)$ is invertible. Fix $(c,s,c')$ and consider the mixed double coset $\mathcal U_c(g)\gamma\mathcal U_{c'}^0(g)$. If $u\gamma=\gamma v$ with $v$ fixing $F$, then $u$ fixes $\gamma F$. The first $o$ columns of $\gamma FZ(\gamma)^{-1}$ have identity matrix in the dual isotropic rows. A unipotent $u$ fixing them must be the identity, and hence so is $v$. Thus the left-right action on the mixed double coset is free. [A unipotent fixing columns of full rank in dual coordinates is the identity](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l174-eq_one_of_mem_besselu_of_fix) · [Lean source · Invertibility of the full frame block gives freeness](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=327#L307)

Choose a term $\rho$ in each mixed double coset, taking a retained near term whenever one exists. Replace the amplitude weight by $\omega_{c'}(\delta_\infty^{-1}y)$ supported on the selected representative $\delta=\rho$. In a fixed left coset of the right subgroup $\mathcal U_{c'}^0(g)$, freeness and the representative condition give a unique left-right pair carrying $\delta$ to $\rho$. The box partition $\omega_{c'}$ therefore has orbit sum one and permits reweighting. If a representative's cut integrand is nonzero, both endpoints lie in the truncation region, and the $\omega_{c'}$ support puts the right endpoint in the box. Move the left endpoint into the box by $\mathcal U_c(g)$ while keeping the right endpoint, producing a near term in the same mixed double coset. Its frame-fixing representative is still near. Hence the selection of $\rho$ gives a retained near term. [Proof · Reweight an amplitude when the orbit sum is one](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l119-hassum_amplitudesum_change_of_weight) · [Lean source · Normalize the box partition and discard orbits with no near term](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=363#L355)

For a retained near term $\gamma$, write $x=\prod_v|\Phi_v(\mathfrak g(\gamma))|$ and $a=\mathrm{classSize}(n,x)$. The frame matrix is integral and $\mathfrak g\ne0$, so $x\ge1$. The top-level mass bound gives $a\ge b^{-k^3f}$ and product of local open-cell masses at most $(\nu a/2)^2$. In each archimedean factor the open-cell lemma provides a compact domain $A_v$ and translates $t_v$ distributed by a probability measure, with an $L^2$ contraction for the translated full kernel. Take the product probability measure and use the test function $\omega_{c'}$, between zero and one. Since $t_v$ is in the group generated by the frame-fixing subgroup and $\mathcal H$, these translations preserve $\omega_{c'}$. The product of the local contraction estimates bounds the average squared norm of the full weighted amplitude over the compact domain. Choose translates satisfying the support requirements and giving norm at most $\nu a/2$ for the full amplitude on $\prod_v A_v$. [Proof · Top-level size and comparison with open-cell mass](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l72-fillingisnearle_classsize_and_cellmass_le) · [The full-kernel contraction on the open cell](/proof/notes?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean#l16-besselsystemopen_cell) · [Lean source · Choose simultaneous translates from the product-probability bound](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=354#L331)

For the cut amplitude substitute $y_v\mapsto\gamma_v t_v y_v$ with the chosen translates. On the support of the cut kernel with $\omega_{c'}\ne0$, the right frame is in the box and stays so after removing $t_v$. The Bessel size on the left is at most $b^{6n+2}\le b^{2n^2}$, so the open-cell support condition puts the integration point in $A_v$. Thus the cut integral is over $\prod_v A_v$. Replacing the cut kernel there by the full kernel with the same weight costs at most $\nu b^{-k^3f}/2\le\nu a/2$ by the kernel-difference bound. The triangle inequality bounds the cut amplitude by $\nu a$. Sum over the chosen terms and enlarge to all retained near terms. [Lean source · Restrict to the cut support and add the kernel error](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=358#L342)

[Lean source](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=363#L304)

### L368 Filling.enorm_amplitudeSum_le_classSize

Let the stable term set $T$ be at level $j$. If $s$ is incompatible, the amplitude sum vanishes by unipotent character cancellation. Take $s$ compatible. Partition $T$ according to whether

$$
\prod_v|\Phi_v(\mathfrak g(\gamma))|>N^f\mathrm{minorNorm}(j,\gamma)
$$

holds. Both sets are stable because the frame discriminant and the principal minor norms are invariant under the two unipotent actions. The first set has nonzero discriminant and can occur only at the top level $j=n$. The leading row range then contains every isotropic row, so both leading row indices are one. Thus $\mathrm{classGauge}$ equals the discriminant product on the left side, and the open-cell estimate applies. [Proof · Incompatible reduction characters give zero amplitude](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l192-amplitudesum_eq_zero_of_not_agrees) · [Lean source · Stability of the partition and top-level row indices](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=381#L365)

In the second set group absolute amplitudes by frame-fixing double cosets. A nonzero absolute amplitude gives nonzero Schur integrals, with support at a point putting both endpoints in the box. Nearness is invariant under the two frame-fixing unipotent actions, so the chosen representative is near. For each such coset, the reversed discriminant inequality gives the thin-class estimate, bounding its total amplitude by $\nu\,\mathrm{classSize}(j,\mathrm{classGauge})$. Absolute convergence allows the triangle inequality over these groups. Adding the first set yields the sum over retained near terms. Apply it with $T$ the terms of one link for the individual link bound. [Proof · Absolute-amplitude estimate on a thin double coset](/proof/notes?file=src%2FNew%2FFilling%2FThinClasses.lean#l131-fillingtsum_amplitudeabs_class_le) · [Lean source · Obtain nearness from a nonzero Schur integral and sum over double cosets](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=394#L379)

[Lean source](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=394#L368)
