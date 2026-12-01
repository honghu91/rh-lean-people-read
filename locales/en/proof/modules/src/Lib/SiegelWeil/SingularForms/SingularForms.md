# Central coefficients of singular automorphic forms and integrally invertible indices

This section makes a Fourier expansion along an extra isotropic line. Shears put general indices into block upper triangular form, after which the proof inducts on a denominator index of an integral lattice. Under the stated local invariance, vanishing at integrally invertible indices extends to the remaining specified points. [Mathematical proof · Central Fourier coefficients and their transformation law](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l48-spacesplittingcentrecoeff)

### L24 Adaptedness after exchanging the two frame blocks

The opposite splitting $D^{\rm symm}$ exchanges $k,l$ and keeps the residual embedding. Its adelic frame permutes the original columns, preserving column orthonormality at infinity and integrality at finite places. [Lean source · Transporting adaptedness to the opposite splitting by permuting columns](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=24#L24)

### L27 isIntMatrix_kAdelic_and_lCoord

Adaptedness gives integrality of every finite coefficient of $k_{\mathbb A}$. The finite part of the coordinate matrix $l^\flat=k_{\mathbb A}^*\varepsilon$ is $k_f^*$ because the finite standard form is the identity and finite integral adèles are closed under conjugation. Both matrices are therefore integral over the pullback of the finite integral adèles. [Lean source · Checking integrality using the finite standard form and conjugation](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=29#L26)

### L33 exists_isBaseAdapted_reindex

Given $e:\mathrm{Unit}\simeq p$, simultaneously reorder the two isotropic column blocks by $e$ and keep the residual columns. The reordered Gram identities give the hyperbolic form with the new indices, and the bijection preserves the rank. This constructs the line splitting. Its adelic frame is a column permutation of the old one, so it is adapted. [Lean source · Constructing the line splitting from the reordered Gram identities](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=36#L33)

### L41 exists_isBaseAdapted_stage

Given $e:n_1\sqcup q\simeq p$, use $e$ to put the $n_1$ hyperbolic pairs in the outer splitting and the $q$ pairs with the original residual columns in the intermediate space. The reordered Gram identities are those of $n_1$ hyperbolic planes summed with $\operatorname{hypSum}(q,V)$, giving the first splitting. The intermediate frame adds the standard frames of $q$ hyperbolic planes. The change to this frame uses a block diagonal matrix whose columns are orthonormal at infinity and integral at finite places, so adaptedness is preserved.

Compose with the second standard splitting to remove the intermediate $q$ hyperbolic planes. The composite isotropic columns first take the $n_1$ block and then the $q$ block mapped into the outer residual space, the original $k$ reindexed along $e$. The residual embedding is still $\iota$. [Lean source · Building the two stages from the grouped Gram identities](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=47#L38)

### L51 Composition of adapted splittings

For adapted $D,A$, start with the adelic frame for $D$ and insert the frame of $A$ in its residual block. The second factor of the matrix product is the identity on the hyperbolic block summed with the frame for $A$. Both factors preserve orthonormality of columns at infinity and finite integrality. Permute the columns into the required order. The composite is adapted. [Lean source · Multiplying by a block diagonal frame and reordering columns](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=53#L51)

### L69 Space.Splitting.symm_adelic

Exchanging rational $k,l$ exchanges the adelic frames and preserves the residual embedding. The coordinate extracting $l$ was $k^*\varepsilon$ and becomes the original $k^\flat$. Residual coordinates are unchanged, and a second exchange recovers the original splitting. [Lean source · Expanding the adelic blocks of the opposite splitting](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=70#L68)

### L73 Space.Splitting.comp_lCoord

The $k$-column blocks of the composite frame are $(k_A,\iota_A k_B)$. Take adjoints and multiply on the right by the outer standard form $\varepsilon$. The first row block is $l_A^\flat$. By $\iota_A^\flat=\varepsilon_0\iota_A^*\varepsilon$ and $l_B^\flat=k_B^*\varepsilon_0$ the second is $l_B^\flat\iota_A^\flat$. [Lean source · Reading the two dual coordinate blocks from the composite frame](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=74#L72)

### L78 Space.Splitting.borderedCentreCoeff

Compose the line splitting $A$ with $B$. In its center take the index

$$
R_\sigma=\begin{pmatrix}\sigma_0&\sigma_1\\0&T\end{pmatrix},
\qquad \sigma=(\sigma_0,\sigma_1).
$$

Define the bordered central coefficient to be $C_{R_\sigma}(f)$. [Lean source · Combining the first row with the fixed lower-right index](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=78#L76)

### L82 Space.Splitting.RadicalInvariant

Fix an adelic support idempotent $e$ and point $g$. For any first-row index $\sigma$ require that the bordered coefficients at $\nu g$ and $g$ agree for unitary elements $\nu$ with matrix $1+\bar e\,k_A c-e\,a$ and $c k_A=0$. This invariance removes shears and translations supported at the specified finite places. [Lean source · Invariance under the unitary deformations on the two supports](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=84#L80)

### L97 Space.Splitting.shearElt

Replace $A$ by its opposite and then compose with $B$. Take a central element for this composite with its only nonzero parameter block the upper-right row $x$. On the original composite frame it sends $k_A$ to $k_A-\iota_A k_B x^*$ and preserves the embedded frame of $B$. [Lean source · Realizing the shear as a central element of the opposite splitting](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=97#L95)

### L103 Space.Splitting.actsOnFrame_shearElt

Insert the single upper-right block of L97 into the central matrix formula. The first column of the opposite splitting is $l_A$, so the dual coordinate reads the original $k_A$-component. The hyperbolic pairings make the negative adjoint block send $k_A$ to $k_A-\iota_A k_B x^*$ and keep the remaining $B$ frame. Thus the action on $(k_A,\iota_Ak_B)$ has matrix $\left(\begin{smallmatrix}1&0\\-x^*&I\end{smallmatrix}\right)$. [Lean source · Computing the action of the shear on the two frame blocks](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=104#L103)

### L109 Space.Splitting.RadicalInvariant.borderedCentreCoeff_radicalElt_mul

Let $S$ be a nonempty set of finite places with $e=e_S$ and invariance L82 at $g$. If $C_{R_\sigma}(f)(g)\ne0$, first prove $\sigma=0$. Take central parameter $M=e[v,0]$ for the composite splitting, with only the first column $v$. The matrix of the central element is $1+k_{\mathrm{comp}}(M-M^*)l_{\mathrm{comp}}^\flat$. The $-M^*$ term has left factor $\bar e k_A$ and right factor annihilating $k_A$, so this is one of the transformations of L82. Invariance and the central translation formula give $\psi(\operatorname{tr}(R_\sigma M))=\psi(\sigma ev)$ equal to $1$. Adding rational columns to columns supported in $S$ also gives character $1$. These columns are dense by strong approximation. Continuity of the character and nondegeneracy of the trace pairing give $\sigma=0$. [Mathematical proof · Density of rational matrices plus specified finite components](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l41-denserange_rat_matrix_add) · [Lean source · Forcing the first row to vanish by the central character](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=116#L106)

Now consider $C_{R_0}(f)(n_A(c,z)g)$. The same strong approximation and continuity allow us to first take $c=x_{W_0}^{-1}Y+ey$ with $Y$ rational. Multiplication in the unipotent group puts the rational column part in a left rational factor, leaving $ey$ and adjusting the central parameter. The rational factor acts by a block upper triangular matrix with diagonal $1,I$ on the composite isotropic frame. Its conjugation preserves $R_0=\operatorname{diag}(0,T)$, so remove the rational column factor. Only the upper-left central block is needed to remove the remaining central parameter, and the character of $R_0$ on this block is $1$. Finally the matrix of $n_A(ey,0)$ is

$$
1+\bar e\, k_A\bigl[y^*\varepsilon_0
 (\iota_A^\flat-\tfrac12 e y\,l_A^\flat)\bigr]
-e\,\iota_A y\,l_A^\flat .
$$

The row matrix in parentheses kills $k_A$, so use L82 to remove this factor as well. For every $c,z$ the coefficient thus equals $C_{R_0}(f)(g)=C_{R_\sigma}(f)(g)$. [Mathematical proof · Index transformation under a rational change of frame](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l107-spacesplittingcentrecoeff_rat_mul) · [Lean source · Removing the rational column, central parameter, and locally supported factor](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=125#L116)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=125#L109)

### L130 Space.Splitting.radicalCentre_eq_comp

Suppose the adelic $k$-frame of $D$ equals $\iota_A k_B$, the second block of the composite frame. With $M$ in the lower-right block of the composite central parameter, only that segment of the $k$-frame and its dual coordinates contribute. They agree entrywise with those of $D$, so the resulting element is $z_D(M)$. [Lean source · Embedding the smaller center in the lower-right matrix block](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=131#L129)

### L133 Space.Splitting.isContPeriodic_centreCoeff

For fixed $X$, $M\mapsto C_T^D(f)(z_{A\circ B}(M)X)$ is continuous. Adding a rational matrix to $M$ introduces a rational central left factor. It fixes the isotropic frame of $D$. Its action matrix in the index transformation is $I$, so the coefficient remains unchanged and the function is rationally periodic. [Lean source · The rational central element acts trivially on the frame](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=134#L133)

### L139 Space.Splitting.centreCoeff_centreCoeff

If $R_{22}$ is the lower-right block of $R$, take the $R_{22}$-coefficient for $D$ and then the $R$-coefficient for the composite. This is a double probability average over $M,N$. L130 places the inner central parameter $N$ in the lower-right block of $M$. The characters combine to $\psi(\operatorname{tr}(R(M+\operatorname{diag}(0,N))))$ and the central actions combine in the same parameter. For each $N$ translate $M$ on its quotient, so the inner average equals the original $R$-coefficient. Averaging that constant over $N$ gives $C_R^{A\circ B}(C_{R_{22}}^D(f))=C_R^{A\circ B}(f)$. [Lean source · Combining the two central parameters in the double compact-quotient average](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=147#L136)

### L152 Space.Splitting.centreCoeff_eq_zero_of_shearElt

Let $T$ be invertible and assume every bordered coefficient $R_\sigma$ vanishes at every sheared point $s_x X$. Fourier-expand the rationally periodic function $M\mapsto C_T^D(f)(z_{A\circ B}(M)X)$. Translation by $N$ in the lower-right block acts on coefficient $R$ by $\psi(\operatorname{tr}((R_{22}-T)N))$ and preserves its value. A nonzero coefficient therefore requires the character to be trivial for all $N$, so $R_{22}=T$. L139 identifies that coefficient with $C_R^{A\circ B}(f)(X)$.

Set $x=-(T^{-1}R_{21})^*$ and take $c=\left(\begin{smallmatrix}1&0\\-x^*&I\end{smallmatrix}\right)$. Define the new first row $\sigma=(R_{11}+R_{12}x^*,\,R_{12}+xT)$. Block multiplication gives $c^*R_\sigma c=R$, using $-Tx^*=R_{21}$ for the lower-left block. Since $x$ is rational, $s_x$ is a rational unitary element, and L103 gives the frame action $c$. The index transformation gives $C_R(f)(X)=C_{R_\sigma}(f)(s_x X)=0$. Every Fourier coefficient vanishes, so the continuous periodic function vanishes by uniqueness of Fourier coefficients. Taking $M=0$ gives $C_T^D(f)(X)=0$. [Mathematical proof · Uniqueness for continuous periodic functions from their Fourier coefficients](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l85-isdualfamilyeq_zero_of_coeff) · [Lean source · Fixing the lower-right block and removing the lower-left block by a rational shear](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=162#L149)

### L181 closureIntegers

Let $e$ be the support idempotent of $S\cup\bar S$. Take the adèles $x$ for which $(ex)_f$ is integral at finite places. This is exactly integrality at the places of $S\cup\bar S$, and the ring operations preserve it. [Lean source · The adèle subring integral on the conjugation-stable set of places](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=182#L180)

### L186 closurePart

Keep the unitary element's finite components in $S\cup\bar S$ and use the identity everywhere else. The set is conjugation-stable. Restriction preserves unitarity and multiplication, giving an endomorphism of the adelic unitary group. [Lean source · Keeping the selected finite components and using the identity at infinity](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=186#L184)

### L192 idemAdele_cj_mul_self

The support idempotent is $0$ or $1$ at each place, so squaring gives $e^2=e$. [Lean source · Idempotence at each place](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=193#L192)

### L195 star_idemAdele_cj

Conjugation sends a support idempotent to that of the conjugate set. Since $S\cup\bar S$ is conjugation-stable, $\bar e=e$. [Lean source · Conjugation invariance of the closed set of places](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=196#L195)

### L199 Conjugation stability of the integral subring

If $(ex)_f$ is integral, closure of finite integral adèles under conjugation gives integrality of $(\overline{ex})_f$. By $\bar e=e$ the finite part of $e\bar x$ is integral, giving the instance. [Lean source · Transferring conjugation stability to the local integral subring](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=199#L198)

### L201 mat_closurePart

By L186 keep the matrix of $g$ on the support and the identity off it. Thus the matrix is $e\,g+(1-e)I$. [Lean source · The matrix after restricting to the selected places](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=203#L201)

### L209 invDifferentIdele

Set $\kappa=\operatorname{scaleIdele}$ and take $\delta=j\kappa\bar\kappa$. Since $j\ne0$ and $\kappa$ is an adelic unit, $\delta$ is an idèle. At finite places it is $j\alpha\bar\alpha$ from the normalization of the finite Heisenberg character. [Lean source · Assembling the idèle from the Weil scale](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=210#L207)

### L214 siegelBracket

For rational $T$ and adelic $\gamma$ take $\delta^{-1}\gamma^*T\gamma$ to test the integrality of the transformed index, reading $T$ through the rational embedding. [Lean source · The congruence normalized by $\delta$](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=214#L212)

### L216 star_invDifferentIdele_inv

The product $\kappa\bar\kappa$ is self-conjugate, and conjugation sends $j$ to $-j$, hence $\bar\delta=-\delta$. Inverting the scalar gives $\overline{\delta^{-1}}=-\delta^{-1}$. [Lean source · Conjugation and inversion of the scalar](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=217#L216)

### L222 closurePart_radicalElt

Multiply $c,z$ by $e$ in the formula for the unipotent matrix. Each linear term acquires $e$, and by $\bar e=e$ and $e^2=e$ each quadratic term also acquires just one factor $e$. This keeps the unipotent components on the support and uses the identity off it. [Lean source · Factoring the common support idempotent out of the unipotent matrix](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=223#L222)

### L227 closurePart_radicalCentre

The central matrix involves $M-M^*$. Restriction to the support replaces $M$ by $eM$ since $(eM)^*=eM^*$. Thus restricting the central element is the same as restricting its parameter first. [Lean source · Moving support restriction to the central parameter](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=228#L227)

### L233 centreCoeff_mul_radicalCentre

Let $X$ and $g$ agree at $S\cup\bar S$, with the frame action of $g$ on $D$ given by $c$. Central conjugation on these places gives

$$
X\,\operatorname{closurePart}(z_D(M))=z_D(ecMc^*)X .
$$

Off the support the right factor on the left side and the left factor on the right side are identities, so the equation holds on the full adelic group. Apply the left central translation formula and cyclically rewrite $\operatorname{tr}(T ecMc^*)$ as $\operatorname{tr}(eM c^*Tc)$. By $\psi_0(t)=\psi_f(\delta_f t)$ the right-translation character is $\psi_0((e\operatorname{tr}(M\delta^{-1}c^*Tc))_f)$. [Mathematical proof · The character of left central translation](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l103-spacesplittingcentrecoeff_radicalcentre_mul) · [Lean source · Using the supported frame action and converting to the finite character](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=240#L232)

### L248 freitag

Let $T$ be invertible, the frame of $D$ equal $\iota_Ak_B$, and $A,B$ adapted. Set $e=e_{S\cup\bar S}$ and let $\mathcal O_S$ be the integral subring of L181. Suppose $f$ is continuous, left invariant under the rational unitary group, and right invariant under the integral unitary group at $S$. Let $U$ be nonempty with support disjoint from $e$. For each appropriate extra line splitting assume L82 at points where the frame's components off the support are fixed as stated. The base case gives zero $T$-coefficient at a point whose action on the $D$-frame is $\gamma$ on the support and the identity off it, with $C=\delta^{-1}\gamma^*T\gamma$ primitive over $\mathcal O_S$. The desired vanishing is the $T$-coefficient at every point supported on $S\cup\bar S$. [Lean source · The base vanishing hypothesis and the target points](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=255#L242)

**Induction assertion.** Write $O(X,g)$ to mean that $X$ and $g$ agree on $e$ and $X$ fixes the $D$-frame on $1-e$. Use block Iwasawa decomposition for $A\circ B$ to choose an integral compact right factor $\kappa$ such that $g\kappa$ acts upper triangularly on the frame, with lower-right block $\gamma$. For integral $C=\delta^{-1}\gamma^*T\gamma$ let $D(C)$ be the index of the sublattice of integral $v$ such that $e\,\det(C)^{-1}v$ is integral. For integral $C$ the sublattice is $\det(C)\widehat{\mathcal O}_E$ on the support and the full integral lattice off it. Use strong induction on an index bound $n$ to prove that every bordered coefficient vanishes under $O(X,g)$, requiring $D(C)<n$ when $C$ is integral. Applying the resulting assertion to every shear in L152 proves vanishing at the original point supported on $e$. Each shear fixes the $D$-frame and admits an index bound. [Definition of the denominator index](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l94-denomindex) · [Lean source · The relation between points and the strong induction assertion](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=268#L256)

**Reduction to a Levi element and integrality of $C$.** Suppose a bordered coefficient is nonzero. Since $g\kappa$ fixes the line of $A$, write it as a unipotent element times a Levi element $u$. This $u$ acts by $\gamma$ on the $D$-frame and by $\operatorname{diag}(t,\gamma)$ and $\operatorname{diag}(t^{-*},\gamma)$ on the frames of $A\circ B$ and $A^{\rm symm}\circ B$. Use L109 to remove the first row and unipotent action, and right invariance under the finite integral group to absorb the restriction of $\kappa$. This makes the original nonzero value the $R_0=\operatorname{diag}(0,T)$-coefficient at a point satisfying $O(X',u)$. For each integral central matrix parameter $M$ supported in a single entry, the restricted right translation is integral because the adapted frame and its dual are integral. By L233 nonvanishing forces $\psi_0((e\operatorname{tr}(M\delta^{-1}\operatorname{diag}(t,\gamma)^*R_0\operatorname{diag}(t,\gamma)))_f)=1$. Let $M$ vary through integral finite adèles in one lower-right entry. Self-duality of the integral lattice for the character makes the corresponding entry of $C$ integral on $S\cup\bar S$. Varying the entry gives integrality of $C$. [Lean source · Moving to the Levi factor and testing each index entry for integrality](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=294#L269)

**The lower triangular block in the induction step.** For any adapted extra line, suppose the reference frame action is $\left(\begin{smallmatrix}\tau&0\\ z&\gamma\end{smallmatrix}\right)$ and a bordered coefficient at the associated comparison point is nonzero. Then $\gamma^{-1}z$ must be integral. To see this, let $b$ be the upper triangular Iwasawa action with lower-right block $\gamma'$. The quotient of the two actions comes from the inverse integral compact factor on the adapted frame, so is integral on $\mathcal O_S$. Its lower-right and lower-left blocks are $r=(\gamma')^{-1}\gamma$ and $(\gamma')^{-1}z=r\gamma^{-1}z$. If $\gamma^{-1}z$ is not integral, $r$ cannot have an integral inverse. Now $C=r^*C'r$ with $C'=\delta^{-1}(\gamma')^*T\gamma'$. If $C'$ is integral then $\det C=\overline{\det r}\det r\,\det C'$, and $\det r$ fails to be a unit somewhere on the support. The denominator index for $C$ is strictly larger than the one for $C'$, so induction applies to $C'$. If $C'$ is not integral the index restriction is vacuous. In either case the coefficient vanishes, a contradiction. [Lean source · Comparing the lower-right blocks and obtaining a strictly smaller index](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=310#L295)

**Integrality of $C^{-1}$.** Take a row $d$ of $C^{-1}$ and let $h_d$ be the restriction of the shear $s_d$ to $e$. Consider $f(\,\cdot\,h_d)-f$. In the opposite line splitting $A^{\rm symm}$, $h_d$ is the upper-right central parameter of the composite. To apply L152 to this difference, examine the bordered coefficients after the opposite shear $s_x^{\rm symm}$. The reference Levi action becomes lower triangular with lower-left block $z=-x^*t^{-*}$ and lower-right block still $\gamma$. If the coefficient is nonzero, the preceding step gives integrality of $\gamma^{-1}z$. By L233 the finite character for the right central parameter $h_d$ evaluates $d C(\gamma^{-1}z)$. Since $dC$ is a standard basis row, this is integral on the support and the character is $1$. Thus the translated coefficient equals the original. If the original coefficient is zero, the same translation formula makes the translated one zero. L152 therefore gives zero $T$-coefficient for the difference on the $D$ side at all points satisfying $O(Y,u)$.

L139 transfers vanishing on the $D$ side to the $R_0$-coefficient of the original composite. In the central average restrict to the dense set of rational matrices plus matrices supported in $U$. Periodicity L133 removes the rational term. Since $U$ is disjoint from $e$, the remaining central element fixes the $D$-frame and preserves $O(Y,u)$. Thus the $R_0$-coefficient of the difference is zero. The original $R_0$-coefficient remains nonzero after right multiplication by $h_d$. The reference point $u s_d$ has lower-left block $-\gamma d^*$ on the original composite frame. The nonzero-support condition of the preceding step makes $-d^*$ integral, hence $d$ integral. Varying over rows of $C^{-1}$ proves integrality of $C^{-1}$. [Lean source · Comparing coefficients by central averaging and proving each inverse row integral](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=326#L311)

**Applying the base vanishing condition.** Both $C$ and $C^{-1}$ are integral, so $C$ is primitive over $\mathcal O_S$. For a point satisfying $O(Y,u)$, $Y$ acts on the $D$-frame by $\gamma$ on the support and the identity off it. The base case therefore makes its $T$-coefficient on the $D$ side zero. By the same dense set and double central average, the $R_0$-coefficient at $X'$ is zero, contradicting the chosen nonzero coefficient. This completes the strong induction. L152 returns to the original $T$-coefficient. [Lean source · Using the base case for a primitive index to finish the induction](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=284#L262) · [Lean source · The integral inverse supplies the witness of primitivity](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=318#L311)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=326#L248)
