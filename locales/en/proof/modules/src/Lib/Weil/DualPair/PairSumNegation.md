# The finite-place Weil action, direct sums, and conjugation

Let $\Theta_V$ be the theta functional on $V$ normalized using the standard signature space, and let $\omega_{a,b}(g,h)$ be the paired Weil action on $\operatorname{Hom}(S,T)$. The elements $g,h$ act on source and target respectively, with matrix action $x\mapsto hxg^{-1}$ and scalar character $a(\det h)b(\det g)^{-1}$. [Mathematical proof · The paired Weil action](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l162-pairweil_apply)

### L28 detOn_star

Write $\det_A(g)$ for the idèle given by the local determinants of $g$ at $A$ and $1$ elsewhere. The finite standard form is the identity, so $g^{-1}=g^*$. At place $w$, determinants give $\det g_w=\overline{(\det g_{\bar w})^{-1}}$. Apply this for $w$ in $\bar A$. At the other places both sides have value $1$. Thus $\det_{\bar A}(g)=\overline{\det_A(g)}^{-1}$. [Lean source · Finite components and determinants at each place](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=29#L28)

### L31 onHom_snd_inv_mulVec

The Kronecker matrix of the inverse paired action is $h_f^{-1}\otimes g_f^{\mathsf T}$. The vectorization identity sends $x=\operatorname{vec}(X)$ to $\operatorname{vec}(h_f^{-1}Xg_f)$. [Lemma · Vectorization for Kronecker matrices](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l91-kronecker_mulvec_eq_mattovec) · [Lean source · The inverse finite action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=32#L31)

### L34 G.onHom_atPlace

Local evaluation preserves products and matrix inverses and commutes with transpose and Kronecker products. Thus at $w$ the paired matrix is $h_w\otimes(g_w^{-1})^{\mathsf T}$. [Lean source · The local paired matrix](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=35#L34)

### L37 G.onHom_mem_supportedOn

If $g_f,h_f$ are identities outside $A\cup\bar A$, the two Kronecker factors are identities there. Thus the Hom action is supported on the same set. [Mathematical proof · The local paired matrix](#l34-gonhom_atplace) · [Lean source · Checking support place by place](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=38#L37)

### L40 G.onHom_atPlace_mem

If $g_w,h_w$ preserve the standard integral lattices, they and their inverses have integral entries. The Kronecker matrix $h_w\otimes(g_w^{-1})^{\mathsf T}$ and its inverse then also have integral entries and preserve the standard Hom lattice. [Lean source · Local integrality of the Kronecker matrix and its inverse](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=41#L40)

### L45 scalarFin

For the finite adelic scalar $\nu$ of norm one, multiplying the adjoint of $\nu I_n$ by itself gives $\bar\nu\nu I_n=I_n$. The scalar matrix construction is multiplicative, giving a homomorphism from the finite norm-one group to the rank $n$ finite unitary group. [Lean source · The finite scalar homomorphism](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=46#L43)

### L48 commute_scalarFin

Since the coefficient ring is commutative, for every finite matrix $g$ one has $(\nu I)g=\nu g=g(\nu I)$. [Lean source · Centrality of scalar matrices](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=49#L48)

### L51 G.det_of_supportedOn

Assume $A\cap\bar A=\varnothing$ and that $g$ is supported on $A\cup\bar A$. Splitting $\det g$ into the two sets gives $\det_A(g)\det_{\bar A}(g)$, since the other local determinants are $1$. By the conjugate-place relation this equals $\det_A(g)/\overline{\det_A(g)}$, viewed as a norm-one adelic scalar. [Mathematical proof · Determinants at conjugate places](#l28-deton_star) · [Lean source · Splitting the finite determinant over disjoint sets](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=54#L51)

### L56 G.mat_scalarFin

The adelic element $(1,\operatorname{scalarFin}(\nu))$ is $I$ at infinity and $\nu I$ at finite places. Together these give $(1,\nu)\,I$. [Lean source · Combining infinite and finite matrices](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=57#L56)

### L59 G.onHom_scalarFin

With source and target actions $\nu I$ and $\nu'I$, the finite matrix $X$ is sent to $(\nu'I)X(\nu I)^{-1}=(\nu'/\nu)X$. The identity action at infinity leaves the full paired action as multiplication by the finite scalar $\nu'/\nu$. [Lean source · Substituting scalars into the Hom action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=60#L59)

### L72 finMultiplier_onHom_left

For source action alone the finite Hom matrix is $I_{\dim T}\otimes(g_f^{-1})^{\mathsf T}$, a direct sum of $\dim T$ identical blocks. The finite multiplier is a homomorphism given by finite determinants. By the transpose formula, transposition preserves each block's multiplier. Multiplying over the blocks gives $\Delta_f((g,1)_{\mathrm{Hom}})=\Delta_f(g_f^{-1})^{\dim T}$. [Definition of the finite multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l169-finmultiplier) · [Lean source · Transpose and block diagonal products](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=75#L70)

### L77 pairWeil_eq_smul_of_projOn_eq

Assume $P^A f=f$ and that $g,h$ are integral finite unitary elements supported on $A\cup\bar A$. The paired matrix satisfies the same support and integrality conditions, so the underlying Weil action on $f$ is the identity. The paired action leaves the scalar $a(\det h)b(\det g)^{-1}$. [Lemma · The integral subgroup acts trivially on projection-fixed data](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l205-space%CF%89_of_mem_kf) · [Lean source · Extracting the paired character](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=79#L77)

### L81 projOn_pairWeil

If the paired matrix preserves the integral lattice at each place in $A$, the underlying Weil operator commutes with $P^A$. Linearity of the projection also makes it commute with the scalar character. Hence $P^A f=f$ implies $P^A\omega_{a,b}(g,h)f=\omega_{a,b}(g,h)f$. [Lean source · Commuting the projection with the paired action](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=82#L81)

### L89 pairWeil_name_on

Suppose $A\cap\bar A=\varnothing$, take a Schwartz–Bruhat function $\Psi$ at $A$, and let $g,h$ be finite unitary elements supported on $A\cup\bar A$. Set $m=\dim S$ and $r=\dim T$, and $d_g=\det_A(g)$ and $d_h=\det_A(h)$. The Hom determinant at $A$ is $D=d_h^m/d_g^r$. The naming formula for the underlying Weil action changes $\Psi$ to $X\mapsto\Psi(h^{-1}Xg)$ and gives scalar $\overline{\chi_{\mathbb A}(D)}=\upsilon(D)^{-1}|D|_{\mathbb A}^{-1/2}$. Multiply by the paired character and use $\det h=d_h/\bar d_h$ and its counterpart for $g$ to obtain

$$
\omega_{a,b}(g,h)(\Psi\otimes f)=
\frac{\chi_{a,m}(d_h)}{\chi_{b,r}(d_g)}
\frac{|d_g|_{\mathbb A}^{r/2}}{|d_h|_{\mathbb A}^{m/2}}\,
\Psi(h^{-1}\,\cdot\, g)\otimes f,\qquad
\chi_{a,m}(d)=a(d/\bar d)\upsilon(d)^{-m}.
$$

[Lemma · The underlying Weil action on local data](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l194-spaceω_name_on) · [Lean source · Substituting the Hom determinant and global characters](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=96#L86)

### L101 pairWeil_name_of_mem

Suppose the finite components of $g,h$ are integral. The general naming formula pulls the lattice indicator back by the finite Hom matrix and pulls $\Psi$ back by its inverse. The indicator is preserved by the integral group and supplies projection $P^A$. Use $\omega P^A=P^A\omega$ and the fact that applying the projection after naming leaves the data unchanged. This gives

$$
\omega_{a,b}(g,h)(\Psi\otimes f)
=\Psi(h_f^{-1}\,\cdot\,g_f)\otimes\omega_{a,b}(g,h)f .
$$

[The general naming formula](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l180-spaceomega_name) · [Lean source · Removing the projection when the integral lattice is preserved](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=104#L98)

### L115 Std.exists_theta_omega_map

Let the coordinate change $D$ have isometric scalar involution $\sigma$. It maps the data semilinearly to the original Weil model and transforms Heisenberg translation parameters by $\phi^{-1}$. Applying $\omega(g)$ gives parameter $g\phi^{-1}x$. By hypothesis if $x$ is rational for $V_1$ then this parameter is rational for $V$. Therefore

$$
f\longmapsto \sigma\!\left(\Theta_V\big(\omega(g)D(f)\big)\right)
$$

is complex-linear and invariant under rational translations from $V_1$. The map $D$ preserves the vacuum and $\omega(g)$ preserves the inner product of the data, so the vacuum normalization is preserved. The pullback then satisfies the theta functional conditions for $V_1$. Uniqueness gives a unit-modulus scalar $c$ such that $\Theta_{V_1}(f)=c\,\sigma(\Theta_V(\omega(g)D(f)))$. [Pullback of a theta functional](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l83-spaceisthetafunctionalcomp) · [Lean source · Rational translations, the vacuum, and the unit-modulus constant](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=122#L112)

### L129 Space.exists_mapsTo_ratVectors

Let $V,W$ have the same signatures. Apply Landherr's change of frame to $(W,V)$ to obtain rational invertible $a$ and $g$ with $x_V=a^{-1}x_Wg$. Thus $g(x_V^{-1}y)=x_W^{-1}ay$ for every rational $y$, and the right side is rational in the standard coordinates of $W$. [Landherr's change-of-frame formula](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l91-spaceexists_eq_move) · [Lean source · Substituting a rational vector in the frame identity](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=131#L127)

### L136 Space.theta_vacElem_eq_prod_lineTheta

Let $g$ map the standard signature space's rational vectors into those of $V$. Let $k$ be the reverse adelic unitary element chosen for $\Theta_V$. Thus $gk$ maps the rational vectors of $V$ back into those of $V$. Its values on the standard basis show that $gk$ has rational coefficients in the rational coordinates. It is invertible and form-preserving, hence in the rational unitary group of $V$. Thus $\Theta_V\omega(g)=\Theta_V\omega(k^{-1})$. The right side is the theta functional normalized on the standard signature space by definition of $\Theta_V$. Apply it to $\varrho(x)\mathrm{vac}$ and use that normalization to obtain

$$
\Theta_V\bigl(\omega(g)\varrho(x)\mathrm{vac}\bigr)
=\prod_i\theta_{s_i}(x_i).
$$

[The vacuum product on the standard space](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l66-exists_isthetafunctional_signedspace) · [Lean source · Rationality of the matrix and left invariance](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=142#L133)

### L144 Space.vacElem_apply_eq_prod_lineTheta

If $V$ and its standard signature space have the same rational coordinate map, the rational vector sets coincide. Use $g=1$ in the preceding result, then use $\mathrm{vac}(x)=\Theta_V(\varrho(x)\mathrm{vac})$ defining evaluation of the data. This gives the coordinatewise product. [Mathematical proof · The product for a vacuum translate](#l136-spacetheta_vacelem_eq_prod_linetheta) · [Lean source · Taking the identity unitary element](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=146#L144)

### L151 Space.theta_boxProd

Suppose the sign-compatible bijection $e$ splits the coordinates into two groups and the adelic frame of $V$ under $e$ is $x_{V_1}\oplus x_{V_2}$. The claim is $\Theta_V(f_1\boxtimes f_2)=\Theta_{V_1}(f_1)\Theta_{V_2}(f_2)$. By the criterion for equality of continuous linear maps on vacuum translates, in each variable take data of the form $\omega(g_i)\varrho(y_i)\mathrm{vac}$ with $g_i$ sending standard rational vectors into those of $V_i$. The box product combines the two Weil actions, translations, and vacua separately. The block diagonal frame ensures $g_1\oplus g_2$ sends standard rational vectors into those of $V$. Each side is then the product of the corresponding one-dimensional theta values over the two coordinate sets. [Equality of continuous linear maps on vacuum coordinates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l227-spaceext_of_vacelem) · [Lean source · Matching the lattice and direct-sum actions by blocks](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=158#L148)

### L172 Space.mem_ratVectors_hom

In standard Hom coordinates write $x$ as a matrix $X$. Returning to rational coordinates uses the frame $x_T\otimes(x_S^{-1})^{\mathsf T}$, sending $X$ to $x_T X x_S^{-1}$. Thus $x$ is rational in Hom exactly when each entry of this matrix comes from $E$. [Lean source · The Hom frame and its rational vectors](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=174#L171)

### L182 homSigns_sum_target

Use $e$ to split the row indices of Hom into two blocks. The sign at $(i,j)$ is the target row sign times the source column sign. Substituting the equality of $s(e(i))$ with the corresponding block sign gives $\operatorname{homSigns}(s',s_1)$ and $\operatorname{homSigns}(s',s_2)$ on the two blocks. [Lean source · Comparing signs in the target row blocks](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=184#L181)

### L187 homSigns_sum_source

A direct sum of sources splits the column indices into two blocks. For a fixed target row, use $s_1$ on the left columns and $s_2$ on the right columns. The sign function is the concatenation of the two Hom sign functions. [Lean source · Comparing signs in the source column blocks](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=188#L186)

### L190 normNegOne_inv

The chosen finite integral adelic unit $\eta$ satisfies $\eta\bar\eta=-1$, hence $\eta^{-1}=-\bar\eta$. [Lean source · Inverse of the chosen unit](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=190#L190)

### L194 negSource

Negating the source form reverses the standard Hom signs at infinity. The coordinate map from the negated space to the original multiplies by $\eta^{-1}$ at finite places and keeps the infinite coordinates. At finite places this multiplies the standard form by $-1$ since $\eta^{-1}\overline{\eta^{-1}}=-1$, and the unit preserves the integral lattice. The infinite sign reversal also reverses the pairing. Thus the map conjugates the Heisenberg character while preserving the lattice and Gaussian conditions for the vacuum. This is the standard coordinate change with complex conjugation as scalar involution. [Lean source · Negating the form, preserving the lattice, and conjugating the Heisenberg character](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=198#L192)

### L200 weilMultiplier_neg

For the same adelic matrix, changing the signature from $t$ to $-t$ exchanges the rows contributing conjugate and unconjugated factors at infinity. The infinite product formula for $\upsilon$ makes their ratio the determinant factor for $\upsilon$. At finite places the matrix stays the same, and the relation of $\upsilon$ to the conjugate finite multiplier gives the same adelic factor. Thus for $g$ the negation of $g_1$,

$$
\overline{\Delta(g_1)}=\upsilon_{U(1)}(\det g_1)\Delta(g).
$$

[Lean source · Comparing the multipliers at infinite and finite places](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=203#L200)

### L206 G.det_neg

Negating a unitary form changes its signs and keeps the underlying matrices, so the determinant is unchanged. [Lean source · The determinant after negating the form](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=206#L205)

### L210 pairWeil_negSource

Let $D$ be the conjugate-semilinear coordinate change above. It multiplies coordinates by a scalar and commutes with the Hom matrix operation. Comparing $D$ with the underlying Weil action using the multiplier negation formula gives extra factor $\upsilon_{U(1)}(\det(h\otimes(g^{-1})^{\mathsf T}))$, or $\upsilon_{U(1)}(\det h)^m\upsilon_{U(1)}(\det g)^{-r}$, where $m=\dim S$ and $r=\dim T$. Under $D$ the paired characters become their conjugates, equal to their inverses since they have unit modulus. Combining gives

$$
D\bigl(\omega_{a,b}(g,h)f\bigr)=
\omega_{a^{-1}\upsilon_{U(1)}^m,\,b^{-1}\upsilon_{U(1)}^r}(g^-,h)D(f).
$$

[Mathematical proof · The Weil multiplier under negation](#l200-weilmultiplier_neg) · [Lean source · Substituting the Hom determinant and combining characters](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=213#L208)

### L219 exists_theta_negSource

Negating the source scales its frame by a finite unit of norm $-1$. In $x_T X x_S^{-1}$ the finite scalar in $D$ cancels that change of source frame. Thus the coordinate change for $D$ sends rational vectors in the negated space into rational vectors in the original. In the theta pullback formula take $g=1$ and let $\sigma$ be conjugation. Adjust the unit-modulus constant to get $\Theta_{S^-,T}(cD(f))=\overline{\Theta_{S,T}(f)}$ with the same $c$ for every $f$. [Mathematical proof · The rational matrix criterion](#l172-spacemem_ratvectors_hom) · [Mathematical proof · The semilinear pullback](#l115-stdexists_theta_omega_map) · [Lean source · Substituting the frames and scalar](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=221#L217)

### L226 theta_boxProd_target

Suppose the target frame is $x_{V_1}\oplus x_{V_2}$ under $e$. Split $\operatorname{Hom}(T,V)$ by rows. Its frame $x_V\otimes(x_T^{-1})^{\mathsf T}$ becomes the direct sum of the two Hom frames under the same partition, and the sign functions split by rows. Apply the theta box product formula to obtain $\Theta_{T,V}(f\boxtimes f')=\Theta_{T,V_1}(f)\Theta_{T,V_2}(f')$. [Mathematical proof · The theta box product on a direct sum](#l151-spacetheta_boxprod) · [Lean source · Splitting the target frame](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=228#L223)

### L232 theta_boxProd_source

For the source $V_1\oplus V_2$, the inverse-transpose source frame is the direct sum of the two inverse-transpose frames. The column partition of Hom gives the required frames and signs for the theta box product. Thus $\Theta_{V_1\oplus V_2,T}(f\boxtimes f')=\Theta_{V_1,T}(f)\Theta_{V_2,T}(f')$. [Mathematical proof · The theta box product on a direct sum](#l151-spacetheta_boxprod) · [Lean source · Splitting the source frame](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=233#L230)

### L238 pairWeil_boxProd_source

With source action $g_1\oplus g_2$, the box product formula makes the underlying Weil action operate on the two sets of columns separately. Since $\det(g_1\oplus g_2)=\det g_1\det g_2$, the overall character is

$$
(bb')(\det h)\,a(\det(g_1\oplus g_2))^{-1}
=\bigl[b(\det h)a(\det g_1)^{-1}\bigr]
\bigl[b'(\det h)a(\det g_2)^{-1}\bigr].
$$

By bilinearity of the box product, absorb the two factors into the corresponding column-block actions. [Lean source · Splitting the source-side paired Weil character](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=241#L235)

### L246 pairWeil_boxProd_target

Suppose $g$ is $g_1\oplus g_2$ in the target decomposition given by $e$. The underlying Weil action operates separately on the two sets of rows. The block determinant identity gives $\det g=\det g_1\det g_2$, so the overall character $a(\det g)(bb')(\det h)^{-1}$ is the product of row-block characters $a(\det g_1)b(\det h)^{-1}$ and $a(\det g_2)b'(\det h)^{-1}$. Bilinearity of the box product gives the identity. [Lean source · Splitting the target-side paired Weil character](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=250#L243)
