# Zero terms along Lagrangian subspaces and bounds under dilation

For an integrable bound on theta, integrate a count of adelic lattice points. For a local bound on the zero term, use compactness and control of determinants. [Quotient integral of a lattice-point count](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l73-spacelintegral_encard_ne_top) · [Compactness from a determinant lower bound](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l28-iscompact_setof_le_ideleabs_det)

### L19 CompleteSplitting

Let $S$ be a Hermitian space. A complete splitting expresses $S$ as the direct sum $lE^p\oplus kE^p$ of two dual totally isotropic frames. In this case the orthogonal complement in the splitting has dimension zero. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=19#L17)

### L23 splitWeil

On the Weil data of $\operatorname{Hom}(S,T)$, use the action of the dual pair $U(S)\times U(T)$ with splitting characters $\upsilon^{\lfloor\dim(S)/2\rfloor}$ and the trivial character. If $S$ has $p$ hyperbolic planes and no residual summand, the first exponent is $p$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=23#L21)

### L27 Lagrangian

A subspace $L\subseteq S$ is Lagrangian if $L=L^\perp$, where orthogonality is for the Hermitian form $x^*J_Sy$. [Lean source · The pointwise orthogonality condition for $L=L^\perp$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=27#L25)

### L29 sourceTerm_zero

The mixed-model coefficient at parameter $x$ is obtained by a Heisenberg translation by $x$ followed by the zero-term operator. At $x=0$ the translation is the identity, giving the zero term for $\operatorname{Hom}(D_1,T)$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source#L29)

### L42 forall_colSpan_dot_eq_zero_iff

If $y$ is orthogonal to every column-space vector of $A$, test each column to obtain $A^*y=0$. Conversely, every column combination $Au$ satisfies $(Au)^*y=u^*(A^*y)=0$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=43#L41)

### L45 exists_decomp_of_orth

Write the frames of the splitting $D_1$ as $(l,k,\iota)$, with $\iota$ embedding the residual space. Their combined Gram matrix is invertible and the number of columns is $\dim S$, so the frames give a coordinate decomposition. If $k^*J_S y=0$, then the $l$-coordinate of $y$ is zero. Indeed, $k$ pairs with $l$ by the identity matrix, and $k$ is orthogonal to $k,\iota$. Thus $y=ka+\iota w$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=48#L45)

### L52 mixedValue

In the mixed model of the complete splitting $P$, take the mixed coefficient in $\operatorname{Hom}(S,T)$ along $P$ and then apply the theta functional for the rank-zero space. The resulting complex number is $f[x]$. Both operations are continuous and linear. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=52#L50)

### L55 CompleteSplitting.lagrangian

The column space of $k$ in a complete splitting $P$ equals its orthogonal complement. The columns are mutually orthogonal, giving the first inclusion. Conversely, decompose an orthogonal vector as $ka+\iota w$ by the preceding coordinate lemma. The residual space is zero, so $y=ka$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=56#L54)

### L59 Lagrangian.eq_of_le

If $L\subseteq L'$ and both are Lagrangian, taking orthogonal complements reverses the inclusion, giving $L'=L'^\perp\subseteq L^\perp=L$. Thus the subspaces are equal. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=60#L58)

### L64 Lagrangian.completeSplitting

Choose a basis of $L$ as the frame $k$. Its Gram matrix is zero by $L\subseteq L^\perp$. Apply the hyperbolic splitting lemma to construct the dual frame and an orthogonal residual space. A residual vector is orthogonal to $k$ and hence belongs to $L$ because $L^\perp=L$. It is also orthogonal to the dual frame, so its coordinates in the frame $k$ of $L$ vanish. The residual space is therefore zero, and the resulting complete splitting has $k$-column space $L$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=71#L62)

### L75 Lagrangian.zeroTerm

Choose a complete splitting with $k$-column space $L$ and take $f[0]$ in its mixed model. This defines the zero term $\operatorname{ev}_L(f)$. The following identity shows that every splitting with this $L$ gives the same functional. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=75#L73)

### L80 zeroTerm_lagrangian_eq_theta

The chosen complete splitting and the given one $P$ have $k$-frames with the same column space. This space is totally isotropic, so the two frames are orthogonal to each other. The residual embeddings in both splittings are zero. The change-of-frame identity for zero terms gives the same zero-term operator. Applying theta gives $\operatorname{ev}_{P.\mathrm{lagrangian}}(f)=\theta((P.\mathrm{homSource}(T)).\mathrm{zeroTerm}(f))$. [Change of frame for the zero term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l233-spacesplittingzeroterm_homsource_congr) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=82#L77)

### L86 isometrySplitting

For a rational isometry $\gamma$, take a splitting with no hyperbolic coordinates. The entire space $S$ is the residual space, embedded by $\gamma$. The isometry property gives the Gram identities for the splitting. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=86#L84)

### L88 zeroTerm_isometrySplitting

The additive quotient for the empty frame is a point. The zero term therefore just embeds the residual coordinates by $\gamma$. On $\operatorname{Hom}(S,T)$ this substitution is the Weil action of $(\gamma^{-1},1)$. Rational isometries contribute no extra character factor, giving the asserted action. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=90#L88)

### L92 exists_isometry_orthogonal

Suppose $A$ has a left inverse and $A^*J_S A=0$. Splitting off its hyperbolic frames bounds the column-space dimension by $p=\tfrac12\dim S$. Choose that many columns of the $k$-frame of the complete splitting. The selected columns and the columns of $A$ are independent with zero Gram matrices, so Witt extension gives an isometry $\gamma$ carrying the selected columns to those of $A$. Consequently the column space of $A$ lies in that of $\gamma k$, and the latter is totally isotropic. Hence $A^*J_S\gamma k=0$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=96#L92)

### L98 exists_lagrangian_equiv_containing

Fix the splitting $D_1=(l,k,\iota)$ with residual space $S_1$, and let $K$ be the column space of $k$. Send a Lagrangian $L_1$ of $S_1$ to $K+\iota L_1$. This is the $k$-column space of the complete splitting obtained by composing $D_1$ with the splitting for $L_1$. Conversely, suppose $L=L^\perp$ and $K\subseteq L$. Then $L\subset K^\perp=K\oplus\iota S_1$. Subtracting the $K$-component of each vector in $L$ gives $L=K+\iota(\iota^{-1}L)$. Taking orthogonality inside $S_1$, the identity $L=L^\perp$ makes $\iota^{-1}L$ equal to its own orthogonal complement. These constructions are mutually inverse.

To take the zero term along the composite splitting, first take it along $K$, then take the remaining zero term along $L_1$. Both sides end with the same theta functional, giving $\operatorname{ev}_{K+\iota L_1}(f)=\operatorname{ev}_{L_1}(\rho_{D_1}f)$. [Zero term of a composite splitting](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l237-spacesplittingzeroterm_homsource_comp) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=110#L98)

### L112 mixedValue_splitWeil

In the Levi formula for the mixed coordinates, set the Levi element on the $S$ side to the identity and keep $h$ on the $T$ side. The determinant factor is $1$ and the action on the zero-dimensional residual space is trivial. The parameter $x$ becomes $h^{-1}x$, so $(\omega(1,h)f)[x]=f[h^{-1}x]$. [Levi formula for the mixed coordinates](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=114#L112)

### L118 normalisedTorus

Let $d$ count the infinite places, set $m=\dim T$, and put $D_x=\operatorname{diag}(2_\infty^{x_i})$ for nonnegative integer exponents. Define the normalized operator by $A_x=2^{-dm\sum_i x_i}\omega(\operatorname{levi}(D_x,1),1)$. The scalar is the inverse of the Levi determinant factor. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=119#L116)

### L121 normalisedTorus_zero

At $x=0$, each power is $1$, so $D_x=1$, the Levi element is the identity, and the normalizing scalar is $1$. Thus $A_0=1$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=122#L121)

### L126 theta_normalisedTorus_le

Assume $m>2p$. The mixed-model summation bound gives a compact set $B$ and constant $M$ such that the sum of the absolute values of the mixed coefficients along an additive map is bounded by the number of points mapped into $B$ times $M\|f\|$. Expand theta and apply the Levi formula for the mixed coefficients to express $\theta(\omega(1,h)A_x f)$ as a sum over rational matrices $\xi$. The normalization cancels the determinant scale and absolute values remove unit-modulus factors. The coordinates are $h^{-1}\xi D_x$, writing $h^{-1}$ in the rational frame. If $h^{-1}\xi D_x\in B$, then $h^{-1}\xi\in B D_x^{-1}$. All inverses $D_x^{-1}$ lie in one compact box, so the sets $B D_x^{-1}$ lie in a fixed compact set $B'$.

Take $N(h)$ to be the number of rational matrices with $h^{-1}\xi\in B'$, times $M$ and the norm of the residual theta functional. The count is the sum of indicators of countably many closed sets and is measurable. The adelic counting bound makes its quotient integral finite under $2p<m$. This gives $|\theta(\omega(1,h)A_x f)|\le N(h)\|f\|$ with $N$ independent of $x,f$. [Summation bound for mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l583-spacesplittingexists_tsum_mixedterm_le) · [Quotient integral of a lattice-point count](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l73-spacelintegral_encard_ne_top) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=142#L124)

### L150 norm_zeroTerm_parabolic_mul

Suppose $g$ acts on the $k$-frame of $P$ by the matrix $a$. When the splitting is complete, the residual space is zero. The parabolic equivariance of the zero term leaves the determinant character and $|\det a|_{\mathbb A}^{m/2}$. The character has modulus $1$. Applying the formula to $\omega(g',1)f$ gives

$$
|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(gg',1)f)|
=|\det a|_{\mathbb A}^{m/2}
|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(g',1)f)|.
$$

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=156#L150)

### L158 norm_zeroTerm_vacElem_pos

In the complete splitting of $\operatorname{Hom}(S,T)$, choose an adapted frame $g_0$. The adapted-frame formula gives the value of its vacuum at zero as a nonzero constant times $\lvert e(0)\rvert^2$ and the zero-space vacuum, with $e(0)=1$. Apply Iwasawa decomposition to the given $g$ and to $g_0$, with compact factors $\kappa_g,\kappa_0$ such that $g\kappa_g$ preserves the standard frame space. The frame $g_0\kappa_0\kappa_g^{-1}$ is still adapted because the finite right factor lies in the standard compact group. Factor the original action using $g\kappa_g$ and this adapted vector. Parabolic equivariance multiplies its nonzero zero term by a nonzero determinant factor. Taking the modulus gives strict positivity. [Iwasawa decomposition](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l65-spacesplittingiwasawa) · [Mixed coefficients of the vacuum in an adapted frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=169#L158)

### L174 exists_zeroTerm_normalisedTorus_le

Set $D_x=\operatorname{diag}(2_\infty^{x_i})$ and let $k'$ be the frame of $P'$. Take nonnegative integer exponents and suppose $Zk'=1$, $g$ is in the compact set $K$, and $ZgkD_x=ZgkD_u$. Apply Iwasawa decomposition for $P'$ to $g\operatorname{levi}(D_x,1)$. Choose $\kappa$ in the standard maximal compact subgroup so that right multiplication by $\kappa$ makes the element act on $k'$ by $a$. Multiply on the left by $Z$ and use the Levi actions by $D_x^{-*},D_x$ on $l,k$, respectively, to obtain

$$
a=Zg lD_x^{-*}l^{\flat}\kappa k'
+ Zgk D_u k^{\flat}\kappa k',
$$

Here $l^\flat,k^\flat$ are the coordinate maps of $P$. Consider the block matrix

$$
B=\begin{pmatrix}
Zg lD_x^{-*}l^{\flat}\kappa k' & Zgk\\
-k^{\flat}\kappa k' & D_u^{-1}
\end{pmatrix}.
$$

The lower-right block is invertible, and its Schur complement is $a$. Thus $\det B=\det a/\det D_u$. The matrices $D_x^{-1},D_u^{-1}$ lie in a fixed compact box, and $g,\kappa$ also range over compact sets. Hence these $B$ lie in a compact family. The adelic absolute values of the invertible determinants in that family are bounded by the local coordinate bounds and integrality outside finitely many places. Thus $|\det a|_{\mathbb A}\le C|\det D_u|_{\mathbb A}$.

The Weil representation has uniformly bounded operator norm on the standard compact subgroup. Apply parabolic scaling and then the normalization factor of $A_x$ to obtain the bound

$$
|\operatorname{ev}_{P'.\mathrm{lagrangian}}(\omega(g,1)A_x f)|
\le R\|f\|\,2^{dm(\sum_i u_i-\sum_i x_i)} .
$$

[Determinant bounds for a compact matrix family](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l28-iscompact_setof_le_ideleabs_det "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=194#L171)
