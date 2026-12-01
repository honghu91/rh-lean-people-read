# Siegel sets, summation of zero terms, and the Hecke maximum principle

Let $S$ contain $p$ hyperbolic planes with fixed complete splitting $P=(l,k)$. Write $u(b)$ for the unipotent element fixing $k$ and $a_x=\operatorname{levi}(D_x,1)$ for the Levi element with $D_x=\operatorname{diag}(2_\infty^{x_i})$, where $2_\infty$ has component $1$ at all finite places. Put $m=\dim T$ and let $d$ be the number of archimedean places. [Proof · Zero terms and normalized torus scaling](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l118-normalisedtorus)

The Siegel set construction uses adelic reduced bases and a finite set of Gram data. A Hermitian matrix counting bound then controls the sum of the zero terms. [Proof · Compactness for reduced bases](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l54-exists_iscompact_profilebases) · [Proof · Finitely many Gram data](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l66-exists_finite_gram) · [Proof · Counting Hermitian matrices](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l48-encard_hermitian_le)

### L19 eq_zero_of_le_tsum_zeroTerm

Let $p>0$ and $m=2p+k_0$ with $k_0>0$. Let $\ell$ be a continuous linear functional invariant under $U(T)$. Assume the zero terms are absolutely summable for each vector and that for each $f$ the function

$$
V_f(g)=|\ell(\omega(g,1)f)|
-\sum_L|\operatorname{ev}_L(\omega(g,1)v)|
$$

is bounded above, where $v$ is the vacuum. We show $\ell=0$. [Lean source · The invariance, summability, and boundedness hypotheses](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=24#L16)

**Choosing the Hecke operator.** Density of integrated vectors reduces the proof to vectors whose real datum is a polynomial vector and whose finite datum is a finite Heisenberg translate of the vacuum. For such an $f$, choose a split place $w$ with finite displacement integral at $w,\bar w$. The local vacuum projection sends $f$ to $f$. Both splitting characters are unramified at $w$. Let $q$ be the residue field cardinality at $w$. The map from $f$ to $g\mapsto\ell(\omega(g,1)f)$ intertwines right translations and carries the trivial action of $U(T)$. Apply Hecke transfer to it at parameter $-1$. The base change of the character $\upsilon_{U(1)}^p$ on the $S$ side is $\upsilon^{2p}$, making the corresponding $\chi_S$ trivial. Put

$$
\lambda=\frac{\prod_{j=0}^{m-1}(1+q^j)}
{\prod_{j=0}^{k_0-1}(1+q^{p+j})}.
$$

Then $\lambda\,\ell(\omega(g,1)f)$ equals the finite sum $\sum_U a_U\ell(\omega(g r_U,1)f)$ over residue-field subspaces $U\subseteq k_w^{2p}$. Here $r_U$ is an inverse coset representative on the source side. If $j=\dim U$, the transfer parameter and the $q$-binomial coefficient give $|a_U|=q^{(k_0/2)j+\binom j2}$ with phase $\upsilon(\varpi_w)^{mj}$. [Lemma · Density of integrated vectors](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l182-spaceext_integrated) · [Proof · Hecke transfer](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l86-hecke_transfer_of_equivariant) · [Lean source · Choosing the split place and deriving the operator identity](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=36#L25)

**The phases agree in the finite sum for vacuum zero terms.** The same identity applies to $\operatorname{ev}_L$ and the vacuum because $\operatorname{ev}_L$ is invariant under $U(T)$. The local action replaces the vacuum at $w$ by a pullback of the integral lattice indicator along a coset representative, times a determinant factor. The phase of this factor cancels that of $a_U$. The local slice at zero is an integral of a nonnegative indicator, hence nonnegative real. The data at the other places and the global factor agree for every $U$. Thus for fixed $g,L$, all terms $a_U\operatorname{ev}_L(\omega(g r_U,1)v)$ are nonnegative real multiples of the same complex number. The modulus of their sum equals the sum of their moduli. Use the triangle inequality for $\ell$, the equality for each vacuum zero term, and absolute summability over $L$ to obtain

$$
\lambda V_f(g)\le\sum_U |a_U|\,V_f(g r_U).
$$

[Lemma · Local Weil action at a split place](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l89-pairweil_name_on) · [Lemma · The slice in adapted coordinates](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l504-spacesplittingisadaptedomega_name_of_ismixedlaw) · [Lean source · Phase cancellation and nonnegative integration](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=70#L57) · [Lean source · Taking moduli and subtracting](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=45#L37)

**The strict inequality.** The $q$-binomial theorem gives $\sum_U|a_U|=\prod_{j=0}^{2p-1}(1+q^{j+k_0/2})$. Cancel the middle $k_0$ factors of the numerator of $\lambda$. Pair the remaining factors by $j=0,\ldots,p-1$. The difference between the corresponding pairs in the two products is

$$
(1+q^j)(1+q^{j+p+k_0})
-(1+q^{j+k_0/2})(1+q^{j+p+k_0/2})
=q^j(q^{k_0/2}-1)(q^{p+k_0/2}-1)>0 .
$$

Each pair is positive and there is at least one pair, giving $\lambda>\sum_U|a_U|$. By the maximum principle $V_f\le0$. Any complex multiple of the same generating vector still satisfies the local vacuum condition, so the same bound applies. At $g=1$ let the modulus of the scalar grow without bound. The fixed vacuum sum stays finite, so $\ell(f)=0$. Density and continuity give $\ell=0$. [Proof · The $q$-binomial theorem](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l38-q_binomial_submodule) · [Proof · The maximum principle](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l16-maximum_principle) · [Lean source · Comparing the paired factors and applying the maximum principle](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=56#L37)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=70#L19)

### L81 radicalElt_eq_conj_levi

The Levi element acts by $a$ on the $k$ frame and by $a^{-*}$ on its dual frame. The block of $u(b)$ from $l$ to $k$ is determined by $b+b^*$. Conjugating changes that block to $a(b+b^*)a^*$, so the unipotent parameter becomes $a b a^*$. [Lemma · Levi conjugation of the unipotent coordinates](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l227-spacesplittinglevi_conj_radicalelt) · [Lean source · Specializing to a complete splitting](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=82#L81)

### L86 exists_compact_parabolic_normal_form

Take $g\in U(S)(\mathbb A_E)$ and a rational isometry $\gamma$. Apply the Iwasawa decomposition to $\gamma^{-1}g$ to write it as $u(z)\operatorname{levi}(a,1)\kappa_0^{-1}$ with $\kappa_0$ in the standard compact group. The compactness lemma for adelic bases gives a rational basis change $Y$ and integer exponents $x$ for which $B=a^{-1}YD_x^{-1}$ belongs to a fixed compact set. Hence $D_xY^{-1}a=B^{-1}$. First left multiply by the rational Levi element $\operatorname{levi}(Y^{-1},1)$, conjugating $z$ to $Y^{-1}zY^{-*}$. A compact cover modulo rational matrices gives a rational $r$ with $\nu=r+Y^{-1}zY^{-*}$ in a fixed compact set. Define $\delta^{-1}\gamma=u(r)\operatorname{levi}(Y^{-1},1)$, whose action on $k$ is by the rational matrix $Y^{-1}$. Then

$$
a_x u(\nu)^{-1}\delta^{-1}g
=\operatorname{levi}(B^{-1},1)\kappa_0^{-1}.
$$

The right side lies in a fixed compact set. Taking its product with the compact set for $\nu$ gives the required compact set. [Lemma · Uniformly compact adelic bases](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l54-exists_iscompact_profilebases) · [Lemma · Iwasawa decomposition](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l65-spacesplittingiwasawa) · [Lean source · Simultaneous reduction by rational Levi and unipotent elements](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=97#L86)

### L102 exists_siegel_set

We show every $g$ is $\delta a_t\kappa'$, with $\delta$ rational, $t_i\ge0$, and $\kappa'$ in a fixed compact set. Apply the finite Gram lemma to the moved adelic frame $Xg$ to get a rational basis $Y$ and $\Delta=\operatorname{diag}(d_i)$. Put $W=(Y^*J)^{-1}$ and $Z=W\Delta$. The pairings of the columns of $Y$ indexed by $d_i,d_j\ne1$ all vanish, including the diagonal pairings. The pair $(\Delta,Z^*JZ)$ ranges over a finite set and $(Xg)^{-1}Z$ belongs to a fixed compact set. [Lemma · Finitely many Gram data](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l66-exists_finite_gram) · [Lean source · The finite Gram data and the associated compact set](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=114#L104)

For each occurring datum, choose a rational $R$ with $\Delta R$ left invertible and $R^*(Z^*JZ)R=0$. To see existence, apply isometric extension to the columns of $Y$ with $d_i\ne1$ to find $\gamma$ with $\gamma k$ orthogonal to those columns. Since $W^{-1}=Y^*J$, the corresponding rows of $W^{-1}\gamma k$ are zero, so multiplication by $\Delta$ leaves it unchanged. Set $R_0=W^{-1}\gamma k$. Then $ZR_0=\gamma k$ and both conditions hold. For the chosen $R$, this matrix $R$ gives columns of $ZR$ forming a linearly independent totally isotropic frame. Witt extension writes it as $\eta k$. [Proof · Isometry placing the two frames orthogonally](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l92-exists_isometry_orthogonal) · [Lean source · Constructing witnesses for the finite data and extending the frame](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=123#L114)

Apply the preceding normal form to $(g,\eta)$. Write $\delta^{-1}g=u(\nu)a_{-x}\kappa$ with $\delta^{-1}\eta$ acting on $k$ by an invertible rational matrix $y$. Project $\kappa (Xg)^{-1}ZR$ to the $k$ coordinates, giving $D_x y$. The expression before projection stays in a fixed compact matrix set because $R$ ranges over finitely many choices and $(Xg)^{-1}Z,\kappa$ lie in compact sets. By discreteness of rational elements, choose a uniform threshold $c_i$ for each row. If $-x_i<c_i$, all rational entries in the row must be zero since their products by $2_\infty^{x_i}$ lie in the fixed compact set. This contradicts invertibility of $y$. Thus $t_i=-x_i-c_i\ge0$. Use the conjugation identity to move $a_t$ to the left, giving

$$
g=\delta a_t\left[u(D_t^{-1}\nu D_t^{-*})a_c\kappa\right].
$$

The matrices $D_t^{-1}$ lie in a fixed compact box. Therefore all the bracketed elements lie in a fixed compact set. [Proof · Compact parabolic normal form](#l86-exists_compact_parabolic_normal_form) · [Lemma · Uniform discreteness threshold for rational elements](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l16-exists_eq_zero_of_zpow_mul_mem) · [Lean source · Bounding the exponents using invertibility of $y$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=130#L124)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=130#L102)

### L135 exists_summable_zeroTerm_bound

Suppose $m>2p$. For each Lagrangian $L$, choose rational $\gamma$ taking the standard subspace $L_0$ to $L$. Apply the compact parabolic normal form to $(1,\gamma)$ to get $\delta$, $x$, $\nu$, and $\kappa$ with $\kappa=a_x u(-\nu)\delta^{-1}$ and $\delta^{-1}\gamma$ preserving $L_0$. Hence $\delta L_0=L$. In rational coordinates $\delta k=X\kappa^{-1}k_{\mathbb A}D_x$. Compactness for $\kappa$ puts the $j$th column of $\delta k$ divided by $2_\infty^{x_j}$ in a fixed compact set. If $x_j$ were below a uniform threshold $b_j$, rational discreteness would force the column to vanish, contrary to independence of the columns of $\delta k$. Thus $t_j=x_j-b_j\ge0$. [Lean source · Rational normal form and nonnegative exponents for each $L$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=148#L137) · [Lean source · Verification of $\delta L_0=L$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=167#L165)

Use the compact cover modulo rational matrices to find rational $r$ with $r+D_t\nu D_t^*$ in a fixed compact set. The conjugation formula gives

$$
q_L=u(r)a_t\delta^{-1}
=u(r+D_t\nu D_t^*)a_{-b}\kappa
$$

in a common compact set $K$. Replace the zero term along $L$ by that along $L_0$ after applying $\omega(\delta^{-1},1)$. Apply the bound on the compact set to $q_L$ and remove the scalar from $u(r)a_t$. The unipotent element acts trivially on $k$, and $a_t$ contributes the factor $2^{dm\sum_j t_j}$. Hence for any $x$

$$
\|\operatorname{ev}_L\circ A_x\|
\le R\,2^{-dm\sum_j t_j}.
$$

[Proof · Bounds for zero terms on a compact set](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l174-exists_zeroterm_normalisedtorus_le) · [Lean source · A common compact set by rational unipotent translation](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=164#L149) · [Lean source · Removing the parabolic scalar factor](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=184#L182)

It remains to count the $L$ with a given $t$. The element $u(r)$ depends only on the rational Hermitian matrix $s=r+r^*$. For fixed $t,s$, choose a single representative $\delta_0$ among the rational $\delta$ satisfying $u(r)a_t\delta^{-1}\in K$. Each remaining $\delta$ is determined by $\delta_0\delta^{-1}$. This is a rational element in $K^{-1}K$, so there are only finitely many possibilities, with a uniform bound. Since $r+D_t\nu D_t^*$ is in a fixed compact set and $D_t^{-1}$ is in a compact box, $D_t^{-1}sD_t^{-*}$ belongs to a fixed compact set. The Hermitian lattice-point bound gives at most a constant times $2^{d\sum_{ij}(t_i+t_j)}=2^{2dp\sum_i t_i}$ possible $s$. The number of $L$ with the same $t$ has the same bound up to a constant. Multiply by the decay of each term and sum over $t\in\mathbb N^p$ to get

$$
\sum_L R\,2^{-dm\sum_i t_i}
\le C\sum_{t\in\mathbb N^p}2^{-d(m-2p)\sum_i t_i}<\infty.
$$

The final sum is a product of finitely many convergent geometric series. This gives a summable majorant independent of $x$. [Lemma · Counting Hermitian lattice points](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l48-encard_hermitian_le) · [Lean source · Counting via the Hermitian parameter and the rational differences](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=173#L168) · [Lean source · Summing geometric series over the exponent vectors](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=181#L174)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=184#L135)
