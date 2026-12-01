# Lie algebra actions, the compact Casimir, and the highest-weight inequality

Let $N$ be the number of indices and $\varepsilon_a\in\{1,-1\}$ the signature of the unitary group. Write $E_{ab}$ for the complex matrix units and for their action on the module. Set $l=2\lambda$, choose positive roots by $l_a>l_b$, and select compact roots by $\varepsilon_a=\varepsilon_b$. Write $\Omega$ and $\Omega_K$ for the Casimir operators from all matrix units and from the compact blocks, respectively. [Definition of the Casimir sum](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l242-glmodulecasimir)

### L20 IsUnitaryCasimirGe

Require $E_{ab}^*=\varepsilon_a\varepsilon_b E_{ba}$ and the real quadratic form bound $\operatorname{Re}\langle y,\Omega y\rangle\ge c_l\|y\|^2$ with $c_l=\|\lambda\|^2-\|\rho\|^2$. The adjoint relation is an algebraic identity on the given inner product space. [Lean source · The adjoint formula and the Casimir quadratic form bound](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=21#L18)

### L25 HCParam.casimirKValue

For weight $\nu$ define $c_K(\nu)=\sum_a\nu_a(\nu_a+2\rho_{c,a})$. Expanding the square gives $\|\nu+\rho_c\|^2-\|\rho_c\|^2$, where $2\rho_c$ is the sum of the positive compact roots. [Lean source · The compact Casimir value](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=25#L23)

### L33 GlModule.adTwist

For $g\in\operatorname{GL}_N(\mathbb C)$, the twisted action of $X$ is $\rho(gXg^{-1})$. Conjugation preserves products and differences, so sends a commutator to the commutator of the conjugates. Composing with the linear map $\rho$ still defines a Lie algebra module. [Lean source · Conjugating before applying the action](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=34#L31)

### L38 GlModule.word

For a list $w=((a_1,b_1),\ldots,(a_m,b_m))$ of index pairs set $E_w=E_{a_1b_1}\cdots E_{a_mb_m}$, composing the linear operators in the listed order. The empty list gives the identity action. [Lean source · Composing the matrix unit actions along a list](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=38#L36)

### L44 GlModule.filtration

Define $F_0$ as the intersection of subspaces containing $x$ and stable under each same-sign $E_{ab}$. Recursively take $F_{s+1}=F_s+\sum_{a,b}E_{ab}F_s$, allowing one additional matrix unit at each step. [Lean source · The intersection at level zero and the sums at successor levels](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=45#L42)

### L51 GlModule.map_single_mul_single

The product $E_{ab}E_{cd}$ has a nonzero entry only when the middle indices satisfy $b=c$. Thus it is $\delta_{bc}E_{ad}$. Applying $\rho$ to both sides gives the corresponding identity for the action of this single matrix product. [Lean source · Multiplication and comparison of the middle indices](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=52#L51)

### L54 GlModule.apply_eq_sum

The matrix unit expansion is $X=\sum_{a,b}X_{ab}E_{ab}$. By complex linearity of the action, $\rho(X)=\sum_{a,b}X_{ab}\rho(E_{ab})$. [Lean source · Moving the matrix unit expansion through the linear map](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=55#L54)

### L57 GlModule.apply_apply_eq_swap_add_bracket

The Lie module axiom gives $[\rho(X),\rho(Y)]=\rho(XY-YX)$. Rearrange and apply to $x$ to get $\rho(X)\rho(Y)x=\rho(Y)\rho(X)x+\rho(XY-YX)x$. [Lean source · Using bracket preservation to exchange the two actions](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=58#L57)

### L60 GlModule.commute_E_sum_E_mul_mul_E

Suppose $\varepsilon_a=\varepsilon_b$ and $E_{ab}$ commutes with $D$. Take the commutator of $\sum_{c,d}f(\varepsilon_c,\varepsilon_d)E_{cd}DE_{dc}$ with $E_{ab}$. The middle factor $D$ gives zero, and the two ends use

$$
[E_{ab},E_{cd}]=\delta_{bc}E_{ad}-\delta_{ad}E_{cb}.
$$

The terms at $c=b$ and $c=a$ cancel, as do those at $d=a$ and $d=b$. Here $f(\varepsilon_a,\varepsilon_d)=f(\varepsilon_b,\varepsilon_d)$, and the same argument applies to the second coordinate. [Lean source · Expanding the commutator and cancelling paired indices](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=63#L60)

### L65 GlModule.commute_E_casimirK

Take $D=1$ and let $f$ indicate equal signs. The preceding sum is $\Omega_K$. Hence every compact matrix unit commutes with $\Omega_K$. [Cancellation in the commutator at both ends](#l60-glmodulecommute_e_sum_e_mul_mul_e) · [Lean source · Taking the indicator of equal signs](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=66#L65)

### L68 GlModule.casimirK_one_adTwist

With all signs $1$, the coefficient of $E_{ij}E_{k\ell}$ in the twisted Casimir is

$$
\sum_{a,b}g_{ia}(g^{-1})_{bj}g_{kb}(g^{-1})_{a\ell}
=\delta_{i\ell}\delta_{kj}.
$$

The sum is therefore $\sum_{i,j}E_{ij}E_{ji}$. The displayed products of matrix units are compositions of their actions. The coefficient contraction uses $gg^{-1}=1$ for the original matrices. [Lean source · Contracting coefficients of conjugation](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=71#L68)

### L73 GlModule.filtration_mono

The first term of the next layer is $F_s$, so $F_s\subseteq F_{s+1}$. Iteration gives monotonicity of the filtration. [Lean source · Monotonicity from consecutive inclusions](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L73)

### L75 GlModule.self_mem_filtration

Every intersected subspace defining $F_0$ contains $x$. By monotonicity, $x$ belongs to every layer. [Lean source · Inclusion of the initial vector in every layer](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L75)

### L79 GlModule.E_mem_filtration_succ

If $y\in F_s$, then $E_{ab}y$ lies in the summand $E_{ab}F_s$ and hence in $F_{s+1}$. [Lean source · Including the image of the specified matrix unit](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=80#L79)

### L82 GlModule.E_mem_filtration

A same-sign $E_{ab}$ preserves $F_0$ by stability of every subspace in the intersection. Assume it preserves $F_s$. For a generator $E_{cd}y$ with $y\in F_s$, commuting the actions gives $E_{cd}E_{ab}y+[E_{ab},E_{cd}]y$. The first term is in $E_{cd}F_s$, and the matrix units in the commutator also send the vector into $F_{s+1}$. Thus $E_{ab}$ preserves every generating term in the next layer. [Lean source · Induction on the layer using commutation of matrix units](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=85#L82)

### L89 GlModule.casimirK_eq_smul_of_mem_filtration

If $\Omega_Kx=cx$, the eigenspace $\ker(\Omega_K-c)$ contains $x$. Every compact matrix unit commutes with $\Omega_K$ and preserves the eigenspace. Minimality of $F_0$ puts all of $F_0$ inside it. [Commutation with the compact Casimir](#l65-glmodulecommute_e_casimirk) · [Lean source · Using the eigenspace in the defining intersection](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=91#L89)

### L95 GlModule.generatedBy

With all signs $1$, the zeroth layer is stable under every matrix unit. Every $\rho(X)$ is a linear combination of these actions and preserves the layer. Restrict the action to this smallest stable space to obtain the Lie module generated by $x$. [Lean source · Checking stability and restricting the action](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=96#L93)

### L98 GlModule.casimirK_generatedBy

If $\Omega x=cx$, apply the zeroth-layer eigenspace result with all signs $1$ to get $\Omega y=cy$ for each $y$ in the generated space. Each matrix unit acts by restriction there, so the Casimir is the restriction of the original operator and equals $c$ times the identity. [The zeroth-layer eigenspace](#l89-glmodulecasimirk_eq_smul_of_mem_filtration) · [Lean source · Comparing the action after inclusion of the subspace](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=99#L98)

### L110 abs_twoRho_le

The value $2\rho_r(a)$ is the difference of two counts for $r$ on either side of $a$ in the order. Both counts lie in $[0,N]$, so the absolute difference is at most $N$. [Lean source · Bounding counts by the size of the finite index set](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L110)

### L112 twoRho_neg

Replacing $l$ by $-l$ exchanges the two strict comparisons, so the difference for relation $r$ changes sign. [Lean source · Reversing the strict comparisons](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L112)

### L114 card_lt_add_card_gt_add_one

If $l$ is injective, partition the indices into $l_j<l_i$, $l_j>l_i$, and $\{i\}$. The parts are disjoint and exhaustive, so the first two cardinalities plus $1$ equal $N$. [Lean source · Taking the disjoint union and adjoining $i$](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=116#L114)

### L120 two_mul_paramAddRho

The full root count difference has the parity of $N-1$. The gap condition makes $l_i$ have the parity of $N-1$ too, so $l_i+2\rho_i$ is even. The integer division defining $\mu_i=\operatorname{paramAddRho}(l)_i$ therefore gives the exact equality $2\mu_i=l_i+2\rho_i$. [Lean source · Removing integer division by parity](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=121#L118)

### L123 two_mul_lowestKType

Set $u_i=2\rho_{c,i}$ and $v_i=2\rho_{n,i}$. The positive roots split into compact and noncompact roots, so $2\rho_i=u_i+v_i$. From $\Lambda_i=\mu_i-u_i$ and $2\mu_i=l_i+u_i+v_i$ obtain $2\Lambda_i=l_i+v_i-u_i$. [Lean source · Splitting the root counts by matching and opposite signs](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=126#L123)

### L130 abs_lowestKType_le

Suppose $|l_i|\le L$ for every coordinate. By $2\Lambda_i=l_i+v_i-u_i$ and $|u_i|,|v_i|\le N$, we have $2|\Lambda_i|\le L+2N$ and hence $|\Lambda_i|\le L+N$. [Bounding the root counts](#l110-abs_tworho_le) · [Lean source · Bounding each coordinate of the lowest weight](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=131#L128)

### L133 HCParam.HasGap.mono

If $h'\le h$, the old gap bound $|l_a-l_b|\ge 2h$ on each opposite-sign pair implies $|l_a-l_b|\ge 2h'$. Injectivity and parity are inherited, giving the gap condition at $h'$. [Lean source · Decreasing the gap threshold](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L133)

### L137 HCParam.HasGap.signs_one

Use all signs $1$ for the compact form. The coordinates remain distinct and satisfy the parity condition, and there are no opposite-sign pairs. [Lean source · The gap condition for the compact form](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=137#L135)

### L139 HCParam.HasGap.neg

Negation preserves distinct coordinates, congruences modulo $2$, and absolute differences. Hence $-l$ satisfies the same gap condition. [Lean source · Preserving the conditions under negation](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L139)

### L141 lowestKType_neg

Replacing $l$ by $-l$ negates every term on the right of $2\Lambda_i=l_i+v_i-u_i$. Multiplication by $2$ is injective on integers, so the lowest weight changes sign. [Reversing the root counts](#l112-tworho_neg) · [Lean source · Comparing twice the lowest weights](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L141)

### L150 HCParam.IsKHighest.of_E_eq_smul

For same-sign $(a,b)$ with $l_b\le l_a$, assume $E_{ab}x$ is $\nu_ax$ when $a=b$ and zero when $a\ne b$. The case $a=b$ gives the weight equation, and $l_b<l_a$ says all compact raising operators kill $x$. These are the $K$-highest-weight conditions. [Lean source · Specializing to the diagonal and to strict comparison](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=151#L150)

### L153 GlModule.casimir_eq_diag_add_twoRho_add

Let $l$ have distinct coordinates and $r$ be symmetric. Pair the off-diagonal terms of $\Omega_r$ by $\{(a,b),(b,a)\}$, taking $l_a<l_b$. By $[E_{ba},E_{ab}]=E_{bb}-E_{aa}$ the contribution of the pair becomes $2E_{ab}E_{ba}+E_{bb}-E_{aa}$. Restoring the diagonal terms gives

$$
\Omega_r=2\!\!\sum_{\substack{r(a,b)\\l_a<l_b}}\! E_{ab}E_{ba}
+\sum_{r(a,a)} E_{aa}^2 +\sum_a 2\rho_r(a)E_{aa}.
$$

The root coefficient of $E_{aa}$ is the number of lower coordinates selected by $r$ minus the number of higher ones. [Lean source · Pairing the terms by swapping indices](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=158#L153)

### L163 HCParam.IsKHighest.casimirK_eq_smul

Apply the decomposition to the same-sign relation. If $x$ has $K$-highest weight $\nu$, then for $l_a<l_b$ the right-hand raising operator $E_{ba}$ kills $x$. Evaluate the remaining terms using $E_{aa}x=\nu_ax$, giving $\Omega_Kx=c_K(\nu)x$. [The commutator pairing identity](#l153-glmodulecasimir_eq_diag_add_tworho_add) · [Lean source · Applying the weight and raising-operator conditions](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=165#L163)

### L169 IsUnitaryCasimirGe.inner_casimir

Use $E_{ab}^*=\varepsilon_a\varepsilon_bE_{ba}$ to move the first matrix unit across the inner product. Term by term this gives

$$
\langle x,\Omega_r x\rangle
=\sum_{r(a,b)}\varepsilon_a\varepsilon_b\,\|E_{ba}x\|^2.
$$

Thus the compact terms are nonnegative and the noncompact terms are nonpositive. [Lean source · Using the adjoints to obtain squared norms](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=170#L169)

### L174 HCParam.IsKHighest.casimir_bound

Assume the gap condition and unitary quadratic form bound, and let $x\ne0$ be a $K$-highest vector of weight $z=\Lambda+\nu$. Split $\Omega$ into compact and noncompact terms and use commutator pairing in the noncompact terms in order $-l$. The noncompact squared norms have negative sign, and the root sum changes from $v=2\rho_n$ to $-v$. Combine this with the compact Casimir value on a highest vector and divide by $\|x\|^2$ to obtain

$$
\frac14\sum_a\big(l_a^2-(u_a+v_a)^2\big)
\ \le\ \sum_a z_a(z_a+u_a-v_a),
\qquad u=2\rho_c.
$$

Expand the right side by $2\Lambda=l+v-u$, obtaining $\big(l_a^2-(v_a-u_a)^2\big)/4+\nu_a(\nu_a+l_a)$ in each coordinate. On rearranging the inequality one can drop the nonnegative contribution of $(v_a-u_a)^2$ from the lower bound. The bound $|u_a+v_a|\le N$ follows from the full root count. Estimate each coordinate by the coarser constant $N^2$ to get $\sum_a\big(N^2+\nu_a(\nu_a+l_a)\big)\ge0$, or $\|\nu\|^2+2\langle\nu,\lambda\rangle\ge-N^3$. [The compact Casimir value](#l163-hcparamiskhighestcasimirk_eq_smul) · [Lean source · Comparing the Casimir quadratic forms](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=181#L174) · [Lean source · Twice the lowest weight and the square-term estimate](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=185#L182)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=185#L174)
