# Identity neighbourhoods and the Tate–Sen argument

### L25 exists_norm_normalizedTrace_le

Write $T$ for the normalized trace $\overline{\mathbb Q}_p\to\mathbb Q_p$. Choose $C>0$ bounding the norms of the traces of the finitely many $p$th roots of unity. Suppose $\eta^{p^{n+1}}=1$ and $\eta^p\ne1$. For each $0\le i<p^n$, the unit $1+pi$ modulo $p^{n+1}$ is realized by the cyclotomic character of some inertia element. Thus $\eta^{1+pi}$ is conjugate to $\eta$ and has trace $T\eta$. Summing these conjugates gives the geometric sum $\eta\sum_i(\eta^p)^i=0$, so $p^nT\eta=0$ and hence $T\eta=0$. Thus $C$ bounds the trace norms of all roots of unity of $p$-power order. [Realizing cyclotomic character values in inertia](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean#l25-exists_inertia_cyclotomicgp_eq)

Suppose $z$ is fixed by the kernel of the cyclotomic character $\chi$. There is some primitive $p^{n+1}$th root $\zeta$ such that every Galois element fixing $\zeta$ fixes $z$. Otherwise the closed set $\{g:g(z)\ne z\}$ would contain elements fixing the roots of unity at every level. The closed-set lemma for the cyclotomic tower would give an element of this set with $\chi(g)=1$, a contradiction. Galois correspondence puts $z\in\mathbb Q_p(\zeta-1)$. Set $\pi=\zeta-1$ and $e=\varphi(p^{n+1})$. The monic polynomial $\Phi_{p^{n+1}}(X+1)$ vanishes at $\pi$. Thus $z=\sum_{i<e}a_i\pi^i$ with $a_i\in\mathbb Q_p$. The norm formula for a primitive root gives $0<\|\pi\|<1$ and $\|\pi\|^e=p^{-1}$. Each nonzero term has norm $\|\pi\|^{e v_p(a_i)+i}$. The exponents are distinct modulo $e$, so the ultrametric inequality makes the largest term norm equal to $\|z\|$. If all terms are zero, the desired bound holds. [Closed sets in the cyclotomic tower](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean#l14-exists_cyclotomicgp_eq_of_isclosed) · [Norm of a primitive root of unity minus one](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l22-norm_zeta_sub_one_pow)

The binomial expansion writes $\pi^i$ as an integer linear combination of powers $\zeta^j$. The earlier bound for roots of unity and the ultrametric inequality give $\|T(\pi^i)\|\le C$. Since $i<e$, we have $\|\pi\|^i\ge p^{-1}$, so $\|T(a_i\pi^i)\|\le Cp\|a_i\pi^i\|\le Cp\|z\|$. The ultrametric inequality again gives the bound with constant $Cp$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=51#L25)

### L57 tate_eq_zero_of_chi_twist

Set $d=v-u\ne0$. Near the identity the given equality reads $g(x)=\chi(g)^d x$. The nonarchimedean Galois group has an open subgroup $U$ on which this holds. Twist the action to $y\mapsto\chi(g)^{-d}g(y)$. It is still semilinear over $\overline{\mathbb Q}_p$, and $U$ fixes $x$. By the fixed-field correspondence for open subgroups and the spanning lemma for invariant vectors, $x$ is in the $\overline{\mathbb Q}_p$-span of vectors fixed by the entire group. It suffices to show that those vectors vanish. [Spanning by invariant vectors of a semilinear action](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l22-mem_span_fixed)

Let $y$ be fixed under the twisted action and suppose $y\ne0$. Then $y^{-1}$ is fixed by $H=\ker\chi$. Let $C$ be the constant in the normalized trace bound. First prove $1\le C\|1-yw\|$ for each algebraic element $w$ fixed by $H$. Choose an element with cyclotomic character value $p+1$. The stabilizer of $w$ is open and of finite index, so some positive power $\gamma$ of the element fixes $w$. The unit $p+1$ has infinite order in $\mathbb Z_p^\times$, so $b=\chi(\gamma)^d\ne1$. Put $z=yw/(b-1)$. Since $b$ is a scalar in $\mathbb Q_p$, the element $z$ is fixed by $H$ and satisfies $\gamma(z)-z=yw$. For each algebraic element $t$ fixed by $H$, the element $1-(\gamma(t)-t)$ is also fixed by $H$ because $H$ is normal. Linearity and Galois invariance make its normalized trace $1$, giving $1\le C\|1-(\gamma(t)-t)\|$. [Bound for the norm of the normalized trace](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l25-exists_norm_normalizedtrace_le)

By Ax's approximation theorem, algebraic elements fixed by $H$ are dense in the $H$-fixed part of $\mathbb C_p$. Continuity of the Galois action and of the norm extends the last inequality to this fixed part. Substitute $t=z$ to get $1\le C\|1-yw\|$. The same density and continuity extend this inequality from algebraic $w$ to $w=y^{-1}$, contradicting $1\le0$. [Ax's approximation theorem for fixed elements](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l40-ax_exists_near_fixed) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=75#L57)

### L84 le_of_echelon

Let $W,W'$ be submodules of the same free module with coordinates given by an isomorphism $b$. Suppose that if a nonzero $v\in W$ satisfies $v_k y=y_k v$ for all $y\in W$ supported within its support and all $k$, then there is a $u\in W\cap W'$ supported within the support of $v$ with a coordinate equal to $1$. Write $w_i=(bw)_i$ and induct by strict inclusion of finite supports. Prove simultaneously that every $w$ in $W$ lies in $W'$ and every nonzero $w$ has such a witness $u$. If some $y\in W$ supported within the support of $w$ and some $k$ satisfy $w_k y\ne y_k w$, then $w_k\ne0$, since otherwise $y_k$ would vanish as well. The nonzero vector $y_k w-w_k y$ belongs to $W$ and has strictly smaller support because its $k$th coordinate vanishes. The witness from induction works for $w$. If no such pair $y,k$ exists, the hypothesis supplies a witness directly.

If $w=0$, then $w\in W'$. If $w$ is nonzero, take a witness $u$ with a coordinate $u_k=1$. Since $u$ is supported within the support of $w$, we have $w_k\ne0$. Eliminate that coordinate to get $w-w_ku\in W$ with strictly smaller support, so it lies in $W'$ by induction. Adding back $w_ku\in W'$ proves the inclusion. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=91#L84)

### L96 le_of_hodgeTate_stable

Apply the support-elimination lemma to $W$. Given a nonzero $v\in W$ satisfying its cross-multiplication condition, choose a nonzero coordinate $v_k$ of maximal norm. Put $w=v_k^{-1}v\in W$. Then $w_k=1$ and every coordinate has norm at most one. Eventually along $\mathcal F$ the twisted vector $\widetilde w_i=\chi(g)^{u_i}g(w_i)$ is in $W$, supported within the support of $v$. The cross-multiplication identity at the $k$th coordinate reads $v_k\widetilde w_i=\widetilde w_k v_i$. Cancel $v_k$ and use $w_k=1$ to obtain $\chi(g)^{u_i}g(w_i)=\chi(g)^{u_k}w_i$. Since $\mathcal N(1)\le\mathcal F$, this equality also holds near the identity. If the weights differ, Tate's vanishing theorem for unequal twists gives $w_i=0$. If the weights agree, cancel the common unit scalar in the equality on the original filter. In either case $g(w_i)=w_i$ eventually along $\mathcal F$. [Elimination by finite support](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l84-le_of_echelon) · [Tate's vanishing theorem for unequal twists](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l57-tate_eq_zero_of_chi_twist)

Each $w_i$ is fixed near the identity, so it is the image of an algebraic element $a_i$. The embedding preserves norms and is injective, so $a$ satisfies the required norm bounds, the weight condition, the coordinate equal to one, and the coordinatewise invariance. The hypothesis $H$ gives $w\in W'$. Since $w$ also belongs to $W$ and has the same support as $v$, it is the required witness for elimination. [Elements fixed near the identity are algebraic](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l63-exists_algebraic_of_fixed_near_one) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=110#L96)

### L114 flat_padicInt_of_algebra_padic

The field $\mathbb Q_p$ is the fraction field of $\mathbb Z_p$ and is flat by localization. The module $B$ is flat over the field $\mathbb Q_p$. The scalar tower makes these scalar actions compatible, so transitivity of flatness makes $B$ flat over $\mathbb Z_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=115#L114)

### L117 nearOne_eq_nhds_one

The filter nearOne is the pullback of the identity neighbourhood filter along $j=\mathcal J.\mathrm{toGp}$. The open embedding pulls neighbourhoods back to neighbourhoods at the corresponding point, and $j(1)=1$. Thus the pullback is the identity neighbourhood filter on $\Gamma$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=118#L117)

### L121 localFieldOf

The intermediate field localFieldOf consists of the elements of $\overline{\mathbb Q}_p$ fixed pointwise by the image of $\mathcal J.\mathrm{toGp}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source#L121)

### L123 mem_localFieldOf

Unfold the fixed-field membership condition. Each element of the image comes from some $g\in\Gamma$, so the condition says exactly that $\mathcal J.\mathrm{toGp}(g)(x)=x$ for all $g$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source#L123)

### L125 exists_gp_eq_algHom

Extend scalars by localization to regard the $\mathbb Z_p$-algebra embedding $\gamma:\overline{\mathbb Q}_p\to\mathbb C_p$ as a $\mathbb Q_p$-algebra embedding. Normality of $\overline{\mathbb Q}_p/\mathbb Q_p$ gives its restriction as a $\mathbb Q_p$-automorphism $s$ of $\overline{\mathbb Q}_p$. By definition of the restriction, embedding $s(x)$ into $\mathbb C_p$ recovers $\gamma(x)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=126#L125)

### L128 nhds_one_le_map_nearOne

The image $j(\Gamma)$ is an open subgroup containing the identity, so it belongs to the identity neighbourhood filter on $G_p$. If $U$ belongs to the pushforward along $j$ of the pullback filter, some identity neighbourhood $V$ satisfies $j^{-1}(V)\subseteq j^{-1}(U)$. Then $V\cap j(\Gamma)\subseteq U$. The intersection remains an identity neighbourhood, so $U$ belongs to the original neighbourhood filter. This gives the filter inequality in `map_comap_of_mem`. [Lean source](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=129#L128)
