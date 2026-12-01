# Finite ideles, Euler products, and Dirichlet density at degree-one primes

### L21 principalIdele

Apply the diagonal algebra map $K\to\mathbb A_{K,f}$ to units. The resulting homomorphism sends $x\in K^\times$ to the principal idele whose components are the local images of $x$, and sends $x^{-1}$ to its inverse. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L21)

### L27 locIdele

The map `singleAdele`, supported at $v$, is a nonunital ring homomorphism. The construction `unitsMapNonUnital` places the unit $x$ on the support and fills the complementary components with $1$. The resulting idele has component $x$ at $v$ and $1$ elsewhere. Componentwise multiplication makes this a group homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L27)

### L31 finIdeleIncl

Sending the finite adele $a$ to $(1,a)$ is a unital ring homomorphism. On units it gives the embedding of finite ideles with all archimedean components equal to $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L31)

### L35 locFullIdele

Use `unitsMapNonUnital` to form the finite idele with the specified component at $v$. Then use `finIdeleIncl` to fill the archimedean components with $1$. Both operations are group homomorphisms. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L35)

### L38 ideleAt

The finite adele component map `evalAt` preserves the identity. It therefore sends units to units in $K_v^\times$ and inverses to local inverses, giving the homomorphism that takes the component at $v$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L38)

### L41 idelesUnitOff

For every $v\notin S$, compose `ideleAt` with multiplicative valuation on the local field's multiplicative group and take its kernel. Intersecting these kernels gives the subgroup of ideles with valuation $1$ at every place outside $S$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L41)

### L43 locIdele_same

Unfold `locIdele`. The map `singleAdele` gives $x$ at the specified place $v$, and the complementary term added by `unitsMapNonUnital` is zero at $v$. The resulting component at that place is $x$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L43)

### L45 ideleAt_locIdele

Both sides are units in the local field. Compare their underlying elements by `locIdele_same` and apply extensionality for units. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L45)

### L47 continuous_ideleAt

The component map on finite adeles is continuous by `continuous_evalAt`. A continuous ring homomorphism gives a continuous map on unit groups by `Continuous.units_map`, so `ideleAt` is continuous. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L47)

### L49 finite_idele_val_ne_one

By `unitsEquiv_finite_valued_eq_one`, a unit of the finite adele ring is a family of nonzero local elements that are integral units at all but finitely many places. Equivalently, apply the restricted-product condition separately to $a$ and $a^{-1}$. At all but finitely many places both $v(a_v)\le1$ and $v(a_v)^{-1}\le1$, giving $v(a_v)=1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=50#L49)

### L52 coe_idelesUnitOff_empty

A finite idele is in `idelesUnitOff ∅` exactly when its multiplicative valuation is $1$ at every place. At each place this is equivalent to the valuations of both $a_v$ and $a_v^{-1}$ being at most $1$. By `mem_Ô`, the combined conditions say that $a$ and its inverse are in the integral finite adele ring $\widehat{\mathcal O}_K$. By the subring unit criterion `mem_units_iff`, the subgroups are equal. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=53#L52)

### L55 isOpen_idelesUnitOff

By `coe_idelesUnitOff_empty`, the everywhere integral-unit subgroup is the unit group of the integral finite adele ring. The subring is open by `isOpen_Ô`, so its unit group is open. For any $S$, `idelesUnitOff S` contains this open subgroup and is therefore open. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=56#L55)

### L60 locIdele_of_ne

If $w\ne v$, the component of `singleAdele` at $w$ is zero and the complementary term from `unitsMapNonUnital` at $w$ is $1$. Hence the component is $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L60)

### L62 ideleAt_locIdele_of_ne

By `locIdele_of_ne`, the element underlying the value of `ideleAt` is $1$. Extensionality of units identifies the local unit with $1$ as well. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=63#L62)

### L65 mem_idelesUnitOff

Membership in the subgroup intersection is membership in each corresponding kernel for $v\notin S$. Each kernel requires the local component to have multiplicative valuation equal to the identity, which means the underlying component has valuation $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=66#L65)

### L68 idelesUnitOff_mono

If $S\subseteq T$, every place outside $T$ is outside $S$. An idele with valuation $1$ at each place outside $S$ therefore meets every condition outside $T$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L68)

### L70 isCompact_idelesUnitOff_empty

The integral finite adele ring is compact by `isCompact_Ô`, and its units are compact in the idele topology by `units_isCompact`. By `coe_idelesUnitOff_empty`, this compact set is the required subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=71#L70)

### L73 principalIdele_mem_idelesUnitOff

By `mem_idelesUnitOff`, the principal idele belongs to the subgroup exactly when it is an integral unit at each $v\notin S$. The diagonal embedding preserves the normalized valuations. The condition is thus that $x$ have valuation $1$ at every $v\notin S$, which makes $x$ an $S$-unit. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=74#L73)

### L76 exists_finset_cover_mulSupport_ideleAt

Let $J$ be the group of finite ideles that are integral units everywhere. The group $J$ is compact by `isCompact_idelesUnitOff_empty`. Since $U$ is open, $J\setminus U$ is compact. Every $a$ in this complement differs from $1$, because $1\in U$. Some place $v$ therefore satisfies $a_v\ne1$. By `continuous_ideleAt`, the sets $\{a:a_v\ne1\}$ are open and cover $J\setminus U$. Take a finite subcover. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=80#L76)

### L84 mem_of_locIdele_mem

Let $H$ be a closed subgroup and assume that every single-place component idele of $a$ lies in $H$. Suppose $a\notin H$ and let $U=a^{-1}H^{\mathrm c}$ be the open left translate of the complement. It contains $1$. By the finite cover lemma, choose a finite set $T$ so every idele in $J\setminus U$ has a component different from $1$ at some $v\in T$. Let $T'$ be the union of $T$ and the finite set of places where $a_v$ is not an integral unit. Multiply the component ideles of $a$ at the places in $T'$ to get $b$. By hypothesis $b\in H$, so $a^{-1}b\notin U$. This idele has component $1$ on $T'$ and integral unit components elsewhere, so it lies in $J\setminus U$. Its components on $T$ are all $1$, contradicting the cover. [Finite cover by nonidentity components](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l76-exists_finset_cover_mulsupport_ideleat) · [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=89#L84)

### L91 locIdele_mem_idelesUnitOff

By `locIdele_same` and `locIdele_of_ne`, the valuation at $v$ is the given $1$, and elsewhere it is the valuation $1$ of the identity. Apply `mem_idelesUnitOff`. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=92#L91)

### L95 IsTotallyPositive

The condition `IsTotallyPositive` requires $\phi(x)>0$ for every real embedding $\phi:K\to\mathbb R$. If there are no real embeddings, the universal condition holds vacuously. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L95)

### L99 eventually_unramified

Apply `exists_finset_cover_mulSupport_ideleAt` to the open set $\ker\psi$ containing $1$, obtaining a finite set $T$. For $v\notin T$ and an integral unit $x$ at $v$, `locIdele_mem_idelesUnitOff` puts the local idele in the everywhere integral-unit group. All its components on $T$ are $1$, so the covering property forces it into the kernel. Thus $\psi$ is trivial on integral local units at all but finitely many places. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=102#L99)

### L111 IsHeckeOfType

Require $\psi$ to have open kernel. Also require that for each $x\in K^\times$, the value of $\psi$ at its principal idele multiplied by the weighted archimedean phase product $\prod_w(\Phi_w(x)/|\Phi_w(x)|)^{n_w}$ equals $1$. This makes the finite part and the specified infinity type cancel on principal ideles. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=112#L111)

### L116 CharUnramifiedAt

For each $u\in K_v^\times$ of multiplicative valuation $1$, require $\psi(\operatorname{locIdele}(v,u))=1$. This says that $\psi$ is trivial on the embedded integral local units. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L116)

### L120 heckeCoeff

Apply the indicator of $S^{\mathrm c}$ to $v\mapsto\psi(\operatorname{locIdele}(v,\pi_v))$. The coefficient is zero for $v\in S$ and otherwise equals the complex value of the character at the chosen uniformizer idele. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L120)

### L124 eulerProd

On the real interval $s>1$, start with the function
\[
s\longmapsto
\exp\!\left(-\sum_v\log(1-a_v q_v^{-s})\right).
\]
The construction `extendFrom` extends this function from the open interval. Wherever the limit from $s>1$ exists, the extension takes that limit. Convergence and values inside the interval are proved in `eulerProd_eq_exp`. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L124)

### L128 HasPrimeDensity

Density $\ell$ means there is a complex remainder $R(s)$ with $R(s)=O(1)$ as real $s\downarrow1$. On some right neighborhood of $1$, the weighted series over places with prime norm $q_v$ converges to $R(s)-\ell\log(s-1)$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=129#L128)

### L136 sum_inv_minFac_sq_le_finrank

For each rational prime $p$, `sum_ramification_inertia_eq_finrank` gives $\sum_{v\mid p}e_v f_v=[K:\mathbb Q]$. Each $e_v f_v$ is a positive integer, so at most $[K:\mathbb Q]$ places lie above $p$. Since $q_v=p^{f_v}$, the least prime factor of $q_v$ is $p$. Group the finite sum by this factor to obtain the bound $[K:\mathbb Q]\sum_p p^{-2}$ over the primes that occur. By `sum_Ioo_inv_sq_le`, that finite square-reciprocal sum is at most $1$. Indeed, bound it by the telescoping sum from $j=2$ to the largest index $j$ of $\sum 1/(j(j-1))\le1$. The empty sum also satisfies the bound. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=151#L136)

### L155 summable_absNorm_rpow

Fix $s>1$. By `tendsto_sub_one_mul_dedekindZeta_nhdsGT`, the product $(t-1)\zeta_K(t)$ tends to a nonzero residue at $1$ from the right. Choose $1<t\le s$ with $\zeta_K(t)\ne0$. The value of Dedekind zeta at $t$ is its Dirichlet series grouped by ideal norm. In Lean a nonsummable series has total sum zero, so the nonzero value implies summability of the grouped series. By `LSeriesSummable.of_re_le_re`, the grouped series is summable also at $s\ge t$. Each norm fiber is finite and the real summands are nonnegative. Apply `summable_partition` for nonnegative terms to ungroup the series. The zero ideal contributes zero. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=160#L155)

### L164 log_euler_factor_bounds

Let $p_v$ be the least prime factor of $q_v$ and put $w=-a_v q_v^{-s}$. From $|a_v|\le1$ and $s\ge\sigma\ge1$ we have $|w|\le q_v^{-t}$ for each $t\le s$, in particular $|w|\le1/q_v\le1/2$. Thus $1+w$ lies in the slit plane of the principal logarithm and `norm_log_one_add_half_le_self` gives $|\log(1+w)|\le 2|w|\le 2q_v^{-\sigma}$.

If $q_v$ is prime, then $p_v=q_v$. By `norm_log_one_add_sub_self_le`, $|\log(1+w)-w|\le2|w|^2\le2/p_v^2$. If $q_v$ is composite, then $q_v\ge p_v^2$ and the subtracted term is zero, so $|\log(1+w)|\le2/q_v\le2/p_v^2$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=173#L164)

### L177 eulerProd_eq_exp

Choose $1<\sigma<s$ and restrict the real variable in a neighborhood of $s$ to $t\ge\sigma$. By `log_euler_factor_bounds`, each term $\log(1-a_vq_v^{-t})$ is continuous and bounded in modulus by $2q_v^{-\sigma}$. This family of bounds is summable by `summable_absNorm_rpow` restricted to prime ideals. The series is summable at $s$ and its sum is continuous at $s$ by `tendsto_tsum_of_dominated_convergence`. Negating preserves continuity. Exponentiation gives the limit from $t>1$, so `extendFrom_eq` identifies the value of `eulerProd` at $s$ with the exponential. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=185#L177)

### L189 hasProd_eulerProd

By `log_euler_factor_bounds`, every $1-a_vq_v^{-s}$ lies in the slit plane of the principal logarithm and is nonzero. The sum of their logarithms converges by `eulerProd_eq_exp`. Exponentiating by `hasProd_of_hasSum_log` gives the unconditional product of the factors. Take their inverses by `HasProd.inv₀`. The product is the exponential of the negative logarithmic sum, the value of `eulerProd`. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=191#L189)

### L196 eulerProd_erase

For a finite set $Q$, put $P(s)=\prod_{w\in Q}(1-a_w q_w^{-s})$. Each local power $q_w^{-s}=\exp(-s\log q_w)$ is analytic in the complex variable because $q_w>0$. The finite product is analytic, so its restriction to the real axis is real analytic at $1$. The local logarithm bound places each factor $1-a_w/q_w$ in the slit plane at $s=1$, where it is nonzero. Thus $P(1)\ne0$. For $s>1$, setting the coefficients in $Q$ to zero replaces those inverse factors by $1$. By the absolutely convergent product formula, the new product equals the old product times $P(s)$. [Convergent Euler product of the local inverses](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l189-hasprod_eulerprod) · [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=202#L196)

### L206 hasPrimeDensity_of_tendsto

Assume $c\ne0$ and $(s-1)^\ell\operatorname{eulerProd}(a,s)\to c$ as $s$ tends to $1$ from the right. For $s>1$ put $L(s)=\sum_v \log(1-a_vq_v^{-s})$ and $Q(s)=\ell\log(s-1)-L(s)$. The exponential formula for the Euler product gives $\exp(Q(s))/c\to1$, and $Q$ is continuous for $s>1$. Choose a right interval $(1,b]$ where $\exp(Q(s))/c$ stays inside the slit plane of the principal logarithm. Then the function
\[
Q(s)-\log(\exp(Q(s))/c)
\]
is continuous with exponential constantly equal to $c$. By `isCoveringMap_exp.constOn_of_comp` it is constant on the connected interval, since the fibers of the exponential are discrete. The principal logarithm term tends to zero, so $Q(s)=O(1)$.

Write $S(s)$ for the sum of $a_vq_v^{-s}$ over places of prime norm. By `log_euler_factor_bounds`, add the terms of $L(s)$ and $S(s)$, padding by zero at the other places. The modulus of the resulting term is bounded by $2/p_v^2$. This bound is summable by `sum_inv_minFac_sq_le_finrank`, so $S(s)$ is the difference of two convergent series and $L(s)+S(s)=O(1)$. Substitute in $Q$ to obtain $S(s)=-\ell\log(s-1)+O(1)$, the claimed density. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=219#L206)

### L225 abs_log_norm_eulerProd_le

Assume $s\ge\sigma\ge2$ and that all coefficient moduli are at most one. The exponential formula gives nonvanishing, and the real logarithm of the modulus is the real part of the negative log series. Its absolute value is bounded by the sum of term moduli, each at most $2q_v^{-\sigma}$ by the local log bound. Since $q_v\ge p_v$, $q_v\ge2$, and $2-\sigma\le0$, we have $q_v^{-\sigma}=q_v^{-2}q_v^{2-\sigma}\le p_v^{-2}2^{2-\sigma}$. Apply L136 to finite partial sums and pass to the limit to obtain the bound $2[K:\mathbb Q]\,2^{2-\sigma}$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=231#L225)

### L237 hasSum_eulerProd

Put $F(I)=\chi(I)N(I)^{-s}$, with zero as the term for the zero ideal. By `summable_absNorm_rpow` and $|\chi(I)|\le1$, the series is absolutely convergent. For a finite set $T$ of places, let $D_T$ sum the terms $F(I)$ precisely when no $v\in T$ divides $I$. For $v\notin T$, the retained ideals divisible by $v$ are exactly $I=vJ$ with $J$ satisfying the same original exclusions. Multiplication by the nonzero prime ideal cancels, and distinct prime ideals do not divide each other. By multiplicativity of the norm and of $\chi$, these terms sum to $\chi(v)q_v^{-s}D_T$. Subtracting gives $D_{T\cup\{v\}}=(1-\chi(v)q_v^{-s})D_T$. Induction from $T=\varnothing$ yields $D_T=D_\varnothing\prod_{v\in T}(1-\chi(v)q_v^{-s})$.

Let $T$ grow along the directed set of finite sets of places. The unit ideal always contributes $1$. Every other nonzero ideal has a prime ideal divisor, so its term is eventually removed. Absolute convergence gives a common summable bound, and dominated convergence gives $D_T\to1$. By `hasProd_eulerProd`, we also have $D_T\to D_\varnothing/\operatorname{eulerProd}(\chi,s)$ with nonzero denominator. Uniqueness of limits gives $D_\varnothing=\operatorname{eulerProd}(\chi,s)$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=251#L237)

### L253 HasPrimeDensity.sum

For each $i$, take the bounded remainder $R_i(s)$ in its density formula. The index set is finite, so all convergent series are available on a common right neighborhood. Multiply by $w_i$ and sum. By `hasSum_sum` the new coefficient series has logarithmic coefficient $\sum_i w_i\ell_i$ and remainder $\sum_i w_iR_i(s)$, which is bounded. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=256#L253)

### L258 HasPrimeDensity.re_le_re

Near $1$ on the right, subtract the convergent series for $a,b$ in the order giving $b-a$. At a place of prime norm the weight $q_v^{-s}$ is positive. By hypothesis the real part of the difference summand is nonnegative except at finitely many places. The sum of the exceptional terms stays bounded as $s\downarrow1$, so the real part of the difference series is bounded below. By the two density formulas its real part is
\[
(\operatorname{Re}\ell'-\operatorname{Re}\ell)(-\log(s-1))+O(1).
\]
If $\operatorname{Re}\ell'<\operatorname{Re}\ell$, the expression tends to $-\infty$, a contradiction. Hence $\operatorname{Re}\ell\le\operatorname{Re}\ell'$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=264#L258)

### L266 hasPrimeDensity_const

Apply `hasSum_eulerProd` to the constant coefficient $1$ and group the ideal series by absolute norm to recover Dedekind zeta $\zeta_K(s)$. The simple-pole limit `tendsto_sub_one_mul_dedekindZeta_nhdsGT` gives a nonzero residue for $(s-1)\zeta_K(s)$. By `hasPrimeDensity_of_tendsto`, the constant $1$ has density $1$. Apply `HasPrimeDensity.sum` with the single weight $c$ to obtain density $c$ for the constant $c$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=270#L266)

### L274 frequently_prime_q

If only finitely many places had prime norm, then away from these places the implication from having prime norm to the real part of the constant $1$ being at most that of the constant $0$ would hold vacuously. Applying `hasPrimeDensity_const` and `HasPrimeDensity.re_le_re` would give $1\le0$, a contradiction. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=275#L274)

### L279 hasPrimeDensity_card_degree_one

Apply the density formula for constant $c$ in $L$ by `hasPrimeDensity_const` and group the series by $w\mapsto w|_K=v$. By the residue degree formula $q_w=q_v^{f(w/v)}$, prime norm $q_w$ requires prime norm $q_v$ and $f(w/v)=1$. Conversely if $q_v$ is prime and $q_w=q_v$, then $w$ contributes to the original series. Thus for each prime-norm $v$, the fiber contributes
\[
c\,\#\{w:w|_K=v,\ q_w=q_v\}\,q_v^{-s}.
\]
The remaining fibers contribute zero. The fibers of any fixed norm are finite. By `HasSum.tsum_fiberwise`, grouping preserves the sum, so the logarithmic coefficient is still $c$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=286#L279)
