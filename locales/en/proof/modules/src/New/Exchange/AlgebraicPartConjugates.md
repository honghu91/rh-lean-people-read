# Galois conjugates and norms of the rank-one lift

[Definitions of the rank-one theta kernel, lift, and normalization](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean)

### L13 LValueData.map_trivialLift

Fix level data $S$ with no twisting places, target dimension $2m$, and an automorphism $\sigma\in\operatorname{Aut}(\mathbb C/K)$. Let $X$ be rank-one lift data with level data $S$, and let $e$ be the permutation of the infinite places induced by $\sigma$. In $Y$, reindex the jet degrees by $e^{-1}$ and take the finite character obtained by applying $\sigma$ pointwise to the finite character of $X$. Put $D_{\mathrm{jet}}=\sum_\tau\mathrm{jetDeg}_X(\tau)$. We seek $t,\ell,u$ independent of $X$ such that at every group point and coordinate,

$$
\sigma\!\left(\mathrm{per}^{D_{\mathrm{jet}}}\Xi_X(h)_i\right)
=t^{D_{\mathrm{jet}}}\ell\,b_Y(u)\,M_\sigma(h)\,
\Xi_Y(h)_{e^{-1}i},
\qquad |t|=\Omega^{-1/2},\quad \ell\ne0,
$$

where $M_\sigma(h)$ is the ratio of the conjugated finite Weil multiplier to the original multiplier.

Use the jet conjugation theorem to choose a semilinear map $L$ taking the original jet at scale $\mathrm{per}$ to the conjugate jet at scale $t$ and permuting the infinite places. Commuting $L$ past the finite Weil operator introduces the conjugation ratio of its multiplier. On the product of the level datum and the vacuum, $L$ conjugates the coefficients pointwise, then applies a fixed translation and a nonzero scalar $\ell$. Since $Q$ is empty, the conjugate residual datum is exactly the datum of $Y$.

Apply these identities term by term in the class sum for the source group of rank one. The fixed translation is absorbed by reindexing the class sum, leaving the finite character value $b_Y(u)$. When extracting the Schur coefficients, permuting the variables reindexes the weight basis by the same $e$. Homogeneity of degree $D_{\mathrm{jet}}$ gives the factor $t^{D_{\mathrm{jet}}}$. The rank-twist character cancels the dependence of the Weil multiplier ratio on the source class representative, leaving $M_\sigma(h)$. Together these give the conjugation formula. [Semilinear jet conjugation theorem](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l164-parametersexists_semilinear_isjetconjugate) · [Lean source · Class sum, Schur coefficients, and multiplier](/?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean&view=source&end=47#L8)

### L52 Data.Pair.log_norm_map_norm_sq_trivialLift

Fix target rank $2z\ge4$ and an automorphism $\sigma$, and use the trivial twist. For pair data $p$ put $\lambda_\tau=p.c(\tau)-p.z$. By L13, the $\sigma$-conjugate of each lift coordinate is the lift for the conjugate character times a common coefficient and a multiplier depending on the group point. In the inner product for the squared norm, apply $\sigma$ to the linear side and $\mathrm{conj}\circ\sigma\circ\mathrm{conj}$ to the conjugate-linear side. The two permutations of the places agree, and the Weil multipliers depending on the group point cancel in the inner product. The common coefficients involve character values of modulus one. After taking absolute values this leaves the two fixed semilinear constants and the jet scales, multiplied by the ordinary squared norm of the conjugate lift.

Both jet scales have absolute value $\Omega^{-1/2}$. The original lift also includes a power of $\bar\pi_G$ of the total jet degree. The two conjugate scalings give an absolute value factor $g^{\sum_\tau\lambda_\tau}$ from this power. The logarithm of the combined scale factor is thus $-\sum_\tau\lambda_\tau\log(\Omega/g)$. The Rallis norm formula for the conjugate character includes the hook factor $\prod_\tau\lambda_\tau!$. Absorb the fixed level factors, vacuum normalization, and semilinear constants into a constant $c$ independent of $p$. This gives

$$
\log\left|\sigma(\|\Xi\|^2)\right|
=c+r+\sum_\tau\!\left(\log(\lambda_\tau!)
-\lambda_\tau\log(\Omega/g)\right).
$$

The remainder is $r=\log\dim(\mathrm{Weyl})+\log|L^S(z,\nu^{-1})|$. Since $z\ge2$ and the Euler coefficients are bounded in modulus, the $L$-value is nonzero and its log absolute value is bounded in absolute value by $4f$. The dimension is at least $1$, so $r\ge-4f$. If every $\lambda_\tau=0$, the weight basis consists of one constant vector and has dimension $1$, which also gives $r\le4f$. [Pairing identity for the conjugate squared norm](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l150-levelplacesmap_inner_self_eq) · [Rallis norm formula](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l191-lvaluedatainner_triviallift_self_eq_l) · [Nonvanishing of the Euler product and its logarithmic bound](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l225-abs_log_norm_eulerprod_le) · [Lean source · Combining the scales, factorials, and remainder](/?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean&view=source&end=81#L49)
