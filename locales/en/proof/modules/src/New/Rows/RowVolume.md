# Squared volumes of the lifting chain and Hecke determinants

The Hecke comparison for the first map leads to the Gram factorization of the whole chain and the weight normalization in the final layer. [The common Hecke operator on the two spaces](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l27-dataexists_common_hecke_rallis) · [Gram factorization of the weighted chain](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq) · [Computing the final-layer index](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l19-datastdlevelindex_lastreslevel_eq)

## Factorization of the squared volume

### L15 normDet_sq_eq_pow_mul_det

Let $u:U\to V$ be a linear map between finite-dimensional complex inner product spaces, and suppose the operator $S:U\to U$ satisfies $\langle ux,uy\rangle=a\langle x,Sy\rangle$. The adjoint identity and nondegeneracy give $u^*u=aS$. Take determinants in a basis of $U$ to obtain $\operatorname{normDet}(u)^2=a^{\dim U}\det S$. [Lean source · Identify the product with the adjoint and take determinants](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=19#L12)

### L23 Data.liftVolume

At auxiliary pair $j$, use twist $\vartheta^j$. Restrict the domain of the auxiliary lift to the good forms on $W_j$. The Gram determinant of the restriction is the single-step squared volume $\lambda_j(\vartheta^j)$. [Lean source · Definition](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=23#L21)

### L27 Data.Θ

Include the row vector into the main-level space for $Y_0$, and then apply the full algebraic lift $\iota_\vartheta$. The resulting $\Theta_\vartheta$ is the lifting chain restricted to the row space. [Lean source · Definition](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=27#L25)

### L30 Data.𝔷

The Gram determinant of $\Theta_\vartheta$ defines $\mathfrak z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)$. Equivalently, it is the squared covolume of the lifts of an orthonormal basis of the row space. [Lean source · Definition](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=30#L29)

### L37 Data.volume_iota_eq_prod_liftVolume

**Proposition.** For every $m$-fold twist $\vartheta$, the squared lifting-chain volume $\mathfrak z(\vartheta)$ is nonzero and satisfies the following formula.

$$
\mathfrak z(\vartheta)=|c(\vartheta)|^{D_0}
\prod_{j=1}^m\lambda_j(\vartheta^j).
$$

For a suitable family of twists, $|c(\vartheta_\iota)/c(1)|^{-2}$ has height at most $2m^2t_D x^{999}$.

**A common Hecke operator on the two spaces.** Write each step's inner product as a Rallis sum. Use the same Hecke element on the initial row model and on the space of good forms at step $j$. Write the restrictions as $S_{j,Y},S_{j,W}$ and their normalization factors as $C_j,A_j\delta_\vartheta$, respectively, where $\delta_\vartheta$ is the Gram factor of the first auxiliary pair. Taking the determinant for the single-step lift gives the following formula.

$$
\lambda_j(\vartheta^j)=|A_j\delta_\vartheta|^{D_0}|\det S_{j,W}|.
$$

Both spaces of good forms have dimension $D_0$, and their Hecke determinants agree. [Lean source · The Rallis sum gives a common Hecke element](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=43#L39) · [Lemma · Transfer of the Hecke determinant](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l94-datadet_heckeongood_eq)

**Cancellation of the normalization factors.** Write $w_i$ for the weight constant of layer $i$ of the triangular model. The inner product identity for the triangle expresses the determinant of the chain's Gram operator as the product of the $m$ step determinants with an additional factor $\kappa_\vartheta w_0 w_1^m/w_m$ in each direction. The height cost of $\kappa_\vartheta$ is $m^2$ squares. Passing from the triangular model back to $\Theta_\vartheta$ scales the inner product by the final-layer index and the dimension of the final weight space. The final-layer index is a twist-independent constant times the following factor.

$$
|\mathcal O_E/\mathfrak m_{\vartheta,0}|^a
\delta_\vartheta^m\frac{w_m}{w_0 w_1^m}
$$

Here $a$ is a fixed integer. The $w$ factors cancel, and $\delta_\vartheta^m$ cancels the matching product from the single-step normalizations. Then $\det S_{j,Y}=\det S_{j,W}$ gives the claimed volume formula. The factor $c(\vartheta)$ is $\kappa_\vartheta$ times a fixed constant, $\prod_j C_j/A_j$, and an integer power of the residue-ring cardinality. [Lemma · The triangular-chain inner product](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq) · [Lemma · Final-layer index and change of inner product](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l19-datastdlevelindex_lastreslevel_eq "Starts at the first subsection for these definitions or lemmas") · [Lean source · Cancel the factors and take determinants](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=58#L44)

Injectivity of the chain gives $\mathfrak z(\vartheta)\ne0$. At the selected finite places the level norms of the twists are units. Integer powers of the residue-ring cardinality ratio therefore add no height cost. The fixed factors cancel in the ratio, leaving the cost of $\kappa_\vartheta$. The definition of the square-cost bound gives height at most $m^2\cdot2t_D x^{999}$. [Lean source · Injectivity, square costs, and integer powers](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=51#L47) · [Square cost of the residue-ring cardinality](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l33-datacostssquaresof_norm_sq_eq_mul_card_zpow)

[Lean source](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=58#L37)

## Idempotents and local tests

### L62 Data.range_tupleIdem_le

Let $p_c$ be the idempotent for a good tuple of labels and $e_0$ the sum of the good idempotents. The $p_c$ are pairwise orthogonal, giving $p_c=e_0 p_c$. Apply the group-algebra representation $f$ to get $f(p_c)=f(e_0)f(p_c)$ and hence $\operatorname{im}f(p_c)\subseteq\operatorname{im}f(e_0)$. [Lean source · Orthogonal idempotents and images of composites](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=65#L60)

### L67 Data.groupAlgAction_auxLift

The auxiliary lift commutes with the action of each element of the finite group. The group algebra consists of finite linear combinations of those elements, and the representation extends linearly. Summing the elementwise equivariance identities with the same coefficients proves equivariance for the group algebra action. [Lean source · Expand the group-algebra element and apply equivariance](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=70#L67)

### L75 Data.range_goodLift_le

Let $N$ be a subspace of the target. Suppose the auxiliary lift of every good Hecke eigenform $y$ belongs to $N$ whenever it is in the image of a good-label idempotent. We show all lifts of good forms belong to $N$.

By the Hecke eigenspace decomposition, first consider $y$ with a fixed Hecke eigensystem. Since it is a good form, $y=e_0 y=\sum_c p_c y$, with the sum over good labels. Each summand is good and has the same eigensystem because the group actions preserve it. Equivariance makes its lift equal to $p_c$ applied to the lift of $y$, so it lies in the image of $p_c$. By hypothesis each such lift is in $N$. Summing over $c$ gives the original lift in $N$. Now decompose a general good form as a sum over Hecke eigenspaces and use linearity. [Lean source · Hecke eigenspaces and sums over good labels](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=82#L72)
