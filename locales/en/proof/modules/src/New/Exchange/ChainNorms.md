# The final level index and inner products along the theta lift chain

The weighted triangle gives the composite lift from $Y_0$ to $Y_m$. When the target is written as a space of algebraic forms with a level and a character, its inner product picks up a level index and the dimension of the weight representation. Factoring the level index cancels the ratio of weights in the triangle Gram formula. [Gram decomposition for the weighted chain](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq)

### L19 Data.stdLevelIndex_lastResLevel_eq

Write $q=N(Q)$ for the norm of the twisting modulus and $w_j$ for the order of the general linear group of rank $r+jt$ over the combined residue ring. At each twisting place $v$, let $q_v$ be the size of the residue field. The order of the parabolic subgroup with one block of size $r$ and $j$ blocks of size $t$ is

$$
P_j(v)=|\mathrm{GL}_r(k_v)|\,|\mathrm{GL}_t(k_v)|^j q_v^{k_j},
$$

Here $k_j$ is the number of free off-diagonal entries, independent of $v$. Put $G_a=\prod_{v\in Q}|\mathrm{GL}_a(k_v)|$. The final level reduces to the identity at the fixed level places and to the parabolic subgroup at the places in $Q$. The joint reduction map is surjective, so the final level index is

$$
[K_0:J_m]=\frac{w_m}{G_r G_t^m q^{k_m}}.
$$

[Order of the parabolic subgroup](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l163-card_parabolic_blocknumber) · [The final residue level](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l98-datalastreslevel) · [Lean source · expanding the index using reduction](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=36#L25)

The level index of the first auxiliary lift is $c_{\mathrm{aux}}w_1/(G_rG_tq^{k_1})$, where $c_{\mathrm{aux}}$ is the reciprocal of the order of the stabilizer at the fixed level places. Let $\delta$ be the Gram normalization factor for this auxiliary lift. Its definition multiplies the index by $G_r^2q^{tr}/w_0$. Using $w_0=w_0(1)G_r$ gives

$$
\delta=\frac{c_{\mathrm{aux}}}{w_0(1)}\,
\frac{w_1}{G_t}q^{tr-k_1}.
$$

For the trivial twist, $q=G_t=1$, so $c_{\mathrm{aux}}/w_0(1)=\delta(1)/w_1(1)$. Use this identity to eliminate $G_t^{-m}$ from the final level index and substitute $G_r=w_0/w_0(1)$. We obtain the following formula, with the constant and the exponent depending only on the initial data.

$$
[K_0:J_m]=
Cq^{m(k_1-tr)-k_m}\delta^m\frac{w_m}{w_0w_1^m},
\qquad C=w_0(1)\left(\frac{w_1(1)}{\delta(1)}\right)^m.
$$

[Definition of the auxiliary Gram factor](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l79-auxpairgramfactor) · [Lean source · substituting the index and normalization](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=37#L16)

### L42 Data.inner_iotaAtLevel

Let $u=C_{0,m}$ be the weighted chain on the main grid. Let $\iota_\vartheta$ be the algebraic-form lift with target restricted to the final level and its character. At each step the lift of forms is scaled by the principal-level index. This index is the order of the corresponding general linear group over the residue ring and hence is exactly the weight used in $u$. Identify the forms on the definite space with algebraic forms. The comparison between the inner product on level forms and the Petersson inner product gives

$$
\langle\iota_\vartheta x,\iota_\vartheta y\rangle
=[K_0:J_m]\,d\,\langle ux,uy\rangle,
\qquad d=\dim(\text{terminal weight representation}).
$$

The factor $d$ is the cardinality of the index set of the Weyl basis for the terminal representation. [Comparing the inner product on level forms with the Petersson inner product](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l76-levelplaceslevelforminner_eq_petersson) · [Definition of the lift to algebraic forms](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l141-dataiotaatlevel) · [Index of the principal level](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l183-levelplacescard_gl_levelmodulus) · [Lean source · comparison of inner products](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=47#L39)

### L53 Data.iotaAtLevel_injective

If $\iota_\vartheta y=0$, L42 with $x=y$ gives $[K_0:J_m]d\|uy\|^2=0$. Both the level index and the dimension of the nonzero weight representation are positive, so $uy=0$. The chain is injective on the common starting space of the main grid, giving $y=0$. The linear map has zero kernel and is therefore injective. [Inner product formula for the final-level lift](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l42-datainner_iotaatlevel) · [Injectivity of the weighted chain](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l47-istriangleeq_zero_of_weightedchain) · [Lean source · using the self-inner product and injectivity of the chain](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=55#L49)
