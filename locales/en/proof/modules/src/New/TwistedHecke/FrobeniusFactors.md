# Frobenius products of generic matrices and coefficient divisibility

### L20 TwistingData.frobGenericMatrix

At step $d$ for letter $s$, take the generic matrix of letter $s-d$ and raise each entry to the power $P_0^d$. The $(b,c)$ entry is $X_{s-d,b,c}^{P_0^d}$. [Lean source · Shifting the letter and raising the entries to powers](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=20#L18)

### L25 TwistingData.frobOperator

Write $\delta(b,s)$ for the deep-variable indicator. For a family $\psi(s,d)$, use the product $\psi(s,m-1)\cdots\psi(s,0)$ of length $m=\ell+\delta(b,s)$ for row $b$ at letter $s$. At an even letter use row $b$ of the product. At an odd letter use row $b$ of its transposed adjugate. Assemble the matrices row by row, take their $n$th symmetric powers, and take the Kronecker product over the letters. [Deep-variable indicator](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l70-twistingdatadeepindicator) · [Lean source · Row-dependent product length, symmetric powers, and tensor product](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=26#L22)

### L30 TwistingData.letterConj

Conjugation at letter $s$ sends $M$ to $\iota_s(h)M\iota_s(h^{-1})$. The two inverse matrices cancel between adjacent factors, so the map preserves the identity and products. [Lean source · Conjugation as a monoid homomorphism](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=31#L28)

### L35 TwistingData.indexWeight

Coordinate $a'$ has weight $P_0^{-\ell}$, coordinate $a$ has weight $-P_0^{-\ell}$, and all others have weight zero. The formula subtracts two indicators, giving cancellation when the coordinates coincide. [Lean source · Normalized coordinate weights](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=35#L33)

### L44 TwistingData.frobOperator_map

Base change commutes with matrix products, adjugates, and symmetric powers. Suppose $h$ is block diagonal with the two blocks for the deep-coordinate condition. Conjugate each factor by $\iota_s(h)$, so a fixed-length product is conjugated as well. At even letters row selection commutes with conjugation because $h$ mixes only rows of the same block, where the length is constant. At odd letters the determinant factors in the adjugates of $h$ and $h^{-1}$ cancel. Transposition then makes the conjugator $\iota_s((h^{-1})^{\mathsf T})$, still mixing only rows of a single block. The symmetric powers and the tensor product over the letters give the mapped Frobenius operator by multiplying the conjugated operator by $\rho(h^{-1})$ on the left and $\rho(h)$ on the right. [Lean source · Adjugate covariance and the block-dependent row lengths](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=56#L41)

### L62 TwistingData.frobOperator_mem

Let $G_t$ be a decreasing multiplicative filtration and let $u\ge0$. Give coordinate $b$ at step $d$ of letter $s$ weight $\alpha_{s,d}(b)$, with sum zero at each step and $|\alpha_{s,0}(b)|\le u$. Suppose $\psi(s,d)_{bc}\in G_{\alpha_{s,d+1}(b)-\alpha_{s,d}(c)-u}$ for $d\le\ell$. In a product of $m$ factors, summing the weights along a path through the intermediate indices gives $\alpha_{s,m}(b)-\alpha_{s,0}(c)-mu$. The initial weight bound puts every entry of row $b$ in $G_{\alpha_{s,m}(b)-(m+1)u}$. For the empty product, use $1\in G_0$ and the initial weight bound on the diagonal, with zero elsewhere. [Lean source · Telescoping weights along a matrix product](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=77#L58)

At an odd letter the transposed adjugate uses cofactors in row $b$ deleting row $b$ of the original matrix. Each term uses the other $k-1$ rows of the product of the same length $m$ once. Their weight sum is $-\alpha_{s,m}(b)$, with error at most $(k-1)(m+1)u$. An even letter keeps the original row weight. Write the final weights as $x(b,s)=\pm\alpha_{s,m}(b)$. Since $m\le\ell+1$, the error allowance $k(\ell+2)u$ works in both cases. The symmetric power accumulates the row weights with output exponent $\beta_s$, using $n$ factors per letter. Multiplying over the letters puts every entry in row $\beta$ in $G_{x\cdot\beta-Lnk(\ell+2)u}$. [Lean source · Cofactor row weights and the symmetric power filtration](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=83#L67)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=83#L62)

### L85 TwistingData.X_mem_gaussFiltration

The variable $X_v$ is a monomial of coefficient $1$, with variable weight $\omega(v)$. Layer $\omega(v)$ therefore requires only that the coefficient lie in layer zero, which contains $1$. [Lean source · The Gauss layer of one variable](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=86#L85)

### L89 TwistingData.p_dvd_cj_frobenius_sub

First reduce to $O/(p)$, where raising entries to the power $P_0^d$ comes from a ring homomorphism. The Frobenius congruence gives $\iota_{s-d}(x)^{P_0^d}=\iota_s(x)$ modulo $p$. Conjugating $Y$ by $h^{-1}$ at letter $s-d$ before taking entrywise powers thus gives conjugation of $Y^{(P_0^d)}$ by $\iota_s(h^{-1})$. Now conjugate by $h$ at $s$ to cancel the two conjugations. Back in the original ring, each entry of the difference from the original entrywise power is divisible by $p$. [Frobenius power congruence for cyclic letters](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l108-twistingdatafrobenius_pow_congr) · [Lean source · Cancel the conjugations modulo $p$](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=96#L88)

### L102 TwistingData.pow_dvd_coeff_conj_frobOperator

Suppose $a'=a+1$, $\ell\le L$, and $Lnk(\ell+2)\le P_0^\ell$, with the blocks cut at $a'$. Take $h\in\mathrm{GL}_k(W)$. Form each factor at letter $s$ from the generic matrix of letter $j=s-d$ by conjugating by $h^{-1}$ at $j$, raising entries to powers $P_0^d$, and conjugating by $h$ at $s$. Fix letter $i$ and put $\lambda_b=(\mathbf1_{b=a'}-\mathbf1_{b=a})/P_0^\ell$. Given an input exponent array $\nu$ and output monomial $\beta$, let $C$ denote the excess of $\beta$ at letter $i+\ell$ and $B$ the row weight of $\nu_i$. Assume equal row and column weights of $\nu_j$ for $j\ne i$. If $|C-B|>2c+1$, then $\varpi^c$ divides the coefficient of $X^\nu$ in every matrix entry in output row $\beta$. [Lean source · Hypotheses of the coefficient divisibility bound](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=107#L98)

**Choosing variable weights.** Take $\epsilon=\pm1$ with $\epsilon(C-B)=|C-B|$. Set

$$
A_t(b)=\frac{\epsilon}{2}\lambda_b\frac{P_0^t}{q},\qquad
u=\frac1{2P_0^\ell},\qquad
\alpha_{s,d}(b)=A_{\,d+[s-d-i]_L}(b).
$$

For $X_{j,b,c}$ use weight $\omega_{jbc}$ equal to $A_L(b)$ when $j=i$, and $A_{[j-i]_L}(b)-A_{[j-i]_L}(c)$ otherwise. The $\alpha_{s,d}$ sum to zero, with initial absolute values at most $u$. If $j=s-d\ne i$, then $\alpha_{s,d+1}(b)-\alpha_{s,d}(c)=P_0^d\omega_{jbc}$. If $j=i$, subtract $A_d(c)$ from the right side, with $|A_d(c)|\le u$. This puts the unconjugated power $X_{j,b,c}^{P_0^d}$ in the required Gauss layer. [Lean source · Comparing the two cases for the weight difference](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=121#L108)

**Controlling the error modulo $p$.** Conjugate by $h^{-1}$ at $j$, take entrywise powers, and conjugate by $h$ at $s$. Every coefficient of the difference from the original power is divisible by $p=\varpi^2$. The error is homogeneous of degree $P_0^d$ in the variables of letter $j$, each of absolute weight at most $1/P_0^d$. Its monomial weight is thus at least $-1$, giving Gauss layer at least $1$. The required step bound is at most $1$, since the main weight $P_0^d\omega_{jbc}\le1$ and subtraction of $u$ absorbs the extra deviation. Thus the error meets the same layer condition. [Conjugation error is divisible by $p$](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l89-twistingdatap_dvd_cj_frobenius_sub) · [Lean source · Gauss layers of the powers and the errors](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=129#L114)

Apply the stepwise filtration estimate with final weights $\pm\alpha_{s,\ell+\delta(b,s)}(b)$, with sign given by the letter parity. Of the coordinates $a,a'$, the deep one has positive sign and the shallow one negative sign. Put $t=[s-i-\ell]_L$. Substitution gives the power exponent $1+[t-1]_L$ at the deep coordinate and $t$ at the shallow coordinate, with zero weight elsewhere. So the final weight is the excess weight based at $i+\ell$ times $\epsilon/2$. Subtract the variable weight of $X^\nu$ from the output weight $\epsilon C/2$. Equal row and column weights away from the chosen input letter cancel their contributions, leaving $\epsilon B/2$. The total error $Lnk(\ell+2)u\le1/2$ leaves coefficient order at least $(|C-B|-1)/2>c$, proving divisibility by $\varpi^c$. [Stepwise filtration bound for a Frobenius product](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l62-twistingdatafroboperator_mem) · [Definition of excess weight](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l81-twistingdataexcessweight) · [Lean source · The final excess and row-minus-column weight balance](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=131#L114)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=131#L102)

### L133 TwistingData.degree_le_of_coeff_frobOperator

Fix a letter $j$, assigning weight $-1$ to its generic matrix variables and $0$ to all others. On coefficients use the divisibility filtration for ring element $0$, whose positive layers contain only zero. Take $\alpha_{s,d}=0$ and $u=P_0^\ell$. Every entry of $\psi(s,d)$ has layer at least $-u$, since $P_0^d\le P_0^\ell$. The stepwise bound gives layer at least $-Lnk(\ell+2)P_0^\ell$ for each final entry. A nonzero coefficient cannot occur at a lower variable weight, so its degree at letter $j$ is at most $Lnk(\ell+2)P_0^\ell$. [Lean source · Recovering a degree bound from the zero coefficient filtration](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=138#L133)
