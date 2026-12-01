# Valuations of least-weight terms and the Frobenius excess inequality

## Root counting and filtrations

### L27 stepanov_count

Suppose $\Phi\ne0$ and for every $r$ its Taylor polynomial at $\iota(r)$ is divisible by $X^E$. When the residue field is finite, choose one lift $r$ of each residue class. The difference of two lifts of distinct classes is a unit in the local ring, and its image is a unit. Thus the factors $X-\iota(r)$ are pairwise coprime. The Taylor condition gives $(X-\iota(r))^E\mid\Phi$, so the product of these powers also divides $\Phi$. This monic product has degree $E$ times the residue cardinality, a lower bound for the degree of $\Phi$. If the residue field is infinite, the natural-number cardinality used here is defined to be zero, and the bound is immediate. [Lean source · Lift residue representatives and compare monic degrees](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=34#L24)

### L38 IsRealFiltration

A decreasing real-indexed multiplicative filtration is a family of additive subgroups $F_t$ with $1\in F_0$, $F_sF_t\subseteq F_{s+t}$, and $F_t\subseteq F_s$ for $s\le t$. [Lean source · Multiplicativity and antitonicity](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=38#L36)

### L44 adicFiltration

Fix a ring element $\varpi$. Layer $t$ consists of the elements divisible by $\varpi^{\max(0,\lceil t\rceil)}$. Multiples of a fixed element are closed under addition and negation, so this is an additive subgroup. [Lean source · The additive subgroup of elements divisible by a power](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=44#L42)

### L46 The real filtration from divisibility by powers

The zero layer asks for divisibility by $1$ and contains $1$. Multiplying elements of layers $s$ and $t$ gives divisibility by the power of $\varpi$ with exponent equal to the sum of the two nonnegative ceilings. This exponent is at least the nonnegative ceiling of $s+t$, putting the product in layer $s+t$. Monotonicity of the ceiling makes the layers decrease with the index. [Lean source · Subadditivity and monotonicity of the ceiling](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=49#L46)

### L53 gaussFiltration

Take a coefficient filtration $F_t$ and variable weights $c_i$. A polynomial lies in Gauss layer $t$ when its coefficient of every $X^\alpha$ lies in $F_{t-\sum_i c_i\alpha_i}$. Addition is coefficientwise, so these polynomials form an additive subgroup. [Lean source · Subtracting the monomial weight from the layer](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=54#L51)

### L58 mem_adicFiltration_of_nonpos

If $x=0$, every power divides it. If $x\ne0$, the hypothesis gives $t\le0$, so its nonnegative ceiling is zero and $\varpi^0=1$ divides $x$. [Lean source · The zero element and nonpositive layers](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=59#L58)

### L61 monomial_mem_gaussFiltration

The only possibly nonzero coefficient of $xX^\alpha$ is at $\alpha$. Its condition is precisely $x\in F_{t-c\cdot\alpha}$. All other coefficients are zero and lie in every layer. [Lean source · Testing the coefficients of a monomial](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=62#L61)

### L64 Multiplicativity of the Gauss filtration

The constant $1$ is in layer zero. In a product of two polynomials the coefficient of exponent $\gamma$ is the sum of products with $\alpha+\beta=\gamma$. Each such term lies in $F_{s-c\cdot\alpha+t-c\cdot\beta}=F_{s+t-c\cdot\gamma}$, hence so does their sum. Decrease of the Gauss layers follows coefficientwise from that of $F$. [Lean source · Coefficient convolution and multiplicativity](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=68#L64)

### L70 aeval_sub_mem_of_gaussFiltration

Assume the coefficient map preserves the filtration, with $\chi(X_i)\in G_{c_i}$ and $\psi(X_i)-\chi(X_i)\in G_{c_i+1/20}$. The filtration is decreasing, so $\psi(X_i)\in G_{c_i}$. Evaluating a monomial by $\psi$ adds the coefficient layer and the variable layers, giving membership in $G_t$. Compare the values of the same monomial under $\psi$ and $\chi$ by writing the product difference as a sum changing one factor at a time. Each term contains one difference with an extra $1/20$ in its layer and the other factors meet the original bounds. Thus the difference belongs to $G_{t+1/20}$. Add over the monomials to get both conclusions. [Lean source · Filtration bounds for substitutions and their difference](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=81#L70)

## The root inequality for a least-weight term

### L88 TwistingData.root_lemma

Take two distinct coordinates in one Levi block. Write $y_s=u_s$ and $x_s=\bar u_s$ for their root variables at each letter, and suppose $2/5\le c(y_s)-c(x_s)\le8/5$. Fix letter $i$. Put $\lambda=l+c\cdot\alpha$ and assume all terms of all Levi translates are in Gauss layer $\lambda$, with $\varpi^{l+1}\nmid f_\alpha$. Construct a univariate polynomial over $R/(\varpi^{l+1})$ and compare its degree with the multiplicities at the lifted residue classes. [Lean source · Hypotheses of the Frobenius root inequality](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=91#L83)

**Substitution with a parameter.** Set $P_0=p^{o_0}$, $q=P_0^L$, and $d_s=[s-i]_L$. Take $q\omega=c(y_i)-c(x_i)$, so $\omega>0$. Let $\pi$ merge $y_i$ into $x_i$ and keep all other variables. Set $m_{x_s}=qP_0^{d_s}$ and all other $m_z$ to zero. Set $e_{y_i}=q$ and, for $s\ne i$, $e_{y_s}=P_0^{d_s}$, with all other $e_z$ zero. Write $M=m\cdot\alpha$ and $E=e\cdot\alpha$. The first substitution $\chi$ sends $X_z$ to $T^{m_z}X_{\pi z}$. Subtract a correction $\eta$ for the second substitution. At $i$ it is zero. At $s\ne i$ subtract $\epsilon_s T^{P_0^{d_s}}X_{y_s}$ from the image of $X_{x_s}$ and subtract $\epsilon_s X_{x_s}$ from the image of $X_{y_s}$. Here $\epsilon_s=\pm1$ is the sign of the root-group action. Define $\Phi(T)$ as the image in the quotient of the coefficient of $X^{\pi_*\alpha}$ after the second substitution. [Lean source · The merged variables and the two substitutions](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=111#L92)

**Degree and nonvanishing.** First give $T$ weight $-\omega$, give $X_z$ weight $c(z)+\omega m_z$, and use the $\varpi$-adic coefficient filtration. The new weights of $x_i,y_i$ agree, so $\chi(X_z)$ has total weight $c(z)$. For $s\ne i$ we have $P_0^{d_s}\ge5$ and $P_0^{d_s}/q\le1/5$. At $y_s$ the correction gains at least $5(2/5)-8/5=2/5$ in weight, and at $x_s$ it gains at least $2/5-(8/5)/5=2/25$. Both gains exceed $1/20$, so the difference between the polynomial evaluations lies in the layer $1/20$ above $\lambda$. In $\chi(f)$, the coefficient of $X^{\pi_*\alpha}T^j$ has order at least $l+\omega(j-M)$, so it vanishes in the quotient when $j>M$. The difference also has vanishing coefficient at $j=M$. If $\pi_*\beta=\pi_*\alpha$ and $m\cdot\beta=M$, every exponent off the merged pair agrees, and the second equality fixes the original exponent of $x_i$. Hence $\beta=\alpha$. The coefficient of $T^M$ in $\Phi$ is the nonzero image of $f_\alpha$, so $\deg\Phi=M$. [Gauss filtration bounds for a substitution and its difference](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l70-aeval_sub_mem_of_gaussfiltration) · [Lean source · The filtration gain and the highest term](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=118#L105) · [Lean source · The degree bound and nonvanishing](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=154#L135)

**Root multiplicities.** Given $r\in W$, let $g_r$ be the product of the swap and the root-group translation in the same Levi block. It sends $x_s$ to $y_s$ and sends $y_s$ to $x_s$ with the extra term $\epsilon_s\iota_s(r)X_{y_s}$, where $\epsilon_i=-1$. Apply $g_r$, the second substitution, and $T\mapsto T+\iota_i(r)$ to $g_r^{-1}f$. The extracted coefficient is $\Phi(T+\iota_i(r))$. Now give $T$ weight $\omega$ and $X_z$ weight $c(z)-\omega e_z$. The new weights of $x_i,y_i$ still agree. The iterated Frobenius congruence gives

$$
(T+\iota_i(r))^{P_0^j}\equiv T^{P_0^j}+\iota_{i+j}(r)\pmod p.
$$

Use this with $j=d_s$ or $L+d_s$ to simplify the composite substitution. For $s\ne i$ the image of $x_s$ is $X_{y_s}-\epsilon_sX_{x_s}$, both terms of weight at least $c(x_s)$. The image of $y_s$ modulo $p$ is
$T^{qP_0^{d_s}}X_{x_s}-\epsilon_s T^{P_0^{d_s}}X_{y_s}$, both terms of weight at least $c(y_s)$. At $i$ the respective images modulo $p$ are $X_{x_i}$ and $T^qX_{x_i}$, also meeting their required weights. Discarded coefficients are divisible by $p=\varpi^2$. The gain of $2$ in filtration covers $c(y_s)-c(x_s)\le8/5$ and the weight adjustment away from the initial letter of at most $(8/5)/5$. At $i$ any error multiplies only $X_{x_i}$ and is likewise covered by $2>8/5$. Thus the composite substitution preserves layer $\lambda$. The coefficient of $X^{\pi_*\alpha}T^j$ now has order at least $l+\omega(E-j)$, so it vanishes in the quotient for $j<E$. Hence $\iota_i(r)$ is a root of $\Phi$ of multiplicity at least $E$. [Lean source · Root-group action, Frobenius congruences, and the variable weights](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=134#L112) · [Lean source · Multiplicity from the bounds on Taylor coefficients](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=143#L135)

The residue field has $q$ elements, so the root count gives $qE\le\deg\Phi=M$. The definitions of $e,m$ make the excess weight $E/q-M/q^2$, which is at most zero by this inequality. [Degree bound from the root multiplicities](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l27-stepanov_count) · [Lean source · The root count implies the excess inequality](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=145#L141)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=154#L88)
