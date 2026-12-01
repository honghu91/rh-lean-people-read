# Finite Gauss sums and bounds by ideal indices

Write $\mathcal O=\widehat{\mathcal O}_E$ and $V=\operatorname{vol}(\mathcal O)$. Use the conductor ideal to bound a Gauss sum pointwise, then integrate over the self-conjugate finite adeles by the conductor index. [Statement of the integral bound for Gauss sums](#l73-lintegral_gauss_sum_le_idealzeta)

## The character annihilator and the ideal zeta sum

### L19 codifferent

Let $\mathfrak C_M$ consist of the self-conjugate finite adeles $b$ with $\psi_f(Mbr)=1$ for every $r\in\mathcal O$. The additive character maps sums to products and negatives to inverses, so the set contains zero and is closed under addition and negation. This is the condition that $Mb$ belong to the inverse different for the standard character. [Lean source · Define the annihilator and check additive closure](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=20#L17)

### L24 isOpen_codifferent

Continuity of multiplication by $M$ makes the set of $b$ with $Mb\in\mathcal O$ an open neighborhood of zero in the self-conjugate space. For those $b$, every $Mbr$ with $r\in\mathcal O$ is integral and the standard finite character equals $1$. Thus $\mathfrak C_M$ contains an open neighborhood of zero and is an open subgroup. [Lean source · Take the preimage of the integral ring](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=25#L22)

### L29 isCompact_codifferent

Assume $M$ is invertible. Let $d$ be the nonzero absolute norm of the different, which is an integer in that ideal. For $b\in\mathfrak C_M$, duality of the standard finite character gives $dMb\in\mathcal O$. Since $dM$ is invertible, this bounds $b$ to a compact set. The open subgroup $\mathfrak C_M$ is also closed, hence compact as a closed subset of that set. [Lemma · Character duality via the different](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_%CF%88f_mul_eq_one) · [Lean source · Bound by an invertible dilation of the compact integral ring](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=32#L27)

### L35 Measure on the self-conjugate finite adeles

The group $\mathfrak C_1$ is compact and open and contains zero. Normalize additive Haar measure on the self-conjugate finite adeles by $\mathfrak C_1$. [Lean source · Choose the set normalizing Haar measure](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=36#L34)

### L38 The volume measure is additive Haar

The normalized construction gives additive Haar measure with translation invariance and finite measure on compact sets. [Lean source · Inherit the normalized additive Haar measure instance](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L38)

### L40 volume_codifferent

The chosen Haar measure is normalized by $\mathfrak C_1$, so $\mathfrak C_1$ has volume $1$. [Lean source · Volume of the normalizing set](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L40)

### L48 idealZeta

For a finite-index ideal $I$, use the quotient size $\lvert R/I\rvert$ for its index $d_I$. The ideal zeta sum is the sum of $d_I^{-s}$ over these ideals. It is allowed to take the value infinity, so the sum of nonnegative terms is defined before proving convergence. [Lean source · Define the ideal zeta sum by finite quotient indices](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=48#L46)

### L50 le_two_of_pow_le_ofReal

For $x\le1$ we already have $x\le2$. For $x>1$ we have $x\le x^{\mu+1}\le1+2^{-e}\le2$, giving the same bound. [Lean source · Use monotonicity of positive powers and the constant bound](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=51#L50)

### L55 lintegral_le_idealZeta_mul

For finite-index $I$ put $d_I=[R:I]$ and $\zeta_R(\mu)=\sum_I d_I^{-\mu}$. Assume $\zeta_R(\mu)\le2$ and suppose almost every $x\in X$ has an ideal $I$ with $x\in S(I)$ and $d_I^\mu f(x)\rho(S(I))\le V_0$. Let $S'(I)$ be the subset of $S(I)$ satisfying this pointwise bound. Finiteness of $\zeta_R(\mu)$ makes the positive-weight ideals at most countable. The sets $S'(I)$ cover almost all of $X$. For $0<\rho(S(I))<\infty$ we have

$$
\int_{S'(I)} f\,d\rho\le
\frac{V_0 d_I^{-\mu}}{\rho(S(I))}\rho(S'(I))
\le V_0 d_I^{-\mu}.
$$

If $\rho(S(I))=0$ the left side is zero. If $\rho(S(I))=\infty$ and $V_0$ is finite, then $f=0$ on $S'(I)$. When $V_0=\infty$ the total estimate holds directly, since the unit ideal gives positive weight. Countable subadditivity of the nonnegative integral gives $\int_X f\,d\rho\le V_0\zeta_R(\mu)$. [Lean source · Cover by the sets satisfying the indexed pointwise bound](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=64#L53)

### L66 coe_stdLattice

The standard integral lattice requires each coordinate to lie in $\mathcal O$, so its underlying set is the product of the coordinate copies of $\mathcal O$. [Lean source · Identify the standard lattice with the Cartesian product](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L66)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=68#L66)

## Conductor bounds and integration

### L73 lintegral_gauss_sum_le_idealZeta

Assume $\zeta_{\mathcal O}(\mu)\le2$. For self-conjugate $b$, take the conductor ideal in $\mathcal O$ of the additive character $\xi_b(r)=\psi_f(br)$.

$$
I_b=\{r\in\mathcal O:\xi_b(rt)=1\ \text{for all }t\in\mathcal O\}.
$$

This ideal is open because the condition holds when $br\in\mathcal O$ and multiplication by $b$ is continuous. An open subgroup of the compact additive group has finite index. For fixed finite-index $I$, the parameters $b$ whose $\xi_b$ factors through $\mathcal O/I$ lie in at most $[\mathcal O:I]$ cosets of $\mathfrak C_1$. Two parameters $b$ giving the same quotient character differ by an element of $\mathfrak C_1$, and the finite additive quotient has as many characters as elements. Thus the parameter set has measure at most $d_I=[\mathcal O:I]$. [Lean source · Construct the conductor and cover the parameters by quotient characters](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=92#L77)

Let $G(b)=\int_{\mathcal O}\psi_f(bw\bar w/2)\,dw$. Expand $|G(b)|^2$ and translate the two integration variables to $w+x$ and $w$. The phase difference has constant term $bx\bar x/2$. The half-trace identity turns the other part into $w\mapsto\psi_f(b\bar x w)$. A nontrivial character integrates to zero on $\mathcal O$, so only $x$ with $\bar x\in I_b$ contribute. Conjugation invariance of $\psi_f$ and $\bar b=b$ make $I_b$ stable under conjugation. Hence

$$
|G(b)|^2\le V\operatorname{vol}(I_b)=V^2/d_{I_b}.
$$

The rank $n$ integral is $G(b)^n$ times a phase of modulus $1$, so its modulus is at most $V^n d_{I_b}^{-n/2}$. By $n\ge2(\mu+1)$, multiplying by $d_{I_b}^\mu$ and the measure bound $d_{I_b}$ gives at most $V^n$. Apply the ideal-index integral bound to this pointwise estimate to obtain total integral at most $\zeta_{\mathcal O}(\mu)V^n$. [Lemma · A nontrivial character has integral zero over the integral subgroup](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l60-setintegral_char) · [Lean source · Expand the square and bound by the conductor index](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=107#L93)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=107#L73)

### L111 idealZeta_intAdeles_pow_le

The contraction of a finite-index ideal $I$ of $\mathcal O$ to $\mathcal O_E$ contains $d_I=[\mathcal O:I]$, since a finite additive quotient is killed by its order. The quotient comparison between integral adeles and global integers gives $\mathrm N(I\cap\mathcal O_E)=d_I$, and contraction is injective on these ideals. Thus $\zeta_{\mathcal O}(\sigma)\le\zeta_E(\sigma)$. [Lemma · Quotients of integral adeles and global integers](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l381-bijective_quot_%C3%B4) · [Lean source · Rewrite the ideal sum as a subsum of the global ideal sum](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=126#L113)

Assume $n[E:\mathbb Q]\le2^v$ and set $\sigma=u+v+4$. For real $\sigma\ge2$, the global zeta sum equals the Euler product with all coefficients $1$. The logarithmic bound for that product gives

$$
n\log\zeta_E(\sigma)\le 2n[E:\mathbb Q]\,2^{2-\sigma}
\le 2^{-(u+1)}
\le \log(1+2^{-u}).
$$

The last inequality follows from $\int_0^a(1+t)^{-1}dt\ge a/2$ at $a=2^{-u}\in[0,1]$. Exponentiate and apply the earlier comparison to obtain $\zeta_{\mathcal O}(u+v+4)^n\le 1+2^{-u}$. [Lemma · The ideal sum and the logarithmic Euler product bound](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l225-abs_log_norm_eulerprod_le "Starts at the first subsection for these definitions or lemmas") · [Lean source · Simplify the exponents in the logarithmic bound](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=125#L118)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=125#L111)

## Principal ideles and an integrable bound at the infinite places

### L130 principalAdeleUnits

Embed $E^\times$ diagonally in the adelic unit group. The image of this homomorphism is the principal idele subgroup. [Lean source · Define the principal idele subgroup](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=130#L129)

### L132 The principal idele subgroup is discrete

The underlying adele of a principal idele belongs to the discrete diagonal subgroup of rational adeles. The map forgetting the unit structure is continuous and injective. For each principal idele choose an open neighborhood separating its underlying rational point from the other rational points. Its preimage isolates the idele in the subgroup. [Lean source · Pull discreteness back from the rational adeles](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=134#L132)

### L136 piUnits_val_apply_ne_zero

The element $a$ is a unit of the function ring $\mathbb C^\iota$, so $a a^{-1}=1$. In coordinate $x$ this gives $a_x(a^{-1})_x=1$ and hence $a_x\ne0$. [Lean source · Read the unit identity coordinatewise](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L136)

### L140 integrable_prod_inv_one_add_log_sq

The map $a\mapsto (\log|a_x|)_x$ is an onto homomorphism from multiplication on $(\mathbb C^\times)^\iota$ to addition on $\mathbb R^\iota$, since one can take $a_x=e^{t_x}$. The pushforward of Haar measure is translation invariant. It is finite on compact sets because the preimage of a compact set $K$ is the image of $K\times(S^1)^\iota$ under $(t,\theta)\mapsto(e^{t_x}\theta_x)_x$, hence compact. The pushforward is therefore a finite constant multiple of Lebesgue measure. Each $(1+t_x^2)^{-1}$ is integrable, so their finite product is integrable by the product formula. Pulling back gives integrability of $\prod_x(1+(\log|a_x|)^2)^{-1}$. [Lean source · Use compact phase coordinates to show local finiteness of the pushed-forward Haar measure](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=150#L138)
