# Dimension bounds modulo $p$ from flags, interlacing, and monomial averages

### L24 Finite index of the parahoric over a finite residue field

The parahoric is the preimage of the residue-field parabolic under reduction. It contains the kernel of reduction, which has finite index because the general linear group over the residue field is finite. The parahoric therefore has finite index as well. [Lean source · Passing finite index from the kernel of reduction](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=25#L24)

### L29 index_borel_le

Let the finite field have $q$ elements. Choosing independent columns in order gives $|\mathrm{GL}_k|=\prod_{i=0}^{k-1}(q^k-q^i)$. Each diagonal entry has $q-1$ nonzero choices and each strictly lower entry has $q$ choices. These choices give distinct invertible lower triangular matrices, so the subgroup has order at least $(q-1)^k q^{k(k-1)/2}$. Dividing the group orders and factoring out $q^i$ from each factor bounds the index by $\prod_{j=1}^k\frac{q^j-1}{q-1}$. [Lean source · Counting lower triangular entries and dividing by the subgroup order](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=38#L27)

### L43 TwistingData.excessCone

Fix a cut at $a'$. At each letter, take the excess functional for each adjacent coordinate pair $b,b+1$. Bound it above by $h$ across the cut, where $b+1=a'$, and above by zero within a block. The intersection of these half-spaces defines the excess region. [Lean source · Thresholds for the adjacent coordinate pairs](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=44#L40)

### L49 TwistingData.finrank_excessCond_le_volume

Assume the coefficient field has characteristic $p$ and that $a'=a+1$. Let $V$ be the space of forms of degree $n$ at each letter subject to the excess condition for the root $(a,a')$ across the cut. After every Levi translate, every coefficient with excess above $h$ at any letter must vanish. Let $\mathcal L$ be the two-block Levi and $\mathcal I$ the lower Iwahori. Choose representatives $R$ for the right cosets of $\mathcal L\cap\mathcal I$ in $\mathcal L$, including the identity. We will bound $\dim V$ by $|R|$ times the volume of the excess region at relaxed threshold $h+L(k+1)$ intersected with a degree slab. [Lean source · The coefficient space and its volume bound](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=51#L46)

**Counting coefficients on a fine grid.** Take $m=q^t$. Index residues $u$ by arrays with integer coordinates from $0$ to $m-1$. If the sum of the exponents at a letter is $d_s$, add $m(k-\lfloor d_s/m\rfloor)$ at coordinate $a$. The resulting exponent $\gamma(u)$ has the same residue and has degree $km+(d_s\bmod m)$ at that letter, between $km$ and $(k+1)m$. For each residue choose an arbitrary $F_u\in V$ and form

$$
\Pi(X)=\sum_u X^{\gamma(u)}F_u(X^m).
$$

Different $u$ give distinct exponent residues, and within each residue the scaling by $m$ and translation of exponents is injective. Thus $\Pi$ is nonzero if any $F_u$ is nonzero. In characteristic $p$, taking $q^t$th powers fixes the substitution coefficients by the full-cycle Frobenius congruence. Hence group substitution commutes with $X\mapsto X^m$. An exponent of a nonzero translated coefficient has the form $\alpha=m\delta+\varepsilon$, where $\delta$ comes from a translate of some $F_u$ and $\varepsilon$ from the corresponding translate of $X^{\gamma(u)}$. Substitution preserves the degree at each letter. Thus $\alpha/m$ has total degree in $[n+k,n+k+1]$ at every letter. [Cyclic Frobenius congruence](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l108-twistingdatafrobenius_pow_congr) · [Lean source · Residues, nonvanishing, Frobenius, and the exponent decomposition](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=102#L67)

**Choosing a term of least weight.** Give coordinates weight $b$ at even letters and $-b$ at odd letters. Among the nonzero terms of the $R$-translates choose one with minimal total weight, of exponent $\alpha$. Across the cut, the defining condition on $F_u$ gives excess at most $h$ for $\delta$. Each variable's excess weight is at most $1$, and $\varepsilon/m$ has degree at most $k+1$ at each letter. Thus the excess of $\alpha/m$ across the cut is at most $h+L(k+1)$. Within a block, a pair of adjacent root variables has weight difference $1$. Every Levi translate of the polynomial is a representative translate followed by an Iwahori element. In characteristic $p$, the latter acts by a lower triangular matrix at even letters and an upper triangular one at odd letters, so substitution cannot create a term of lower weight. Since $\varpi^2=p=0$ in the coefficient field, $\varpi=0$. The chosen nonzero coefficient therefore satisfies the root lemma with $l=0$. The lemma gives excess at most zero for each root within a block. [Root inequality for a term of least weight](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l88-twistingdataroot_lemma) · [Lean source · Across-cut error and the root lemma within each block](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=115#L101)

The linear map from $(F_u)_u$ recording the coefficients of the $R$-translates at the grid points of this region is injective. Indeed, any nonzero input has a least-weight term of a representative translate with normalized exponent in the region just proved. The domain has dimension $m^{kL}\dim V$ and the target dimension is $|R|$ times the number of $1/m$ grid points in the region. Divide by $m^{kL}$ and let $m=q^t$ tend to infinity. The region is bounded by the degree slab, and its boundary has measure zero since it is a bounded polyhedron. The normalized grid count tends to its volume, proving the bound. [Lean source · Coefficient-map injectivity and the grid limit](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=76#L52)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=115#L49)

### L120 TwistingData.excessWeight_dotProduct_permStep

Put $\beta=L_1\nu$ and $D_s=\nu_{a,s}-\nu_{a',s}$. Write $u_s,\bar u_s$ for the two root variables. For either parity the definition of the step map gives $\beta_{u_s}-\beta_{\bar u_s}=D_s-P_0D_{s+1}$. The positive and negative powers in the excess weight agree away from $s=i$. At $s=i$ the positive weight is $1$, adding the correction $(1-1/q)\beta_{u_i}$. Reindex the remaining sum cyclically to obtain

$$
\frac1q\sum_s P_0^{[s-i]_L}(D_s-P_0D_{s+1})=-(1-1/q)D_i.
$$

Adding the correction gives $(1-1/q)(\beta_{u_i}-D_i)$. [Lean source · Shifting the cyclic sum and keeping the initial-letter term](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=127#L117)

### L131 TwistingData.exists_mem_excessCone_mem_Icc

Suppose $a'=a+1$. Take $u_b=2P_0^{2(a-b)}$ when $b\le a$ and $0$ elsewhere. Let $\nu_{b,s}$ be $u_b$ at even letters and $P_0u_b$ at odd letters. Then $\sigma=L_1\nu$ has coordinates $(P_0^2-1)u_b$ at even letters and zero at odd letters. Since $P_0\ge5$, each nonzero coordinate is at most $P_0^{2a+3}\le P_0^{3a'}$. For any adjacent root $(b,b+1)$, we have $u_b=P_0^2u_{b+1}+2\mathbf1_{b+1=a'}$. In the preceding identity, $\beta_{u_i}-D_i$ is therefore $-2\mathbf1_{b+1=a'}$ at an even letter and $-P_0(u_b-u_{b+1})$ at an odd letter. Both are nonpositive and at most $-2$ across the cut. After multiplication by $1-1/q\ge4/5$, the excess across the cut is at most $-1$. Thus $\sigma$ belongs to the region at threshold $-1$. [Excess identity after a step map](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l120-twistingdataexcessweight_dotproduct_permstep) · [Lean source · A geometric sequence of coordinates and the check at each letter](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=145#L129)

### L149 volume_sum_mem_Icc_le

Suppose $d\le D$. The nonnegative coordinates must have sum in $[d-1,d]$. For $d\le0$ the region is empty or consists of the origin, giving volume zero. In the remaining case $D>0$. In one dimension the interval has length at most $1$, giving the case $n=0$. In dimension $n+1$ with $n\ge1$, fix the first coordinate $x\in[0,d]$. The other $n$ coordinates have sum in $[d-x-1,d-x]$. By induction the cross-section has volume at most $(d-x)^{n-1}/(n-1)!$. Integrating gives $d^n/n!\le D^n/n!$, so the volume is bounded by $|D^n/n!|$. [Lean source · Slicing by the first coordinate and integrating](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=159#L147)

### L163 HeckeSizes

Set $c=2k(k+1)dL^2+2$. The parameter size conditions are

$$
\begin{gathered}
0<2r\le k,\quad \kappa\le1\le y,\quad 2\ell=L,\quad
Lnk(\ell+2)+n+k<P_0^\ell,\\
6c+2\le y,\qquad 2(L+2)k/y\le\kappa,\\
(y+L(k+1))kP_0^{3r}+k+2\le n/y,\qquad
Ln(P_0^{-2r}+r^2/(kP_0))\le z .
\end{gathered}
$$

They control the volume of the translated interlacing region, give a projector modulo $p$, and bound the mean cost of deep forms. [Lean source · The size conditions](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=166#L161)

### L173 TwistingData.index_mul_finrank_excessCond_le

Start with the dimension bound. Take the nonnegative vector $\sigma$ at threshold $-1$ and add $(h+L(k+1))\sigma$ to the entire region. The scale is positive, so coordinates stay nonnegative. The excess across the cut decreases to at most zero, and each within-block excess remains at most zero. The degree interval at each letter is translated by the sum of the shifts at that letter, preserving its width. The Levi and the Iwahori are both contained in the block parahoric $\mathcal P$, giving [Dimension bound by slab volume](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l49-twistingdatafinrank_excesscond_le_volume) · [Nonnegative shift vector at a negative threshold](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l131-twistingdataexists_mem_excesscone_mem_icc)
$[G:\mathcal P][\mathcal L:\mathcal L\cap\mathcal I]\le[G:\mathcal I]$。
In fact, the Levi cosets of the intersection with the Iwahori inject into the parahoric cosets of the Iwahori, and indices multiply along the subgroup chain. Reduction bounds the right-hand index by the finite-field flag product. The telescoping identity identifies the preimage of the zero-threshold region under $L_1$ with the interlacing cone, since the common scaling factor in the excess identity is positive. The volume identity cancels the flag product, leaving the entire volume of the translated slab. [Volume fraction of the interlacing cone](/proof/notes?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean#l111-prod_mul_volume_inter_slab) · [Lean source · Translating the region, comparing group indices, and substituting the volume identity](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=203#L179)

At each letter the upper degree endpoint is at most $n+k+1+(h+L(k+1))kP_0^{3r}\le n+n/h\le ne^{1/h}$. Multiply the slab volume bounds over the letters to get $(n^{k-1}/(k-1)!)^L e^{L(k-1)/h}$. Let $m_n=\binom{n+k-1}{k-1}$ count monomials at each letter. The product in its numerator gives $m_n\ge n^{k-1}/(k-1)!$. The size conditions give $0\le L(k-1)/h\le\kappa/2\le1/2$. On this interval the exponential series satisfies $e^t\le 1/(1-t)\le 1+2t$, so $e^{L(k-1)/h}\le1+\kappa$. Hence $[G:\mathcal P]\dim V\le(1+\kappa)m_n^L$. [Slab volume bound by slicing](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l149-volume_sum_mem_icc_le) · [Lean source · Slice volumes, binomial counts, and the exponential bound](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=197#L189)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=203#L173)

### L210 TwistingData.sum_finrank_deepForms_le

The size conditions give $h\ge1$, and the $kP_0^{3r}$ term in the lower bound gives $P_0^{3r}\le n<P_0^\ell$. Hence $3r<\ell$ and in particular $2r<L=2\ell$. This permits use of the high-cost monomial lemma for deep forms. Write $C(\beta)$ for the cost of monomial $\beta$. Restricting $V_d$ to the coefficients with $C(\beta)\ge d$ is injective, since a nonzero form in the kernel would contradict that lemma. Reversing the sum over $d<M$ counts each monomial at most $1+C(\beta)$ times. [High-cost monomial of a deep form](/proof/notes?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean#l21-twistingdataexists_le_weight_of_mem_deepforms) · [Lean source · Restriction to high-cost coefficients and exchanging the sums](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=224#L205)

Coordinate permutations preserve the count of all multihomogeneous monomials, so each coordinate at each letter has mean exponent $n/k$. Each coordinate is deep at exactly $L/2$ letters and has zero cost at the other letters. At the deep letters the cost per exponent is $1/P_0$ for the first $2r$ coordinates and $P_0^{-2r}$ for the remaining coordinates. Thus the mean cost is [Every coordinate is deep at half the letters](/proof/notes?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean#l13-twistingdatasum_deepindicator)

$$
\frac{Ln}{2k}\left(\frac{2r}{P_0}+\frac{k-2r}{P_0^{2r}}\right)
\le Ln\left(P_0^{-2r}+\frac{r^2}{kP_0}\right)\le z .
$$

Add the one initial count per monomial and multiply by the number of monomials. This gives $\sum_{d<M}\dim V_d\le(1+z)m_n^L$. [Lean source · Averaging over coordinate permutations and counting deep letters](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=233#L223)

[Lean source](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=233#L210)
