# Three estimates for the defect at a crystalline place

### L17 crystalline_defect_le

Let $L$ be crystalline, with allowed jumps $U'$. Pair $L$ against test lattices with allowed jumps $U$. The two sides share the low window $[-\eta,\eta]$. Their distant windows have opposite signs and width $W$, and start at $b+\delta$ or $G+\delta$ according as the letter is thick or thin. Write $r_L=\operatorname{rank}_O L$. Assume $j$ is an open embedding. The ramification index and residue degree $e,f$ of the Kummer chart satisfy $I=[G_\ell:j(\Gamma)]=ef$ and $e\le h$. The size conditions are $Q>0$, $99(Q^2+(W+1)Q+Q+W+m)\le h$, $99h^3\le G$, $99G(h^3+1)\le b$, $2\log(4b)<m$, $\delta<\eta$, and $99((\eta+W)Q+\eta+h)\le h^3$. Assume either that negative jumps in $U,U'$ all satisfy $2u\le-h$ and the low-window multiplicity of $L$ at every embedding is at most $\mu$, or that $U'$ is contained in $[-\eta,0]$ at every embedding. At thick positions and, if $ell>Q$, at all positions, thickness and sign are determined by the letters of the chart. Either the chart is unramified and $\ell\ge7$, or $\ell\le Q$ and the sign on letters is constant. At small primes assume also the exclusion of three successive thick letters with the short gaps used below. We bound the normalized length of the crystalline cocycles modulo those whose cup products with all crystalline test lattices are coboundaries. [Cup-product orthogonal submodule](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l72-liftcuporthogonal) · [Lean source · Hypotheses and conclusion](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=30#L11)

Put

$$
v=\lambda_{\mathrm{loss}}(h,b,\ell)
=v_\ell\!\left((2b)!\left(\prod_{\max(b-30h^3,0)<j\le b+30h^3} j\right)^{h^3}\right),
\qquad K=\left\lfloor\frac{2v}{Q}\right\rfloor .
$$

The factorial contributes $v_\ell((2b)!)\ge\lfloor2b/\ell\rfloor$, giving $2b<\ell(v+1)$. Also $2\log(4b)<m$ and $\ell\ge2$ imply $\lfloor\log_\ell H\rfloor+1\le m$ for $H\le4b$. The first bound compares the window sizes and the second bounds the exponent from the Frobenius steps. Aggregate jumps at coefficient embeddings by their Teichmüller letters to obtain the windows needed for the two sides. If a local criterion gives a uniform exponent $10^4 K x$ for every pairing, with $x\le m$, then $\ell^{10^4 K x}$ kills the whole defect module. The normalized length lemma gives the bound $I\cdot2r_L\cdot10^4 K x$, which is at most $Iy$. [Lean source · Factorial and uniform exponent bound](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=47#L31) · [Normalized defect-length lemma](/proof/notes?file=src%2FNew%2FSelmer%2FCrystallineRank.lean#l47-normlength_defect_le)

**Case one, $\ell\le Q$.** Enlarge the low window to $[-2G,2G]$, which also contains the smaller distant window. Use $9G$ as the total window bound for the cut-point estimates and let $J=\lfloor\log_\ell(h^3)\rfloor$. The assumptions exclude three thick letters with each successive Frobenius gap at most $J$ and ensure an unramified chart with $\ell\ge7$, or a constant sign. From $2v<Q(K+1)$, $2b<\ell(v+1)$, and the lower bound on $h$, deduce $2(b+\delta)<h^2K$. Then $e\cdot2(b+\delta)\le\ell^{J+1}K$. The bound $b\ge99G(h^3+1)$ ensures the width condition. Apply the sparse-thick-jump theorem for exponent $10^4K(J+1)$, with $J+1\le m$. [Lean source · Small primes](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=59#L48) · [Exponent for sparse thick jumps](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l253-liftkummerchartpairingsidesidepairingscaledcupbounds_sparse_thick)

**Case two, $\ell>Q$ and $h^3\le v$.** The chart is unramified and $\ell\ge7$. Use $2b<\ell(v+1)$ and $2v<Q(K+1)$ with the size assumptions to get $b+\delta<K\ell^2$, $2(G+\delta)<K\ell$, and the required width bound. Apply the unramified two-size theorem to the two distant windows. The resulting exponent is $10^4K(\lfloor\log_\ell(2(b+\delta))\rfloor+1)\le 10^4 K m$. [Lean source · Large valuation](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=64#L60) · [Two-size estimate](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l273-liftkummerchartpairingsidesidepairingscaledcupbounds_two_sizes)

**Case three, $\ell>Q$ and $v<h^3$.** Put $a=2(v+1)$. Because $2b<\ell(v+1)$ and $b$ is sufficiently large compared with $G h^3$, we have $\ell\ge9G$. This excludes nonzero multiples of $\ell$ in the prescribed windows near $0$ and $\pm(G+\delta)$. If there were such a multiple near $\pm(b+\delta)$, its absolute value would lie in $(b-30h^3,b+30h^3]$. The product defining $v$ would then gain at least $h^3$ from this factor, a contradiction. Thus the few-low-jumps criterion applies. [Lean source · Excluding multiples in the windows](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=69#L65)

If $v\ge\lfloor h/5\rfloor$ and the low-window multiplicity of each embedding is $\le\mu$, the criterion bounds the normalized length by $11f(\mu(a+1)+r_L(W+1))$. The size assumptions give $a+1\le6v$ and $W+1\le K$, and in the unramified case $I=f$. Hence this length is also bounded by $Iy$. If the conditions fail, the hypotheses give that $U'$ is contained in $[-\eta,0]$ at every embedding, or that $v<\lfloor h/5\rfloor$ and all negative jumps on both sides satisfy $2u\le-h$. In the latter case $a=2(v+1)\le2\lfloor h/5\rfloor<h/2$, so neither side has jumps in $[-a,0)$. In both cases the same criterion gives zero defect. Combining the cases yields

$$
\operatorname{normLength}_O\!\left(Z_f^1(L)/(Z_f^1(L)\cap Q_{\rm cup}^{\perp})\right)\le I\,y,
\qquad y\ge 10^5\bigl(r_L K m+\mu v\bigr),
$$

Here $Q_{\rm cup}$ is the class of crystalline test lattices with jumps constrained by $U$. [Lean source · Length bound or vanishing defect](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=74#L70) · [Few-low-jumps theorem](/proof/notes?file=src%2FNew%2FLift%2FExponentTheorems.lean#l69-liftkummerchartfew_low_jumps)

[Lean source](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=74#L17)
