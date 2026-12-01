# Rank of crystalline cocycles and the normalized length of a defect

### L22 matrixLattice

Given a matrix representation $\rho:\Gamma\to\operatorname{Mat}_n(R)$, let the group act on $R^n$ by matrix multiplication. This gives the corresponding $R$-lattice. [Lean source](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=23#L20)

### L28 finrank_crysCocycles_eq_add_neg_jumps

Let $j(\Gamma)$ be the Galois group of the completion determined by the embedding $e:E\hookrightarrow\overline{\mathbb Q}_\ell$, and assume $L$ is potentially crystalline. Put $I=[G_\ell:j(\Gamma)]$ and $d_O=[O:\mathbb Z_\ell]$. Let $J_\sigma$ be the multiset of jumps associated to the complex embedding $\sigma$. After restriction of scalars, the Bloch–Kato rank formula gives

$$
d_O\operatorname{rank}_O Z_f^1(L)
=d_O\operatorname{rank}_O L
+ I\sum_{\gamma:O\hookrightarrow\mathbb C_\ell}\#\{\text{negative jump at }\gamma\}.
$$

The multiset of jumps after restriction of scalars is the sum of the multisets at the coefficient embeddings $\gamma$. [Bloch–Kato rank formula](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean#l37-cryscocyclesfinrank_eq) · [Lean source · Restriction of scalars](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=38#L25)

The image of $G_\ell$ under $\sigma=\iota_\ell^{-1}g^{-1}e$ has exactly $I$ elements. Choose group representatives $\tilde g_\sigma,s_\gamma$ for these $\sigma$ and the coefficient embeddings $\gamma$, respectively. Count negative jumps at $\tilde g_\sigma s_\gamma$ and sum over both indices. For fixed $\sigma$, left multiplication by $\tilde g_\sigma$ permutes the coefficient embeddings. For fixed $\gamma$, right multiplication by $s_\gamma$ permutes the image of the complex embeddings. Thus the same double sum equals $d_O\sum_\sigma\#\{u\in J_\sigma:u<0\}$. Substituting and dividing by $d_O$ gives

$$
\operatorname{rank}_O Z_f^1(L)=\operatorname{rank}_O L+\sum_\sigma\#\{u\in J_\sigma:u<0\}.
$$

[Lean source · Exchanging the sums over both kinds of embedding](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=42#L32)

[Lean source](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=42#L28)

### L47 normLength_defect_le

Suppose $L$ is potentially crystalline and $\ell^k Z_f^1(L)\subseteq S$. The defect module $Z_f^1(L)/(Z_f^1(L)\cap S)$ is a quotient of $Z_f^1(L)/\ell^kZ_f^1(L)$. Crystalline cocycles form a finitely generated torsion-free module, hence a free module over the discrete valuation ring $O$. The normalization gives $O/\ell O$ length $1$, so the latter quotient has normalized length $k\operatorname{rank}_O Z_f^1(L)$. [Finite generation of crystalline cocycles](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean#l95-cryscocyclesfg) · [Lean source · Quotient length from the annihilating power](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=53#L44) · [Definition of normalized length](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean#l54-coeffringnormlength)

Let $I=[G_\ell:j(\Gamma)]\ge1$. After restriction of scalars, the number of negative jumps is at most the total rank of the lattice. The Bloch–Kato formula then gives $\operatorname{rank}_O Z_f^1(L)\le(1+I)\operatorname{rank}_O L\le2I\operatorname{rank}_O L$. If $2k\operatorname{rank}_O L\le y$, the normalized length of the defect is at most $Iy$. [Lean source · Rank bound](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=56#L54)

[Lean source](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=56#L47)
