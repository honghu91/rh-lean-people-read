# Iwahori double-coset degrees and partial Satake sums

Over $E_w$, let $\mathcal O$ be the valuation ring, $\varpi$ a uniformizer, and $q$ the residue cardinality. Put $\Lambda=\mathcal O^N$, $K=\operatorname{GL}_N(\mathcal O)$, let $I$ be the pro-p Iwahori subgroup, and denote its normalized averaging operator by $P_I$. The basic double coset for index $j$ corresponds to lattices $M=g\Lambda$ with $\varpi\Lambda\subseteq M\subseteq\Lambda$ and residue dimension $j$ for $\Lambda/M$. [Classification of basic double cosets by residue subspaces](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l145-basicdoublecoset_eq)

### L24 iwahoriDegree

For the diagonal parameter $t$, define the complex scalar

$$
d(t)=\prod_{a<b}|t_b/t_a|_w.
$$

The local absolute value is normalized by $|\varpi|_w=q^{-1}$. For dominant parameters and $a<b$, each ratio $t_a/t_b$ is integral. The factors are the indices of their principal ideals. [Lean source · Product of absolute values over ordered pairs](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=24#L22)

### L29 hecke_dominant_eq_iwahoriDegree_smul

Suppose $t$ is dominant. The right $I$-cosets in $I D_t I$ have the form $kD_tI$. For $k\in I$, the Iwahori decomposition gives an upper unitriangular $u\in I$ with $D_t^{-1}u^{-1}kD_t\in I$, so we may use unitriangular representatives. For each $a<b$, choose a residue class $c_{ab}$ in $\mathcal O/(t_a/t_b)$. Use fixed lifts as the strictly upper triangular entries of $r(c)$, with $1$ on the diagonal. [Decomposition giving upper triangular representatives](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l320-exists_unipotent_conj_mem_proiwahori) · [Lean source · The finite quotient coordinates and the representatives](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=47#L26)

Fix $u$ and take the entries of $u^{-1}r(c)$ modulo $(t_a/t_b)$ for each $(a,b)$. This is an injective map of the finite product of residue classes into itself. To see this, induct on rows from last to first. If two outputs agree, the later rows have already been shown equal, including their fixed lifts. In the multiplication at $(a,b)$, the other contributions therefore cancel, leaving $r(c)_{ab}-r(c')_{ab}$. Thus the residue classes on row $a$ agree. Finiteness gives surjectivity, so there is exactly one $c$ with $D_t^{-1}u^{-1}r(c)D_t\in I$. Hence the $r(c)D_t$ represent the required right cosets once each. [Lean source · Uniqueness by descending induction on the rows](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=59#L40)

Each quotient has size $|t_b/t_a|_w$, so the total number of representatives is $d(t)$. On $I$-fixed $x$ the Hecke action sums the representative actions, and the sum is itself $I$-fixed. Apply $P_I$. Each term $P_I\rho(r(c))\rho(D_t)x$ becomes $P_I\rho(D_t)x$, giving $d(t)P_I\rho(D_t)x$. [Lean source · From the coset sum to the degree times the average](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=45#L34)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=59#L29)

### L61 coe_normAbsChar_locField

For $x\in E_w^\times$, the integer logarithm of the multiplicative valuation is $-\operatorname{ord}_w(x)$. The character $\operatorname{normAbsChar}$ raises $q$ to this exponent, which gives the local absolute value $\|x\|$. [Lean source · Normalization of the local absolute value](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=62#L61)

### L64 heckeCoset_mulSingle_zero_eq

The diagonal $t=(\varpi,1,\ldots,1)$ is dominant since $v(\varpi)<1$. In the degree product, each pair of the first coordinate with one of the $N-1$ later ones contributes $q$. Every other factor is $1$. The degree formula thus gives the Hecke operator $q^{N-1}P_I\rho(D_t)$ on the $I$-fixed space. [Degree formula for a dominant double coset](#l29-hecke_dominant_eq_iwahoridegree_smul) · [Lean source · Degree of the single-coordinate double coset](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=68#L64)

### L72 partialCosets

In the basic double coset of index $j$, keep those $g$ for which $g\Lambda$ contains the first $r$ standard basis vectors. The condition $e_b\in g\Lambda$ is equivalent to $g^{-1}e_b\in\Lambda$, or integrality of the first $r$ columns of $g^{-1}$. [Lean source · Lattice condition on the initial basis vectors](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=72#L70)

### L76 partialHecke

Let $T_j^r$ be the Hecke operator defined by the indicator of $\operatorname{partialCosets}(r,j)$. On $K$-fixed vectors it sums the actions of one right $K$-coset representative per lattice. [Lean source · Definition of the partial Hecke operator](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=76#L74)

### L78 mul_mem_partialCosets_iff

Right multiplication by $K$ preserves $g\Lambda$. Left multiplication by $P=\operatorname{blockParahoric}(i\mapsto\max(0,i+1-r))$ preserves the basic double coset. Modulo the maximal ideal, $P$ preserves the span of the first $r$ basis vectors. Since $g\Lambda$ already contains $\varpi\Lambda$, containing the first $r$ basis vectors is equivalent to its reduction containing that span. Thus left multiplication by $P$ preserves the lattice condition. Use inverse elements to get both equivalences. [Lean source · Left and right invariance of the partial cosets](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=86#L78)

### L88 hasFiniteCosets_partialCosets

The partial cosets lie in the basic double coset, which has finitely many right $K$-cosets by its description using subspaces over the finite residue field. Hence the partial indicator also has finite coset support. [Lean source · Finite support modulo the right level](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=90#L88)

### L94 partialHecke_zero_eq_heckeGL

For $r=0$ there are no required basis vectors, so the partial cosets are the full basic double coset and $T_j^0=T_j$. [Lean source · No column condition at index zero](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=95#L92)

### L97 partialHecke_top_eq_zero

For $r=N$ the lattice must contain all of $\Lambda$. The basic double coset also requires it to lie in $\Lambda$, so the lattice equals $\Lambda$. The positive codimension $j+1$ is impossible and the indicator is zero everywhere. [Lean source · Only codimension zero can contain the whole standard lattice](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=99#L97)

### L103 partialHecke_mem_levelSpace

If $x$ is fixed by $K$, then left multiplication by $P$ permutes the coset sum defining $T_j^r x$, by left $P$-invariance of the partial indicator. The result is $P$-fixed. [Stability of the partial cosets under the parahoric subgroup](#l78-mul_mem_partialcosets_iff) · [Lean source · Parahoric invariance of the output](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=104#L103)

### L106 partialHecke_zero_right

At $j=0$ the basic double coset is $K$ and gives only $\Lambda$, which contains every prescribed basis vector. Thus $T_0^r=T_0$, the identity on $K$-fixed vectors, giving $T_0^r x=x$. [Lean source · The zeroth operator is the identity on spherical vectors](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=108#L106)

### L115 partialHecke_hyperplane_count

Let $x$ be fixed by $K$. With zero-based indices take $b=D_t$, where $t_r=\varpi$ and every other coordinate equals $1$. Suppose the linear map $\psi$ satisfies $\psi\rho(k^{-1})=\psi$ for $k^{-1}\in I$ whenever $k$ has no off-diagonal entries outside row $r$. The identity is

$$
q^{N-1-r}\psi\big(\rho(b)T_j^{r+1}x\big)
=q^j\psi\big((T_{j+1}^r-T_{j+1}^{r+1})x\big).
$$

For a lattice $M=g\Lambda$, the lattice $b^{-1}M$ is counted by $T_j^{r+1}$ exactly when $M$ is counted by $T_{j+1}^r$ and all its coordinates in row $r$ belong to $\varpi\mathcal O$. The condition on row $r$ makes $b^{-1}M$ integral. Since $M$ contains $\varpi e_r$, the new lattice contains $e_r$, while the preceding $r$ basis vectors are unchanged. Both lattices contain the required $\varpi\Lambda$, and the determinant valuation changes by one. Conversely multiply back by $b$ to get the stated conditions. [Lean source · Comparing the lattices before and after diagonal multiplication](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=122#L112)

Choose a row $u$ over the residue field with its first $r$ entries zero, entry $r$ equal to $1$, and the later entries arbitrary. For each $u$, replace row $r$ of the identity by an integral lift, giving $n(u)\in I$. There are $q^{N-1-r}$ choices. By invariance of $\psi$, we may replace $\rho(b)$ with $\rho(n(u)^{-1}b)$ for each choice of $u$. After applying the lattice criterion and regrouping, the multiplicity of $M$ is the number of rows $u$ with $u|_{\bar M}=0$. [Lean source · Sum over rows and regroup by the resulting lattices](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=143#L123)

If $\bar M$ contains $e_r$, no such $u$ exists. Otherwise, taking coordinate $r$ is a nonzero linear functional on the annihilator of $\bar M$. That space has dimension $j+1$, with its first $r$ coordinates automatically zero since $\bar M$ contains the first $r$ basis vectors. The fiber where coordinate $r$ is $1$ has size $q^j$, the size of its kernel of dimension $j$. The lattices that contribute are exactly those in $T_{j+1}^r$ after removing those in $T_{j+1}^{r+1}$. This proves the formula. [Lean source · Counting one fiber of the coordinate functional](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=152#L136)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=152#L115)

### L159 IsExponent.apply_partialHecke

Let $(\operatorname{torusChar}(\theta),\ell)$ be an exponent, put $a_i=\theta_i(\varpi)$, and take $x$ fixed by $K$. The formula is

$$
\ell(T_j^r x)=q^{-\binom{j}{2}} e_j(a_r,\ldots,a_{N-1})\,\ell(x)
$$

The formula holds for $0\le r\le N$. For $j=0$ it follows from $T^r_0x=x$. For $r=N$ only codimension zero survives. Suppose $r<N$. The vector $T_j^{r+1}x$ is fixed by the parahoric subgroup in the left-invariance result. For the diagonal $b$, any pair of indices where dominance fails lies in the first $r+1$ coordinates of that parahoric, and the valuation gap is exactly one. The monomial translation formula therefore gives
$\ell(\rho(b)T_j^{r+1}x)=a_r q^{-(N-1-r)}\ell(T_j^{r+1}x)$。

Insert this into the hyperplane count and cancel the nonzero powers of $q$ to get

$$
\ell(T_{j+1}^r x)=\ell(T_{j+1}^{r+1}x)+q^{-j}a_r\ell(T_j^{r+1}x).
$$

The elementary symmetric sums satisfy $e_{j+1}(a_r,\ldots)=e_{j+1}(a_{r+1},\ldots)+a_r e_j(a_{r+1},\ldots)$. Since $\binom{j+1}{2}-\binom j2=j$, the normalized expressions satisfy the same recurrence. Descending induction from $r=N$ gives the formula. [Exponent formula for monomial translation](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l117-isexponentapply_monomial_translate) · [Lean source · The recurrence for elementary symmetric sums](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=168#L156)

### L173 partialHecke_dual

Suppose $r+i+j=N$ and let $D$ be diagonal with its first $r$ entries $1$ and the others $\varpi^{-1}$. For a lattice $M$ counted by $T_j^r$, take the dual $M^\vee=g^{-{\mathsf t}}\Lambda$ for the standard pairing. The first $r$ coordinates are integral since $M$ contains those basis vectors. The other coordinates lie in $\varpi^{-1}\mathcal O$ since $M$ contains $\varpi\Lambda$. Thus $D^{-1}M^\vee$ lies between $\varpi\Lambda$ and $\Lambda$ and contains the first $r$ basis vectors. Duality negates the exponent of the determinant and multiplication by $D^{-1}$ adds $N-r$. The new codimension is $N-r-j=i$. The operation $M\mapsto D^{-1}M^\vee$ is an involution, giving a bijection between the two sets of lattices.

In the sum for $T_j^r$ on the representation $\rho\circ(g\mapsto g^{-{\mathsf t}})$, reindex by this bijection. If $h\Lambda=D^{-1}M^\vee$, then $g^{-{\mathsf t}}$ and $Dh$ differ by a right $K$ factor and act alike on $K$-fixed $x$. Therefore the sum is $\rho(D)T_i^r x$. [Lean source · Inverse transpose and diagonal rescaling of the indicator](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=179#L170)
