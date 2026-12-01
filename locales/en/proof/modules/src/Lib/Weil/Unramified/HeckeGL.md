# Basic Hecke double cosets for the local general linear group

Let $F=E_w$ with ring of integers $\mathcal O$, maximal ideal $\mathfrak p=(\varpi)$, and residue field $k$. Write $N$ for the matrix size and $K=\operatorname{GL}_N(\mathcal O)$. The multiplicative valuation is normalized by $v(\varpi)=\exp(-1)$. The basic set $D_j$ is characterized by $g,\varpi g^{-1}\in M_N(\mathcal O)$ and $\operatorname{ord}_w(\det g)=j$. The integrality conditions give an inclusion of kernels after reduction, and the kernels classify the cosets used in the Hecke sum on $K$-fixed vectors. [Definition of the basic set](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l77-basicdoublecoset)

To construct a coset representative, lift the chosen invertible residue matrix to $K$. [Surjectivity of reduction for local integral invertible matrices](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l41-reducegl_surjective)

Use the finite coset sum on fixed vectors to compute the action of these representatives. [Abstract finite Hecke sum](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l54-heckefun_eq_sum)

## Principal congruence subgroups

### L19 Compactness of the local ring of integers

The completion at the finite place is a nonarchimedean local field. Its closed unit ball is the ring of integers, which is compact in the induced topology by compactness of that ball. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L19)

### L21 Compactness of the integral local general linear group

Record an invertible matrix and its inverse together. The integral invertible matrices identify with the closed set of integral matrix pairs $(g,h)$ satisfying $gh=hg=I$. The ambient finite product of compact integer rings is compact, so this set is compact and gives the compact topology on $K$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L21) · [General proof of compactness](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l50-iscompact_intgl)

### L28 localCongruence

The group of level $m$ is $K_m=\{g\in K:g-I\in M_N(\mathfrak p^{m+1})\}$. In other words, each entry of the difference has multiplicative valuation at most $\exp(-(m+1))$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=29#L26)

### L34 isOpen_localCongruence

The ring of integers is open in $F$. By discreteness the weak inequality $v(x)\le\exp(-(m+1))$ is equivalent to $v(x)<\exp(-m)$, an open ball condition. Imposing it on finitely many entries shows that $K_m$ is open. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=35#L34)

### L37 mem_localCongruence_zero

For $g\in K$, reduction is the identity precisely when each $g_{ab}-I_{ab}$ lies in $\mathfrak p$. This is the level-zero condition on the entries. Thus $g\in K_0$ exactly when $g$ comes from an integral invertible matrix whose reduction is $I$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=40#L37)

### L44 eventually_localCongruence_subset

For any neighborhood of $I$, choose a sufficiently small entrywise difference neighborhood in the invertible group. As $m$ increases, $\mathfrak p^{m+1}$ eventually lies in each given zero neighborhood. Imposing the entrywise conditions on the congruence subgroups therefore puts all of $K_m$ in the original neighborhood for sufficiently large $m$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=48#L42)

### L52 pow_pow_mem_localCongruence

Suppose a natural number $q$ maps into $\mathfrak p$ at $w$, and let $g\in K_0$. Induct on $r$ to show $g^{q^r}\in K_r$. The case $r=0$ is the hypothesis. Set $A=g^{q^r}$ and use

$$
A^q-I=(A-I)\sum_{a=0}^{q-1}A^a.
$$

Use the empty sum convention when $q=0$. The entries of the first factor lie in $\mathfrak p^{r+1}$. Since $A\equiv I\bmod\mathfrak p$, the second factor reduces to $qI=0$, so its entries lie in $\mathfrak p$. The product thus has entries in $\mathfrak p^{r+2}$, and $A^q$ is still in $K$. This completes the induction. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=58#L50)

## Residue kernels and double cosets

### L62 residueOrZero

For $x\in F$, take its image in $k$ if $x\in\mathcal O$, and assign zero otherwise. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=62#L60)

### L66 residueKer

For a matrix $Z$ with $N$ columns, apply L62 entrywise to form $\bar Z$. The residue kernel is the kernel of the column map $u\mapsto\bar Z u$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=66#L64)

### L68 residueOrZero_coe

An integral element comes with $v(x)\le1$, so the definition selects ordinary reduction. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L68)

### L70 residueOrZero_eq_zero

An integral element reduces to zero exactly when $v(x)<1$. Under $v(x)\le1$, this rules out $v(x)=1$. A nonintegral element has $v(x)>1$ and also maps to zero by definition. Taken together, the value in L62 is zero precisely when $v(x)\ne1$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=71#L70)

### L74 map_residueOrZero_mul

Suppose both factors have integral entries. Each matrix product entry is a finite sum of products in the ring of integers. The reduction ring homomorphism commutes with those sums and products, giving $\overline{ZY}=\bar Z\bar Y$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=77#L73)

### L79 card_sub_rank

Apply rank–nullity to $Z$. Its domain has dimension $N$, the number of columns, and the dimension of its image is the matrix rank. Therefore $\dim\ker Z=N-\operatorname{rk} Z$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=80#L79)

### L84 index_stabilizer_line

Let the field have $q$ elements. The $i$th column can be nonzero only at entry $i$ exactly when the matrix preserves the coordinate line $k e_i$. The general linear group acts transitively on lines, so the index of the stabilizer is the number of lines. Each has $q-1$ nonzero vectors, and the lines partition the $q^N-1$ nonzero vectors. The index is $\sum_{a=0}^{N-1}q^a$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=88#L82)

### L93 diagGL_mem_basicDoubleCoset

For a coordinate subset $S$, put $\varpi$ on the diagonal of $d$ at indices in $S$, and $1$ elsewhere. The matrix $d$ is integral, and $\varpi d^{-1}$ is integral because its diagonal entries are $1$ or $\varpi$. The determinant is $\varpi^{|S|}$, giving $d\in D_{|S|}$. Exactly the diagonal entries at $S$ reduce to zero, so the residue kernel is the sum of those coordinate lines and has dimension $|S|$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=97#L90)

### L101 mul_mul_mem_basicDoubleCoset

Let $g\in D_j$ and $k,k'\in K$. Then $kgk'$ is integral, and so is $\varpi(kgk')^{-1}=(k')^{-1}(\varpi g^{-1})k^{-1}$. The two $K$ determinants are units, so the product has determinant order $j$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=104#L101)

### L109 v_mul_inv_le_one_iff

Let $g\in D_j$ and let $Z$ have $N$ columns. If $Zg^{-1}$ is integral, then $Z=(Zg^{-1})g$ is integral, and $\bar Z=\overline{Zg^{-1}}\,\bar g$ implies $\ker\bar g\subseteq\ker\bar Z$.

Conversely, suppose $Z$ is integral and the kernels satisfy that inclusion. Set $C=\varpi g^{-1}$. The matrix $C$ is integral and satisfies $gC=\varpi I$, so the image of $\bar C$ lies in $\ker\bar g$ and $\bar Z\bar C=0$. Hence every entry of $ZC=\varpi Zg^{-1}$ is divisible by $\varpi$. Dividing by $\varpi$ gives integrality of $Zg^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=115#L106)

### L117 mul_inv_mem_Kw_iff

Let $g,g'$ lie in basic sets. Then $g(g')^{-1}$ belongs to $K$ precisely when it and its inverse $g'g^{-1}$ are integral. The preceding result applied in both directions gives mutual inclusion of the residue kernels. Thus $Kg=Kg'$ exactly when $\ker\bar g=\ker\bar g'$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=119#L117)

### L121 exists_residueKer_mul_eq

Suppose $U$ has the same dimension as $\ker\bar g$. Extend bases of the two subspaces to bases of the ambient space to get $\bar b\in\operatorname{GL}_N(k)$ carrying $U$ to $\ker\bar g$. Surjectivity of reduction lifts $\bar b$ to $b\in K$. Put $a=gb$. Then $a\in D_j$, $\ker\bar a=\bar b^{-1}\ker\bar g=U$, and $a^{-1}g=b^{-1}\in K$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=129#L121)

### L133 basicCosetRep

For a subspace $U$ of $k^N$, choose $\dim U$ coordinates. The corresponding diagonal matrix first gives an element of $D_{\dim U}$. Use L121 to prescribe its residue kernel and choose the resulting element as $\gamma_U$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=134#L131)

### L136 basicCosetRep_spec

Unpack the choice from L133. The first two properties of its witness are $\gamma_U\in D_{\dim U}$ and $\ker\bar\gamma_U=U$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=137#L136)

### L139 finrank_residueKer

For $g\in D_j$ put $U=\ker\bar g$. By construction $\gamma_U$ and $g$ have the same residue kernel. L117 gives $\gamma_U g^{-1}\in K$, so its determinant is a unit. Comparing determinant orders gives $\dim U=j$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=141#L139)

### L145 basicDoubleCoset_eq

Fix $g\in D_j$. Every $x\in D_j$ likewise has residue kernel of dimension $j$. Apply L121 to $g$ and $\ker\bar x$ to give $a=gb$ with $b\in K$ and $\ker\bar a=\ker\bar x$. By L117, $xa^{-1}\in K$. Hence $x=(xa^{-1})gb\in KgK$. L101 gives the other inclusion. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=148#L143)

### L150 le_card_of_mem_basicDoubleCoset

If $D_j$ is nonempty, L139 makes $j$ the dimension of one of the residue kernels. It is a subspace of $k^N$, so $j\le N$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=151#L150)

### L155 Finiteness of the residue subspaces

The field $k$ is finite, so the finite-dimensional coordinate space $k^N$ is finite. Each subspace is determined by its underlying subset, giving a finite type of subspaces. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L155)

### L157 transposeGL_mem_basicDoubleCoset

Transposition interchanges the entry indices and preserves integrality. It also commutes with inversion and preserves determinants, so it preserves all three defining conditions of $D_j$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=158#L157)

### L162 isBiInvariant_basicDoubleCoset

If $D_j$ is empty, its indicator is zero. If $D_j$ is nonempty, L145 writes it as $KgK$. The set is bi-invariant under $K$ and compact. Its image in the discrete coset space $\operatorname{GL}_N(F)/K$ is then compact and finite. Thus the indicator has finite coset support. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=165#L162) · [Double cosets of a compact open subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l40-isbiinvariant_doublecoset)

## Expansion on spherical vectors

### L172 heckeFun_basicDoubleCoset_inv

Let $u$ be fixed by $K$. By L117, L136 and L139, the cosets $Kg$ in $D_j$ correspond bijectively to the $j$-dimensional residue subspaces. Inversion gives the cosets $\gamma_U^{-1}K$ in $D_j^{-1}$, each with Hecke weight $1$. Since $\pi(gk)u=\pi(g)u$, evaluate the action at the chosen representatives. The indicator of the inverse double coset acts by $\sum_{\dim U=j}\pi(\gamma_U^{-1})u$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=176#L169) · [General Hecke sum on a fixed vector](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l54-heckefun_eq_sum)

### L181 heckeGL_eq_sum

Define $a(g)=(g^{-1})^{\mathsf T}$, a group automorphism preserving $K$. By L157, $1_{D_j}(a(g))=1_{D_j}(g^{-1})$. Thus the inverse double coset sum of L172 in $\pi\circ a$ equals the sum over $D_j$ in $\pi$. Since $a(\gamma_U^{-1})=\gamma_U^{\mathsf T}$, we obtain

$$
T_ju=\sum_{\substack{U\le k^N\\\dim U=j}}\pi(\gamma_U^{\mathsf T})u .
$$

[Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=185#L178)

### L190 heckeGL_dual

Suppose $N=i+j$ and put $s=\varpi I$. For $g\in D_i$, the matrix $h=sg^{-1}$ is integral and $\varpi h^{-1}=g$ is integral. The determinant has order $N-i=j$. The same transformation is an involution, so $D_j=sD_i^{-1}$. Left translation of the Hecke support applies $\pi(s)$ to the sum. Thus the action of the inverse of $D_i$ followed by $\pi(s)$ is $T_j$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=193#L187) · [Left translation of a Hecke operator](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l78-apply_heckefun)

### L195 heckeGL_zero

In L181 the only zero-dimensional subspace is $\{0\}$. Its transposed representative belongs to $D_0$, so it is integral with unit determinant and lies in $K$. It fixes $u$, giving $T_0u=u$. [Lean source](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=197#L195)
