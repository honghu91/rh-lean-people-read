# Bounding submodule indices by determinants

## Basic operations on recombinations

### L20 IndexDvd

Let $O$ be a commutative ring and let $M,N$ be submodules of a common $O$-module. The condition $\operatorname{IndexDvd}(M,N,z)$ says that for every finite family $(v_i)_{i=1}^n\subset M$ there is a matrix $A\in O^{n\times n}$ whose determinant divides $z$ and whose row combinations $\sum_j A_{ij}v_j$ belong to $N$. The definition includes $n=0$. [Lean source · Definition of index divisibility](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=20#L17)

### L24 IndexDvd.comap

Let $f:U\to V$ be linear with $f(M')\subseteq M$ and suppose that each $x\in M'$ satisfies $f(x)\in N\Rightarrow x\in N'$. Given a family $x_i\in M'$, apply $\operatorname{IndexDvd}(M,N,z)$ to the $f(x_i)$ to choose a matrix. Its combinations of the original family are in $M'$ and map into $N$ by linearity, so they belong to $N'$. The same determinant divides the same bound. [Lean source · Pulling back a recombination](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=25#L22)

### L28 IndexDvd.of_le

If $M\subseteq N$, use the identity matrix for every family. Its output vectors belong to $N$, and its determinant $1$ divides every $z$. [Lean source · Identity matrix witness](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=28#L27)

### L31 IndexDvd.trans

Given $\operatorname{IndexDvd}(M,N,z)$ and $\operatorname{IndexDvd}(N,P,a)$, first recombine the family $v$ into $N$ with $A$, and then into $P$ with $B$. The combined matrix is $BA$, with determinant $\det B\det A$, which divides $az=za$. [Lean source · Matrix multiplication and determinants](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=33#L30)

### L37 IndexDvd.map

Let $f:V\to U$ be linear, with $M'\subseteq f(M)+N'$ and $f(N)\subseteq N'$. Write the family $v_i\in M'$ as $f(x_i)+w_i$, with $x_i\in M$ and $w_i\in N'$. Apply $\operatorname{IndexDvd}(M,N,z)$ to the $x_i$ and use the same matrix on the $v_i$. The resulting first summands lie in $f(N)\subseteq N'$, and the second summands are combinations of vectors in $N'$, so they too lie in $N'$. This witnesses the pushed-forward index bound, with determinant dividing $z$. [Lean source · Decomposition as a sum of an image and the target submodule](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=41#L35)

### L46 IndexDvd.sup

Let $s$ be a finite set of indices, and suppose $\operatorname{IndexDvd}(M,f_i^{-1}(N'),z)$ holds for every $i$. Take a finite family in $N'+\sum_{i\in s} f_i(M)$ and decompose each vector into a component in $N'$ and components in the $f_i(M)$. Process the indices one by one. At step $i$ choose the matrix for the current family of preimages in $M$ for that index and act with it on the whole family. The processed components stay in $N'$, and the unprocessed preimages stay in $M$. At the end all components lie in $N'$. The determinants multiply and their product divides $z^{|s|}$. Use the identity for the empty set. [Lean source · Induction over the finite index set](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=48#L43)

### L50 IndexDvd.comp

Assume $f(M)\subseteq M$. Suppose the index from $M$ to $f(M)+aM$ divides $z$ and the index from $M$ to $N+aM$ divides $z'$. Push the second bound forward along $f$ with source $f(M)+aM$. Its enlarged target is valid since $f(N+aM)\subseteq f(N)+aM$. Compose with the first bound to obtain an index from $M$ to $f(N)+aM$ dividing $zz'$. [Lean source · Push forward and compose](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=51#L50)

## Indices of operators

### L55 HasType

Fix a scaling element $p\in O$, a truncation $s$, and a bound $c$. A linear operator $T$ satisfies $\operatorname{HasType}(p,M,s,T,c)$ if $T(M)\subseteq M$ and there is a nonnegative integer $\ell\le c$ such that $\operatorname{IndexDvd}(M,T(M)+p^sM,p^\ell)$ holds. Thus the definition records preservation of the integral module and the recombination bound modulo $p^s$. [Lean source · The two conditions on the operator](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=56#L53)

### L60 HasType.prod

An operator $T$ has `HasType` with bound $c$ when $T(M)\subseteq M$ and some nonnegative integer $\ell\le c$ bounds the index from $M$ to $T(M)+z^sM$ by divisibility by $z^\ell$. Consider a list whose operators $T_i$ have respective bounds $t_i$. The empty product is the identity, with witness exponent $0$. Every successive composition preserves $M$. The preceding composition rule with $a=z^s$ combines witnesses $z^{\ell_1}$ and $z^{\ell_2}$ into $z^{\ell_1+\ell_2}$. Induction gives the bound $\sum_i t_i$ for the product. [Lean source · Definition, list induction, and the composition lemma](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=64#L53)

### L68 IndexDvd.of_det_dvd

**Proposition.** Let $O$ be a valuation domain, let $A$ be a matrix on $O^d$, and suppose $\det A\mid z$ and $A(O^d)\subseteq N$. Then the index from $O^d$ to $N$ divides $z$.

**Proof.** If $z=0$, the zero matrix works. Otherwise $\det A\ne0$. Divisibility is a total preorder in a valuation domain. Pick a nonzero entry dividing every entry and use invertible row and column operations to clear its row and column. Inductively this reduces $A$ to $\mathrm{diag}(a_1,\ldots,a_d)$, with the product of the diagonal entries associated to $\det A$. The column operations preserve the image and the row operations are an invertible change of coordinates in the ambient module. Thus we may assume $A$ is diagonal.

Take a finite family of vectors and enforce coordinate divisibility one coordinate at a time. At coordinate $i$, leave the family as it is if every entry there is divisible by $a_i$. Otherwise some nonzero coordinate entry $x$ divides all the entries there and $a_i$, by total comparability of divisibility. Subtract multiples of its vector from the other vectors to make their entries in that coordinate $0$. To make the remaining entry divisible by $a_i$, multiply the pivot vector by $a_i/x$. The determinant of this recombination divides $a_i$. Every earlier coordinate condition is preserved because all entries of the recombination matrix lie in $O$. At the end, the vectors lie in $A(O^d)\subseteq N$ and the total determinant divides $\prod_i a_i$, hence divides $z$. Lean implements the recombination by block Hermite elimination. [Lean source · Block elimination over a valuation domain](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=73#L66)
