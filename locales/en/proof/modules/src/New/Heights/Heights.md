# Heights indexed by embeddings and the product formula

### L17 PrimePadicIso

An index is a pair $\iota=(p,\jmath)$, where $p$ is prime and $\jmath:\mathbb C\simeq\overline{\mathbb Q}_p$ is a field isomorphism. All such isomorphisms for a given $p$ are included. [Lean source · Embedding indices](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=17#L15)

### L21 HeightLe

A family $y$ has height bound $c$ if there are a nonzero auxiliary number $H$, a real number $\alpha$, and local bounds $e_p$ satisfying the following inequalities.

$$
|\sigma H|\le e^\alpha,\qquad
|\jmath(H y_\iota)|_p\le e^{e_p},\qquad
\alpha+\sum_{p<M}e_p\le c .
$$

The first holds for every automorphism $\sigma$ of the complex field, the second for every $\iota$, and the third for all sufficiently large integers $M$, with the sum restricted to primes. [Lean source · Definition of the height bound](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=23#L19)

## The product formula and operations on heights

### L28 log_product_formula

Let $q=a/b$ be a reduced fraction with $b>0$ and $M>\max(|a|,b)$. If $q\ne0$, prime factorization of $|a|$ and $b$ gives $|q|=\prod_{p<M}p^{v_p(q)}$. Since $|q|_p=p^{-v_p(q)}$, taking logarithms yields the product formula.

$$
\log|q|+\sum_{p<M}\log|q|_p=0.
$$

Lean's real logarithm satisfies $\log q=\log|q|$. When $q=0$, Lean uses $\log0=0$ and $|0|_p=0$, so every term in the identity is zero. [Lean source · Expand the numerator and denominator separately](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=30#L25)

### L36 HeightLe.mono

Suppose $y$ has height bound $c$, with $c'\ge c$ and $|\jmath(y'_\iota)|_p\le|\jmath(y_\iota)|_p$. Keep the witnesses $H,\alpha,e_p$. Multiplication by $|\jmath(H)|_p$ preserves the local inequalities. The complex inequalities are unchanged, and the upper bound $c$ can be enlarged to $c'$. Thus $y'$ has height bound $c'$. [Lean source · Use the same witnesses](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=37#L34)

### L42 HeightLe.of_le

Suppose $|\jmath(y_\iota)|_p\le e^{e_p}$ and $\sum_{p\in T}e_p\le c$ for each finite set $T$ of primes. Take $H=1$ and $\alpha=0$. The first hypothesis gives the local condition. Each truncated sum is a special case of the finite-set bound. [Lean source · Choose auxiliary number 1](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=43#L39)

### L47 HeightLe.mul

Suppose $H,\alpha,e_p$ and $K,\beta,f_p$ witness the height bounds $c,c'$ for the two families $y,y'$, respectively. For $yy'$ choose $HK\ne0$, $\alpha+\beta$, and $e_p+f_p$. Multiplicativity gives the complex and local bounds. Take $M$ beyond both original thresholds, so both truncated sum bounds hold. Adding them gives height bound $c+c'$. [Lean source · Multiply and choose a common threshold](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=50#L45)

### L54 HeightLe.prod

Let $S$ be finite, and suppose each $y_i$ has height bound $c_i$. Induct on the finite set. The empty product is $1$ and has witnesses $H=1$ with all bounds $0$. For the induction step, apply the multiplication lemma to the existing product and the new factor. This gives height bound $\sum_{i\in S}c_i$ for $\prod_{i\in S}y_i$. [Lean source · Induction over a finite set](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=55#L52)

### L59 HeightLe.pow

If $y$ has height bound $c$, apply the finite product result to the same family $y$ on an index set of cardinality $n$. Thus $y^n$ has height bound $nc$. The case $n=0$ uses the empty product. [Lean source · A special case of the finite product result](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=60#L57)

## Height of a constant family

### L65 HeightLe.nonneg

**Proposition.** If the constant family $1$ has height bound $c$, then $c\ge0$.

**Proof.** Take witnesses $H\ne0,\alpha,e_p$ for the height bound. At $p=2$, the second inequality bounds the absolute value of $H$ uniformly over all field isomorphisms to $\overline{\mathbb Q}_2$. The algebraicity criterion implies $H$ is algebraic. Set $K=\mathbb Q(H)$, $d=[K:\mathbb Q]$, and $q=N_{K/\mathbb Q}(H)\ne0$. [Lean source · Infer algebraicity using one prime](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=68#L65) · [Lemma · Uniform local boundedness](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l17-isalgebraic_of_padic)

In $\mathbb C$ or $\overline{\mathbb Q}_p$, write $q$ as the product of the $d$ images of $H$ under the embeddings. Each embedding of $K$ extends to an automorphism of the complex field or to the corresponding field isomorphism. This gives the following inequalities.

$$
\frac{\log|q|}{d}\le\alpha,\qquad
\frac{\log|q|_p}{d}\le e_p .
$$

Choose $M$ large enough to include all finite-place contributions of $q$ and exceed the threshold for the height witnesses. Apply the rational product formula to $q$ and divide by $d$ to obtain $0\le\alpha+\sum_{p<M}e_p\le c$. [Lean source · Use the field norm to combine the embeddings](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=77#L69) · [Lemma · Extending embeddings](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l38-exists_ringequiv_extend)

[Lean source](/?file=src%2FNew%2FHeights%2FHeights.lean&view=source&end=77#L65)
