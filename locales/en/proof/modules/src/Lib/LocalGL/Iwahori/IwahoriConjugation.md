# Twisted diagonalization in a strictly dominant Iwahori double coset

Let $F$ be a discretely valued field, $v$ its multiplicative valuation, and $I$ its pro-p Iwahori subgroup. Its elements are invertible integral matrices that reduce to upper triangular matrices with all diagonal entries equal to $1$. The diagonal entries have valuation $1$ and the entries below the diagonal have valuation strictly less than $1$. [Matrix conditions for the pro-p Iwahori subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l273-mem_proiwahori)

### L18 iwahoriDoubleCoset

For a tuple of nonzero entries $t=(t_i)$, write $D_t=\operatorname{diag}(t)$. Define the double coset $I D_t I$ to consist of the products $k_1 D_t k_2$ with $k_1,k_2\in I$. [Lean source · Double coset of a diagonal matrix](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=19#L16)

### L21 diagGL_mem_proIwahori

The off-diagonal conditions hold automatically for a diagonal matrix. If $v(t_i-1)<1$, the nonarchimedean equality gives $v(t_i)=1$. The matrix is integral and invertible over the valuation ring with all diagonal entries congruent to one. The converse is the diagonal condition itself. [Lean source · Compare a diagonal entry to $1$](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=22#L21)

### L24 map_mem_proIwahori_iff_of_isEquiv

When the valuation pulled back by the ring homomorphism is equivalent to the original valuation, both give the same $\le1$ and $<1$ tests. Apply these tests to the entries and to the diagonal entries minus $1$ to see that the mapped matrix belongs to the pro-p Iwahori subgroup exactly when the original one does. [Lean source · Transport the valuation inequalities in the definition](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=25#L24)

### L29 eventually_v_mul_pow_le_one

If the $v(t_i)$ are strictly increasing, then $i<j$ gives $v(t_i/t_j)<1$. Hence $(t_i/t_j)^k$ tends to zero, and so does its product with the fixed $a_{ij}$. The valuation ring is an open neighborhood of zero, so this product is eventually integral. There are only finitely many pairs, so one bound on $k$ suffices for all $i<j$. [Lean source · Convergence of the powers and the finite intersection of the conditions](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=33#L29)

### L35 eventually_pow_mul_mem_dominantTorus

Take $a_{ij}=s_i/s_j$ in the preceding lemma. The conclusion becomes $v(t_i^k s_i)\le v(t_j^k s_j)$ for every $i<j$, so $t^k s$ eventually belongs to the dominant diagonal monoid. [Lean source · Turn integrality into comparison of the diagonal valuations](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=37#L35)

### L42 exists_twisted_conj_diag

Assume the valuation ring is compact and $\sigma:F\to F$ is a continuous valuation-preserving field endomorphism inducing a surjection on the general linear group of the given rank. Let $D=D_t$, suppose the $v(t_i)$ are strictly increasing, and take $g\in I D I$. For $j\in\mathbb Z$, define

$$
H_j=\{h:D^jhD^{-j}\in I\},\qquad X(k)=D^{-1}k^{-1}g\,\sigma(k)
\quad(k\in I).
$$

Membership in $H_j$ is tested entry by entry using the valuation, the valuations of the ratios $t_a/t_b$, and the unit diagonal condition. Since $\sigma$ preserves the valuations, $\sigma(h)\in H_j$ holds exactly when $h\in H_j$. [Lean source · Define the conjugate subgroups and check the equivalence under $\sigma$](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=49#L42)

**Extend the interval to the right.** When $g=k_1Dk_2$, we have $X(k_1)=k_2\sigma(k_1)\in H_0$. Suppose $X(k)\in H_j$ for $0\le j\le y$. The Iwahori factorization gives an upper unitriangular $u\in I$ with $u^{-1}X(k)\in H_{-1}$. Dominance of $D$ gives $u\in H_j$ for all $j\ge0$. By surjectivity choose $z$ with $\sigma(z)=u^{-1}X(k)$. Using the membership equivalence, the conditions give $z\in H_{j-1}$ for $0\le j\le y+1$, in particular $z\in I$. Replace the original element by $kz^{-1}$. Then

$$
X(kz^{-1})=D^{-1}zD\,u\in H_j\qquad(0\le j\le y+1).
$$

[Upper unitriangular factorization and conjugation by a dominant diagonal](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l320-exists_unipotent_conj_mem_proiwahori "Starts at the first subsection for these definitions or lemmas") · [Lean source · Use surjectivity to extend the right endpoint by one](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=59#L50)

**Extend the interval to the left.** If $X(k)\in H_j$ for $-x\le j\le y+1$, take $z=D X(k)D^{-1}\in I$. Then

$$
X(kz)=D^{-1}z^{-1}D X(k)\sigma(z)=\sigma(z).
$$

The relation $z\in H_j$ is equivalent to $X(k)\in H_{j+1}$, so the new condition holds for $-(x+1)\le j\le y$. Thus there is a suitable $k$ for every finite integer interval. [Lean source · Conjugate $X(k)$ once and extend the left endpoint](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=61#L59)

**Take a cluster point satisfying all the conditions.** The group $I$ is compact, $X$ is continuous, and every $H_j$ is closed. Choose $k_m$ for $[-m,m]$ and take a cluster point $k$. For each fixed index the condition $X(k_m)\in H_j$ holds eventually, so $X(k)$ belongs to every $H_j$. If $a\ne b$ and $X(k)_{ab}\ne0$, its valuation after conjugation by $D^j$ is $v((t_a/t_b)^j)v(X(k)_{ab})$. Since $v(t_a/t_b)\ne1$, the powers in one direction eventually make it greater than $1$, contradicting membership in $I$. Thus $X(k)=D_d$ is diagonal and $D_d\in I$ by $H_0$. The definition of $X(k)$ now gives $k^{-1}g\sigma(k)=D_{td}$. [Lean source · Take a cluster point by compactness and exclude off-diagonal entries](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=70#L62)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=70#L42)
