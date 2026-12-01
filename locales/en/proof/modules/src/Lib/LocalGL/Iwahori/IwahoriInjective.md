# The adjacent Hecke relation and injectivity of dominant operators

Let $I$ be the pro-p Iwahori subgroup and $P_I$ the normalized average over $I$. Write $U_{ab}(c)=1+cE_{ab}$, $D_t=\operatorname{diag}(t)$, and let $P_\sigma$ be a permutation matrix. The normalized dominant operator $U_t=P_I\rho(D_t)$ acts on the $I$-fixed vectors and is multiplicative on the monoid of dominant diagonals. [Monoid action of the dominant averages](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l333-iwahori_operator_mul "Starts at the first subsection for these definitions or lemmas")

### L20 mem_blockParahoric

Fix the block-index function $c$. Membership means that $g$ is an invertible integral matrix and that its entry $(i,j)$ is in the maximal ideal whenever $c(j)<c(i)$. This is block upper triangularity of the reduction in the order given by $c$. [Lean source · Reduction condition by block indices](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=21#L20)

### L24 mem_proIwahori_iff_blockParahoric

With $c(i)=i$, the parahoric condition means that the matrix is invertible over the valuation ring and has zero entries below the diagonal after reduction. Imposing $v(g_{ii}-1)<1$ on each diagonal entry $g_{ii}$ gives exactly the pro-p Iwahori subgroup. [Lean source · Triangular and diagonal conditions for the pro-p Iwahori subgroup](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=25#L24)

### L31 conj_monomial_mem_blockParahoric

Let $g\in P_d$ have diagonal entries in $S$, and take $h=P_\sigma D_t$. The $(a,b)$ entry of the conjugate is $t_a^{-1}g_{\sigma(a),\sigma(b)}t_b$. For a nonzero middle entry, the $P_d$ condition bounds its logarithmic valuation by $-[d(\sigma b)<d(\sigma a)]$. The hypothesis $\log v(t_b)+[c(b)<c(a)]\le\log v(t_a)+[d(\sigma b)<d(\sigma a)]$ therefore bounds the conjugated entry by $-[c(b)<c(a)]$ in logarithmic valuation. A zero entry satisfies the condition automatically. Conjugation preserves the unit determinant, so the matrix remains invertible over the valuation ring. The diagonal entries are only permuted and remain in $S$. Thus $h^{-1}gh\in P_c$ with the required diagonal condition. [Lean source · Entrywise valuation under monomial conjugation](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=37#L28)

### L40 transvectionGL_apply_permGL_inv

Suppose $x$ is fixed by $I$, $\sigma(a)<\sigma(b)$, and $c$ is integral. The conjugate $P_\sigma U_{ab}(c)P_{\sigma^{-1}}=U_{\sigma(a),\sigma(b)}(c)$ is upper unitriangular in $I$. It fixes $x$, so $U_{ab}(c)$ fixes $\rho(P_{\sigma^{-1}})x$. [Lean source · Transporting an integral transvection by a permutation](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=42#L40)

### L45 proIwahori_le_blockParahoric

If $c(j)<c(i)$ always implies $j<i$, then the entries required by $P_c$ to lie in the maximal ideal are strictly below the diagonal. The subgroup $I$ already satisfies those conditions and consists of invertible integral matrices, so $I\subseteq P_c$. [Lean source · Comparing the constrained entries below the diagonal](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=46#L45)

### L49 swap_mul_transvectionGL

Let $s$ exchange $a,b$ and let $u$ be a unit. The identity acts only on those two coordinates. In the order $(a,b)$, the block of $P_sU_{ab}(u)$ is $\left(\begin{smallmatrix}0&1\\1&u\end{smallmatrix}\right)$. Multiplying the factors gives

$$
P_s U_{ab}(u)
=U_{ab}(u^{-1})\operatorname{diag}_{a,b}(-u^{-1},u)U_{ba}(u^{-1}),
$$

with all other diagonal entries equal to $1$. [Lean source · Multiplying the two-by-two blocks](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=52#L49)

### L55 exists_swap_conj_mem_proIwahori

For adjacent $a,b$ with $a<b$ and $g\in I$, choose $c=-g_{ab}/g_{aa}$, which is integral. Right multiplication by $U_{ab}(c)$ kills entry $(a,b)$ and changes the diagonal at $b$ by $c g_{ba}$ in the maximal ideal. Swapping rows and columns $a,b$ now reverses only this pair of positions. The cleared entry becomes zero below the diagonal and all other lower triangular and principal diagonal conditions persist. The conjugate lies in $I$. [Lean source · Clear the entry before swapping adjacent coordinates](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=61#L55)

### L66 quadratic_relation

Let $a<b$ be adjacent, set $s=(a\,b)$, and suppose $\phi$ is invariant under the action of $I$. Let $x$ be fixed by $U_{ba}(\mathcal O_F)$ and assume every unit $u$ gives the same value $\phi(\rho(D)x)=C$ for the diagonal $\operatorname{diag}_{a,b}(-u^{-1},u)$, denoted by D. Write $q$ for the residue-field cardinality.

If $w\in\mathcal O_F$ reduces to zero, then $P_s U_{ab}(w)P_s^{-1}=U_{ba}(w)\in I$, so $\phi(\rho(P_s U_{ab}(w))x)=\phi(\rho(P_s)x)$. If $w$ is a unit, use the two-coordinate factorization. Its left factor lies in $I$ and its right factor fixes $x$, giving the value $C$. [Lean source · The values for zero and nonzero residues](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=75#L63)

For each $k\in I$, the adjacent conjugation lemma gives $P_s k=k' P_sU_{ab}(-z)$ with $k'\in I$ and $z$ integral. Let $r$ run through residue representatives. The value $\phi(\rho(P_s k U_{ab}(r))x)$ depends on the residue of $r-z$. One residue is zero, and the other $q-1$ give $C$. Average over $k\in I$. Since $U_{ab}(r)\in I$, right translation by it is absorbed by the average. Hence

$$
q\,\phi(\rho(P_s)P_Ix)=\phi(\rho(P_s)x)+(q-1)C.
$$

[Lean source · Sum over the residue classes and take the compact average](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=81#L76)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=81#L66)

### L85 exists_iwahoriHeckeHom_injective

For each cut $a$ define $s_a$ with coordinate $i$ equal to $\varpi^{-1}$ for $i\ge a$ and $1$ elsewhere. These diagonals are dominant, and coordinate $i$ of $t=\prod_a s_a$ has valuation $\exp(i+1)$, so it is strictly dominant. By multiplicativity of $U_t$ on the dominant torus, it suffices to prove injectivity of each $U_{s_a}$. [Lean source · Strict dominance by multiplying the step diagonals](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=91#L83)

Suppose $x$ is fixed by $I$ and $U_{s_a}x=0$. Put $n=P_{\mathrm{cyc}(a)^{-1}}D_{s_a}$, where the inverse cyclic permutation moves the first $a$ indices to the end and preserves order within both blocks. For $k\in I$, conjugation to $n^{-1}kn$ preserves the triangular and principal diagonal conditions within each block. Across the blocks, lower entries move above the diagonal and are multiplied by $\varpi^{-1}$, so they are still integral. Upper entries move below the diagonal and are multiplied by $\varpi$, so they lie in the maximal ideal. Hence $n^{-1}kn\in I$, and $z=\rho(n)x$ is also $I$-fixed. At $\sigma=\mathrm{cyc}(a)^{-1}$ we have $P_I\rho(P_{\sigma^{-1}})z=P_I\rho(D_{s_a})x=0$. [Lean source · Valuations after the cyclic permutation](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=98#L91)

Suppose the average vanishes for some $\sigma$, and $\sigma$ has an inversion at adjacent $i<j$. Put $z'=\rho(P_{\sigma^{-1}})z$. The integral $U_{ji}$ fix $z'$ because the conjugated matrix unit is upper triangular. Diagonal units normalize $I$, so moving their action through $P_I$ still gives zero. Apply the quadratic relation with $\phi=P_I$ and $C=0$. From $P_Iz'=0$ we get $P_I\rho(P_{(i\,j)})z'=0$, transferring vanishing to $\sigma(i\,j)$. Repeatedly removing inversions of $\sigma$ reaches the identity, giving $0=P_Iz=z$. Invertibility of $\rho(n)$ gives $x=0$. [Sorting by adjacent swaps](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l88-exists_antitone_of_swap) · [Lean source · Propagating vanishing by the quadratic relation](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=101#L96)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=101#L85)

### L103 IsExponent.apply_compactMean

The exponent functional $\ell$ satisfies the formula for dominant diagonals. Taking the diagonal $1$, both $\rho(1)$ and the value of the exponent character at $1$ act as the identity. Thus $\ell(P_Iz)=\ell(z)$. [Lean source · The exponent formula at the identity](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=104#L103)

### L106 IsExponent.apply_proIwahori

For $k\in I$, normalized compact averaging over $I$ satisfies $P_I\rho(k)=P_I$. Apply the previous identity at $\rho(k)z$ and at $z$ to insert or remove the average, giving $\ell(\rho(k)z)=\ell(z)$. [Lean source · Iwahori invariance of the exponent functional](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=107#L106)

### L110 IsExponent.apply_diagGL_unit

If $v(t_i)=1$ for every $i$, $D_t$ normalizes $I$ by scaling off-diagonal entries by unit ratios. The invariance of $\ell$ under $I$ lets us insert $P_I$ on the input in $\ell(\rho(D_t)z)$. A diagonal with unit entries is itself dominant, so the exponent formula gives $\ell(\rho(D_t)z)=\xi(t)\ell(z)$. [Lean source · Evaluating the exponent on diagonal units](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=112#L110)

### L117 IsExponent.apply_monomial_translate

Let $y$ be fixed by $K$. Assume $K$ contains the elements of $P_c$ with diagonal congruent to $1$ modulo the maximal ideal, and fix a permutation $\sigma$. For every $\sigma(b)<\sigma(a)$, assume either $v(t_{\sigma(b)})\le v(t_{\sigma(a)})$, or $c(a)\le c(b)$ and $v(t_{\sigma(b)})\le e\,v(t_{\sigma(a)})$. We prove $\ell(\rho(D_tP_\sigma)y)=\xi(t)\ell(\rho(P_\sigma)y)$. Here $e=\exp(1)$ is one positive step in the value group. [Lean source · Dominance and level assumptions for monomial translation](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=121#L114)

Fix an arbitrary dominant $d$ and let $s=1$ or $s=t$. For $k\in I$, use the Iwahori decomposition $k=u b$, with $u$ upper unitriangular in $I$ and $b$ lower triangular in $I$. Since $d$ is dominant, $D_d uD_d^{-1}\in I$ and can be dropped against $\ell$. The monomial conjugation criterion gives $(D_sP_\sigma)^{-1}b(D_sP_\sigma)\in P_c$ with diagonal still congruent to $1$, so it fixes $y$. Indeed, strictly lower nonzero entries of $b$ have valuation less than $1$. The first comparison preserves this bound. The second uses at most one valuation step, and its block condition allows an integral entry. Consequently

$$
\ell(\rho(D_d k D_s P_\sigma)y)=\ell(\rho(D_d D_s P_\sigma)y).
$$

Averaging over $k$ and applying the exponent formula for $\ell$ shows that the right side equals $\xi(d)\ell(\rho(D_sP_\sigma)y)$. [Lean source · Removing the average using Iwahori invariance](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=126#L122)

Choose strictly dominant $r$ and take $m$ large enough that $r^m t$ is also dominant. Compute the same value using $d=r^m,s=t$ and $d=r^m t,s=1$. Use $\xi(r^m t)=\xi(r^m)\xi(t)$ and cancel the nonzero factor $\xi(r^m)\ne0$ to obtain the result. [A large strictly dominant power makes a fixed diagonal dominant](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean#l35-eventually_pow_mul_mem_dominanttorus) · [Lean source · Cancelling the character of the auxiliary dominant power](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=129#L127)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=129#L117)
