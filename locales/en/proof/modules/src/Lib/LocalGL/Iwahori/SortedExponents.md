# Adjacent swaps and sorting of Iwahori exponents

Write $I$ for the pro-p Iwahori subgroup and $P=P_I$ for the normalized average over it. For a diagonal $t$ put $A_t=\rho(D_t)P$. For dominant $t$ the operators $PA_t$ form a commuting monoid action on $I$-fixed vectors. An exponent $(\xi,\ell)$ satisfies $\ell A_t=\xi(t)\ell$ for such $t$. For residue-field cardinality $q$ and $|\varpi|=q^{-1}$, use indices starting at $0$. The normalization is

$$
\operatorname{torusChar}(\theta)(t)=\prod_i\theta_i(t_i)|t_i|^{N-1-i}.
$$

[Exponent condition and common eigenvectors](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l244-isexponent "Starts at the first subsection for these definitions or lemmas") · [Normalization of the diagonal character](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l259-toruschar)

### L30 IsExponent.exists_sorted

Suppose $x$ is fixed by $I$, that diagonal units act on it by $\tau$, and that permutations preserving the coordinate unit characters act on $x$ by scalars. Take an exponent $(\operatorname{torusChar}(\theta),\ell)$ with $\ell(x)\ne0$. We seek a permutation $\sigma$ for which $|\theta_{\sigma(i)}(\varpi)|$ is nonincreasing, and a corresponding exponent nonzero on $\rho(P_{\sigma^{-1}})x$.

**Construct the exponent after a swap.** Suppose we have $\sigma$ and an exponent $(\xi,\ell)$ with $\xi=\operatorname{torusChar}(\theta\circ\sigma)$ and $\ell(\rho(P_{\sigma^{-1}})x)\ne0$. For adjacent $i<j$, put $s=(i\,j)$, $\pi=\sigma s$, and $y=\rho(P_{\pi^{-1}})x$. Write $\lambda=\ell\circ\rho(P_s)$ and $L=\lambda P$, so $\lambda(y)\ne0$. The new character is

$$
\xi'(t)=\xi(t\circ s)|t_i/t_j|.
$$

The modulus factor is due to the difference $1$ between the normalization exponents $N-1-i$ and $N-1-j$. Put $w_k=\varpi$ for $k<j$ and $w_k=1$ for $k\ge j$. This diagonal is dominant, with $w_j/w_i=\varpi^{-1}$. [Lean source · The modulus factor from swapping two coordinates](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=48#L30)

For dominant $t$, let $r(t)=\log v(t_j/t_i)\ge0$. If $r(t)\le1$, the monomial translation formula gives $\lambda A_t=\xi(t\circ s)L$. If a vector $z$ is fixed by the upper adjacent transvections $U_{ij}(\mathcal O_F)$, the adjacent conjugation decomposition gives $Lz=\lambda z$. Indeed, for each $k\in I$, the vectors $\rho(P_s k)z$ and $\rho(P_s)z$ have the same value under $\ell$. For $r(t)=0$, the vector $A_tz$ is fixed by those upper transvections, so $LA_t=\xi'(t)L$. [Exponent formula for monomial translation](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l117-isexponentapply_monomial_translate) · [Lean source · Control of adjacent valuations and transvection invariance](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=55#L42)

The vector $A_wz$ is fixed by the lower adjacent transvections $U_{ji}(\mathcal O_F)$, since conjugating to the side of $Pz$ multiplies the parameter by $\varpi$. If the values $\ell(\rho(D_{ij}(-u^{-1},u))A_w z)$ are all the same $C$ for diagonal units $D_{ij}(-u^{-1},u)$, the quadratic relation gives

$$
q\,L A_w z=\xi(w\circ s)Lz+(q-1)C .
$$

If $\ell(z)=0$, the exponent formula gives $\ell A_w z=0$, and the diagonal-unit formula gives $C=0$. Then $LA_wz=\xi'(w)Lz$, since $|w_i/w_j|=q^{-1}$. For dominant $t$ with $r(t)>0$, the diagonal $t/w$ stays dominant and $r(t/w)=r(t)-1$. Because $L$ includes the left average, multiplicativity of the dominant operators gives $LA_tz=LA_{t/w}A_wz$. Induct on $r(t)$, using $A_wz\in\ker\ell$ and multiplicativity of $\xi'$, to obtain $LA_tz=\xi'(t)Lz$ for every $z\in\ker\ell$. [Quadratic relation for an adjacent swap](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l66-quadratic_relation) · [Lean source · Induction on the adjacent valuation gap](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=67#L56)

Define $\ell'=L(A_w-\xi(w))$. The operator $A_w-\xi(w)$ sends every vector into $\ker\ell$. Since $L$ already includes the left average, the dominant monoid law lets us commute $A_w$ with any dominant $A_t$ after applying the functional. Hence $\ell'A_t=\xi'(t)\ell'$, giving the exponent after the swap. [Lean source · The operator difference takes values in the old kernel](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=69#L68)

**Nonvanishing after the swap.** Set $\eta_i=\theta_{\sigma(i)}(\varpi)$ and $\eta_j=\theta_{\sigma(j)}(\varpi)$, and assume $|\eta_i|<|\eta_j|$. The ratio is $\xi(w\circ s)/\xi(w)=q\eta_j/\eta_i$. We check $\ell'(y)\ne0$ in two cases.

If the swap $(\sigma i\,\sigma j)$ changes the unit characters of $\tau$, then $\ell(y)=0$. Moving a diagonal unit past the permutation, the condition $\ell(\rho(P_{\sigma^{-1}})x)\ne0$ forces the unit exponent to be the $\sigma$-permuted $\tau$. A nonzero value on $y$ would force the same unit exponent to be the $\pi$-permuted $\tau$, a contradiction. Since $\pi(i),\pi(j)$ are distinct, either the upper or the lower adjacent integral transvections fix $y$. In the upper case $Ly=\lambda y$. In the lower case the quadratic relation with $C=0$ gives $qLy=\lambda y$. Hence $Ly\ne0$. If $\ell'(y)=0$, the exponent relation on the kernel gives $\xi'(w)=\xi(w)$, or $\eta_j/\eta_i=1$, contradicting strict inequality. [Lean source · Unit characters distinguish the two permutations](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=78#L70)

If the swap preserves the unit characters of $\tau$, then it acts on $x$ by a nonzero scalar. Thus $y$ is proportional to $\rho(P_{\sigma^{-1}})x$. The two permutations give opposite orders at the adjacent positions, so both the upper and the lower integral transvections fix $y$. In particular $Ly=\lambda y\ne0$. For a unit $u$, multiply the swap matrix by the upper adjacent transvection. The two invariances and the two-coordinate factorization give $\ell(\rho(D_{ij}(-u^{-1},u))y)=\lambda y$. Applying the unit and dominant exponent formulas in succession to $A_w$ allows us to take $C$ equal to $\xi(w)\lambda y$ in the quadratic relation. If $\ell'(y)=0$, then $LA_wy=\xi(w)Ly$. Substitution in the quadratic relation gives $\xi(w\circ s)=\xi(w)$, so $\eta_j/\eta_i=q^{-1}$, again contradicting strict increase. [Lean source · Nonvanishing when the swap preserves the unit characters](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=84#L79)

Start with the identity permutation and swap adjacent pairs with strictly increasing absolute values. Each swap gives an exponent nonzero on the newly translated vector. The finite sorting lemma yields a nonincreasing order and the required exponent. [Sorting by adjacent swaps](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l88-exists_antitone_of_swap) · [Lean source · Sorting within the set of admissible permutations](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=33#L30)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=84#L30)

### L92 IsIwahoriEigen.exists_isExponent

Assume $\rho$ is smooth and preserves a positive-definite Hermitian form $B$. Let $W$ be the $I$-fixed part of the span of translates of $x$, assumed finite-dimensional. If $0\ne y\in W$ is a common eigenvector of the dominant operators for $\xi$, consider the functionals $B(w,\cdot)|_W$ in $W^*$ for $w\in W$. The adjoint of $P\rho(D_t)$ on $W$ is $P\rho(D_t^{-1})$, since $P$ is self-adjoint and fixes the arguments in this space. Thus the space of functionals is stable under the commuting dual operators. [Lean source · Finite-dimensional space stable under the dual operators](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=97#L89)

Evaluation at $y$ is nonzero on this space since $B(y,y)>0$, and has eigenvalue system $\xi$. The common eigenvector lemma gives a nonzero $B(w,\cdot)|_W$ for the same system. Thus $P\rho(D_t^{-1})w-\overline{\xi(t)}w$ is orthogonal to $W$. It belongs to $W$, hence is zero. For arbitrary $z$, adjointness gives $B(w,\rho(D_t)Pz)=B(P\rho(D_t^{-1})w,z)=\xi(t)B(w,z)$. Therefore $B(w,\cdot)$ is an exponent on the entire representation, and $w\ne0$ gives $B(w,w)\ne0$. [Common eigenvector with the evaluation functional's system](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l106-exists_eigenvector_of_functional) · [Lean source · The exponent as a matrix coefficient](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=101#L97)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=101#L92)

### L108 exists_sorted_of_type

Let $x\ne0$ satisfy the preceding fixed-vector, unit-character, and permutation conditions. Assume the representation is unitary and the $I$-fixed part of its cyclic space is finite-dimensional. Choose strictly dominant $s$ with $U_s$ injective. Inside the $I$-fixed cyclic space take the subspace on which the single-coordinate diagonal units have the same characters as on $x$. It contains $x$ and is stable by commutativity of the dominant operators. Choose a nonzero common eigenvector and write $\chi$ for the monoid eigencharacter. Injectivity gives $\chi(s)\ne0$. Every diagonal $t$ becomes dominant after multiplication by a sufficiently large power $s^m$, so define $\chi(t)=\chi(s^mt)/\chi(s)^m$. Increasing $m$ multiplies numerator and denominator by the same power, so the choice is immaterial. For a product of two diagonals, take sufficiently large powers for both factors and use multiplicativity on the dominant monoid. This is a character of the full diagonal group and can be written as $\operatorname{torusChar}(\theta)$. The absolute value factor on units is $1$, so each $\theta_i$ restricts to $\tau_i$ on the units. [Injectivity for a strictly dominant operator](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l85-exists_iwahoriheckehom_injective) · [Lean source · Extension of the dominant eigencharacter](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=123#L108)

The eigenvector gives an exponent $\ell=B(w,\cdot)$ with $w$ in the cyclic space and $B(w,w)\ne0$. Suppose $\ell(x)=0$. If some permutation $\pi$ has $\ell(\rho(P_\pi)x)\ne0$, compare the diagonal-unit action with the exponent formula. The exponent and the original vector already have the same unit characters, so $\pi$ must preserve the coordinate unit characters. It acts on $x$ by a scalar, a contradiction. Thus all permutation values vanish. For each $g$, use the Iwasawa–Bruhat decomposition $g=uD_tP_\pi k$ with $u$ upper unitriangular and $k\in I$. For large $m$, the conjugate $D_{s^m}uD_{s^m}^{-1}\in I$ and the diagonal $s^mt$ is dominant. Drop the actions of $I$ at the two ends and apply the monomial translation formula to get

$$
\ell(\rho(D_{s^m}g)x)=\xi(s^mt)\ell(\rho(P_\pi)x)=0.
$$

For every vector in the cyclic space, the left side therefore vanishes for all large enough powers, since each vector is a finite linear combination of translates of $x$. For $P w$ in that space, the exponent formula instead gives $\ell(\rho(D_{s^m})Pw)=\xi(s)^mB(w,w)\ne0$, a contradiction. Thus $\ell(x)\ne0$. [Lean source · Strictly dominant powers detect a nonzero evaluation at the original vector](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=144#L131)

Adjacent sorting gives $\sigma$ and the new exponent $\ell'$ nonzero at $\rho(P_{\sigma^{-1}})x$. Averaging this vector stays in the cyclic space, and $\ell'P=\ell'$ preserves its nonzero evaluation. Restrict $\ell'$ to the $I$-fixed cyclic space to get a nonzero common eigenfunctional. Use the common eigenvector lemma to obtain a nonzero vector in the original space with the same system, the sorted $\operatorname{torusChar}(\theta\circ\sigma)$. [Construction of the sorted exponent by adjacent swaps](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean#l30-isexponentexists_sorted) · [Obtaining a common eigenvector from an eigenfunctional](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l106-exists_eigenvector_of_functional) · [Lean source · The sorted common eigenvector in the cyclic space](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=130#L124)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=144#L108)
