# Graded lattice bases and integrality away from the modulus

### L16 gradedLatticeBasis

Let $s$ be the string length and $e$ the last basis vector outside the string. For even $s$, the other coordinates are fixed, the first half of the string is scaled by $ua^{-1}$, and the second half by $u\bar a$. For odd $s$, all string coordinates are scaled by $u$, and $e$ is replaced by $\bar\pi^{-1}e+u(\pi\bar\pi)^{-1}z$, where $z$ is the unique middle coordinate of the string. Finally reindex the matrix using the given coordinate labels. [Lean source · definition](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=19#L13)

### L25 Grading.SpansLattice

The condition requires the actual finite frame of the space to equal the graded lattice basis multiplied on the right by an invertible integral matrix. This change of basis and its inverse preserve the integral lattice, so both frames span the same integral lattice over the finite adeles. [Lean source · definition](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=26#L23)

### L30 integralAway

A complex number $z$ is integral away from $n$ if for every prime $\ell$ coprime to $n$ and every ring homomorphism $\sigma:\mathbb C\to\mathbb C_\ell$, one has $\|\sigma z\|_\ell\le1$. This condition holds for $0,1$. The ultrametric inequality gives closure under addition, multiplicativity of the norm gives closure under multiplication, and negation preserves the norm. Thus the set is a subring. [Lean source · definition and closure](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=31#L28)

### L35 IsAdmissibleCoeffs

Require the finitely supported coefficients $r$ to have support in $A$. After multiplication by the common factor $d$, each coefficient must be integral away from $n$. If the proposition $p$ holds, also require that the sum of the absolute values of the coefficients after applying any automorphism of the complex field be at most $B$. [Lean source · definition](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=38#L33)

### L46 weightedTranslations

Fix coordinate weights $d_i$. At each finite place $w$ away from $q$, require the local component of $d_i x_i$ to have multiplicative valuation at most $1$. The local valuation ring is closed under addition and negation, and multiplication by a fixed weight is additive. The intersection of these conditions therefore defines an additive subgroup. [Lean source · definition and closure](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=48#L44)

### L52 translations

Set every weight in L46 equal to $d$. This gives the subgroup of translations weighted by $d$ whose weighted coordinates are integral away from $q$. [Lean source · definition](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=52#L50)

### L58 IsSplitSquarefree

Require the finite idele $\pi$ times its conjugate to equal $N$. At the places in $P$, require the local order of $\pi$ to be $1$, or equivalently its multiplicative valuation to be $\exp(-1)$. At all other places it is a unit. Also require $P$ to be disjoint from its conjugate. [Lean source · definition](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=59#L56)
