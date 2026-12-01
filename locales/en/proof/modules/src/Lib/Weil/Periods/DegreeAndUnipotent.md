# Graded Hermitian spaces and Bessel subgroups

Present the Hermitian space $V=(J,x)$ using a standard positive-definite basis $X$ and an orthogonal string basis $e_0,\ldots,e_{s-1}$ of length $s$. Paired indices in the string are symmetric about its midpoint. The grades constrain the matrix entries and specify the Bessel subgroup and the unipotent subgroup contained in it.

### L18 gradedBlocks

Take the block diagonal matrix with the matrix $A$ from $X\to X'$ and the matrix $B$ between string bases as its two diagonal blocks. The cross blocks are zero. Reindex the columns and rows using the source and target basis bijections. [Lean source · Define the reindexed block matrix](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=18#L16)

### L22 gradedGram

Use the identity matrix on the positive-definite block. Only a pair $e_a$ and $e_{s-1-a}$ can have nonzero pairing in the string block. The value is $1$ when the two vectors are distinct and $-N$ when they are equal. [Lean source · Define the antidiagonal Gram matrix on the string](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=22#L20)

### L28 Space.ratCoordMatrix

Write $g$ for the matrix of a group element in standard adelic coordinates. Its matrix in rational coordinates is $xgx^{-1}$, an adelic matrix preserving $J$. This assignment respects the group law. [Lean source · Take the underlying matrix in rational coordinates](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=28#L26) · [Change to rational coordinates](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l278-spacetoratcoords)

### L32 Grading

A grading records a bijection from $X\sqcup\{0,\ldots,s-1\}$ to the original basis indices, requires $J$ to equal the matrix of L22 and records two nonzero self-adjoint scalars $N,c$. [Lean source · Specify the change of indexing, Gram matrix and scalars](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=36#L30)

### L44 Grading.gradeOf

The grade on $X$ is $0$, and the grade of the string vector $e_a$ is $s-1-2a$. Adjacent string vectors differ in grade by $2$. [Lean source · Assign grades in each basis block](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=44#L42)

### L47 Grading.gradeOf_inl

For an index from $X$, the left branch of L44 gives grade $0$. [Lean source · Compute the grade in the positive-definite block](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=48#L47)

### L51 Grading.gradeOf_inr

For the string index $a$, the right branch of L44 gives grade $s-1-2a$. [Lean source · Compute the grade at a string position](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=52#L51)

### L56 Grading.unipotent

Take those group elements $g$ for which the rational-coordinate matrix $M$ has $M-I$ sending each basis vector into strictly higher grades. This is the preimage in the unitary group of the block unitriangular subgroup ordered by negative grade. [Lean source · Pull back the block unitriangular group](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=56#L54)

### L60 Grading.inclX

In rational coordinates put the element of $U(X)$ in the positive-definite block and the identity in the string block. This block diagonal matrix preserves the Gram matrix from L22. Change coordinates using the frame to obtain $U(X)(\mathbb A)\to U(V)(\mathbb A)$. [Lean source · Compose the block diagonal inclusion with the coordinate isomorphism](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=61#L58)

### L63 Grading.ratCoordMatrix_inclX

Taking rational coordinates of the embedded element cancels the last change of frame in L60. This leaves the reindexed matrix $\operatorname{diag}(h,I)$. [Lean source · Cancel the inverse changes of coordinates](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=64#L63)

### L68 Grading.besselGroup

Require each string vector $e_a$ of nonnegative grade to map to $e_a$ plus a vector of strictly higher grades. The condition on columns of the positive-definite block only applies at grade at least $1$. Those columns have grade $0$ and impose no such condition. [Lean source · Match the identity on the specified row and column ranges](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=69#L66)

### L73 Grading.ratBessel

Intersect the Bessel subgroup with the adelic image $\Gamma_V$ of the rational unitary group to obtain its rational points. [Lean source · Intersect with the rational points](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=73#L71)

### L82 HasDegreeGe

For source weights $w$ and target weights $w'$, a matrix $M$ has degree at least $d$ if $M_{ba}=0$ whenever $w'(b)<w(a)+d$. Thus every nonzero entry raises weight by at least $d$. [Lean source · Define vanishing by the weight difference](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=83#L81)

### L85 HasDegreeGe.mul

Let $X,Y$ have degree bounds $d,d'$ respectively. A nonzero term $X_{bk}Y_{ka}$ of $(XY)_{ba}$ requires $w''(b)\ge w'(k)+d$ and $w'(k)\ge w(a)+d'$. Therefore $w''(b)\ge w(a)+d+d'$. If this last inequality fails, every summand is zero. The product has degree at least $d+d'$ and hence at least any specified lower bound for that sum. [Lean source · Add the two degree bounds at each intermediate index](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=87#L85)

### L89 Space.isEmbedding_ratCoordMatrix

The matrix-coordinate map of the group is a topological embedding. Conjugation $g\mapsto xgx^{-1}$ is a homeomorphism of matrix space, with inverse given by the opposite conjugation. The composition is again a topological embedding. [Lean source · Compose the matrix embedding with conjugation](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=90#L89)

### L92 Space.mem_Gamma_iff_ratCoordMatrix

By the entrywise criterion for rational points, $g\in\Gamma_V$ exactly when all entries of $xgx^{-1}$ lie in the image of $E$ in the adeles. [Lean source · Apply the rational-coordinate membership criterion](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=93#L92) · [Proof of the membership criterion for rational points](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l51-spacemem_%CE%B3_iff_range)

### L95 ratCoordMatrix_stdSpace

The standard positive-definite space has frame $I$, so $I g I^{-1}=g$. [Lean source · Simplify conjugation by the identity frame](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=96#L95)

### L106 Grading.mem_unipotent

The unitriangular condition of L56 requires the entries of $M-I$ to vanish whenever the target grade is at most the source grade. For integer grades this says exactly that $M-I$ has degree at least $1$. [Lean source · Match strict increase of grade with the unitriangular condition](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=107#L103)

### L110 Grading.hasDegreeGe_two_of_odd

If $s$ is odd, the string grades $s-1-2a$ are all even, as are the grades of the positive-definite block. Strict increase then means increase by at least $2$. Apply this to every nonzero entry of the difference matrix in L106. [Lean source · All grade differences are even at odd string length](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=111#L110)

### L117 Grading.mem_besselGroup_iff_sub_one

For each string column specified in L68 compare the entries of $M$ and $I$. The condition is exactly that the difference entry is zero whenever the row grade is at most the column grade. [Lean source · Rewrite equality with the identity as vanishing of the difference](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=119#L114)

### L121 Grading.inclX_mem_besselGroup

The block diagonal matrix from L63 has $I$ on the string block and zero cross blocks. It fixes every string column, giving L68. [Lean source · The positive-definite block inclusion fixes the string](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source#L121)

### L124 Grading.unipotent_le_besselGroup

By L106, every difference entry that fails to strictly raise the grade vanishes. L117 asks for this only on the specified string columns. Hence the unipotent subgroup is contained in the Bessel subgroup. [Lean source · Restrict strict grade increase to the required string columns](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source#L124)

### L126 Grading.instIsClosedGCoeSubgroupRg

Each constraint in L68 prescribes a constant value of a continuous matrix entry. Every such equation defines a closed set, so their intersection is the closed Bessel subgroup. [Lean source · Extend each entry equality to the closure](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=128#L126)

### L130 Grading.continuous_inclX

By L89 it suffices to check continuity in rational matrix coordinates. The formula in L63 inserts fixed zero and identity blocks and reindexes the entries, which are continuous operations. [Lean source · Check the inclusion in rational matrix coordinates](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=131#L130)

### L133 Grading.inclX_mem_ratBessel

If $a$ is a rational point of the positive-definite block, its standard matrix entries are rational. The inclusion in L63 adds only rational zero and identity entries, so L92 makes the image rational. L121 places it in the Bessel subgroup and hence in its rational subgroup. [Lean source · Combine rationality of entries with the Bessel condition](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=134#L133)
