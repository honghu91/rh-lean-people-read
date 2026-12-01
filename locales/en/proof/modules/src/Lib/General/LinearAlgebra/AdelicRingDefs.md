# Generalized inverses of matrices, integral lattices, and unitary levels

### L18 exists_generalized_inverse

Restrict the codomain of $f$ to its image $\operatorname{im}f$ to get a surjection. Apply `exists_rightInverse_of_surjective` to choose a linear right inverse $g:\operatorname{im}f\to M$. Use `exists_extend` to extend $g$ to $s:N\to M$. For every $x$ we have $s(fx)=g(fx)$, so the right-inverse identity gives $f(s(fx))=fx$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=21#L18)

### L24 Filling.exists_mul_eq_of_col_mem_range

For each column $b$ of $y$, membership of the column in $\operatorname{im}x$ gives $s_b$ with $xs_b=y_b$. Use these $s_b$ as the columns of $s$. Columnwise equality by `Matrix.ext_col` gives $xs=y$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=25#L24)

### L29 exists_mul_add_mul_eq

Take a generalized inverse of the linear map of $x$ and write $b$ for its matrix. Then $xbx=x$. Since $x(1-bx)=0$, the columns of $1-bx$ lie in $\ker x$. By hypothesis they belong to $\operatorname{im}y$. Taking preimages column by column gives $e$ with $ye=1-bx$, and hence $ye+bx=1$. [Generalized inverse of a linear map](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l18-exists_generalized_inverse) · [Choosing preimages column by column](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l24-fillingexists_mul_eq_of_col_mem_range) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=32#L29)

### L37 exists_mulVec_eq_of_annihilator

Let $U_s,U_{s'}$ be the coordinate subspaces supported on $s,s'$, respectively, and set $W=P'U_{s'}+(-P)U_s$. If $PX-P'Y\notin W$, the separation lemma `exists_le_ker_of_notMem` gives a linear functional vanishing on $W$ but taking a nonzero value on $PX-P'Y$. In finite coordinates every functional is a dot product with a row vector by `dotProductEquiv`. Vanishing on $W$ means vanishing on the columns of $P$ in $s$ and the columns of $P'$ in $s'$. The hypothesis then forces it to vanish on $PX-P'Y$, a contradiction. Hence $PX-P'Y=P'u-Pv$ for some $u\in U_{s'}$ and $v\in U_s$. Set $x=X+v$ and $y=Y+u$. Substitution yields $Px=P'y$. Outside the respective supports the corrections vanish, so the original coordinates are retained. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=43#L37)

### L49 intVectors

Take the vectors in $A^n$ whose coordinates all lie in $R'$. The zero vector belongs to this set. Addition and multiplication by scalars from $R'$ preserve it by the subring properties in each coordinate, so it is an $R'$-submodule. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=50#L49)

### L53 IsIntMatrix

A matrix is integral over $R$ if every entry lies in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L53)

### L56 submoduleIndex

Use the underlying additive groups of the two submodules and take the relative index $[M':M'\cap M]$. The convention for `relIndex` assigns value $0$ when the index is infinite. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=57#L56)

### L61 IsIntMatrix.add

The $(i,j)$ entry of the sum is the sum of the two entries. Closure under addition in $R$ gives the conclusion entrywise. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L61)

### L63 IsIntMatrix.sub

The $(i,j)$ entry of the difference is the difference of the two entries. Use closure under subtraction in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L63)

### L65 IsIntMatrix.smul

The $(i,j)$ entry of the scalar multiple is $aM_{ij}$. Both factors lie in $R$, so each such entry lies in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L65)

### L67 IsIntMatrix.isInt_transpose

The $(i,j)$ entry of the transpose is the $(j,i)$ entry of the original matrix, which lies in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L67)

### L69 IsIntMatrix.one

The diagonal entries of the identity are $1$ and all others are $0$. Both belong to $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L69)

### L71 Filling.mem_span_unit_iff

If $x=rg$ with $r\in R$, then $g^{-1}x=r$. Conversely, if $r=g^{-1}x\in R$, then $x=rg$. These are the membership conditions for the cyclic submodule $R\cdot g$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L71)

### L73 IsIntMatrix.mulVec

The $i$th entry of the matrix-vector product is $\sum_j M_{ij}v_j$. Each product lies in $R$, and their finite sum lies in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=74#L73)

### L76 IsIntMatrix.mul

The $(i,j)$ entry of the matrix product is $\sum_a M_{ia}N_{aj}$. Each summand is a product of two members of $R$, and the finite sum lies in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=77#L76)

### L80 IsStarStable

The property requires the subring to be stable under the involution. Thus $a\in R$ implies $\operatorname{star}(a)\in R$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L80)

### L86 IsAdelic

In addition to stability under involution, $R$ is compact and open in $A$ and $R\subseteq A$ satisfies `IsValuationPair`. There must be elements $i,\tau\in R$ with $(-i)i=1$, $\bar i=-i$, and $\tau+\bar\tau=1$, and an element $c\in R$ with $\bar c c=-1$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=90#L86)

### L94 denomIndex

Pull the additive group of $R'$ back along left multiplication by $a$. Its relative index in $R'$ is $[R':\{r\in R':ar\in R'\}]$, with value $0$ in the infinite case. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L94)

### L97 colLattice

Restrict scalars in the matrix map and take the image of the integral coordinate submodule. This image consists of the $R'$-linear combinations of the matrix columns. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L97)

### L100 preimageLattice

Take the inverse image of the integral coordinate submodule under the same matrix map with restricted scalars. It consists of the $v\in A^n$ with $Mv\in (R')^m$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L100)

### L104 unitaryLevel

Restrict the congruence subgroup for $R'\cdot g$ to $U(J)$. An element $k$ must belong to $\mathrm{GL}_n(R')$. By L71 applied entrywise, the condition that the entries of $k-1$ lie in $R'\cdot g$ is equivalent to all entries of $g^{-1}(k-1)$ lying in $R'$. [Definition of the congruence subgroup](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l168-congruencegl) · [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=106#L104)

### L109 IsUnimodular

Require $T^\dagger=T$ and an element of $\mathrm{GL}_n(R')$ whose underlying matrix over $A$ is $T$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L109)

### L112 IsHermUnit

The class requires $J^\dagger=J$ and invertibility of $J$ in the matrix ring. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L112)
