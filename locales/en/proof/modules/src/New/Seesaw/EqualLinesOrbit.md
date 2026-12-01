# String valuations of adapted lattice bases and Bessel orbits

Split the lattice basis indices into a degree-zero block $X$ and a string of length $s$. Its $i$th vector has degree $s-1-2i$ and pairs only with the reverse index $\operatorname{rev}(i)=s-1-i$. For block triangular matrices give all $X$ indices order $2s$, and string index $i$ order $4i+1$. Let $F$ be the string indices of nonnegative degree, namely $i\le\operatorname{rev}(i)$. [Gram matrix and degrees](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l22-gradedgram "Starts at the first subsection for these definitions or lemmas") · [Triangular order and conditions for an adapted basis](#l18-flagorder "Starts at the first subsection for these definitions or lemmas")

## Adapted bases and their comparable invariants

### L18 flagOrder

Use the grading's index bijection to split the lattice basis into the degree-zero block and the string. Give string index $i$ label $4i+1$ and every index in the degree-zero block label $2s$. The string labels are distinct and differ from the even label of the degree-zero block. [Lean source · The ordering for block triangularity](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=18#L16)

### L24 mul_apply_string_of_blockTriangular

Suppose $A,B$ are block upper triangular in this order. Consider the diagonal entry $(AB)_{ii}$ at a string index $i$. A nonzero term $A_{ij}B_{ji}$ requires the order of $j$ to be both at least and at most that of $i$. The string orders are distinct and differ from the even order of $X$, so only $j=i$ contributes. Therefore $(AB)_{ii}=A_{ii}B_{ii}$. [Lean source · Using uniqueness of the string order in the diagonal product](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=27#L22)

### L31 Grading.IsAdaptedBasis

A basis $b$ of $x\widehat{\mathcal O}_E^\iota$ is adapted if $b$ is block upper triangular in the specified order, $b^{-1}x$ is integral and invertible over the integral adeles, and its diagonal value at each string index is the prescribed $\beta_i$. The second condition makes the two column families span the same integral lattice. [Lean source · Triangularity, integral change of basis, and string diagonal entries](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=34#L29)

### L38 Grading.IsAdaptedAt

For a point $y$ of the finite adelic group, express its lattice in the finite frame $x_f$ of the original space. This is the lattice spanned by the columns of $x_fy$. Apply the adapted-basis condition to that lattice. [Lean source · Applying the adapted-basis condition at the finite adelic point](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=38#L36)

### L42 Grading.HasNearLines

Fix a scale $a$, a set of places $Q$, and integers $n,k$. Require an adapted basis for which the logarithmic valuation of the $i$th string diagonal entry $\beta_i$ is close to that of $(a/\bar a)^n c_i$. For an odd-length string take $c_i=1$. For even length use $a^{-1}$ in the first half and $\bar a$ in the second. At places in $Q\cup\bar Q$ allow absolute error $k$. At all other places require equality. [Lean source · Bounding the valuation differences for every string index and place](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=44#L40)

### L46 Grading.exists_isAdaptedAt

Write $M=V.x_{\!f}y$, which is invertible. Apply the integral primitive matrix lemma to $M^{-1}$ to get a block triangular invertible matrix $b$ for which $M^{-1}b$ is integral with an integral left inverse. Because the matrix is square and invertible over the finite adeles, this left inverse is its inverse. Thus $b^{-1}M$ is integral invertible, and the columns of $b$ generate the lattice of $M$. At each string index, block triangularity of $b$ and $b^{-1}$ makes the product of their diagonal entries $1$. The string diagonal entries of $b$ are therefore finite ideles, available as the required $\beta_i$. [Producing an integral primitive matrix by a block triangular right factor](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean source · Applying the lemma to the inverse lattice basis and defining $\beta_i$](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=49#L46)

### L54 Grading.IsAdaptedAt.gram_string_entry

Let $b$ be adapted at $y$ and set $k=(b^{-1}V.x_{\!f}y)^{-1}$. Then $b=V.x_{\!f}yk$. The matrix $V.x_{\!f}y$ identifies the standard unitary form with the Gram matrix $J$ in field coordinates, so $b^*Jb=k^*k$. When $j\le\operatorname{rev}(i)$, expand $(b^*Jb)_{ij}$. The string components of column $i$ occur only at indices at most $i$, and the same bound holds for column $j$ with its own index. A nonzero pairing of such components requires their indices to sum to $s-1$. Since $i+j\le s-1$, only the two diagonal entries can contribute. The columns cannot both have components in $X$, since that would force both $4i+1$ and $4j+1$ to be at least $2s$ and hence $i+j>s-1$. Therefore

$$
(k^*k)_{ij}=J_{ij}\,\bar\beta_i\beta_j .
$$

[Lean source · Using the Gram identity and triangularity to retain only the string diagonal terms](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=60#L54)

### L62 Grading.IsAdaptedBasis.inv

If $b$ is block triangular, so is $b^{-1}$. At a string index the product identity gives $(b^{-1})_{ii}\beta_i=1$, so the string diagonal entry is $\beta_i^{-1}$. The change of basis of $b^{-1}$ for its own lattice is the identity. Thus $b^{-1}$ with $\beta^{-1}$ is an adapted basis for that lattice. [Lean source · Applying triangularity and the diagonal product identity to the inverse](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=64#L62)

### L68 Grading.IsAdaptedBasis.ideleLogVal_le

Suppose $b,b'$ are adapted to $g,g'$ and that the entries of $g^{-1}g'$ are integral at $w$. Use

$$
b^{-1}b'=(b^{-1}g)(g^{-1}g')\bigl((b')^{-1}g'\bigr)^{-1},
$$

Both change-of-basis matrices are integral invertible, so the right side is integral at $w$. Its $i$th string diagonal entry is $\beta_i^{-1}\beta'_i$, hence has multiplicative valuation at most $1$. Taking the corresponding integer logarithms gives $\operatorname{logval}_w(\beta'_i)\le\operatorname{logval}_w(\beta_i)$. [Lean source · Comparing lattices by adapted bases and reading off the string diagonal](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=73#L68)

### L75 Grading.IsAdaptedBasis.ideleLogVal_eq

If $g$ and $g'$ have the same component at $w$, the matrices comparing them in both orders are identity matrices there. Apply the preceding result in both directions. Each string valuation is at most the other, so they are equal. [Lean source · Applying the local comparison in both directions](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=77#L75)

## Obtaining a finite Bessel move from the string valuations

### L84 Grading.IsAdaptedAt.exists_mem_besselFin

Assume $E$ is stably unramified. Suppose $x,x'$ have adapted bases $b,b'$ and equal string diagonal valuations at every place for each $i\in F$. Then for $i\in F$ the ratio $\beta_i/\beta'_i$ is an integral idele unit. Scale the corresponding columns of $b'$ by these units. The lattice and triangularity are preserved, and the two sets of diagonal entries on $F$ now agree exactly. [Lean source · Using integral coordinate scalings to match the selected string diagonal entries](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=92#L81)

Write $k=(b^{-1}V.x_{\!f}x)^{-1}$ and $k'=((b')^{-1}V.x_{\!f}x')^{-1}$. Both are integral invertible, so their selected columns for $F$ have integral left inverses. For $i,j\in F$ we have $j\le\operatorname{rev}(i)$. The Gram formula and equality of the diagonal entries give equal Gram matrices for the two selected frames. Integral Witt extension gives an integral unitary matrix $u$ carrying the selected columns of $k$ to those of $k'$. [Integral Witt extension for primitive frames with equal Gram matrices](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l42-witt_%C3%B4) · [Lean source · Primitivity of the subframes and the integral Witt argument](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=98#L93)

Let $R_0$ be the matrix of $x'u x^{-1}$ in field coordinates. The column identity makes $R_0$ send the $i$th string column of $b$ to the corresponding column of $b'$ for every $i\in F$. Since $4i+1<2s$, both columns use only the string vectors indexed by $0,\ldots,i$, with the same coefficient $\beta_i$ on vector $i$. Thus $R_0$ preserves the flag spanned by the first $i+1$ string vectors and acts trivially on successive quotients. On each string vector of nonnegative degree, the difference between $R_0$ and the identity therefore takes values in strictly higher string degrees. By the finite Bessel group condition, the chosen $u\in K_f$ gives $x' u x^{-1}\in\operatorname{besselFin}$. [Entry criterion for the finite Bessel group](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l117-gradingmem_besselgroup_iff_sub_one) · [Lean source · Comparing the adapted bases to verify the Bessel group condition](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=106#L99)

[Lean source](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=106#L84)
