# Unimodularity of the graded lattice and frames at infinity

In the graded numbering, the Gram matrix is the identity off the string. Reversal pairs in the string give hyperbolic blocks. For odd string length the middle coordinate has value $-N$. [Graded Gram matrix](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l22-gradedgram)

### L15 isUnimodular_gradedLatticeBasis_gram

Assume that $\pi\bar\pi$ is the image of $N$ in the coefficient ring and that $u\bar u=1$. For even string length the scalings of each paired pair of string coordinates are $ua^{-1}$ and $u\bar a$. The conjugate of the first times the second is $1$, so the hyperbolic block stays $\begin{pmatrix}0&1\\1&0\end{pmatrix}$. Off the string the identity block also stays unchanged.

For odd string length, both sides of each noncentral hyperbolic pair are scaled by $u$, leaving the Gram entries unchanged. Write $e$ for the last basis vector off the string and $z$ for the middle vector in the string. Take $e'=\bar\pi^{-1}e+u(\pi\bar\pi)^{-1}z$ and $z'=uz$. The original vectors are orthogonal and have squares $1,-N$, respectively. Thus the new Gram block and its inverse are

$$
 \begin{pmatrix}0&-1\\-1&-N\end{pmatrix},
 \qquad
 \begin{pmatrix}N&-1\\-1&0\end{pmatrix}.
$$

The upper left entry is zero by $1/(\pi\bar\pi)-N/(\pi\bar\pi)^2=0$. Both matrices have integer entries, and the other hyperbolic and identity blocks also have integer inverses. Hence the full transformed Gram matrix is Hermitian and invertible over the specified integral subring. [Graded lattice basis](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l16-gradedlatticebasis) · [Lean source · The Gram blocks and their inverses](/?file=src%2FNew%2FSeesaw%2FFramesForY.lean&view=source&end=24#L15)

### L29 exists_frame_gradedGram

Assume $N>0$. For each hyperbolic pair $(z_b,z_{b^{\mathrm{rev}}})$, take the sum and difference vectors and divide each by $\sqrt2$. They are orthogonal for the Gram form and have squares $1,-1$. Divide the middle vector of an odd string by $\sqrt N$ to give square $-1$. Keep the other unit vectors. There are $\lfloor(s+1)/2\rfloor$ negative vectors, exactly the number of negative signs prescribed. Reindex the positive and negative vectors to obtain the required frame. If $N=1$, the hyperbolic basis changes and the middle-coordinate scaling are unitary for the standard complex inner product. Reindexing preserves unitarity, hence $y^*y=I$. [Lean source · Constructing the frame and verifying orthogonality](/?file=src%2FNew%2FSeesaw%2FFramesForY.lean&view=source&end=36#L26)
