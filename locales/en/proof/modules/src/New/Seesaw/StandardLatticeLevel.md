# String valuations of the standard lattice and an integral embedding of column levels

## Two consequences of the graded lattice basis

### L16 Grading.hasNearLines_zero

Assume the finite frame of $Y$ and the graded lattice basis $L$ generate the same lattice, with the string rows scaled by $(a/\bar a)^n$. Let $K\subseteq K_f$ and suppose some finite Bessel group element carries $x$ into $K$ by left multiplication. Take its inverse $r$, so $r^{-1}x\in K_f$. Let $R$ be the matrix of $r$ in rational coordinates and set $b=RL$. The bases $L$ and $V.x_{\!f}$ differ by right multiplication by an integral invertible matrix. Together with $r^{-1}x\in K_f$, this makes $b^{-1}V.x_{\!f}x$ integral and invertible over the integers. Thus $b$ is a basis of the lattice determined by $x$. [Lean source · Moving the graded lattice basis by a Bessel group element](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=23#L16)

The matrix $R$ is block triangular in grading order and has diagonal entry $1$ on every string coordinate. The graded lattice basis $L$ is also block triangular, so the string diagonal entries of $b$ equal those of $L$. For odd-length strings the value is $(a/\bar a)^n$. For even-length strings there is an additional factor $a^{-1}$ on the first half and $\bar a$ on the second half. These are exactly the reference values, so the logarithmic valuation difference is $0$ at every place, the zero-error case of $\operatorname{HasNearLines}$. [Triangularity and string diagonals of the Bessel group in rational coordinates](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l96-gradingmem_besselgroup_iff "Starts at the first subsection for these definitions or lemmas") · [Blocks of the graded lattice basis](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l16-gradedlatticebasis) · [Lean source · Comparing string valuations of $b$ with the reference values](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=23#L19)

### L25 Grading.inclXFin_mem_Kf

Let $h$ be integral unitary on the standard $X$, with last row congruent to the last row of the identity modulo $\pi$. Assume $\pi$ satisfies the split squarefree level condition. Put $r=\operatorname{inclXFin}(h)$. In rational coordinates the matrix $R$ of $r$ acts by $h$ on $X$ and by the identity on the strings. Let $F$ be the finite frame matrix of $V$ and $J$ the rational Gram matrix. From $F^*JF=1$ we get $F^{-1}=F^*J$. The block of $J$ on $X$ is the identity and $R-1$ is supported on that block, so

$$
F^{-1}(R-1)F=F^*(R-1)F.
$$

Write $F=L k$ with $k$ the integral invertible change of graded basis from $L$. If $D_X$ is the block of $L$ with rows and columns in $X$, the right-hand side is the embedding of $D_X^*(h-1)D_X$ in the full matrix, multiplied by $k^*,k$ on the left and right. It therefore suffices to check that the $X$ block is integral. [Lean source · Expressing the difference from the identity in the graded basis](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=33#L25)

For even-length strings, $D_X=1$ and $h-1$ is integral. For odd-length strings, $D_X$ scales the last column by $\bar\pi^{-1}$ and $D_X^*$ scales the last row by $\pi^{-1}$. The hypothesis gives divisibility of the last row by $\pi$. The row congruence defines a subgroup, so it holds for $h^{-1}$. Taking its conjugate transpose gives divisibility of the last column by $\bar\pi$. The final diagonal entry requires division by $\pi\bar\pi$. The split condition ensures that at every finite place at least one of $\pi,\bar\pi$ is a unit, so this entry remains integral. The finite matrix of $r$ is therefore $1$ plus an integral matrix. It is unitary, so its inverse is its conjugate transpose and is also integral. Thus $r\in K_f$. [Integrality after simultaneous scaling of the last row and column at a split level](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l49-isintmatrix_scaleat_sub_one) · [Lean source · Using parity to obtain integral unitarity](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=33#L25)
