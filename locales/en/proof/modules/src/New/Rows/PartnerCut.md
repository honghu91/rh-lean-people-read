# Stabilizers defined by a condition on columns

### L16 FixesColsOff

Let $E=\operatorname{inc}(e)$ be the matrix of the index embedding. The matrix $1-EE^{\mathsf T}$ projects onto the complementary coordinates. The equality $z(1-EE^{\mathsf T})=1-EE^{\mathsf T}$ says exactly that the columns of $z$ in those coordinates agree with the identity columns. [Lean source · The column condition](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=17#L15)

### L21 rowStabilizer

In $\mathrm{GL}_N(R)$, intersect the column stabilizer of L16 with the stabilizer of $w$ under right multiplication after mapping coefficients by $\varphi:R\to S$. This gives the subgroup $H$ defined by the complementary-column condition and $w\varphi(A)=w$. [Lean source · Intersection of the two stabilizers](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=23#L19)

### L27 columnDatum

For an $N\times r$ matrix $\sigma$ with $w\varphi(\sigma)=wE$, form the square submatrix of the $r$ rows specified by $e$ and apply $\chi$ to its determinant. The datum is zero on the remaining matrices. [Lean source · Definition of the datum](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=28#L25)

### L33 columnDatum_mul_ite_eq

Suppose $F$ is invariant under left multiplication by $H$. If $z$ satisfies the complementary-column condition, then $z=1+(z-1)EE^{\mathsf T}$. With $E^{\mathsf T}E=I$ this makes the support condition in L27 equivalent to $w\varphi(z)=w$. The identity $\det(I+AB)=\det(I+BA)$ shows that the determinant of $z$ equals the determinant of its square block on the rows and columns specified by $e$. If $z$ is noninvertible, its determinant is a nonunit, so $\chi(\det z)=0$. If $z$ is invertible, the support and complementary-column conditions together give $z\in H$, and then $F(z^{-1}y)=F(y)$. Thus the column datum times the indicator of the complementary-column condition and times $F(y)$ equals $\mathbf1_H(z)\chi(\det z)F(z^{-1}y)$, with the expression on the right evaluated only for $z\in H$. [Lean source · Reduction to a block determinant and the two invertibility cases](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=43#L30)
