# Tame inertia eigenvalues and spanning the integral matrix algebra

### L13 IsLatticeIn.span_eq_top_of_tame_pair

The lattice identifies $R(g)$ with $u(g)$ after embedding the coefficients and changing the basis. Injectivity of the coefficient embedding allows the matrix equalities in $R$ to be pulled back to $u$. Let $\tau$ be the representation obtained by passing to the residue field. Characteristic polynomials commute with basis change and coefficient reduction, so $\bar\zeta$ is an eigenvalue of $\tau(\gamma)$. Choose a nonzero eigenvector $v$.

From $R(\phi^{-1}\gamma\phi)=R(\gamma)^q$, induction gives $R(\gamma\phi^i)=R(\phi^i\gamma^{q^i})$. After reduction, $v_i=\tau(\phi)^i v$ is a nonzero eigenvector with eigenvalue $\lambda_i=\bar\zeta^{q^i}$. A difference of norm $1$ has nonzero reduction, so the $\lambda_i$ are pairwise distinct over the index range. For $0\le i<|n|$, the vectors $(v_i)_i$ are linearly independent and their number is the dimension, so they form a basis.

Consider the $|n|^2$ matrices $\tau(\phi^a\gamma^b)$ with $0\le a,b<|n|$. If a linear combination with coefficients $c_{a,b}$ is zero, its application to $v_i$ gives
$$
\sum_a\left(\sum_b c_{a,b}\lambda_i^b\right)\tau(\phi)^a v_i=0.
$$
For fixed $i$, the outer vectors form the image of the eigenbasis under the invertible operator $\tau(\phi)^i$. The coefficients in parentheses therefore vanish. For each $a$, the polynomial $\sum_b c_{a,b}X^b$ has degree less than $|n|$ and vanishes at $|n|$ distinct points, so it is zero. Thus the reduced matrices are linearly independent. The determinant of the coordinate matrix of the original matrices in the standard matrix basis remains nonzero after reduction. It is therefore a unit of $O$, so the original matrices already form a basis of the integral matrix algebra. In particular the span of $u(G)$ is the whole algebra.

Finally set $i=|n|$. Using $R(\gamma^{q^{|n|}})=R(\gamma)$, the earlier identity shows that $R(\phi^{|n|})$ commutes with $R(\gamma)$. Its inverse commutes with $R(\gamma)$ as well, and with $R(\phi)$. Pull back to the lattice. Then $u(\phi^{-|n|})$ commutes with all the basis matrices just constructed, hence with every matrix. The center of the matrix algebra consists of the scalar matrices, which gives $\alpha$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FResidualIrreducibility.lean&view=source&end=41#L13)
