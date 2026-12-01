# Recovering a product label from a parahoric action

### L17 HasParahoricType

Let $\iota$ embed the original rows into block zero. Require that an integral matrix $k$ whose reduction is block triangular with block zero equal to $x$ act by right translation according to

$$
k\cdot f=\left(\prod_l\chi_l(\det k_{l+1,l+1})\right)\psi(\det x)\,F(x).
$$

The condition also says that the indices of block zero are precisely the image of $\iota$, so the reindexing of $x$ is determined. [Lean source · definition](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=20#L15)

### L24 HasProductLabel

A product label uses a rank-$d$ label $c$, characters $\chi_l$ for the other blocks, and block sizes $t_l$. Require $c\prod_l(X-x_{\chi_l})$ to be separable and $d+\sum_l t_l$ to equal the total rank. The associated finite-group character is the Hall product of $\Xi_c$ with the determinant characters $\chi_l\circ\det$, taking the rank-$t_l$ component for each additional block. Finally, the local weighted sum for this induced character must act nontrivially on $f$, and the principal congruence kernel must fix $f$. [Lean source · definition](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=26#L22)

### L31 HasParahoricType.hasProductLabel

Let $\sigma$ be the base-block representation. The label projection of $y$ satisfies $e_c y\ne0$, and $L$ is an injection into the function space. The label element is defined to be zero for polynomials that are outside the labels of the base-block rank. Thus the nonzero projection gives that label condition. Write the block-parabolic action using $F(x)=L(\sigma(x)y)$, the base-block character $\psi$, and pairwise distinct additional characters $\chi_l$. Scale the roots of $c$ by the named unit $x_\psi$ to obtain $c'$. Scaling by a unit preserves the label conditions. Injectivity of the character naming makes the linear factors $X-x_{\chi_l}$ distinct, and the hypothesis excludes their roots from $c'$. Thus $c'\prod_l(X-x_{\chi_l})$ is separable. The fibers partition the coordinate indices, so the block sizes add up to the full rank. [Definition of the label element](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l61-labelidem) · [Lean source · label and rank conditions](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=45#L28)

Apply the block formula to an element of the principal congruence kernel. All its reduced blocks are identities, so it has the same action on $f$ as the identity matrix. The kernel is normal in the integral local group, so the action on the orbit of $f$ factors through the residue group.

Suppose the weighted sum over the full residue group kills $f$. The Frobenius reciprocity criterion gives vanishing of the parabolic weighted sum, evaluated at the identity translate. Substituting L17, the factors $\chi_l$ cancel against their conjugates, as the characters are unitary on units. On the base block $\Xi_{c'}(x)=\Xi_c(x)\psi(\det x)$, so $\psi$ likewise cancels. The remaining summand on the zeroth block is $\overline{\Xi_c(x)}L(\sigma(x)y)$. Projection from the parabolic to the zeroth block is surjective with fibers of equal size. The sum is a nonzero scalar multiple of $L(e_c y)$, since the common fiber size and the scalar normalizing the label element are nonzero. By injectivity and $e_c y\ne0$ it is nonzero, a contradiction. The full weighted sum is therefore nonzero, giving the product label. [Determinant twist](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l39-labelchar_mul_det) · [Vanishing criterion for induced averages](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean#l23-sum_evalgl_prod_eq_zero_iff) · [Lean source · reduction to the zeroth block](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=56#L45)

[Lean source](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=56#L31)
