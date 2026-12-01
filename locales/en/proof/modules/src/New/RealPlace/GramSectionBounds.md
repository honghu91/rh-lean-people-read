# The open-cell section, its differentiability, and its norm bounds

Put $n=o+1$, $F=(e_0,\ldots,e_{o-1},z)$, and $F'=(e_0^*,\ldots,e_{o-1}^*,x_{k_0})$. The combined columns of $F,F'$ are Euclidean orthonormal. We construct the section matrix and bound its local variation as a function of the frame pairing matrix. [The frame and complementary frame used in the section](#l44-sectionframe "Starts at the first subsection for these definitions or lemmas")

### L18 invCorner

For a matrix $Z$ of order $n$, write $\xi(Z)=(Z^{-1})_{oo}$ for the bottom-right entry of its inverse. We use this coordinate on the set where $Z$ is invertible. [Lean source · Reading the last entry on the inverse diagonal](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=18#L16)

### L22 Shape.openCell

The open cell $\Omega$ consists of matrices with $\det Z\ne0$ and $|\xi(Z)|<1$. [Lean source · The two defining conditions of the open cell](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=22#L20)

### L26 cornerDefect

Define $\delta(Z)=1-|\xi(Z)|^2$. It is positive on $\Omega$ and determines the scale of the last column in the section. [Lean source · Definition of the last-coordinate defect](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=26#L24)

### L30 IsBoundedInCell

The condition $\mathrm{IsBoundedInCell}(Z,P)$ means that $Z\in\Omega$ and that $\|Z^{-1}\|,\|Z\|,\delta(Z)^{-1/2}$ are all at most $P$. [Lean source · Three uniform bounds inside the cell](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=30#L28)

### L33 diagLast

Write $D(t)=\operatorname{diag}(1,\ldots,1,t)$, which scales only frame coordinate $o$. [Lean source · Diagonal scaling of the last coordinate](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=33#L32)

### L39 sectionCoeff

Let $P_o=\mathbf e_o\mathbf e_o^*$ be the projection onto the last coordinate. The section coefficient is the matrix

$$
Y(Z,W)=-P_o-\tfrac12(I-P_o)W^{-1}P_o Z^{-1}(I+P_o).
$$

This follows by substituting $D(0)=I-P_o$ and $I-D(1/2)=P_o/2$. The actual section uses $W=Z^*$, while keeping an independent variable $W$ gives a complex differentiability estimate. [Lean source · Coefficient of the section on the original frame](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=40#L35)

### L44 sectionFrame

Let $s=\sqrt{1-\xi(Z)\xi(W)}$ be the principal square root, and define $S(Z,W)=(FY(Z,W)+F'D(s))Z$. Its columns will be the images of $F$ under the section. For $Z\in\Omega$ and $W=Z^*$ we have $s=\sqrt{\delta(Z)}$. [Lean source · Assembling the section columns from the two frames](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=44#L42)

### L48 sectionMatrix

The section matrix takes the value $S=S(Z,W)$ on $F$, the value $(FW^{-1}-SY(W,Z))D(s^{-1})$ on $F'$, and the identity on the Euclidean orthogonal complement of their column spaces. In terms of the corresponding projections it is

$$
I-FF^*-F'(F')^*+SF^*
+ (FW^{-1}-SY(W,Z))D(s^{-1})(F')^*.
$$

[Lean source · Assembling the three blocks of the section matrix](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=49#L46)

### L57 gramDiscReal_eq

When $\det Z\ne0$, the adjugate formula gives $\xi(Z)=D_o(Z)/\det Z$, where $D_o$ is the principal minor obtained by deleting the last row and column. Consequently

$$
\mathfrak g(Z)=|\det Z|^2-|D_o(Z)|^2=|\det Z|^2\delta(Z).
$$

[Lean source · Reading the inverse corner from the adjugate](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=58#L57)

### L60 mem_openCell_iff

If $\det Z=0$, then $\mathfrak g(Z)=-|D_o(Z)|^2\le0$. If $\det Z\ne0$, the displayed formula gives $\mathfrak g(Z)>0$ exactly when $\delta(Z)>0$, or equivalently $|\xi(Z)|<1$. Thus $Z\in\Omega$ if and only if $\mathfrak g(Z)>0$. [Lean source · Invertible and singular cases](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=61#L60)

### L63 continuous_gramDiscReal

The function $\mathfrak g(Z)$ is the difference of the squared absolute values of two determinants, so it is continuous on all matrices. [Lean source · Continuity of determinants and squared absolute values](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=64#L63)

### L67 isOpen_openCell

The preceding equivalence gives $\Omega=\mathfrak g^{-1}((0,\infty))$. Thus $\Omega$ is open as the inverse image of an open set by a continuous function. [Lean source · The open cell as the inverse image of the positive real axis](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=68#L66)

### L72 differentiableAt_sectionMatrix_uncurry

If $Z,W\in\Omega$, both matrices are invertible and $|\xi(Z)\xi(W)|<1$. Thus $1-\xi(Z)\xi(W)$ lies in the right half-plane, where the principal square root is holomorphic and nonzero. Matrix inversion is holomorphic on the invertible matrices. Treating $Z,W$ as independent complex variables, the section matrix is jointly complex differentiable by these facts and holomorphicity of addition and multiplication. [Lean source · Independent complex variables and the holomorphic domain of the principal square root](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=79#L72)

### L81 cornerDefect_pos

For $|\xi(Z)|<1$ we have $|\xi(Z)|^2<1$, hence $\delta(Z)>0$. [Lean source · Positivity from the open-cell condition](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source#L81)

### L83 sqrt_eq_sqrt_cornerDefect

If $Z\in\Omega$, then $Z$ is invertible and $\xi(Z^*)=\overline{\xi(Z)}$. Thus $1-\xi(Z)\xi(Z^*)=\delta(Z)$ is positive real, and its principal complex square root is its positive real square root. [Lean source · Real square root on the conjugate-transpose pair](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=84#L83)

### L89 differentiableAt_sectionMatrix

Regard the jointly complex differentiable map as real-differentiable and compose with the real-linear map $Z\mapsto(Z,Z^*)$. The chain rule gives real differentiability of the section matrix as a function of $Z$. [Lean source · Restricting the complexified matrix to conjugate-transpose pairs](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=91#L86)

### L96 norm_sectionMatrix_le

Let $\epsilon>0$ and $P\ge8$. Suppose every matrix in the open ball of radius $\epsilon$ about $Z_0$ satisfies $\mathrm{IsBoundedInCell}(\,\cdot\,,P)$. If $(Z,W)$ belongs to the product ball, then $Z$ is within $\epsilon$ of $Z_0$ and $W$ is within $\epsilon$ of $Z_0^*$. Thus $W^*$ also lies in the original ball, so the norm, inverse norm, and last-coordinate defect of $W$ satisfy the same bounds with $P$. For the complex square root we use the lower bound

$$
|1-\xi(Z)\xi(W)|\ge 1-|\xi(Z)|
=\frac{\delta(Z)}{1+|\xi(Z)|}\ge \frac{1}{2P^2}.
$$

Hence $|s|\le2$ and $|s^{-1}|\le2P$. In the coefficient formula the projection and the diagonal factor yield $\|Y(Z,W)\|,\|Y(W,Z)\|\le1+P^2$. Since $F,F'$ are isometric embeddings, $\|S(Z,W)\|\le(P^2+3)P\le2P^3$, and $\|(F W^{-1}-S Y(W,Z))D(s^{-1})\|\le(P+2P^3(1+P^2))2P\le10P^6$. The orthogonal-complement projection has norm at most one, so the complexified section has operator norm at most $1+2P^3+10P^6\le P^{12}$. In particular $\|\mathrm{sectionMatrix}(Z_0)\|\le P^{12}$. [Lean source · Bounding the square root, inverses, and section blocks on the product ball](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=111#L94)

The complexified section is holomorphic and bounded on the product ball. Use the maximum norm of the two components, so $Z\mapsto(Z,Z^*)$ preserves distances. Apply the Lipschitz estimate centered at the center of the ball and restrict to these conjugate-transpose pairs to obtain

$$
\|\mathrm{sectionMatrix}(Z)-\mathrm{sectionMatrix}(Z_0)\|
\le (2P^{12}/\epsilon)\|Z-Z_0\| .
$$

Taking the derivative at the center gives $\|d\,\mathrm{sectionMatrix}(Z_0)\|\le2P^{12}/\epsilon$. [Local Lipschitz estimate for a bounded holomorphic function](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l87-norm_sub_le_of_holomorphic_bdd) · [Lean source · Transferring the neighborhood estimate to the real derivative](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=114#L112)

[Lean source](/?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean&view=source&end=114#L96)
