# Rational points and direct sums of framed Hermitian spaces

Let $V=(J,x)$, with Hermitian matrix $J$ over $E$ and adelic frame $x$ satisfying $x^*Jx=J_{\mathrm{std}}$. A rational point acts in standard coordinates by $x^{-1}\gamma x$, and a rational column vector $y$ has standard coordinates $x^{-1}y$. These formulas give criteria for changing coordinates, taking direct sums, and moving the frame. [Definition of a framed Hermitian space](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l268-space)

### L21 U.mem_range_sum

Set $J''=\operatorname{diag}(J,J')$. Suppose $J'$ is invertible and $g\in U(J'')$ has the same second block column as the identity. Write $g=\begin{pmatrix}a&0\\c&I\end{pmatrix}$. The upper right block of $g^*J''g=J''$ gives $c^*J'=0$, so $c=0$. Invertibility of $g$ makes $a$ invertible, and the upper left block gives $a^*Ja=J$. Thus $g=\operatorname{diag}(a,I)$ with $a\in U(J)$. Conversely this block diagonal matrix has the required second block column. If $J$ is invertible, the same cross-block comparison on the first block column gives the criterion for $g=\operatorname{diag}(I,b)$. [Lean source · Expanding the unitary condition in blocks and using invertibility](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=28#L18)

### L32 G.isClosedEmbedding_sum

Each adelic unitary group embeds as a closed subspace of its matrix space. The block diagonal matrix map has a continuous left inverse given by the two diagonal-block projections. Its image is closed, given by the vanishing of both off-diagonal blocks. Composing this map with the two closed matrix embeddings gives the closed embedding of the direct-sum group. [Lean source · Continuous block projections and the closed matrix embeddings](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=35#L30) · [Matrix formula for the direct-sum group map](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l155-gmat_sum)

### L37 G.continuous_reindex

In matrix coordinates, reindexing sends the entry at $(e^{-1}i,e^{-1}j)$ to the new position $(i,j)$. Every component is a continuous coordinate projection, so the matrix map is continuous. The topology on the group is induced by its matrix coordinates, giving continuity of the group map. [Lean source · Reducing continuity to entry projections](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=38#L37)

### L40 G.continuous_neg

Reversing the signs multiplies both sides of the archimedean unitary identity by $-1$ and leaves the finite condition the same. The group map therefore leaves the matrix coordinates as they are. Continuity follows from that of the matrix coordinate map. [Lean source · Applying the matrix criterion for continuity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source#L40)

### L48 Space.ext

Suppose two spaces of the same signature have frame $x$. Their frame identities give $x^*Jx=x^*J'x$, viewing the rational matrices as adelic. Cancel the two invertible frame factors to get equality of the matrices over the adeles. The embedding of $E$ into the adeles is injective entrywise, so $J=J'$ and the spaces are equal. [Lean source · Canceling the common frame and using injectivity](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=49#L48)

### L51 Space.mem_Γ_iff_range

An element of $\Gamma_V$ is of the form $x^{-1}\gamma x$ with $\gamma\in U(J)(E)$, so every entry of $xgx^{-1}$ comes from $E$. Conversely, if all entries come from $E$, take their preimages to get $\gamma$. The conjugated unitary identity $\gamma^*J\gamma=J$ descends from the adeles to $E$ by injectivity. The adelic matrix is invertible, so the determinant of $\gamma$ is nonzero in $E$. Thus $\gamma\in U(J)(E)$ and $g$ is its rational embedding. [Lean source · Taking rational preimages and testing membership in the unitary group](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=54#L51)

### L58 Space.witt

Let $X,Y$ be column frames with left inverses and $X^*JX=Y^*JY$. This gives an isometry from the column space of $X$ to that of $Y$. The frame identity makes $J$ Hermitian and nondegenerate. CM conjugation is nontrivial, so there is $z\in E$ with $z-\bar z$ nonzero and hence invertible. Witt extension now gives $g\in U(J)(E)$ satisfying $gX=Y$. [Lean source · Hermitian, nondegeneracy, and conjugation hypotheses](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=59#L56) · [Witt extension by successive quasi-reflections](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l118-witt_of_quasireflection_mem)

### L61 Space.ratEmbed_mulVec_vecAtPoint

Act in standard coordinates after changing coordinates for the vector. The result is $(x^{-1}\gamma x)(x^{-1}y)=x^{-1}(\gamma y)$, which also comes from acting in rational coordinates and then changing coordinates. [Lean source · Expanding the rational embedding and the frame coordinates](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=62#L61)

### L64 Space.stdForm_vecAtPoint

In $(x^{-1}y)^*J_{\mathrm{std}}(x^{-1}z)$ substitute $J_{\mathrm{std}}=x^*Jx$. The frame factors cancel on both sides of the form, leaving the adelic image of $y^*Jz$. [Lean source · Substituting the frame identity and canceling the factors](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=65#L64)

### L67 Space.vecAtPoint_injective

The map $y\mapsto x^{-1}y$ embeds each entry into the adeles and then multiplies by an invertible matrix. Both steps are injective, so their composite is injective. [Lean source · Composing an injective embedding with an invertible action](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=68#L67)

### L70 Space.sum_ratEmbed

The direct sum uses block diagonal frames and rational group elements. Conjugation takes place in each block separately because the off-diagonal blocks vanish. Thus taking the direct sum before rational embedding gives the same result as embedding each factor and then taking the direct sum. [Lean source · Comparing matrix coordinates before and after the direct sum](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=71#L70)

### L73 Space.sum_vecAtPoint

The inverse of the direct-sum frame is the block diagonal sum of $x_V^{-1}$ and $x_W^{-1}$. Multiplying the vector $(y,z)$ gives $(x_V^{-1}y,x_W^{-1}z)$. [Lean source · Multiplying a split column vector by the block diagonal frame](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=74#L73)

### L76 Space.sum_mem_Γ

In rational coordinates, the conjugated matrix of $G.\mathrm{sum}(g_V,g_W)$ has diagonal blocks $x_Vg_Vx_V^{-1}$ and $x_Wg_Wx_W^{-1}$. Its off-diagonal blocks vanish, so every entry is rational exactly when both diagonal blocks are rational entrywise. Applying L51 to each block gives the two conditions for $\Gamma_V$ and $\Gamma_W$. [Lean source · Applying the entrywise rationality criterion to both blocks](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source#L76)

### L78 Space.signedSpace_eq_reindex

Under the stably unramified hypothesis, suppose the frame of $V$ equals the standard frame for signs $s$, and the index bijection $e$ carries $s$ to $t$. Each diagonal entry of the standard frame depends only on its coordinate's sign. Thus reindexing by $e$ gives the standard frame for signs $t$. By L48 the two spaces with the same frame are equal. [Lean source · Comparing the reindexed diagonal frames and applying extensionality](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source&end=79#L78) · [Definition of the standard space of a given signature](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l203-signedspace)

### L81 Space.mem_move_Γ

Move the frame from $x$ to $xa$. The rational coordinate matrix of $g$ in the new frame is $(xa)g(xa)^{-1}=x(aga^{-1})x^{-1}$. By L51, entrywise rationality is equivalent to $aga^{-1}$ belonging to $\Gamma_V$ for the old frame. [Lean source · Translating rationality in the moved frame into conjugation in the old one](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean&view=source#L81)
