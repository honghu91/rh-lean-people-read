# Matrix relations and cocycles for column representations

### L16 obeyingCocycles

Given column representations $u_x$, a target representation $\rho$, and a scalar $a$, take a $\rho$-cocycle $c$ modulo $a$. For every finitely supported coefficient family $\theta$ satisfying $\sum_g\theta_g(u_x(g)-1)=0$ for all $x$, require $\sum_g\theta_g c(g)=0$. This is the intersection of the cocycle module with the kernels of evaluation of all matrix-difference relations. [Lean source](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=17#L14)

### L22 obeyingCocycles.exists_graph_subrepresentation

Let $O$ be a commutative Noetherian ring and assume the family of representations is finite. Define $L(\theta)=(\sum_g\theta_g(u_x(g)-1))_x$ and $C(\theta)=\sum_g\theta_g c(g)$. Because $c$ satisfies all the relations, $\ker L\subseteq\ker C$. Let $\mathcal M$ be the ambient module of integral matrix families. Artin–Rees gives $k$ with $\operatorname{im}L\cap a^{k+1}\mathcal M\subseteq a\operatorname{im}L$. Consider the module of points $(L(\theta)+a^{k+1}v,C(\theta))$. If the first coordinate is zero, then $L(\theta)=aL(\eta)$ for some $\eta$, so $C(\theta)=aC(\eta)=0$ because $a$ kills the cocycle coefficient module. Hence the first projection is injective on this submodule. [Lean source · Artin–Rees and injectivity](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=37#L19)

Under the action of $g$, the vector from a single point $h$ satisfies

$$
u(g)(u(h)-1)=(u(gh)-1)-(u(g)-1),\qquad
\rho(g)c(h)=c(gh)-c(g).
$$

The submodule $a^{k+1}\mathcal M$ is stable under left multiplication by the representation matrices. The two identities give the action on each graph generator as a matrix difference in the first component and its cocycle value in the second. Thus the whole graph module is stable. Take $\theta=[g]$ to obtain the required graph points. [Lean source · Stability of the graph under the group](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=34#L29)

### L41 RowBlockIndex

Index the row block and the string of character blocks by $\operatorname{Option}(\operatorname{Fin} t)$. The empty option gives the row block, with coordinates indexed by $r$. Each character block has one coordinate. [Lean source](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=41#L39)

### L46 Finiteness of the block indices

The row block uses the finite original row index set. Each character line has a one-element index type, which is finite. [Lean source](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=46#L46)

### L50 blockRep

On the row block use the given representation $T$. Character block $e$ is the rank-one Tate representation with action by the $-e$ power of the cyclotomic character. [Lean source](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=51#L48)
