# 列表示的矩阵关系与余循环

### L16 obeyingCocycles

给定列表示 $u_x$、目标表示 $\rho$ 和模数 $a$，取模 $a$ 的 $\rho$-余循环 $c$。额外要求任一有限支撑系数族 $\theta$ 若满足 $\sum_g\theta_g(u_x(g)-1)=0$ 对所有 $x$ 成立，则也满足 $\sum_g\theta_g c(g)=0$。这是余循环模与所有矩阵差关系求值之核的交。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=17#L14)

### L22 obeyingCocycles.exists_graph_subrepresentation

记 $L(\theta)=(\sum_g\theta_g(u_x(g)-1))_x$，$C(\theta)=\sum_g\theta_g c(g)$。因为 $c$ 遵从所有关系，$\ker L\subseteq\ker C$。设 $\mathcal M$ 为整矩阵族的环境模。Artin–Rees 给 $k$，使 $\operatorname{im}L\cap a^{k+1}\mathcal M\subseteq a\operatorname{im}L$。考虑由点 $(L(\theta)+a^{k+1}v,C(\theta))$ 组成的模。若第一坐标为零，则 $L(\theta)=aL(\eta)$ 对某个 $\eta$ 成立，所以 $C(\theta)=aC(\eta)=0$。因此环境模的第一投影在该子模上单射。 [Lean 源码 · Artin–Rees 与单射](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=37#L19)

作用 $g$ 后，来自单点 $h$ 的向量满足

$$
u(g)(u(h)-1)=(u(gh)-1)-(u(g)-1),\qquad
\rho(g)c(h)=c(gh)-c(g).
$$

清分母空间 $a^{k+1}\mathcal M$ 也保持，所以此模为群作用下的子表示。取 $\theta=[g]$，得到每个所需的图点。 [Lean 源码 · 图在群作用下稳定](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=34#L29)

### L41 RowBlockIndex

行加上字符串的块使用 $\operatorname{Option}(\operatorname{Fin} t)$ 编号。无索引的块是整个行，其基由 $r$ 编号。每个字符块的基仅有一个元素。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=41#L39)

### L46 块指标的有限性

行块使用原行指标的有限性。每条字符线的基由单元素类型编号，自然有限。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=46#L46)

### L50 blockRep

行块上的表示为给定 $T$。第 $e$ 个字符块为秩一 Tate 表示，群作用由圆分特征的 $-e$ 次幂给出。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean&view=source&end=51#L48)
