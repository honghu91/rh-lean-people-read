# Schur 矩阵的连续性

### L10 continuous_schur

在交换拓扑环 $R$ 上，先取每个条目都是独立变量的通用方阵族 $X$。$S_\kappa(X)$ 的每个条目是多项式。对实际矩阵族 $g$，Schur 矩阵的基变换公式给 $S_\kappa(g)=\operatorname{ev}_g(S_\kappa(X))$。多项式求值由有限次连续的加法和乘法组成，因此各条目关于 $g$ 连续，矩阵值映射也连续。 [Lean 源码 · 用通用矩阵的多项式评价证明连续性](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurContinuous.lean&view=source&end=13#L8) · [Schur 基变换](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l155-schur_map)
