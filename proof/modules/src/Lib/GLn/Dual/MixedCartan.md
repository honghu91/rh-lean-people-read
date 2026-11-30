# Weyl 格与对偶 Weyl 格的 Cartan 嵌入

普通 Cartan 矩阵每一行记录两个标准基多项式的积在合并权的基中的坐标。对第二个张量因子接上补子式对偶，便得到一个整系数的等距嵌入。[普通 Cartan 映射的证明](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l109-polyrepcomulmatrix_isometry_and_equivariant) · [整数对偶等距](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l102-exists_dual_isometry)

### L15 mixedWeight

令 $m=|n|$。在每个位点 $\tau$，令 $\kappa_-^\vee(\tau,h)=\kappa_-(\tau,m-h)$，减法在自然数中截断。混合形状定义为 $\ell=\kappa_+ + \kappa_-^\vee$。有效高度满足 $0<h<m$，此处第二项把高度反射成补列高度。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=15#L13)

### L20 PolyRep.MixedCartanEmbedding

这个结构保存一个从 $\Delta_\ell$ 到 $\Delta_{\kappa_+}\otimes\Delta_{\kappa_-}$ 的整数矩阵 $M$，一个整数左逆的存在性和 Gram 等式 $M^{\mathsf T}(G_{\kappa_+}\otimes G_{\kappa_-})M=G_\ell$。在任意特征零域上，还要求单位阵处的评价向量映到 $e_{\kappa_+}(I)\otimes e_{\kappa_-}(w_0)$，其中 $w_0$ 是逆序置换。等变关系为

$$
(S_{\kappa_+}(g)\otimes S_{\kappa_-}(g^{-\mathsf T}))M
=\left(\prod_\tau \det(g_\tau)^{-d_\tau}\right)M S_\ell(g),
\qquad d_\tau=\sum_{0<h<m}\kappa_-(\tau,h).
$$

[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=29#L17)

### L34 nonempty_mixedCartanEmbedding

令 $C$ 为形状 $\kappa_+,\kappa_-^\vee$ 的普通 Cartan 映射，并令 $J:\Delta_{\kappa_-^\vee}\to\Delta_{\kappa_-}$ 为整数对偶等距。取 $M=(I\otimes J)C$。若 $C$ 的整数左逆为 $D$，$M$ 的整数左逆便为 $D(I\otimes J^{-1})$。同样，$J^{\mathsf T}G_{\kappa_-}J=G_{\kappa_-^\vee}$ 和 $C$ 的 Gram 等距式合起来给出 $M$ 的 Gram 等距式。 [普通 Cartan 映射的整数左逆](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l119-polyrephasleftinv_comulmatrix)

$C$ 把 $e_\ell(I)$ 分成两个同处单位阵的评价向量，而 $J$ 把第二个送到逆序置换阵的评价向量。用普通 Cartan 映射的等变性，将 $S_\ell(g)$ 移到张量两因子中。再由 $S_{\kappa_-}(g^{-\mathsf T})J=(\prod_\tau\det(g_\tau)^{-d_\tau})J S_{\kappa_-^\vee}(g)$，得到结构所需的扭转等变关系。目标域上的矩阵由整数矩阵作基变换得到。 [Lean 源码 · 构造](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=43#L31)

### L47 mixedCartan

从 L34 给出的非空类型中选择一个嵌入，其矩阵和全部性质随该结构一并保留。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=47#L45)
