# 用标签投影构造共同基底层

### L23 exists_baseLevel

设标签族 $c$ 对辅助对 $O$ 适配，且扭转 $\vartheta$ 的分歧集 $Q$ 满足辅助条件。要找一个基底层 $B$，容纳标签投影 $e_c$ 的像，使 $M_ke_c$ 保整，并使 $B$ 的附着表示带有统一的跳跃和指定的局部消去式。这里 $M_k=D.\mathrm{chosenGroupOrder}$。 [Lean 源码 · 基底层的三个要求](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=31#L18)

**取标签幂等算子的固定空间。** 在辅助位点的局部群上作平移，限制到给定层群及层角色的空间。约化到选定位点的有限群后，标签中心幂等元的作用记为 $\rho$。原形式空间通过取光滑形式嵌到这里，而且 $\rho$ 在嵌入上恰对应 $e_c$。定义 $B$ 的底空间为 $\rho=1$ 的固定空间在光滑形式空间中的像。与相应局部作用交换的算子保持这个空间。因为 $e_c^2=e_c$，其像在 $\rho$ 的固定空间中，并且满足基底层本身的层约束。 [Lean 源码 · 固定空间与层条件](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=50#L32)

**消去积分投影的分母。** 标签中心幂等元是有限群元的线性组合，唯一需要清除的公共分母来自该群的阶。适配条件保证这个阶整除 $M_k$。乘 $M_k$ 以后，每项系数由整的特征标值和范数为 $1$ 的有限阶行列式角色组成，所用平移也保整。因此 $e_c$ 的 $M_k$ 倍将整形式映到整形式。 [Lean 源码 · 逐项验证整性](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=56#L50)

**识别基底层的归一化表示。** 对在坏位点之外加了有限层的特征系统，选一个非零本征形式。它在指定层之外球形。在每个选定位点，标签固定性给一个非零的抛物型分量，局部整体相容赋予该处的标签 $c_i$ 与 $\#n-\#r$ 个平凡根。乘归一化角色后，标签变为 $\widetilde c_i(X)(X-1)^{\#n-\#r}$，跳跃改成只由辅助对权及这次固定归一化决定的同一个 $J$。在 $Q$ 的位点，基底层角色给抛物型 $(1,\psi_w^{-1})$。惯性引理于是给

$$
(N(g)-\vartheta^{-1}_{\ell}(g)I)(N(g)-I)=0,
\qquad g\in I_{Q\cup\overline Q},
$$

其中 $N$ 是归一化表示，$\vartheta^{-1}_{\ell}$ 是逆角色的 $\ell$ 进实现，$I_{Q\cup\overline Q}$ 表示这些位点惯性群的并。所需的列条件和惯性约束都成立。 [Lean 源码 · 球形条件、标签和归一化](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=74#L57) · [带标签列的构造](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l187-islabelledcolumn_of_hasproductlabel) · [辅助位点的二次消去式](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l130-normalisedrep_quadratic_on_inertia)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean&view=source&end=74#L23)
