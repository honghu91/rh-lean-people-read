# 有限重合点与局部 Jacobian 比值

### L15 ConstIfCoincident

在对偶数环值点 $x$ 上，若两映射的值相同，要求先将 $x$ 沿 $\varepsilon\mapsto0$ 化为 $k$ 点，再扩回 $k[\varepsilon]$ 后仍等于 $x$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source#L15)

### L19 IsCoincidenceSet

要求每个对偶数环值重合点都满足 L15，有限集 $s$ 中各点均重合，而且任意域值重合点都由 $s$ 的某个元素沿结构映射延拓得到。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=20#L19)

### L25 exists_isCoincidenceSet

设 $k$ 代数闭，$X$ 分离，所有对偶数值重合点都常值，且有限张 étale 图覆盖全部域值重合点。在每张图的通用点上，用分离性选重合理想 $J$，沿图坐标环的同态取像后，两像相等恰等价于消去 $J$。图的坐标环是有限型 $k$ 代数，故诺特，$J$ 有有限个极小素理想。对每个这样的 $\mathfrak p$，用零点定理取 $k$ 点 $o$ 使 $\mathfrak p\subseteq\ker o$。收集各图的这些点成有限集。每点都消去 $J$，因此确为重合点。

反过来，给域值重合点，将它写成所覆盖图的坐标环到域的映射 $\phi$。其素核含 $J$，故含某个上述 $\mathfrak p$。在对应的 $o$ 处，任一消去 $J$ 的切向量都给对偶数值重合点。它按假设为常值，图的单射性使环映射的 $\varepsilon$ 分量逐项为零。由 `exists_mem_colon_of_tangent`，存在 $b\notin\ker o$ 且 $b\,\ker o\subseteq J$。因为 $b\notin\mathfrak p$ 而 $\mathfrak p$ 素且包含 $J$，得 $\ker o\subseteq\mathfrak p\subseteq\ker\phi$。由 `eq_comp_structureMap_of_ker_le`，$\phi$ 是沿 $k\to K$ 的 $o$ 的延拓。对偶数值条件就是原假设，故得 L19 的全部条件。 [由切向量消失控制冒号理想](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean#l10-exists_mem_colon_of_tangent) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=41#L25)

### L45 HasJacobianRatio

对每个含 $c(w)$ 的 $d$ 坐标图，把切向量的坐标读作各图坐标的 $\varepsilon$ 分量。要求存在行列式为 $n$ 的矩阵 $N$，使对每个基点为 $w$ 的切向量，及表示 $u,c$ 两像的图坐标的箭头 $\alpha,\gamma$，有 $t\xi(\alpha)-\xi(\gamma)=N(\xi(\alpha)-\xi(\gamma))$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=48#L45)

### L53 EtaleChart.tangent_mem_range_of_jet

从 $k\oplus T^*$ 到 $k$ 的投影和从 $k[\varepsilon]$ 到 $k$ 的投影都是平方零扩张。图的开性使 $v$ 有图坐标环映射 $\gamma$，且同一基点的切向量都还在图中。图的 étale 唯一性说明两个切向量若基点相同且 $\varepsilon$ 坐标均相同，表示它们的环映射相等。对 $v$ 沿 $\phi\in T$ 求值所得的向量，其第 $i$ 个坐标是线性式 $\gamma(X_i)$ 的平方零分量在 $\phi$ 上的值。若这些坐标相同，étale 唯一性先给向量相同，再由题设的注入性得 $\phi$ 相同。故这个坐标映射线性单射，由两空间同维扩成线性同构 $D$。任给同基点的切向量，取其图坐标的 $D$ 原像，再用同一个唯一性得它是相应的求值切向量。坐标式也由图的单射性得出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=67#L53)

### L72 IsTangentPoly.hasJacobianRatio

取切多项式数据中的 $T$、射流 $v$ 及线性算子 $B$。在第 $\phi$ 个切向量上，$u$ 的值等于 $c$ 在第 $B\phi$ 个切向量上的值，且 $c$ 在这些向量上单射。多项式公式为 $P(t)=P(0)\det(1-tB)$。由 $P(1)\ne0$，$S=1-B$ 可逆且 $P(0)\ne0$。由 L53 对源的图应用，所有在 $w$ 上方的切向量都是射流求值向量。若它在两映射下重合，单射性给 $B\phi=\phi$，所以 $S\phi=0$、$\phi=0$。零方向的求值通过 $k$，故该切向量常值。

再对含 $c(w)$ 的任一目标图用 L53，得到 $D:T\simeq k^d$，使 $u,c$ 的坐标分别为 $D(B\phi),D(\phi)$。取算子 $D(1-tB)S^{-1}D^{-1}$ 的矩阵。它把坐标差 $-D(S\phi)$ 送到 $D(tB\phi-\phi)$。由行列式乘法性与共轭不变性，其行列式为 $\det(1-tB)/\det(1-B)=P(t)/P(1)$。这给 L45 所需结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FWoodsHole%2FIsolatedCoincidences.lean&view=source&end=85#L72)
