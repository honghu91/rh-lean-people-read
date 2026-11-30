# 映射关系与上同调拉回

### L15 relationLocus

对对象 $A$，取 $W(A)$ 中满足 $\sum_i c_i[f_i(A)(x)]=0$ 的点。对任意箭头 $A\to B$，$f_i$ 的自然性给出 $f_i(B)(W(A\to B)x)=Y(A\to B)f_i(A)x$。把同一个 $Y(A\to B)$ 线性延拓后应用于零关系，关系仍为零。这是 `Cancels.mono` 在此处的应用，因而这些点构成子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean&view=source#L15)

### L17 relationLocus_sum_eq_zero

把关系子函子包含进 $W$ 后，在线性延拓的映射和 $\sum_i c_i\mathbb Z[f_i]$ 下，一个生成元 $[x]$ 的像恰为 $\sum_i c_i[f_i(x)]$。由 $x$ 的定义此和为零。`freeAb.hom_ext` 由生成元推广到整个自由阿贝尔群函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean&view=source&end=18#L17)

### L22 H.sum_map_eq_zero_of_relationLocus

设 $j$ 是关系子函子的包含，$x\in H^n(Y,F)$。所求和的拉回为 $j^*(\sum_i c_i f_i^*x)=\sum_i c_i(f_i\circ j)^*x$。上同调映射对自由阿贝尔群函子之间的态射可加，又尊重复合。上一条 `relationLocus_sum_eq_zero` 说明对应的态射之和为零，所以拉回为零。假设此包含是系数 $F$ 的上同调等价，故 $j^*$ 在第 $n$ 次单射，原和也为零。 [关系子函子的自由阿贝尔群恒等式](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean#l17-relationlocus_sum_eq_zero) · [上同调等价的定义](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean#l102-iscohomequiv) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FRelations.lean&view=source&end=24#L22)
