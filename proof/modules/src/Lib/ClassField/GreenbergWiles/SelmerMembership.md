# Selmer 余循环的成员条件

### L17 mem_selmerModule_iff

展开 `selmerModule`，得到由关系定义的子模与局部常值函数子模的交。把关系集合的并按来源拆开。余循环关系给 $c(gh)=c(g)+\rho(g)c(h)$。在每个 $g\in\mathrm{inertiaAbove}(S^{\mathrm c})$ 处，单点关系要求 $c(g)=0$。其余关系合起来正是 $c\in\mathrm{obeying}(L,B)$。这些条件加上局部常值逐项等价于原来的成员条件。 [Selmer 模的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l76-selmermodule) · [余循环关系的成员判据](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l97-mem_obeying_cocyclerels) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerMembership.lean&view=source&end=19#L17)

### L23 selmerModule_mono

按 L17 展开两个成员条件。余循环等式与局部常值来自原假设，$K\subseteq L$ 使得满足 $L$ 的关系就满足 $K$ 的关系。若某处 $v\notin T$，则 $v\notin S$ 时由原非分歧条件得惯性取值为零，$v\in S$ 时有 $v\in S\setminus T$，由新增假设得相同结论。于是 $c$ 满足全部目标条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerMembership.lean&view=source&end=25#L23)
