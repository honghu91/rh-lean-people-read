# 循环子表示与光滑向量

### L10 cyclicSpan

固定向量 $y$，取全部平移 $\rho(g)y$ 的复线性张成，记作 $\operatorname{cyclicSpan}(\rho,y)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source#L10)

### L12 self_mem_cyclicSpan

取 $g=1$，$y=\rho(1)y$ 是张成集中的一个向量，所以属于循环子空间。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=13#L12)

### L15 apply_mem_cyclicSpan

对生成元，$\rho(g)\rho(h)y=\rho(gh)y$，仍是一个生成元。由线性，`Submodule.mapsTo_span` 把稳定性推广到其整个线性包。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=16#L15)

### L18 compactMean_mem_cyclicSpan

设 $x$ 属于循环子空间。把表示空间映到循环子空间的商。由于循环子空间对所有群元的作用稳定，$\rho(t)\rho(g)x$ 对每个 $t\in K$ 的商像都为零。光滑表示下紧群平均可用 `map_compactMean_of_const` 计算，故均值的商像仍为零。商映射核就是循环子空间。 [常值情形下的紧群平均公式](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean#l52-map_compactmean_of_const) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=21#L18)

### L25 smoothVectorRep

取被某个单位元邻域中所有元素固定的向量。零向量具有此性质。对两个向量取共同固定邻域的交，可证其和仍具有此性质，标量乘法直接由表示的线性保持。对 $a\in G$，若 $x$ 被邻域 $U$ 固定，则 $\rho(a)x$ 被连续映射 $g\mapsto a^{-1}ga$ 的逆像邻域固定，因为 $\rho(g)\rho(a)x=\rho(a)\rho(a^{-1}ga)x$。所以得到一个不变子空间及其子表示。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=27#L25)

### L29 类型类实例 L29

子表示中的元素附带了它在大表示中被某个单位元邻域固定的证明。这个邻域也固定受限表示中的该元素，因为子空间元素相等可由底层向量相等判定。故该子表示是光滑表示。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCyclicSubrep.lean&view=source&end=30#L29)
