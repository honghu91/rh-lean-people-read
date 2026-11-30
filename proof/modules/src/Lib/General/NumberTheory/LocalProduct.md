# 有限个局部完备化的乘积

设 $P$ 是有限位集，$E_w$ 与 $\mathcal O_w$ 分别是各位的完备化和整数环。此处的半局部结构把这些局部数据逐坐标合并。 [半局部结构要求的整数环、均匀化元和 Haar 条件](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l47-semilocalfield)

### L13 LocProd

定义 $E_P=\prod_{w\in P}E_w$，环运算和拓扑都按有限乘积取得。 [Lean 源码 · 有限位完备化乘积](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean&view=source&end=13#L12)

### L17 局部乘积的半局部结构

取整数环 $\mathcal O_P=\prod_{w\in P}\mathcal O_w$。每个因子紧且开，局部 Haar 测度给它体积一，所以有限积也紧、开且体积一。取 $\varpi=(\pi_w)_w$，其中每个 $\pi_w$ 为均匀化元。它在环境乘积中可逆且逐坐标整。因每个 $\pi_w$ 的赋值严格小于一，$\varpi^j$ 逐坐标趋于零，故在乘积中趋于零。给定环境环的两个元素，在各局部因子分别取赋值对条件中的幂等元和系数。逐坐标合并这些选择，便给出乘积中的幂等元和系数，验证了乘积的赋值对条件。 [赋值子环给出赋值对](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l384-isvaluationpair_valuationsubring) · [Lean 源码 · 将紧开整环、均匀化元和赋值对逐坐标组装](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean&view=source&end=23#L17)

### L25 mem_O_locProd

按整数环的乘积定义，$x\in\mathcal O_P$ 恰好当每个 $x_w$ 在 $\mathcal O_w$ 中，即 $v_w(x_w)\le1$。 [Lean 源码 · 展开乘积子环的成员关系](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean&view=source#L25)
