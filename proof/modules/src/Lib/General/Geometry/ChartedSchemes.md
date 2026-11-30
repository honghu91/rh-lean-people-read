# 比较同构的封闭性与带图册概形

### L23 Comparison.isClosedClass

给定沿源范畴之间的函子定义的比较 $c$。对目标范畴上的阿贝尔群值函子 $N$，在两个源范畴上分别用 $\psi$ 与 $\psi'$ 预合成。函子范畴的正合性逐对象判定，所以两个预合成函子都正合。用 $N$ 对 $\eta$ 逐点取像，得到所需的自然比较映射。此时 `Comparison.devissage` 的 `isClosedClass` 分量给出所求结论。零函子满足各阶双射，且短正合列的首项满足条件时，中项与末项的条件等价。 [比较同构的 dévissage 引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l176-comparisondevissage) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FChartedSchemes.lean&view=source&end=24#L23)

### L28 Comparison.IsBijectiveOn

给定集合值函子 $P$，两边的系数对象分别从 $P\circ\psi$ 与 $P\circ\psi'$ 取自由阿贝尔群。把 $P$ 对 $\eta$ 的逐点像线性延拓后配合 $c$，得到从前者的上同调到后者的比较映射。性质 `IsBijectiveOn` 要求每个次数的映射都是双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FChartedSchemes.lean&view=source#L28)

### L32 IsCharted

设 $k$ 为 $R$-代数。对 $Y\to\operatorname{Spec}R$ 取其在 $k$-代数上的点函子。类 `IsCharted` 的数据是一条存在性证明，即此点函子存在某个满足 `IsCharting` 的子函子 $V$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FChartedSchemes.lean&view=source&end=33#L32)
