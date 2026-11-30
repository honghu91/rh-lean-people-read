# 不交并的上同调

### L9 H.sigma_bijective

对次数 $n$ 作归纳，并允许系数函子 $F$ 变化。零阶用 `homEquiv₀` 把上同调识别为态射，再用 `freeAb.homEquiv` 识别为从集合值函子到 $F$ 底层的自然变换。不交并的泛性质使给出该自然变换等价于给出到每个分量的限制，正是这里的映射。

归纳步取 $F$ 的内射嵌入 $0\to F\to I$，以 $Q$ 为余核。对不交并及各分量，系数短正合列给出自然的上同调长正合列。由于 $I$ 内射，$H^{n+1}(-,I)=0$，故从 $H^n(-,Q)$ 的连接映射满射到 $H^{n+1}(-,F)$，其核为 $H^n(-,I)$ 的像。归纳假设使 $I,Q$ 在第 $n$ 阶的两个限制映射都是双射。应用 `LongExactSeq.Hom.bijective_succ_family`，由这些相容的核与满射，得到 $F$ 在第 $n+1$ 阶的限制双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDisjointUnions.lean&view=source&end=17#L9)
