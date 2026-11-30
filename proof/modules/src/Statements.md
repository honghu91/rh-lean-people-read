# 黎曼猜想与 Dirichlet L 函数的命题定义

设 $N\ge1$，$\chi$ 是模 $N$ 的复 Dirichlet 特征标，$L(s,\chi)$ 是对应的 $L$ 函数。

### L3 RiemannZetaZerosOnLine

对任意 $s\in\mathbb C$，若 $\zeta(s)=0$，$s$ 不属于 $-2,-4,-6,\ldots$，且 $s\ne1$，则 $\operatorname{Re}s=1/2$。入口定理从模 $1$ 的 Dirichlet $L$ 函数和完备 $\zeta$ 函数的反射公式推出这个命题。 [证明入口](/proof/notes?file=src%2FMain.lean#l4-riemannhypothesis) · [Lean 源码 · 量化与零点条件](/?file=src%2FStatements.lean&view=source&end=4#L3)

### L6 DirichletLNonvanishingRightOfHalf

对所有 $N\ge1$、模 $N$ 的 $\chi$ 和复数 $s$，若 $\operatorname{Re}s>1/2$，且 $\chi$ 非主或 $s\ne1$，则 $L(s,\chi)\ne0$。后一个条件排除主特征标在 $s=1$ 的极点。 [右半平面无零点的证明](/proof/grh#证明右半平面无零点) · [Lean 源码 · 半平面与极点条件](/?file=src%2FStatements.lean&view=source&end=8#L6)

### L10 DirichletLZerosOnLine

对所有 $N\ge1$ 和模 $N$ 的 $\chi$，若 $s$ 满足 $0<\operatorname{Re}s<1$ 且 $L(s,\chi)=0$，则 $\operatorname{Re}s=1/2$。证明把右半平面无零点性分别用于零点和函数方程给出的反射点。 [反射到临界线的推导](/proof/notes?file=src%2FMain.lean#l10-lfunction_eq_zero_re) · [Lean 源码 · 临界带内的零点](/?file=src%2FStatements.lean&view=source&end=12#L10)

### L14 PrimitiveDirichletLZerosOnLine

对上一条增加 $\chi$ 是本原特征标的条件，结论仍是所有临界带零点都满足 $\operatorname{Re}s=1/2$。对应的入口证明直接用任意特征标的结果。 [本原特征标的推论](/proof/notes?file=src%2FMain.lean#l12-lfunction_eq_zero_re_of_isprimitive) · [Lean 源码 · 限制到本原特征标](/?file=src%2FStatements.lean&view=source&end=16#L14)
