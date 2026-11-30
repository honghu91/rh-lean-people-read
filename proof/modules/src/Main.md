# 证明入口的五个定理

设 $N$ 为正整数，$\chi$ 是模 $N$ 的复 Dirichlet 特征标。记 $L(s,\chi)$ 为它的 $L$ 函数，$\zeta$ 为黎曼 zeta 函数。

## 黎曼 ζ 函数

### L4 riemannHypothesis

**命题。** 若 $\zeta(s)=0$，且 $s$ 不属于 $-2,-4,-6,\ldots$，也不等于 $1$，则 $\operatorname{Re}s=\tfrac12$。

**证明。** 用右半平面无零点定理 `New.grh` 满足 `New.zeta_zeros_on_line` 的前提。后者用模 $1$ 的情形和 $\zeta$ 的函数方程给出这里的零点命题。 [零点命题的定义](/proof/notes?file=src%2FStatements.lean#l3-riemannzetazerosonline) · [黎曼 ζ 函数的非平凡零点证明](/proof/grh#黎曼-ζ-函数的非平凡零点) · [Lean 源码 · 两个证明的组合](/?file=src%2FMain.lean&view=source#L4)

### L6 riemannZeta_eq_zero_re

在本项目中 `RiemannZetaZerosOnLine` 与 Mathlib 的 `RiemannHypothesis` 展开后是同一命题，即上一条中关于非平凡零点实部的陈述。因此直接使用 `riemannHypothesis`。 [命题定义](/proof/notes?file=src%2FStatements.lean#l3-riemannzetazerosonline) · [Lean 源码 · 证明确切引用](/?file=src%2FMain.lean&view=source#L6)

## Dirichlet L 函数

### L8 LFunction_ne_zero_of_half_lt_re

若 $\operatorname{Re}s>\tfrac12$，并且 $\chi$ 非主或 $s\ne1$，则 $L(s,\chi)\ne0$。这正是 `New.grh` 的结论。 [命题定义](/proof/notes?file=src%2FStatements.lean#l6-dirichletlnonvanishingrightofhalf) · [右半平面无零点的推导](/proof/grh#证明右半平面无零点) · [Lean 源码 · 证明确切引用](/?file=src%2FMain.lean&view=source#L8)

### L10 LFunction_eq_zero_re

若 $L(s,\chi)=0$ 且 $0<\operatorname{Re}s<1$，则 $\operatorname{Re}s=\tfrac12$。把 `New.grh` 代入 `New.zeros_on_line`。后者分别对 $s$ 和反射点 $1-s$ 使用右半平面无零点性。 [命题定义](/proof/notes?file=src%2FStatements.lean#l10-dirichletlzerosonline) · [狄利克雷 L 函数的临界带零点证明](/proof/grh#狄利克雷-l-函数的临界带零点) · [Lean 源码 · 两条定理的组合](/?file=src%2FMain.lean&view=source#L10)

### L12 LFunction_eq_zero_re_of_isPrimitive

给定本原特征标 $\chi$ 及其在临界带的零点，直接用上一条对任意特征标的结论。 [命题定义](/proof/notes?file=src%2FStatements.lean#l14-primitivedirichletlzerosonline) · [Lean 源码 · 限制到本原特征标](/?file=src%2FMain.lean&view=source&end=13#L12)
