# 变量重命名下的射流配对

### L10 jet_rename

由 $Q=\operatorname{rename}_e(P)$，只需对 $P$ 证明。先取 $P=aX^\alpha$。沿单射 $e$ 重命名后，指数为 $e_*\alpha$，像外各项为零，相应幂级数系数仍是原来的 $[X^\alpha]F$。由 `jet_monomial`，射流配对是该系数乘 $a\prod_i\alpha_i!$。新增的零指数只贡献因子 $0!=1$，其余因子经 $e$ 一一对应。于是单项式的两边相等，再用配对对多项式的加法性推广到 $P$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetRename.lean&view=source&end=12#L10)
