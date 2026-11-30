# 整阿代尔点行列式的剩余特征

### L17 AutChar.HasWeight.apply_det_eq_prod

由 $k\in K_f$，其矩阵条目是有限整阿代尔，故有限行列式也整。`detFin` 把无穷分量取为单位阵，故特征权重公式的无穷因子为 $1$。有限因子是各处约化所得特征的有限乘积。$\psi$ 在 $w_i$ 之外平凡，按 `finprod_tame_eq_prod_reduceU1` 将乘积限于这些互异的 $w_i$。因为环同态与行列式交换，先取行列式再约化等于先对矩阵约化再取行列式，给出右端。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharOfDet.lean&view=source&end=22#L17)

### L24 AutChar.HasWeight.apply_det_eq_one

由 $k\in K_f$，其有限行列式整。按 L17 的计算，无穷因子为 $1$。温和部分完全平凡，故有限乘积可限于空集，也为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharOfDet.lean&view=source&end=25#L24)
