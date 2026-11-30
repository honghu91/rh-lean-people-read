# Hodge–Tate 余特征在 Laurent 多项式上的消失

### L19 aeval_cocharacter_eq_zero

取开子群 $V\subset G_p$ 包含于给定消失条件所成立的单位邻域。以 $F$ 的有限单项式支集为指标，记 $u_\alpha=\sum_i\alpha_i\kappa_i$、$x^\alpha=\prod_i x_i^{\alpha_i}$。设 $W$ 为所有系数向量 $a$ 构成的子空间，条件为对所有 $g\in V$ 都有
$$
\sum_\alpha a_\alpha\chi(g)^{-u_\alpha}g(x^\alpha)=0.
$$
再令 $W'$ 为映射 $a\mapsto\sum_\alpha a_\alpha x^\alpha T^{u_\alpha}$ 的核。要证 $W\subset W'$。

对 $k\in V$，令 $a'_\alpha=\chi(k)^{u_\alpha}k(a_\alpha)$。将 $a'$ 代入 $g$ 对应的关系，恰得对 $a$ 在 $k^{-1}g$ 的关系应用 $k$ 后的结果，因为 $\chi(k^{-1}g)=\chi(k)^{-1}\chi(g)$，且圆分特征标的值被 $G_p$ 固定。因此 $W$ 对所需的 Hodge–Tate 扭曲作用稳定。对仅支撑在某一权重 $u$ 上的 $a\in W$，在关系中令 $g=1$ 得 $\sum_\alpha a_\alpha x^\alpha=0$，故乘上共同的 $T^u$ 即得 $a\in W'$。这覆盖 `le_of_hodgeTate_stable` 所需的同权支撑向量，故 $W\subset W'$。假设恰说 $F$ 的系数属于 $W$，结论就是它们属于 $W'$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FHodgeTateCocharacter%2FHodgeTateCocharacter.lean&view=source&end=30#L19)
