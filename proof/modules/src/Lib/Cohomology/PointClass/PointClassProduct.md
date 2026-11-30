# 点类与外积

### L18 IsPointSum.cup_pointClass

写 $z=(z_X,z_Y)$。由 `exists_diagonal_pointClass` 及点类的定义，取分别支撑在 $z_X,z_Y$ 的相对类及相应的乘数为 $1$ 的局部符号见证。也就是说，各自在包含该点的 étale 图上由 $d$ 个坐标函数 $g_i$、一个坐标函数 $g'_0$ 切出该点，相对类在图上是这些函数的对数微分符号。

在积图上取 $d+1$ 个函数 $g_i\otimes1$ 和 $1\otimes g'_0$。它们生成的理想给出的零点条件恰是两组条件同时成立，因此切出 $z$ 的像。由 `EtaleChart.exists_isLocalSymbol` 得一个支撑在 $z$ 的类 $\xi$，在这张图上等于该组函数的符号，乘数为 $1$。

令 $D$ 为至少一个坐标避开其指定点的子函子。它包含在避开积点的子函子内，因此可把 $\xi$ 和两相对类的外积比较于 $H^{d+1}(X\times Y,D)$。外积在积图上的限制，由 `cup_map` 和相对自由群积映射的自然性，是两个坐标符号的外积。由 `symbolClass_succ`，该外积等于按上述坐标顺序给出的 $d+1$ 维符号，正是 $\xi$ 的限制。为把局部相等提升到整空间，应用 `hodge_excision`。一个域值点若不在积图里，则至少有一坐标不在对应图中。用 `exists_isOpenSub_le_offPoints` 在该因子选一个避开指定点的开子函子，并拉回到积上。这验证了切除所需的覆盖条件，因而限制单射。故外积与 $\xi$ 在相对群里相等。最后忘掉支集，投影与外积相容，而 `IsPointSum.map_eq_smul_pointClass` 把 $\xi$ 的像认作 $1\cdot\operatorname{cl}(z)$，得到等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FPointClassProduct.lean&view=source&end=43#L18)
