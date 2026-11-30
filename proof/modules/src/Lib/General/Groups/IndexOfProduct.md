# 有限直积的子群指数

### L9 index_pi_univ

令 $G=\prod_iG_i$、$H=\prod_i H_i$。两个 $G$ 元素在同一左陪集，当且仅当每个坐标在同一个 $H_i$ 左陪集中（`QuotientGroup.leftRel_pi`）。故逐坐标取陪集给出 $G/H\simeq\prod_i(G_i/H_i)$（`Setoid.piQuotientEquiv`）。有限指标积的自然数基数按 `Nat.card_pi` 相乘，得到指数公式。这里使用 Lean 的自然数基数，因子无限时其自然数基数记作零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FIndexOfProduct.lean&view=source&end=11#L9)
