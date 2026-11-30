# 多项式乘积的 Weyl 权与范数

### L11 HasWeightNormLe

$\mathrm{HasWeightNormLe}(p,\kappa,F,b)$ 表示存在权 $\kappa$ 的 Weyl 向量 $\xi$，其多项式为 $F$，并在条件 $p$ 成立时满足 $\|\xi\|_{\mathrm{Weyl}}^2\le b$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FSemiInvariantNorm.lean&view=source&end=11#L9)

### L13 HasWeightNormLe.prod

空积由权零、平方范数一的常向量表示。归纳假设给出已取因子的乘积代表，再加入权 $\kappa_i$ 的因子。Weyl 多项式的分次乘法给出两权之和中的代表向量，其多项式是两者之积。Cartan 乘积的范数不等式将该向量的平方范数控制为两个平方范数的乘积。若 $p$ 成立，逐项代入上界，得到总权 $\sum_i\kappa_i$ 与平方范数界 $\prod_i b_i$。[Lean 源码 · 空积、分次乘积及范数归纳](/?file=src%2FNew%2FRows%2FSemiInvariantNorm.lean&view=source&end=20#L13)
