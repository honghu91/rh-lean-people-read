# 互补秩下的 theta 积分交换定理

[等秩常数与双曲平面下降](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l160-exists_equalrankthetaratio_value) · [单个 theta 方块怎样应用交换](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square)

### L16 exchange_theorem

设 $W,V,V'$ 的秩为 $n,a,b$，$a+b=n$、$a-b=2e$。设 $W$ 的负号数 $q$ 等于 $V,V'$ 的负号数之和，且 $2q+2\le n\le 2\mu_v+2q$ 对每个无穷位成立。给定 $V'$ 路线的快速衰减无穷位数据，目标是在 $V$ 路线上选择一个统一的快速衰减数据，使两条积分在相配的剩余环数据上只相差由 $L$ 值积控制的标量。

因为 $a-b=2e$，$n$ 为偶数。取 $k=n/2-q$，由秩界有 $1\le k\le\mu_v$。在 $W$ 上添一个双曲平面，使用等秩比值定理选择无穷位数据，使等秩 theta 比值为与驯角色无关的非零常数 $C_0$。沿这条适配分裂，互补秩的局部相配数据定理给出另一份快速衰减数据，并给出比例因子 $c$，满足

$$
C\,|c|^2=C_0\,\mathrm{lValueProdInt}(\nu,a-n/2).
$$

这里 $a-n/2=e\ge0$，整数指数版本的分母为 $1$，所以右边为 $C_0\,\mathrm{lValueProd}(\nu,e)$。该积为正，因而 $C,c$ 都非零，可以用 $C_0/C$ 写比例的模平方。[等秩比值与相配数据定理](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l97-exchange_of_partners "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 检查偶秩、常数与 $L$ 值积](/?file=src%2FNew%2FExchange%2FExchangeTheorem.lean&view=source&end=30#L11)

最后需要使局部相配定理适用于剩余环函数。固定模数及驯角色。由所选位点与其共轭支撑分离，将驯角色写成有分裂支撑的局部角色。联合约化从这些位点的整局部环积满射到剩余环，并满足全局整元素的约化与局部逐位点读数一致。因此剩余环函数沿该约化拉回，与 theta datum 中的提升函数相同，且是局部常值的。可逆补全的行与列块在约化下相容，局部单位上的驯角色值等于剩余环角色值。于是相配支撑和相配等式都沿约化提升。把两份局部函数代入前一步的积分恒等式，便得到所需的全部剩余环配对的交换公式。[Lean 源码 · 构造约化、提升数据和传递相配关系](/?file=src%2FNew%2FExchange%2FExchangeTheorem.lean&view=source&end=46#L27)

[Lean 源码](/?file=src%2FNew%2FExchange%2FExchangeTheorem.lean&view=source&end=46#L16)
