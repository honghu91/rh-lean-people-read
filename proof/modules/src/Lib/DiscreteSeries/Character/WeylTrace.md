# 正则半单元上的 Weyl 特征标公式

### L13 det_zpow_add

$r_i$ 是可逆矩阵的特征值，因此非零。逐行用 $r_i^{d+k_j}=r_i^d r_i^{k_j}$，取出公因子 $r_i^d$。行列式乘上 $\prod_i r_i^d=(\prod_i r_i)^d$，余下行列式的条目为 $r_i^{k_j}$。 [Lean 源码 · 提取相同的行指数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FWeylTrace.lean&view=source&end=16#L13)

### L23 trace_weylRep

对每个位点 $v$，$g_v$ 的全部特征值两两不同，所以可对角化，且特征值均非零。通过表示的乘法性和迹的共轭不变性，把所求迹换成对角元处的迹。对 Weyl 模在对角元处应用已有的特征标公式，分母是 Vandermonde 行列式，分子是由图形权 $\lambda_{v,a-1-j}+j$ 决定的交错行列式。行列式扭转 $(\det g_v)^{e_v}$ 可按上一条把 $e_v$ 加入每个指数。对所有位点相乘，即得

$$
\operatorname{tr}(\operatorname{weylRep}_{\kappa,e}(g))
\prod_v\det(x_{v,i}^{\,j})
=\prod_v\det(x_{v,i}^{\,e_v+\lambda_{v,a-1-j}+j}).
$$

[Weyl 模的对角特征标公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l124-weyl_character) · [Lean 源码 · 对角化并加入行列式扭转](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FWeylTrace.lean&view=source&end=30#L18)
