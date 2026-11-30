# 权重主子式的三角变换

记 $m_w$ 为整数权重 $w$ 的主子式乘积，$\chi_w(b)=\prod_i b_{ii}^{w_i}$。这里权重在每个签名块内按次序 $o$ 非增。 [数学证明 · 主子式乘积的有限阈值公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l35-weightminors_eq_det_zpow_mul_prod)

### L14 IsHolOfWeight.sum

设有限多个函数 $F_i$ 具有同一全纯权重 $u$。选取各自的解析延拓，在同一个矩阵点按系数 $c_i$ 作有限线性组合。和在所需点解析，且每个延拓都乘同一个权重角色，故这个角色可从和中提出。于是 $\sum_i c_i F_i$ 仍具权重 $u$。 [Lean 源码 · 用各解析延拓的线性组合构造和的延拓](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=16#L14)

### L18 IsHolOfWeight.mul

设 $F,G$ 的全纯权重为 $u,v$。将两个局部解析延拓逐点相乘，仍解析。可逆上三角矩阵的每个对角项非零，故其整数幂满足加权指数的乘法。于是 $\chi_u(b)\chi_v(b)=\chi_{u+v}(b)$，乘积函数具权重 $u+v$。 [Lean 源码 · 相乘解析延拓并合并对角角色](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=20#L18)

### L26 IsKDominant.weightMinors_mul_borel

设 $x$ 可逆，$b$ 按签名分块，且是依 $o$ 可逆上三角的矩阵。对阈值子集 $I_t=\{i:w_i\ge t\}$，若 $k\in I_t$ 而 $j\notin I_t$，则 $b_{jk}=0$。确实，非零项要求 $j,k$ 同号且 $o_j\le o_k$，由块内占优性即有 $w_j\ge w_k$，与 $j\notin I_t$ 矛盾。

因此 $(xb)_{I_t,I_t}=x_{I_t,I_t}b_{I_t,I_t}$。其主子式等于 $\Delta_{I_t}(x)$ 乘 $\prod_{i\in I_t}b_{ii}$。全行列式也乘所有对角项。将这些因子代入有限阈值乘积，坐标 $i$ 的总指数为 $w_i$，所以

$$
m_w(xb)=m_w(x)\chi_w(b).
$$

[Lean 源码 · 利用块内权重顺序分解每个阈值主子式](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=32#L24)

### L34 IsKDominant.weightMinors_oppBorel_mul

若 $b$ 按 $-o$ 为可逆上三角，则 $b^{\mathsf T}$ 按 $o$ 为可逆上三角，且仍分块。将 $bx$ 转置后对 $x^{\mathsf T}b^{\mathsf T}$ 应用 L26。主子式在转置下保持，对角项也不变，故 $m_w(bx)=\chi_w(b)m_w(x)$。 [Lean 源码 · 转置后使用右乘上三角公式](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean&view=source&end=37#L34)
