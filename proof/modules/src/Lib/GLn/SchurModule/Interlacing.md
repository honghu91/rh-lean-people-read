# Borel 半不变多项式的首指数与首系数

取一行 $y$，将多项式 $f$ 按该行变量 $X_j$ 展开，记

$$
f=\sum_\delta F_\delta X^\delta .
$$

系数 $F_\delta$ 是其余各行的多项式。首指数 $\gamma$ 由从最大列指标比较的字典序取得。半不变性是关于任意交换系数代数的多项式恒等式，可以用独立的形式参数代入上三角变换。 [Borel 半不变性的通用代入判据](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l22-mem_nabla)

### L21 PolyRep.degree_rowExpansion_mem_interlacing

设 $f$ 的 Borel 权为 $l$。固定行 $y$ 的颜色在列 $i,i+1$ 上的权 $\lambda_i,\lambda_{i+1}$。若 $f=0$，首指数取零，结论成立。现在设 $f\ne0$。若 $\gamma_i$ 超过 $\lambda_i-\lambda_{i+1}$ 的截断非负差，则 $\lambda_{i+1}+\gamma_i>\lambda_i$。

引入形式参数 $a,b$，在颜色 $c(y)$ 的这两列使用上三角块

$$
\begin{pmatrix}a&-1\\0&b\end{pmatrix}.
$$

其余列及其他颜色取恒等作用。为测试半不变式，在行 $y$ 的两列代入 $(bU,U)$，其中 $U=X_iX_{i+1}$。同色的其他行原取变量 $(Y_i,Y_{i+1})$，这里先代入 $(Y_i+bY_{i+1},Y_{i+1})$。将这些行乘以上三角块后，行 $y$ 的两列变为 $(abU,0)$，而其他同色行的两列变为 $(aY_i+abY_{i+1},-Y_i)$。 [Lean 源码 · 构造在相邻两列上的通用位移与三角缩放](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=37#L23)

半不变式的左边在这些变换后的行上取 $f$。其中每次出现 $b$ 都同时带一个 $a$，所以 $b$ 的次数超过 $a$ 的次数的系数为零。特别地，取参数系数

$$
[a^{\lambda_i}b^{\lambda_{i+1}+\gamma_i}]
$$

时，左边为零。右边由权先提出 $a^{\lambda_i}b^{\lambda_{i+1}}$，因此还须在变换前的代入式中取 $b^{\gamma_i}$。同时取行变量 $X$ 的指数，使两列 $i,i+1$ 的指数都为 $\gamma_i+\gamma_{i+1}$，其余列等于 $\gamma$。

候选项 $\delta$ 满足 $\delta_i+\delta_{i+1}=\gamma_i+\gamma_{i+1}$，且其余坐标等于 $\gamma$。行 $y$ 的代入已贡献 $b^{\delta_i}$，故目标系数的贡献要求 $\delta_i\le\gamma_i$。若严格小于，则 $\delta_{i+1}>\gamma_{i+1}$，按列的字典序有 $\delta>\gamma$，与首指数定义矛盾。唯一可能贡献的是 $\delta=\gamma$。其余行的系数只需取 $b=0$ 的值，故右边给出 $F_\gamma\ne0$，矛盾。 [由最大不同列比较指数](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l23-polyrepcolumnorder_lt_of_eq_above)

于是每个 $\gamma_i$ 都不超过 $\lambda_i-\lambda_{i+1}$ 的截断非负差，正是交错条件。整个论证只比较形式系数，因此适用于任意交换环。 [Lean 源码 · 逐层提取参数与行变量的系数并排除更大的指数](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=42#L31)

[Lean 源码](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=42#L21)

### L44 PolyRep.HasLeadingTerm.leadingCoeff_mem_nabla

设 $f$ 的总半不变权写成 $l$ 加上 $\gamma$ 在行 $y$ 颜色上的贡献。代入各颜色的一般上三角矩阵。行 $y$ 的变量 $X_j$ 被送到 $b_{jj}X_j$ 加较低列指标的线性组合。因此每个行变量单项式只会产生原指数或更小指数，原指数项的系数是相应对角元的幂积。

比较半不变式两边行变量的 $X^\gamma$ 系数。左边只能由原首项贡献，所得为

$$
\left(\prod_j b_{jj}^{\gamma_j}\right) F_\gamma(YB).
$$

右边是总权的对角特征标乘 $F_\gamma(Y)$，其中包含完全相同的 $\prod_j b_{jj}^{\gamma_j}$。在含通用三角矩阵变量的多项式环中，乘以这个单项式是单射，所以可消去它。余下的等式正是 $F_\gamma$ 在删去 $y$ 的行集上具有权 $l$ 的半不变式。 [Lean 源码 · 用首项比较和形式单项式的正则性消去被删行的权](/?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean&view=source&end=56#L44)
