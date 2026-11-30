# 粘合后的 Cartan 乘积损失多少整性

### L19 DividedSplitting.loss

对每个无穷位，正权列数之和乘被划分出的列数 $|a|$，负权列数之和乘负权子块的秩 $|m|$；把这两数逐位相加。所得指数是一次 Cartan 乘积须预先乘入的分母幂。[Lean 源码 · 指数定义](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=20#L17)

### L29 DividedSplitting.norm_schur_inv_cols_le_weylGauge

设 $\varpi$ 是基本模数 $M_0$ 的有限生成元，$M$ 是该理想中的非零整数，$L$ 的数据保证 $\varpi\gamma_L^{-1}$ 整。令 $T$ 为 $\gamma_L^{-1}$ 的 $f$ 列。按消列假设选模 $M_0^2$ 的可逆矩阵 $K$，再选其紧群提升 $k$。条件给出 $\varpi^2 Tk$ 在 $S$ 外的列落入 $(\varpi^2)$。消去生成元平方，得 $Tk$ 在这些列已整。在 $S$ 内乘 $M$ 后也整，因为 $M/\varpi$ 整。令 $D_S$ 为 $S$ 内对角元是 $M$、其余为 $1$ 的对角矩阵，则 $B=TkD_S$ 处处整。 [Lean 源码 · 约化消掉一层模数和列清分母](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=46#L24)

由 $g^{-1}\operatorname{inc}(f)=\operatorname{inc}(f)h^{-1}$，所求逆矩阵的 $f$ 列为 $Th^{-1}=BD_S^{-1}k^{-1}h^{-1}$。权的列高条件允许按这个乘积分解 Schur 作用。整矩阵 $B$ 的 Schur 矩阵保持单位格。$k^{-1}h^{-1}$ 给出 $hk$ 处的 Weyl gauge，它与 $h$ 处相同。$D_S^{-1}$ 的每个对角权指数是相应填表中 $S$ 内字母的总出现次数。每个字母在每列中至多一次，故该指数至多 $|S|\sum_{i<|l|}\kappa_\tau(i)$。对无穷位求和，得到因子 $|M|_p^{-\nu}$，其中 $\nu=\sum_\tau |S|\sum_{i<|l|}\kappa_\tau(i)$。 [列高条件下 Schur 矩阵的乘积公式](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean#l42-hascolumnsbelowschur_mul_schur) · [填表权重的总出现次数上界](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l31-sum_tableauweight_le) · [Lean 源码 · Schur 矩阵复合及表权估计](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=51#L37)

[Lean 源码](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=51#L29)

### L56 DividedSplitting.weylGauge_cartanProduct_le

令 $g=\operatorname{diag}(h_1,h_2)$ 按分块重编号，考察 $g\gamma_L$ 处的 Cartan 乘积。把 Weyl 作用移入 Cartan 乘积后，两输入分别受相应逆列的 Schur 作用。正块用粘合数据的消列条件，将 L29 应用于 $S=V.\mathrm{dividedEmb}(a)$。负块用酉性把转置变成共轭逆，于是以共轭嵌入及 $\bar\eta$ 应用 L29，允许所有负块列都在 $S$ 中。这两次指数之和就是 L19 的 $\mathrm{loss}$。张量积的坐标最大范数是两因子的乘积，整数 Cartan 矩阵在 $p$ 进坐标范数下至多一。故乘积在 $g\gamma_L$ 的 Weyl 规范至多

$$
|M|_p^{-\mathrm{loss}}\,
\operatorname{gauge}_{\iota_p}(h_1,y)\,
\operatorname{gauge}_{\iota_p\circ\operatorname{conj}}(h_2,\bar\eta).
$$

[Lean 源码 · Cartan 等变、两块的估计和共轭](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=69#L53)
