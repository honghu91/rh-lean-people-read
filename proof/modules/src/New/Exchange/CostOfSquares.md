# 扭转归一化因子的平方代价

固定数据 $D$。称复数族 $c(\vartheta)$ 的平方代价至多为 $n$，若对每个合适扭转族 $\vartheta_\iota$，其逆平方比 $|c(\vartheta_\iota)/c(1)|^{-2}$ 的高度至多为 $2nt_D x^{999}$。 [平方代价的定义](#l17-datacostssquares)

## 乘法及剩余环基数

### L17 Data.CostsSquares

给定扭转函数 $c$。对每个适配扭转族 $\theta$，考察由各嵌入标记的族 $\|c(\theta_\iota)/c(1)\|^{-2}$。称 $c$ 的代价至多 $n$ 个平方，指每个这样的族都有高度上界 $2ntx^{999}$。 [Lean 源码 · 用高度规定平方代价](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=18#L14) · [高度的定义](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l21-heightle)

### L22 Data.CostsSquares.mul

对每个扭转，乘积 $cc'$ 的逆平方比是两个因子的逆平方比的乘积。用高度次可加性，界为 $2(n+n')t_D x^{999}$。若 $n+n'\le N$，可放宽到 $2Nt_Dx^{999}$。 [Lean 源码 · 用高度的乘法及单调性](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=24#L20)

### L28 Data.card_𝔪

模数 $\mathfrak m_{\vartheta,e}$ 的所选位点有指数 $e$，扭转位点的指数为 $1$，两类位点互不相交。用中国剩余定理分解剩余环；每个 $w$ 的指数 $e$ 部分的基数是 $q_w^e$。故总基数为 $(\prod_{w\text{ 所选}}q_w)^e$ 乘以扭转层范数。 [Lean 源码 · 剩余环基数逐位点相乘](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=29#L26)

### L33 Data.CostsSquares.of_norm_sq_eq_mul_card_zpow

设 $|c(\vartheta)|^2=C\,|\mathcal O_E/\mathfrak m_{\vartheta,e}|^k$，其中 $C,k$ 固定。若逆平方比非零，可消去公共常数与所选位点的公共因子，剩下扭转层范数的 $-k$ 次幂。在 $\iota$ 所标记的素数处，该层范数互素于该素数，故其局部绝对值是 $1$。逆平方比为零时同样由 $1$ 控制。因此以辅助数 $1$、所有对数界为零见证高度上界 $0$。 [Lean 源码 · 去掉层范数的整数幂](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=36#L31) · [引用引理 · 合适扭转中的局部单位](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l151-dataisfitfamilyheightle_of_eq_zpow_mul)

### L38 Data.CostsSquares.one

将上一条用于常量族 $c=1$，取 $C=1,k=0$，即得平方代价为零。 [Lean 源码 · 代入常量](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source#L38)

## 分歧特征标与剩余因子

### L42 Data.isPrimitiveMulChar_of_isTameFor

模数的指数为 $1$，故剩余环是各相应剩余域的乘积。若 $a\ne0$，取其一个非零局部坐标 $a_w$。tame 前提给出这一因子上的非平凡乘法特征标。选一个单位 $u$，使特征标在 $u$ 的值不为 $1$。令 $c$ 在该因子上的坐标是 $(u-1)/a_w$，其余坐标取零。则 $1+ca$ 在该因子是 $u$，在其余因子都是 $1$。因而 $\chi(1+ca)$ 既非零又非 $1$，正是要求的本原性判据。 [Lean 源码 · 找非零局部坐标、选择单位并提升](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=49#L40)

### L54 Data.exists_isTameFor_costsSquares_one

设 $(\nu,z)$ 在所选位点恰好分歧，$1\le j\le m$，且模数指数 $e\ge1$。将 $\nu$ 和 $\vartheta^j$ 的无穷权及 tame 局部特征标相乘。由于两者的所选分歧位点与扭转位点分开，乘积满足该模数下的 tame 条件，取逆得到命题中的特征标。 [Lean 源码 · 乘积的权和 tame 特征标再取逆](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=59#L51)

若 $|c(\vartheta)|^2$ 是固定常数乘点 $z$ 的 $L$ 值乘积，在逆平方比非零时应用 `Pair.lValueProd_eq`，有

$$
|c(\vartheta_\iota)/c(1)|^{-2}
=\mathrm{levelNorm}(\vartheta_\iota)^{-z^2}
\prod_{u=1}^z \rho_u(\vartheta_\iota^j)^{-2}
$$

其中 $\rho_u$ 是同一个特征标在较低点 $u$ 的归一化比。选定的素数处，层范数项是单位。合适扭转族的分歧比条件给每个 $\rho_u^{-1}$ 高度上界 $x^{999}$。取平方后相加，给上界 $2zx^{999}\le2t_Dx^{999}$。允许逆平方比为零的项由高度单调性一并处理，所以平方代价至多为一。 [引用引理 · $L$ 值乘积的分解](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l166-datapairlvalueprod_eq) · [引用引理 · 合适扭转的分歧比条件](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l256-dataisfitfamily) · [Lean 源码 · 叠加这些倒数比的高度](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=63#L59)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCostOfSquares.lean&view=source&end=63#L54)
