# 晶体余循环的秩与归一化缺陷长度

### L22 matrixLattice

给定矩阵表示 $\rho:\Gamma\to\operatorname{Mat}_n(R)$，在 $R^n$ 上用矩阵乘法定义群作用，所得为相应的 $R$-格。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=23#L20)

### L28 finrank_crysCocycles_eq_add_neg_jumps

设 $j(\Gamma)$ 是嵌入 $e:E\hookrightarrow\overline{\mathbb Q}_\ell$ 所决定的完备化的 Galois 群，且 $L$ 潜在晶体。令 $I=[G_\ell:j(\Gamma)]$，$d_O=[O:\mathbb Z_\ell]$，$J_\sigma$ 是与复嵌入 $\sigma$ 对应的跳跃重集。限制标量后，Bloch–Kato 的秩公式给出

$$
d_O\operatorname{rank}_O Z_f^1(L)
=d_O\operatorname{rank}_O L
+ I\sum_{\gamma:O\hookrightarrow\mathbb C_\ell}\#\{\text{负跳跃于 }\gamma\}.
$$

这里限制标量的跳跃重集是各 $\gamma$ 的重集之和。 [Bloch–Kato 秩公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean#l37-cryscocyclesfinrank_eq) · [Lean 源码 · 限制标量](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=38#L25)

从 $G_\ell$ 到 $\sigma=\iota_\ell^{-1}g^{-1}e$ 的像恰有 $I$ 项。分别为这些 $\sigma$ 和系数嵌入 $\gamma$ 选群元素代表 $\tilde g_\sigma,s_\gamma$。对 $\tilde g_\sigma s_\gamma$ 读取负跳跃并在两指标上求和。固定 $\sigma$ 时，左乘 $\tilde g_\sigma$ 置换系数嵌入；固定 $\gamma$ 时，右乘 $s_\gamma$ 置换复嵌入的像。因此同一个双重和也等于 $d_O\sum_\sigma\#\{u\in J_\sigma:u<0\}$。代回并除以 $d_O$，得到

$$
\operatorname{rank}_O Z_f^1(L)=\operatorname{rank}_O L+\sum_\sigma\#\{u\in J_\sigma:u<0\}.
$$

[Lean 源码 · 对两类嵌入交换求和](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=42#L32)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=42#L28)

### L47 normLength_defect_le

设 $L$ 潜在晶体，且 $\ell^k Z_f^1(L)\subseteq S$。缺陷模 $Z_f^1(L)/(Z_f^1(L)\cap S)$ 是 $Z_f^1(L)/\ell^kZ_f^1(L)$ 的商。晶体余循环模有限生成、无挠，故在离散赋值环 $O$ 上自由。归一化规定 $O/\ell O$ 的长度为 $1$，所以后一商的归一化长度是 $k\operatorname{rank}_O Z_f^1(L)$。 [晶体余循环模的有限生成性](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean#l95-cryscocyclesfg) · [Lean 源码 · 从消去幂得到商长度](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=53#L44) · [归一化长度的定义](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean#l54-coeffringnormlength)

设 $I=[G_\ell:j(\Gamma)]\ge1$。限制标量后，负跳跃数至多格的总秩。Bloch–Kato 公式因此给 $\operatorname{rank}_O Z_f^1(L)\le(1+I)\operatorname{rank}_O L\le2I\operatorname{rank}_O L$。若 $2k\operatorname{rank}_O L\le y$，便有归一化缺陷长度至多 $Iy$。 [Lean 源码 · 秩的上界](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=56#L54)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FCrystallineRank.lean&view=source&end=56#L47)
