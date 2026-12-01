# 从范数一向量计数得到相邻秩质量比

设 $E$ 为带有所需 Weil 数据的 CM 域，$f$ 为无穷位点数，$d_E$ 为根判别式，记 $M_j=\operatorname{mass}(E,j)$。下文用一个有限阿代尔上的 Gauss 和积分表示 $M_{j+1}/M_j$，再估计它与主项的误差。 [相邻秩质量比的精确陈述](#l21-abs_log_mass_ratio_sub_le)

范数一向量计数的类和恒等式来自对基向量的轨道和稳定子的比较。 [数学证明 · 范数一向量的类和等于低一秩质量](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l192-classsum_card_norm_one_eq_mass)

类和的积分公式可沿着混合模型中的字符筛选和 Siegel–Weil 平均继续展开。 [数学证明 · 单向量的 Siegel 公式](/proof/notes?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean#l41-classsum_norm_eq)

## 相邻秩质量比

### L21 abs_log_mass_ratio_sub_le

设自然数满足 $8f\le2^u$、$j\ge4u+12$，令 $n=j+1$、$\mathcal O=\widehat{\mathcal O}_E$、$V=\operatorname{vol}(\mathcal O)$。对自共轭的有限阿代尔 $z$，记

$$
F(z)=\int_{\mathcal O^n}
\psi_f\!\left(\tfrac12 z(\bar x\cdot x-1)\right)\,dx .
$$

对标准整格的指示函数使用范数一向量的 Siegel 公式。格的稳定子下，这个指示函数不变。在左边，每个类贡献其格中范数为 $1$ 的有理向量个数，并按类稳定子的倒数加权。此类和等于秩 $j$ 的质量；常数函数的类和则等于秩 $j+1$ 的质量。因此

$$
M_j=M_{j+1}\,|D_E|^{1/4}
\left(\frac{\pi^{j+1}}{j!}\right)^f \int F(z)\,dz .
$$

[引用引理 · 单向量的 Siegel 公式](/proof/notes?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean#l41-classsum_norm_eq) · [引用引理 · 范数一向量的类和](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l182-classsum_stdratpoints_eq_mass "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 代入标准格指示函数](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=33#L24)

令 $\mathfrak C$ 为自共轭阿代尔中满足 $\psi_f(zy)=1$ 对所有 $y\in\mathcal O$ 成立的加法群，其 Haar 测度归一为 $1$。在 $z\in\mathfrak C$ 处，取迹为一的整元 $\tau$。对 $x\in\mathcal O^n$，$a=z\tau(\bar x\cdot x-1)$ 满足 $a+\bar a=z(\bar x\cdot x-1)$。有限字符的半迹公式把被积函数化为 $\psi_f(a)=1$，因为 $\tau(\bar x\cdot x-1)$ 整。故 $F(z)=V^n$ 在 $\mathfrak C$ 上恒成立。 [引用引理 · 有限字符的半迹公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l17-%CF%88f_half) · [数学证明 · 余不同理想的测度归一](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l40-volume_codifferent) · [Lean 源码 · 求主积分](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=38#L34)

取 $\mu=2u+5$。由 $[E:\mathbb Q]=2f\le2^u$，整阿代尔的理想 ζ 和满足 $\zeta_{\mathcal O}(\mu)\le1+2^{-(u+1)}\le2$。同时 $n\ge2(\mu+1)$。Gauss 和积分估计给出 $\int|F|\le \zeta_{\mathcal O}(\mu)V^n$，故 $F$ 可积。扣去 $\mathfrak C$ 上已知的积分，

$$
\int F=V^n(1+\epsilon),\qquad
|\epsilon|\le V^{-n}\int_{\mathfrak C^{\mathrm c}}|F(z)|\,dz\le2^{-(u+1)}.
$$

[数学证明 · 理想 ζ 和的界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l111-idealzeta_intadeles_pow_le) · [数学证明 · Gauss 和的积分界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l73-lintegral_gauss_sum_le_idealzeta) · [Lean 源码 · 总积分减去主项后控制余项](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=47#L39)

在质量等式中取模。由于 $V=(d_E/2)^{-f}$、$|D_E|^{1/4}=d_E^{f/2}$，整理得到

$$
\frac{M_{j+1}}{M_j}
=\left(\frac{d_E^{j+1/2}\,j!}{(2\pi)^{j+1}}\right)^f |1+\epsilon|^{-1}.
$$

所有质量均正。由 $1-|\epsilon|\le |1+\epsilon|\le1+|\epsilon|$ 和 $|\epsilon|\le1/2$，有 $\bigl|\log|1+\epsilon|\bigr|\le2|\epsilon|\le2/2^u$。故质量比的对数与主项的对数相差至多 $2/2^u$，给出可在连续秩上相加的误差。 [引用引理 · 整阿代尔体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq) · [Lean 源码 · 代入体积、整理幂次并取对数](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=48#L42)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=48#L21)
