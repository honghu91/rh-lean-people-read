# 在标记素数处控制 Hecke 像的指数

### L15 Data.IsMarked.hasType_markOperator

设 $p$ 的标记族为 $\Lambda$，$l\in\Lambda$，取一个诱导 $l$ 的顶位点 $\tau_0$。记 $\alpha=\operatorname{place}(-p)$，$d_0=o_0$ 为它模 $N_0$ 的阶，$c=\alpha^{d_0}$，$L=\operatorname{ord}(c)$。因为 $d_0$ 整除 $\operatorname{ord}(\alpha)$，有 $\operatorname{ord}(\alpha)=d_0L$。用 $t_s=c^s\tau_0$ 对 $s\in\mathbb Z/L$ 编号。阶数的定义给出注入性。根据 Frobenius 轨道判据，诱导 $l$ 或 $\bar l$ 的位点恰在 $\alpha$ 的轨道上，而其中留在顶部的幂恰为 $d_0$ 的倍数。因此这些 $t_s$ 恰好枚举了需要扭转的顶位点。 [数学证明 · 标记的 Frobenius 轨道判据](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l66-datainducedplace_eq_or_star_iff) · [Lean 源码 · 枚举轨道并比较两个阶数](/?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean&view=source&end=34#L19)

**构造扭转数据。** 令 $W$ 为 $l$ 的赋值整环。若 $l(t_s)=l$，取 $\Phi_{t_s}$ 在 $W$ 上的限制作为 $\iota_s$；若 $l(t_s)=\bar l$，先取复共轭再施加 $\Phi_{t_s}$，使诱导位点成为 $l$。两种映射都把 $W$ 送入嵌入赋值环。因为步长 $d_0$ 为奇数，每次移动 $s\mapsto s+1$ 交换两种类型。模 $p$ 后，相邻映射相差 $p^{d_0}$ 次幂的 Frobenius 映射，这先在整数环上由圆分与二次域的 Frobenius 公式检验，再延拓到 $W$。另取 $p$ 的平方根，它在嵌入赋值环内。由 $m\mid\operatorname{ord}(\alpha)$ 且 $m$ 偶，$l$ 的剩余域有 $p^{d_0L}$ 个元素。因此这批映射、交替类型和平方根满足抽象扭转数据的全部条件。 [Lean 源码 · 局部嵌入、奇偶交替、Frobenius 同余和剩余域大小](/?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean&view=source&end=51#L35)

**给定指数界。** 设 $\ell=L/2$。平移 $s\mapsto s+1$ 将两种类型配成双射，故各有 $\ell$ 个，标记缩放指数 $A_l=a\ell$。将 $P_0=p^{d_0}$、$r=\lceil\log_p m\rceil$ 代入抽象 Hecke 大小条件。用 $m\mid d_0L$、$d_0\le r$、$p<x_1$ 和 $p^r\ge m$ 放缩这些条件。特别地，非分裂范围给出 $p\ge13$，而 $L$ 的阶数界使 $P_0^\ell$ 足够控制维数计算里的多项式项；$P_0^{3r}$ 的上界由 $p<x_1$ 和给定对数尺度吸收。余下的深度费用 $La(P_0^{-2r}+r^2/(kP_0))$ 由 $128 A_l\log b/(mp)$ 控制。 [Lean 源码 · 两类型基数相等及所有尺度比较](/?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean&view=source&end=67#L52) · [抽象大小条件](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l163-heckesizes)

应用列上的抽象 Hecke 估计，得到 $Y_l=p^{A_l}T_{l,r}$ 保持整列模 $\mathcal A$。对任意截断 $s$，存在非负整数 $c_s$，使 $\mathcal A$ 到 $Y_l\mathcal A+p^s\mathcal A$ 的指数整除 $p^{c_s}$，并且

$$
c_s\le\left(\frac{128 A_l\log b}{mp}+\frac{s}{x^{14}}+x^{40}\right)\dim_{\mathbb C}\mathcal C.
$$

这里的指数整除由有限向量族的行列式见证给出。 [数学证明 · 将抽象 Hecke 估计放到列空间上](/proof/notes?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean#l146-columnshastype_markoperator) · [Lean 源码 · 陈述及调用](/?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean&view=source&end=18#L12)

[Lean 源码](/?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean&view=source&end=67#L15)
