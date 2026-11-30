# 共轭不变有限位的剩余域

### L12 card_selfAdjoint

设有限域 $k$ 有一个对合，且存在 $i^2=-1$、$\bar i\ne i$。由于 $T^2+1$ 在 $k$ 的两根为 $\pm i$，必有 $\bar i=-i$，并且特征为奇数。令 $k^+$ 为固定域。对任意 $z\in k$，

$$
z=\frac{z+\bar z}{2}+i\,\frac{z-\bar z}{2i}.
$$

两系数均在固定域内，且这个表达唯一，因为 $i\notin k^+$。故若 $r=|k^+|$，则 $|k|=r^2$。$-1$ 在 $k^+$ 中没有平方根，因为 $k$ 中的两根都被对合互换。对有限域的循环乘法群，$-1$ 不是平方等价于 $r\equiv3\pmod4$。 [Lean 源码 · 建立固定坐标的双射并使用有限域的平方判据](/?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean&view=source&end=17#L10)

### L23 StablyUnram.exists_sq_eq_q_of_inert

若有限位 $w=\bar w$，共轭在其剩余域上诱导对合。稳定无分歧假设给出整元 $i,\omega$，满足 $i^2=-1$、$\bar i=-i$，以及 $\omega+\bar\omega=1$、$\omega\bar\omega=2$。降到剩余域后，若特征为 $2$，乘积为零会迫使 $\omega$ 或 $\bar\omega$ 的像为零。对合保持零，故两者均为零，与和为 $1$ 矛盾。于是剩余特征为奇数。此时 $i$ 的像非零并被对合变号，因而不固定。应用上一条，得到 $q_w=r^2$ 且 $r\equiv3\pmod4$。 [数学证明 · 构造所用整元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c₀) · [Lean 源码 · 在剩余域诱导共轭并应用固定域计数](/?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean&view=source&end=29#L21)

### L31 isSplit_of_q_prime

若 $q_w$ 是素数，而 $w$ 在共轭下固定，则上一条将 $q_w$ 写成一个整数的平方，这与素性矛盾。因此 $w\ne\bar w$，即 $w$ 分裂。 [Lean 源码 · 用素性排除固定有限位的平方范数](/?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean&view=source&end=32#L31)
