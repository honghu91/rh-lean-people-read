# 从最小项的赋值推出 Frobenius 超额不等式

## 零点计数与滤过

### L27 stepanov_count

设 $\Phi\ne0$，且对每个 $r$，在 $\iota(r)$ 处的 Taylor 多项式都被 $X^E$ 整除。剩余域有限时，为每个剩余类选一个提升 $r$。不同剩余类的提升之差是局部环单位，其像仍为单位，故各 $X-\iota(r)$ 两两互素。Taylor 条件说明 $(X-\iota(r))^E\mid\Phi$，因此这些幂的乘积也整除 $\Phi$。该乘积首一，次数为 $E$ 乘剩余域基数，所以 $\Phi$ 的次数至少为此值。若剩余域无限，则所用自然数基数按定义为零，结论直接成立。 [Lean 源码 · 取剩余类代表并用首一多项式的次数](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=34#L24)

### L38 IsRealFiltration

实指标的递减乘法滤过是一族加法子群 $F_t$，满足 $1\in F_0$、$F_sF_t\subseteq F_{s+t}$，以及 $s\le t$ 时 $F_t\subseteq F_s$。 [Lean 源码 · 乘法公理与逆单调性](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=38#L36)

### L44 adicFiltration

固定环元素 $\varpi$。第 $t$ 层由被 $\varpi^{\max(0,\lceil t\rceil)}$ 整除的元素组成。固定环元素的倍数对加法及取负封闭，故这是加法子群。 [Lean 源码 · 用乘幂整除定义加法子群](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=44#L42)

### L46 乘幂整除给出的实滤过

零层要求被 $1$ 整除，包含 $1$。第 $s$ 层与第 $t$ 层的元素相乘，被指数为两次自然数上取整之和的 $\varpi$ 幂整除。该和至少为 $s+t$ 的自然数上取整，故乘积在第 $s+t$ 层。上取整随指标递增，因而层随指标递减。 [Lean 源码 · 上取整的次可加性及单调性](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=49#L46)

### L53 gaussFiltration

给定系数滤过 $F_t$ 和变量权 $c_i$。多项式处于 Gauss 滤过的第 $t$ 层，当其每个 $X^\alpha$ 系数都属于 $F_{t-\sum_i c_i\alpha_i}$。加法逐系数进行，因此这些多项式组成加法子群。 [Lean 源码 · 将单项式权从系数层数扣除](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=54#L51)

### L58 mem_adicFiltration_of_nonpos

若 $x=0$，它被所有幂整除。若 $x\ne0$，给定条件使 $t\le0$，所以自然数上取整为零，$x$ 被 $\varpi^0=1$ 整除。 [Lean 源码 · 零元与非正层](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=59#L58)

### L61 monomial_mem_gaussFiltration

单项式 $xX^\alpha$ 只有 $\alpha$ 处可能有非零系数，恰要求 $x\in F_{t-c\cdot\alpha}$。其他系数是零，属于每一层。 [Lean 源码 · 检查单项式的全部系数](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=62#L61)

### L64 Gauss 滤过的乘法结构

常数 $1$ 在零层。对两个多项式的乘积，指数 $\gamma$ 的系数是所有 $\alpha+\beta=\gamma$ 的系数乘积之和。每项落在 $F_{s-c\cdot\alpha+t-c\cdot\beta}=F_{s+t-c\cdot\gamma}$，所以整个和也在该层。递减性逐系数由 $F$ 的递减性得到。 [Lean 源码 · 展开卷积并应用系数滤过](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=68#L64)

### L70 aeval_sub_mem_of_gaussFiltration

设系数映射保持滤过，且 $\chi(X_i)\in G_{c_i}$、$\psi(X_i)-\chi(X_i)\in G_{c_i+1/20}$。递减性给出 $\psi(X_i)\in G_{c_i}$。故把每个单项式代入 $\psi$ 后，系数层与各变量层相加，结果在 $G_t$。比较同一单项式在 $\psi$ 与 $\chi$ 下的值，将乘积差分解为一次只替换一个因子的和。每项包含一个高出 $1/20$ 的差，其余因子仍满足原层界，所以总差在 $G_{t+1/20}$。在各单项式上相加即得两条结论。 [Lean 源码 · 按多项式归纳控制代入及其差](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=81#L70)

## 最小项的根不等式

### L88 TwistingData.root_lemma

取同一 Levi 块内两个不同坐标。令 $y_s=u_s$ 和 $x_s=\bar u_s$ 为各字母的两个根变量，假定 $2/5\le c(y_s)-c(x_s)\le8/5$。固定字母 $i$。设 $\lambda=l+c\cdot\alpha$，所有 Levi 平移的项都在 Gauss 滤过第 $\lambda$ 层，且 $\varpi^{l+1}\nmid f_\alpha$。在 $R/(\varpi^{l+1})$ 中构造一个一元多项式，比较它的次数与各剩余类提升处的零点重数。 [Lean 源码 · 根不等式的前提](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=91#L83)

**带参数的代入。** 记 $P_0=p^{o_0}$、$q=P_0^L$、$d_s=[s-i]_L$，取 $q\omega=c(y_i)-c(x_i)$，于是 $\omega>0$。用 $\pi$ 把 $y_i$ 合并到 $x_i$，其余变量保留。令 $m_{x_s}=qP_0^{d_s}$，其他 $m_z$ 为零。令 $e_{y_i}=q$，对 $s\ne i$ 取 $e_{y_s}=P_0^{d_s}$，其余 $e_z$ 为零。写 $M=m\cdot\alpha$、$E=e\cdot\alpha$。第一次代入 $\chi$ 将 $X_z$ 送到 $T^{m_z}X_{\pi z}$。第二次在其上减去修正项 $\eta$，它在 $i$ 处为零；在 $s\ne i$ 处把 $X_{x_s}$ 的像减去 $\epsilon_s T^{P_0^{d_s}}X_{y_s}$，把 $X_{y_s}$ 的像减去 $\epsilon_s X_{x_s}$。其中 $\epsilon_s=\pm1$ 是相应根群的符号。记 $\Phi(T)$ 为第二次代入的 $X^{\pi_*\alpha}$ 系数在商环中的像。 [Lean 源码 · 合并变量、定义两次代入与指数标签](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=111#L92)

**次数与非零性。** 先给 $T$ 权 $-\omega$，给 $X_z$ 权 $c(z)+\omega m_z$，系数采用 $\varpi$ 的滤过。$x_i,y_i$ 的新权相同，因而 $\chi(X_z)$ 的总权等于 $c(z)$。对 $s\ne i$，$P_0^{d_s}\ge5$ 且 $P_0^{d_s}/q\le1/5$。修正项在 $y_s$ 处的增益至少为 $5(2/5)-8/5=2/5$，在 $x_s$ 处至少为 $2/5-(8/5)/5=2/25$。都超过 $1/20$，故修正项造成的多项式差的滤过层比 $\lambda$ 高 $1/20$。$\chi(f)$ 中 $X^{\pi_*\alpha}T^j$ 的系数阶数至少为 $l+\omega(j-M)$，所以 $j>M$ 时在商环中消失；差的系数在 $j=M$ 时也消失。若 $\pi_*\beta=\pi_*\alpha$ 且 $m\cdot\beta=M$，除合并的两个变量外各指数已相同，而第二式固定 $x_i$ 的指数，所以 $\beta=\alpha$。因此 $\Phi$ 的 $T^M$ 系数为 $f_\alpha$ 的非零像，故 $\deg\Phi=M$。 [代入和代入差的 Gauss 滤过界](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l70-aeval_sub_mem_of_gaussfiltration) · [Lean 源码 · 比较两次代入的滤过并抽取唯一的最高项](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=118#L105) · [Lean 源码 · 由系数的阶数推出次数上界与非零性](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=154#L135)

**零点重数。** 给定 $r\in W$，在同一个 Levi 块内取交换与根群平移的乘积 $g_r$。在 $x_s$ 的像中只交换到 $y_s$；在 $y_s$ 的像中交换到 $x_s$ 后加 $\epsilon_s\iota_s(r)X_{y_s}$，且 $\epsilon_i=-1$。对 $g_r^{-1}f$ 施加 $g_r$、第二次代入和 $T\mapsto T+\iota_i(r)$，抽取的系数就是 $\Phi(T+\iota_i(r))$。现在给 $T$ 权 $\omega$，给 $X_z$ 权 $c(z)-\omega e_z$，$x_i,y_i$ 的新权仍相同。Frobenius 同余给出

$$
(T+\iota_i(r))^{P_0^j}\equiv T^{P_0^j}+\iota_{i+j}(r)\pmod p.
$$

取 $j=d_s$ 或 $L+d_s$，用这个式子化简上述复合代入。若 $s\ne i$，$x_s$ 的像为 $X_{y_s}-\epsilon_sX_{x_s}$，两项权均至少 $c(x_s)$。$y_s$ 的像模 $p$ 是
$T^{qP_0^{d_s}}X_{x_s}-\epsilon_s T^{P_0^{d_s}}X_{y_s}$，两项权均至少 $c(y_s)$。在 $i$ 处，两个像模 $p$ 分别为 $X_{x_i}$ 和 $T^qX_{x_i}$，也有各自所需的权。所有被省略的系数含 $p=\varpi^2$，其增加的 $2$ 个层数足以支付 $c(y_s)-c(x_s)\le8/5$ 以及非首字母上最多 $(8/5)/5$ 的权调整。在 $i$ 处误差只乘 $X_{x_i}$，同样由 $2>8/5$ 控制。故复合代入保持第 $\lambda$ 层。此时 $X^{\pi_*\alpha}T^j$ 系数的阶数至少为 $l+\omega(E-j)$，在 $j<E$ 时于商环消失。因此 $\iota_i(r)$ 是 $\Phi$ 的至少 $E$ 重零点。 [Lean 源码 · 根群作用、Frobenius 同余和代入的逐变量权比较](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=134#L112) · [Lean 源码 · 从 Taylor 系数的层数推出零点重数](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=143#L135)

剩余域有 $q$ 个元素，零点计数给 $qE\le\deg\Phi=M$。按 $e,m$ 的定义，超额权等于 $E/q-M/q^2$，由该不等式知其至多为零。 [用零点重数给次数下界](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l27-stepanov_count) · [Lean 源码 · 代入剩余域基数并整理超额权](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=145#L141)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean&view=source&end=154#L88)
