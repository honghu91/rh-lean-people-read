# 相邻换位的 Hecke 关系与占优算子的注入性

令 $I$ 为 pro-p Iwahori，$P_I$ 为对 $I$ 的归一化平均。记 $U_{ab}(c)=1+cE_{ab}$、$D_t=\operatorname{diag}(t)$、$P_\sigma$ 为置换矩阵。归一化占优算子 $U_t=P_I\rho(D_t)$ 作用在 $I$ 固定向量空间，并在占优对角幺半群上保持乘法。 [占优平均的幺半群作用](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l333-iwahori_operator_mul "从这组定义或引理的第一条中文小节开始")

### L20 mem_blockParahoric

给索引分块函数 $c$。成员条件是 $g$ 为整可逆矩阵，且若 $c(j)<c(i)$，则第 $(i,j)$ 项在极大理想内。这等价于约化矩阵按 $c$ 的块为上三角。 [Lean 源码 · 按块编号写出约化条件](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=21#L20)

### L24 mem_proIwahori_iff_blockParahoric

取 $c(i)=i$，块抛物型条件即整可逆且严格下三角项模极大理想为零。再要求每个对角项 $g_{ii}$ 满足 $v(g_{ii}-1)<1$，便得到 pro-p Iwahori 的全部条件。 [Lean 源码 · 将定义分成三角条件和单位对角条件](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=25#L24)

### L31 conj_monomial_mem_blockParahoric

设 $g\in P_d$，其各对角元在 $S$ 内。令 $h=P_\sigma D_t$。共轭矩阵的 $(a,b)$ 项为 $t_a^{-1}g_{\sigma(a),\sigma(b)}t_b$。对非零的中间条目，$P_d$ 条件把对数赋值界定为至多 $-[d(\sigma b)<d(\sigma a)]$。假设 $\log v(t_b)+[c(b)<c(a)]\le\log v(t_a)+[d(\sigma b)<d(\sigma a)]$，所以共轭后该项的对数赋值至多 $-[c(b)<c(a)]$。零项自动满足相应赋值条件。行列式在共轭下不变，仍为单位，因此矩阵在整数环上可逆。对角元只被置换，故仍在 $S$，于是 $h^{-1}gh\in P_c$ 且满足指定的对角条件。 [Lean 源码 · 量化共轭后每个条目的整数赋值](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=37#L28)

### L40 transvectionGL_apply_permGL_inv

若 $x$ 被 $I$ 固定、$\sigma(a)<\sigma(b)$ 且 $c$ 整，则共轭 $P_\sigma U_{ab}(c)P_{\sigma^{-1}}=U_{\sigma(a),\sigma(b)}(c)$ 是 $I$ 中的上三角单位矩阵。它固定 $x$，故 $U_{ab}(c)$ 固定 $\rho(P_{\sigma^{-1}})x$。 [Lean 源码 · 把整上三角变换经置换传到移动向量](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=42#L40)

### L45 proIwahori_le_blockParahoric

若 $c(j)<c(i)$ 总蕴涵 $j<i$，则 $P_c$ 要求入极大理想的条目都在严格下三角内。$I$ 已满足这些条件，且整可逆，故 $I\subseteq P_c$。 [Lean 源码 · 比较所约束的下三角条目](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=46#L45)

### L49 swap_mul_transvectionGL

令 $s$ 交换 $a,b$，$u$ 可逆。等式只作用于这两个坐标。在块顺序 $(a,b)$ 上，$P_sU_{ab}(u)$ 的矩阵是 $\left(\begin{smallmatrix}0&1\\1&u\end{smallmatrix}\right)$，直接相乘得

$$
P_s U_{ab}(u)
=U_{ab}(u^{-1})\operatorname{diag}_{a,b}(-u^{-1},u)U_{ba}(u^{-1}),
$$

其中其余对角项均为 $1$。 [Lean 源码 · 展开两个坐标上的矩阵乘积](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=52#L49)

### L55 exists_swap_conj_mem_proIwahori

若 $a,b$ 相邻且 $a<b$，对 $g\in I$ 取 $c=-g_{ab}/g_{aa}$，它是整数。右乘 $U_{ab}(c)$ 后第 $(a,b)$ 项为零，且第 $b$ 个对角项只加上极大理想中的 $c g_{ba}$。再同时交换第 $a,b$ 行和列，只有这对坐标的相对顺序反转。先清去的条目移到下三角仍为零，其他下三角及单位对角条件都保持。因此共轭结果在 $I$。 [Lean 源码 · 选择整列操作并验证相邻置换后的赋值](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=61#L55)

### L66 quadratic_relation

设 $a<b$ 相邻，$s=(a\,b)$，$\phi$ 在左边对 $I$ 作用不变。设 $x$ 被 $U_{ba}(\mathcal O_F)$ 固定，且每个单位 $u$ 的 $\operatorname{diag}_{a,b}(-u^{-1},u)$ 给同一值 $\phi(\rho(D)x)=C$。记剩余域基数为 $q$。

若 $w\in\mathcal O_F$ 约化为零，$P_s U_{ab}(w)P_s^{-1}=U_{ba}(w)\in I$，故 $\phi(\rho(P_s U_{ab}(w))x)=\phi(\rho(P_s)x)$。若 $w$ 是单位，则用 L49 分解，左因子在 $I$，右因子固定 $x$，得到值 $C$。 [Lean 源码 · 分别计算参数在极大理想内及为单位时的值](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=75#L63)

对每个 $k\in I$，L55 可写 $P_s k=k' P_sU_{ab}(-z)$，其中 $k'\in I$、$z$ 整。令 $r$ 跑过剩余类的代表，$\phi(\rho(P_s k U_{ab}(r))x)$ 于是由 $r-z$ 的剩余类决定。其中恰有一个零类，其他 $q-1$ 类都给 $C$。对 $k\in I$ 平均，由 $U_{ab}(r)\in I$ 可将右乘它吸收到平均中，故

$$
q\,\phi(\rho(P_s)P_Ix)=\phi(\rho(P_s)x)+(q-1)C.
$$

[Lean 源码 · 对剩余类求和再移过紧群平均](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=81#L76)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=81#L66)

### L85 exists_iwahoriHeckeHom_injective

给每个坐标分割点 $a$ 定义 $s_a$，其第 $i$ 坐标在 $i\ge a$ 时为 $\varpi^{-1}$，否则为 $1$。这些对角都占优，乘积 $t=\prod_a s_a$ 的第 $i$ 项赋值为 $\exp(i+1)$，故严格占优。由于 $U_t$ 对占优对角保持乘法，逐个证明 $U_{s_a}$ 注入即可。 [Lean 源码 · 构造占优阶梯并计算乘积的严格赋值](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=91#L83)

设 $x$ 被 $I$ 固定且 $U_{s_a}x=0$。令 $n=P_{\mathrm{cyc}(a)^{-1}}D_{s_a}$，其中逆循环置换把前 $a$ 个指标移到末尾，并保持两块的内部次序。对 $k\in I$，共轭 $n^{-1}kn$ 在同一块内保持三角和单位对角条件。跨块时，下三角项移到上三角并乘 $\varpi^{-1}$，仍整；上三角项移到下三角并乘 $\varpi$，落在极大理想，故 $n^{-1}kn\in I$。所以 $z=\rho(n)x$ 也被 $I$ 固定。取 $\sigma=\mathrm{cyc}(a)^{-1}$，有 $P_I\rho(P_{\sigma^{-1}})z=P_I\rho(D_{s_a})x=0$。 [Lean 源码 · 用循环置换和赋值验证新向量仍固定](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=98#L91)

若某个 $\sigma$ 满足该平均为零，且 $\sigma$ 在相邻 $i<j$ 有逆序，令 $z'=\rho(P_{\sigma^{-1}})z$。整的 $U_{ji}$ 固定 $z'$，因为共轭后的矩阵单位在上三角。单位对角矩阵正规化 $I$，故其作用移过 $P_I$ 后仍为零。在二次关系中取 $\phi=P_I$、$C=0$，由 $P_Iz'=0$ 得 $P_I\rho(P_{(i\,j)})z'=0$。这正把零平均条件传到 $\sigma(i\,j)$。逐步交换逆序可令 $\sigma$ 为恒等，得到 $0=P_Iz=z$。$\rho(n)$ 可逆，故 $x=0$。 [相邻交换的排序引理](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l88-exists_antitone_of_swap) · [Lean 源码 · 以二次关系逐个去掉排列的逆序](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=101#L96)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=101#L85)

### L103 IsExponent.apply_compactMean

指数泛函 $\ell$ 满足占优对角公式。取单位对角，$\rho(1)$ 和指数特征标在 $1$ 的值均为 $1$，于是 $\ell(P_Iz)=\ell(z)$。 [Lean 源码 · 用单位对角实例化指数条件](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=104#L103)

### L106 IsExponent.apply_proIwahori

对 $k\in I$，紧群的归一化平均满足 $P_I\rho(k)=P_I$。用上一条在 $\rho(k)z$ 和 $z$ 上各插入或消去一次平均，得到 $\ell(\rho(k)z)=\ell(z)$。 [Lean 源码 · 通过紧群平均得指数泛函的 $I$ 不变性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=107#L106)

### L110 IsExponent.apply_diagGL_unit

若 $v(t_i)=1$ 对所有 $i$ 成立，$D_t$ 通过单位比缩放各非对角项，故正规化 $I$。由于 $\ell$ 对 $I$ 不变，可把 $P_I$ 插入 $\ell(\rho(D_t)z)$ 中。单位赋值的对角本身占优，指数条件于是给 $\ell(\rho(D_t)z)=\xi(t)\ell(z)$。 [Lean 源码 · 用单位比的共轭条件把平均插入](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=112#L110)

### L117 IsExponent.apply_monomial_translate

设 $y$ 被 $K$ 固定，$K$ 包含 $P_c$ 中对角模极大理想为 $1$ 的元素，并给定置换 $\sigma$。假设对 $\sigma(b)<\sigma(a)$，或者 $v(t_{\sigma(b)})\le v(t_{\sigma(a)})$，或者 $c(a)\le c(b)$ 且 $v(t_{\sigma(b)})\le e\,v(t_{\sigma(a)})$。要证明 $\ell(\rho(D_tP_\sigma)y)=\xi(t)\ell(\rho(P_\sigma)y)$。这里 $e=\exp(1)$ 表示赋值群的一个正指数步。 [Lean 源码 · 对角比、块次序及不变性前提](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=121#L114)

先取任意占优 $d$，并取 $s=1$ 或 $s=t$。对 $k\in I$，Iwahori 分解写 $k=u b$，其中 $u$ 为上三角幺元且在 $I$，$b$ 下三角且在 $I$。因 $d$ 占优，$D_d uD_d^{-1}\in I$，所以它在 $\ell$ 上无作用。用单项式共轭判据，$(D_sP_\sigma)^{-1}b(D_sP_\sigma)\in P_c$ 且对角仍模极大理想为 $1$，所以它固定 $y$。具体地，对 $b$ 的严格下三角非零项，原赋值已严格小于 $1$；题设的第一种比较保留这个条件，第二种至多消耗一个赋值步，且对应目标块允许整条目即可。于是

$$
\ell(\rho(D_d k D_s P_\sigma)y)=\ell(\rho(D_d D_s P_\sigma)y).
$$

对 $k$ 平均并应用 $\ell$ 的指数公式，得右侧等于 $\xi(d)\ell(\rho(D_sP_\sigma)y)$。 [Lean 源码 · 在每个 Iwahori 因子上去掉平均](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=126#L122)

最后取严格占优 $r$，选足够大的 $m$ 使 $r^m t$ 也占优。分别用 $d=r^m,s=t$ 与 $d=r^m t,s=1$ 计算同一值，再用 $\xi(r^m t)=\xi(r^m)\xi(t)$ 且 $\xi(r^m)\ne0$ 消去该因子，得结论。 [严格占优幂最终吸收固定对角](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean#l35-eventually_pow_mul_mem_dominanttorus) · [Lean 源码 · 乘严格占优幂并约去它的特征值](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=129#L127)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean&view=source&end=129#L117)
