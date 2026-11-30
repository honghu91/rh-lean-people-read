# 有限阿代尔的幂等元、剩余与共轭

设 $E$ 为数域，$E_w$ 为有限位点 $w$ 处的完备化，$\mathcal O_w$ 为局部整数环。记 $v_w$ 为乘法赋值，$\widehat{\mathcal O}_E=\prod_w\mathcal O_w$。有限阿代尔环是各 $E_w$ 对 $\mathcal O_w$ 的限制积，环运算按分量进行。 [有限阿代尔的分量、整数环与剩余映射](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l87-singleadele "从这组定义或引理的第一条中文小节开始")

### L13 finAdele_add_apply

加法在限制积中逐分量定义，因此 $(x+y)_w=x_w+y_w$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L13)

### L15 finAdele_sub_apply

减法在限制积中逐分量定义，因此 $(x-y)_w=x_w-y_w$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L15)

### L17 finAdele_neg_apply

加法逆元在限制积中逐分量定义，因此 $(-x)_w=-x_w$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L17)

### L19 finAdele_one_apply

各分量都等于 $1$ 的元属于限制积，并在逐分量乘法下充当单位元，因此 $1_w=1$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L19)

### L21 finAdele_pow_apply

投影到 $E_w$ 保持单位元和乘法，故对每个 $k\in\mathbb N$ 有 $(x^k)_w=x_w^k$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L21)

### L23 finAdele_natCast_apply

投影到 $E_w$ 保持 $0,1$ 和加法，故自然数 $k$ 在有限阿代尔环中的像在 $w$ 处就是 $k$ 在 $E_w$ 中的像。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L23)

### L25 finAdele_zero_apply

各分量都等于 $0$ 的元是逐分量加法的零元，因此 $0_w=0$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L25)

### L27 v_inv

若 $x$ 是有限伊代尔，将 $xx^{-1}=1$ 投影到 $E_w$，得到 $x_w(x^{-1})_w=1$。因此 $x_w\ne0$ 且 $(x^{-1})_w=(x_w)^{-1}$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=28#L27)

### L31 idem

对任意有限位点的集合 $S$，令 $e_S$ 在 $S$ 中的位点取值 $1$，在其余位点取值 $0$。每个分量都在相应的 $\mathcal O_w$ 中，故 $e_S$ 定义了一个有限阿代尔。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L31)

### L33 reduceAt_algebraMap

设 $a\in\mathcal O_E$。全局整数到 $\widehat{\mathcal O}_E$ 的嵌入在 $w$ 处分量就是 $a$ 到 $\mathcal O_w$ 的像，再取剩余正是 $\mathcal O_E\to\mathcal O_w/\mathfrak m_w$ 的自然映射。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L33)

### L35 idem_apply

由 $e_S$ 的定义，$(e_S)_w=\mathbf 1_{w\in S}$，其中指标函数的值取在 $E_w$ 中。 [定义](#l31-idem)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L35)

### L37 idem_mem_Ô

无论 $w$ 是否属于 $S$，$(e_S)_w$ 都是 $0$ 或 $1$，赋值至多为 $1$。故 $e_S\in\widehat{\mathcal O}_E$。 [逐位点整性的判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l96-%C3%B4 "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L37)

### L39 reduceAt_idem

若 $w\in S$，则 $e_S$ 在 $w$ 处的值为 $1$，剩余为 $1$。若 $w\notin S$，则该分量为 $0$，剩余为 $0$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=40#L39)

### L42 idem_mul_self

对每个 $w$，$(e_S)_w$ 属于 $\{0,1\}$，故 $(e_S)_w^2=(e_S)_w$。逐分量相等给出 $e_S^2=e_S$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L42)

### L44 idem_compl

对每个 $w$，$S$ 和 $S^{\mathrm c}$ 的两个指标值之和是 $1$。逐分量相等给出 $e_{S^{\mathrm c}}=1-e_S$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L44)

### L46 exists_idele_eq_uniformizer_zpow

设整数值函数 $d(w)$ 只有有限多个非零值，并在每个 $E_w$ 选定均匀化元 $\pi_w$。令 $x_w=(\pi_w^{-1})^{d(w)}$。这些分量全都非零，且在 $d$ 的支撑之外，$x_w$ 与 $x_w^{-1}$ 都等于 $1$。因此两组分量都属于限制积，逐分量相乘为 $1$，所构造的 $x$ 是具有指定分量的有限伊代尔。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=47#L46)

### L51 idem_of_mem

若 $w\in S$，则指标函数在 $w$ 处取值 $1$。 [分量公式](#l35-idem_apply)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L51)

### L53 idem_of_notMem

若 $w\notin S$，则指标函数在 $w$ 处取值 $0$。 [分量公式](#l35-idem_apply)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L53)

### L55 idem_mul_mem_Ô

$(e_Sx)_w$ 在 $w\in S$ 时等于 $x_w$，在其他位点等于 $0$。后者自动为整元，因此 $e_Sx\in\widehat{\mathcal O}_E$ 当且仅当所有 $w\in S$ 都满足 $v_w(x_w)\le1$。 [逐位点整性的判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l96-%C3%B4 "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L55)

### L57 reduceAt_eq_zero

对 $x\in\widehat{\mathcal O}_E$，$x$ 在 $w$ 处的剩余为零，当且仅当 $x_w\in\mathfrak m_w$，即 $v_w(x_w)<1$。也可在剩余相等判据中把另一项取为零。 [剩余相等判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l19-residue_eq_iff_valuation_sub_lt_one)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=58#L57)

### L60 isUnit_Ô

若 $x$ 在 $\widehat{\mathcal O}_E$ 中有逆，则每个 $x_w$ 和它的逆都在 $\mathcal O_w$ 中，故 $v_w(x_w)\le1$ 且 $v_w(x_w)^{-1}\le1$，于是 $v_w(x_w)=1$。反过来，若这些赋值都为 $1$，则 $x_w\ne0$ 且 $x_w^{-1}\in\mathcal O_w$ 对所有 $w$ 成立。逐分量组成的逆属于 $\widehat{\mathcal O}_E$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=61#L60)

### L65 类型类实例 L65

设 $E$ 为 CM 域。有限阿代尔的共轭把 $w$ 分量移到 $\bar w$，并通过完备化之间的同构保持局部赋值。因此共轭保持 $\widehat{\mathcal O}_E$，有限阿代尔环的对合限制为这个子环上的对合。 [共轭的分量公式及整性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l150-%E6%9C%89%E9%99%90%E9%98%BF%E4%BB%A3%E5%B0%94%E7%8E%AF%E7%9A%84%E5%85%B1%E8%BD%AD "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L65)

### L67 coe_star_Ô

整数有限阿代尔上的共轭由大环上的共轭限制而来，故忘去整性条件与取共轭可交换。 [整数子环上的对合](#l65-类型类实例-l65)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L67)

### L69 v_star_apply

记 $c_{\bar w,w}\colon E_{\bar w}\to E_w$ 为复共轭诱导的映射。有限阿代尔共轭的 $w$ 分量是 $c_{\bar w,w}(x_{\bar w})$。由局部共轭保持乘法赋值，$v_w((\bar x)_w)=v_{\bar w}(x_{\bar w})$。 [共轭保持局部赋值](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l250-conjloc "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L69)

### L71 q_star

$\bar w$ 对应素理想是 $w$ 对应素理想在 $\mathcal O_E$ 的复共轭下的逆像。该环自同构诱导两个商域的同构，故它们的基数相同，即 $q_{\bar w}=q_w$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=72#L71)

### L74 star_idem

在位点 $w$ 取值时，共轭先取 $e_S$ 在 $\bar w$ 处的分量，再将它送到 $E_w$。局部映射保持 $0,1$，所得分量恰为 $\mathbf 1_{\bar w\in S}$。逐分量相等给出 $\overline{e_S}=e_{\{w:\bar w\in S\}}$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L74)

### L76 star_singleAdele

设 $\bar u=w$，$z\in E_u$。令 $j_u(z)$ 表示只在 $u$ 处取值 $z$ 的有限阿代尔。取共轭后，在 $w$ 处的值是 $c_{u,w}(z)$，因为 $\bar w=u$。若 $v\ne w$，则 $\bar v\ne u$，共轭后的 $v$ 分量是局部映射作用于 $0$ 的结果。因此 $\overline{j_u(z)}=j_w(c_{u,w}(z))$。 [单位点阿代尔的分量](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l87-singleadele "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=77#L76)
