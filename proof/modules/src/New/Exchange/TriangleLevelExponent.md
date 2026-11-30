# 秩一提升的整测度与 L 值比

## 整测度的两个操作

### L25 Data.TameChar.IsIntegralMeasure

令 $\vartheta$ 为温和扭转，$Q$ 为其分歧位点集。称 $F$ 在此层给出整测度，指存在一个固定有限族 $(c_a,u_a)$，使每个具有同一 $Q$ 的 $\vartheta'$ 都满足 $F(\vartheta')=\sum_a c_a\vartheta'(u_a)$。各 $u_a$ 是 $U(1)$ 的阿代尔点。每个 $c_a$ 在所有不整除层范数的素数上逐嵌入为整。 [Lean 源码 · 整测度定义](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=27#L23)

### L31 Data.TameChar.IsIntegralMeasure.norm_sq

若 $F(\vartheta')=\sum_a c_a\vartheta'(u_a)$，则复共轭将特征标值变成其逆，因为这些值在单位圆上。于是

$$
|F(\vartheta')|^2=\sum_{a,b}c_a\bar c_b\,\vartheta'(u_a u_b^{-1}).
$$

对每个有限位点，$\bar c_b$ 在给定嵌入下整，来自 $c_b$ 在该嵌入复合共轭后整。因此 $c_a\bar c_b$ 仍在所需的所有局部整环中，这个双和就给出平方范数的整测度。 [Lean 源码 · 展开双和，使用共轭嵌入](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=34#L29)

### L40 Data.TameChar.IsIntegralMeasure.norm_apply_one_le

平凡扭转的层范数为 $1$，所以其整测度的系数在每个素数处都整。平凡特征标在所有 $u_a$ 取 $1$，故 $F(1)=\sum_a c_a$。局部整环对有限加法封闭，因而每个局部嵌入下的绝对值不超过 $1$。 [Lean 源码 · 在平凡扭转取值并逐项求和](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=44#L36)

## 点核与秩一提升的整性

### L48 点的对数尺度上界

对 $(\nu,z)$，定义给出 $z\le t_D$。若 $t_D$ 有某个对数尺度上界，由非负数的单调性，相同上界适用于 $z$。这正是该实例使用的 `hasLogUpper_of_le`。 [点的范围](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l115-datapair) · [Lean 源码 · 对数尺度实例](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source#L48)

### L55 Data.Pair.pointDatum

在目标指标与秩一指标的乘积中，取整向量的真空数据。其有限部分要求在所选层位点约化到指定基向量，在扭转位点要求标定坐标约化为 $1$。再乘真空尺度 $\kappa_0^{\#(n\times\mathrm{Unit})}$，得到点数据。 [Lean 源码 · 层指示函数与真空尺度](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=56#L52)

### L61 Data.Pair.pointKernel

对给定秩一数据与扭转，用刚定义的真空点数据取核，并以 $\overline{\pi_G}\,\mathrm{per}$ 为喷射尺度，这里的 $\mathrm{per}$ 是全局固定的喷射周期。所得函数在 $U(1)$ 和提升目标的有限阿代尔点上取值。 [Lean 源码 · 点核及其尺度](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=62#L58)

### L67 Data.Pair.trivialLift_apply

设 $|n|=2z\ge4$。未缩放的平凡特征标提升是对 $U(1)$ 各类的核形式取类和。选择层稳定子平凡，类和化为对普通类代表 $u$ 的有限和。核中的扭转层数据可进一步展开成各扭转位点的单位群元素 $A$。其对应的有限点为 $u k_A$，其中 $k_A$ 是这些单位的提升。将方括号中的类和和有限和移到 jet 算子外，再乘真空尺度 $\kappa_0^{|n|}$ 与项目的 jet 尺度，得到对每个目标有限点 $h$ 的取值公式

$$
u_\vartheta(h)=\sum_{u,A}\operatorname{pointKernel}_{\vartheta}(u k_A,h).
$$

[Lean 源码 · 将两种类指标和全部归一化移入点核](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=75#L64)

### L80 Data.Pair.weylGauge_pointKernel_le_one

固定 $\ell$ 与扭转层范数互素。设总 jet 次数为 $L=\sum_\tau(c_\tau-z)$。须证明点核乘

$$
d_0=g_{\rm Prod}^{\,2f|n|}(g_{\rm Prod}d)^L
$$

后，在任一 $\ell$ 进嵌入处的 Weyl gauge 至多为 $1$。缩放真空的局部整性引理把点 datum 乘 $g_{\rm Prod}^{2f|n|}$ 后送入以 $g_{\rm Prod}$ 为参数的标准 datum 模。核使用的额外尺度 $\overline{\pi_G}$ 是代数整数，所以局部范数不超过 $1$。核的整除定理要求另乘 $(g_{\rm Prod}d)^L$，恰是 $d_0$ 的第二个因子。于是乘上 $d_0$ 后的核算子把 gauge 至多为 $1$ 的输入送到 gauge 至多为 $1$ 的输出。秩一源的 Weyl 向量 $1$ 满足输入条件，代入即得点核界。 [Lean 源码 · 点 datum、尺度与乘数](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=86#L76) · [引用引理 · 整除条件保证 gauge 不增加](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l148-parametersmem_raises_of_dvd)

### L94 Data.Pair.isIntegralMeasure_intAlgPart

设 $Q$ 固定。用点核公式展开 $u_{\vartheta'}$，使扭转字符值取自相同的有限点 $g_x=u k_A$。展开平方范数时，两个点的字符因子相乘，合成 $\vartheta'(u_{xy})$，其中 $u_{xy}=\det(1,g_y)/\det(1,g_x)$。有限 Weil 作用的字符只通过这些因子进入，因此剩下的两个点核的配对及类和系数可只按 $Q$ 选取，与同层字符 $\vartheta'$ 无关。这给出形式 $\mathrm{intAlgPart}(\vartheta')=\sum_{x,y}c_{xy}\vartheta'(u_{xy})$。 [Lean 源码 · 点核展开后的统一系数](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=107#L88)

对任一不整除层范数的素数，上一条保证乘 $\mathrm{denomBound}$ 后的两个点核分别在所需的共轭嵌入和原嵌入处为整。它们的 Gram 配对为整。类和前乘 $\mathrm{chosenGroupOrder}$，消掉稳定子阶的分母；除以 $\mathrm{levelNorm}(Q)^{|n|-1}$ 只除以局部单位。因此所有 $c_{xy}$ 都整，有限表达式确实见证整测度。 [Lean 源码 · 分母、Gram 配对和局部单位](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=101#L94)

## 归一化的 L 值及其比

### L115 Data.Pair.intAlgPart_eq_mul_L

对 $|n|=2z\ge4$，秩一 Rallis 范数公式给出未缩放提升的平方范数等于

$$
C\,\left(\prod_{w\ {\rm 所选}}(q_w-1)\right)\,
(\text{hook 常数})\,(\text{权空间维数})\,
L^S(z,(\nu\vartheta)^{-1})\,\mathrm{levelNorm}(Q)^{|n|-1},
$$

其中 $S$ 为所选位点与 $Q$，公式中约定同时移除共轭位点，$C\ne0$。$C$、所选位点与权空间均不随扭转改变。按 `trivialLift` 乘固定的真空和 jet 尺度后取平方范数，再乘 $\mathrm{chosenGroupOrder}\cdot\mathrm{denomBound}^2$，仍只改变与扭转无关的非零常数。`intAlgPart` 定义的分母恰消去 $\mathrm{levelNorm}(Q)^{|n|-1}$，因此 $\mathrm{intAlgPart}(\vartheta)=A\,L^S(z,(\nu\vartheta)^{-1})$，其中 $A\ne0$ 与 $\vartheta$ 无关。 [引用引理 · Rallis 平方范数公式](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l191-lvaluedatainner_triviallift_self_eq_l) · [归一化定义](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l249-datapairtriviallift "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 消去层范数](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=121#L112)

### L125 Data.Pair.ratio_ne_zero_and_real

比 $\rho_p(\vartheta,s)$ 定义为相应两个 $L$ 值绝对值的商，因此取实值。$z\ge1$，而特征标对的权满足 $c_\tau\ge z$，所以权不全为零。扭转的无穷权为零，取 $s=\pm1$ 或取逆也保留应用 $L$ 值非零引理的前提。因而两个 $L$ 值均非零，该商严格为正。 [比的定义](/proof/notes?file=src%2FNew%2FExchange%2FLValueRatio.lean#l47-datapairratio) · [引用引理 · 此处 $L$ 值非零](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l68-autcharhasweightl_ne_zero) · [Lean 源码 · 取实值并确认非零](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=127#L123)

### L131 Data.Pair.ratio_eq_intAlgPart_div

用 $A\,L^S$ 公式分别表示平凡和扭转下的 `intAlgPart`，再相除，公共常数 $A$ 消去。由于两个归一化值都是非负实数且 $L$ 值非零，商等于它的复绝对值。于是商等于 $L$ 值绝对值之比，也就是 $\rho_p(\vartheta)$。 [Lean 源码 · 相除后取范数](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=133#L129)

### L137 Data.Pair.intAlgPart_ne_zero

若扭转下的 `intAlgPart` 为零，由上一条，$\rho_p(\vartheta)$ 为零，与已知非零性矛盾。所以扭转值非零。对平凡扭转同样成立。 [Lean 源码 · 用比值非零排除分子为零](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=138#L135)

### L142 Data.Pair.trivialLift_ne_zero

若秩一提升为零，其平方范数为零，归一化后的 `intAlgPart` 也为零。这与上一条矛盾。 [Lean 源码 · 平方范数与归一化值](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=142#L140)

## 相邻点的 L 值及扭转层的因子

### L151 Data.IsFitFamily.heightLe_of_eq_zpow_mul

对每个 $\iota$，若 $y'_\iota\ne0$，它是 $y_\iota$ 乘以扭转层范数的一个整数次幂。因该层范数与 $\iota$ 的素数互素，它在此处绝对值为 $1$，所以 $y_\iota,y'_\iota$ 具有相同的局部绝对值。若 $y'_\iota=0$，其绝对值仍由 $y_\iota$ 的绝对值控制。由高度的单调性，$y$ 的上界 $c$ 在放宽到 $c'\ge c$ 后用于 $y'$。 [Lean 源码 · 互素条件与高度单调性](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=154#L148)

### L160 Data.Pair.lowerPoint

对给定的新点 $u$，取 $u'=\max(1,\min(u,z))$，并保留原特征标和各处权参数。因为原点 $z\in[1,t_D]$，有 $1\le u'\le z\le t_D$，验证了新结构中的 `z_mem`。逐处又有 $u'\le z\le c_\tau$，所以 `le_c` 也成立。其余字段由原来的对直接给出。 [Lean 源码 · 两个证明字段](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=161#L158)

### L166 Data.Pair.lValueProd_eq

写 $\Pi_S(\eta,z)=(\prod_{w\in S}q_w)^{z^2}\prod_{u=1}^z|L^S(u,\eta)|^2$。扭转时，位点集由所选集 $S$ 扩大为与 $Q$ 的不交并，因而前面的素数范数乘积多出 $\mathrm{levelNorm}(Q)^{z^2}$。对每个 $1\le u\le z$，把点降到 $u$ 后不改变特征标与权。对应 $\rho_u$ 的平方恰是该点扭转后和扭转前的 $L$ 值绝对值平方的商。将全部点的等式相乘即得

$$
\Pi_{S\cup Q}((\nu\vartheta^s)^{-1},z)
=\mathrm{levelNorm}(Q)^{z^2}\,
\Pi_S(\nu^{-1},z)\prod_{u=1}^z \rho_u(\vartheta,s)^2 .
$$

[乘积定义](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l24-lvalueprod) · [Lean 源码 · 不交并、换点及逐点比值](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source&end=173#L163)

### L175 两种长度参数都非零

布尔参数选择 $1$ 或 $D.b_1$。前者非零，后者已有非零实例，因此对布尔值分类即可得到所选参数非零。 [Lean 源码 · 分类得到非零实例](/?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean&view=source#L175)
