# 格基换算、Bessel 特征与主同余层

把有理框架中的 Gram 矩阵记为 $J_{\rm rat}$，格基矩阵记为 $B$，格基中的 Gram 矩阵为 $J=B^* J_{\rm rat} B$。源空间的幺幂部分记为 $\mathcal U$，作用于 $X_0$ 且固定其余框架的部分记为 $\mathcal H$。记 $\mathcal O=\widehat{\mathcal O}_E$。 [格基与换基映射](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l192-fillinglatbasis "从这组定义或引理的第一条中文小节开始")

## 两种框架中的群与同余类

### L29 map_splitGram_latMiddle

格基 Gram 矩阵由双曲对上的 $0,1$ 项和中间块构成。中间块的项来自 $0,\pm1,-N$。任意环同态保持这些整数及矩阵分块，因此先取 Gram 矩阵再映射各项，等于先换系数环再取 Gram 矩阵。 [Lean 源码 · 逐项映射格基 Gram 矩阵](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=30#L29)

### L32 Membership.mem.map_mem_unitriangularOn

所用的三角条件指定某些矩阵项等于单位矩阵的对应项。任意环同态保持 $0$ 和 $1$，故逐项映射后仍满足这些等式。 [Lean 源码 · 逐项保留三角条件](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=33#L32)

### L35 有理框架的 Hermitian 非退化性

双曲块为 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，中间块为 $\operatorname{diag}(I,-N)$。这些块均为 Hermitian 矩阵。双曲块的行列式为 $-1$，中间块的行列式为 $-N\ne0$。故整个 Gram 矩阵 Hermitian 且可逆。 [Lean 源码 · 有理 Gram 矩阵的可逆性](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L35)

### L39 toLatBasis_mem_besselU

格基换基在每个双曲层上保持 $e_a,e_a^*$，只在中间部分作可逆变换。因而 $B$ 和 $B^{-1}$ 保持定义 $\mathcal U$ 的分块旗标。共轭保持相对于这条旗标的三角性，并把各对角块的恒等矩阵仍变成恒等矩阵。分别用 $B,B^{-1}$ 即得两个方向。 [Lean 源码 · 分别对换基及其逆应用三角共轭](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=41#L39)

### L43 ratToFin_mem_besselU

有理元转入有限框架时，先用 $E\hookrightarrow\mathbb A_{E,f}$ 映射各项，再换到格基。单射保持并反映指定矩阵项等于 $0,1$ 的条件；换基前后的幺幂性又由上一条等价。 [Lean 源码 · 沿单射和格基变换传递幺幂性](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=44#L43)

### L46 inclHFin_mem_besselH

$X_0$ 的酉矩阵沿分块嵌入时固定双曲基与 $z$。由于格基变换固定这些向量，换基后的矩阵仍固定它们，故属于 $\mathcal H$。 [Lean 源码 · 嵌入保持框架向量](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L46)

### L48 range_inclHFin

上一条给出嵌入的像包含于 $\mathcal H$。反过来，将 $\mathcal H$ 中的矩阵换回有理框架。它固定双曲对和 $z$，是酉矩阵，因而保持这些向量张成空间的正交补 $X_0$。限制到 $X_0$ 便得一个标准酉矩阵。将该限制嵌入并换到格基即恢复原矩阵。 [引用引理 · 从固定框架的酉矩阵还原次数零块](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean#l26-exists_tobesselh_eq) · [Lean 源码 · 证明嵌入的像等于 $\mathcal H$](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=50#L48)

### L52 ratToFin_toBesselH

先嵌入 $X_0$ 的有理酉矩阵再转到有限框架时，只有 $X_0$ 块需要取有理矩阵的有限阿代尔像。恒等块保持不变。因此这等于先取有限阿代尔像，再作有限嵌入并换到格基。 [Lean 源码 · 比较两种次序的矩阵块](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=53#L52)

### L57 classBasis

标准格的列向量由格基 $B$ 给出。将类代表 $h_c^{\rm rat}$ 施加给每一列，得到移动后格 $h_c^{\rm rat}\Lambda_0$ 的基，其矩阵为 $B_c=h_c^{\rm rat} B$。 [Lean 源码 · 类格基定义](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=57#L55)

### L59 coe_termPosition

设 $h_c^{\rm rat}$ 为类代表在有理框架中的分块嵌入，$B_c=h_c^{\rm rat} B$。格基中的类代表为 $h_c^{\rm lat}=B^{-1}h_c^{\rm rat}B$。将它代入位置矩阵，

$$
(h_c^{\rm lat})^{-1}(B^{-1}\gamma_f B)h_{c'}^{\rm lat}
=B_c^{-1}\gamma_f B_{c'}.
$$

所以位置矩阵也可以直接看成把从 $c'$ 到 $c$ 的有理变换写成两个类格基之间的矩阵。 [Lean 源码 · 类格基与位置矩阵等式](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=60#L55)

### L62 Membership.mem.termPosition_mem_besselU

若 $\gamma\in\mathcal U$，则转入有限格基后仍属于 $\mathcal U$。当两个类相同时，位置矩阵进一步以 $h_c^{\rm lat}$ 共轭。$\mathcal H$ 正规化 $\mathcal U$，而 $h_c^{\rm lat}$ 属于 $\mathcal H$，于是位置矩阵也属于 $\mathcal U$。 [引用引理 · Bessel 子群正规化幺幂部分](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l43-bessels_le_normalizer_besselu) · [Lean 源码 · 类相同时保留幺幂性](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=64#L62)

### L66 termsOver.mul

设 $k=B_c^{-1}\gamma_f B_{c'}$、$l=B_{c'}^{-1}\delta_f B_{c''}$ 在格稳定子，分别约化为 $s,t$。中间的 $B_{c'}$ 相消，故 $\gamma\delta$ 的位置矩阵是 $kl$。它仍在稳定子中，约化为 $st$。 [Lean 源码 · 用两个位置矩阵的乘积作为代表](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=67#L66)

### L69 termsOver.inv

取 $B_c^{-1}\gamma_f B_{c'}$ 的逆即得 $B_{c'}^{-1}(\gamma^{-1})_f B_c$。格稳定子对逆封闭，约化保持逆，故 $\gamma^{-1}$ 是从 $c$ 到 $c'$、约化为 $s^{-1}$ 的项。 [Lean 源码 · 交换两类并取位置矩阵的逆](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L69)

## 约化与无穷位的相位

### L71 simpleRootSum_adelicToFin

简单根和由 $(e_a,e_{a+1})$ 的矩阵项和最后的 $(e_{o-1},z)$ 项组成。变换 $B^{-1}u_f B$ 时，$B^{-1}$ 保持所有 $e_a$ 的坐标行，而 $B$ 保持 $e_{a+1},z$ 的基列。故这些项保持为 $u_f$ 的对应项，简单根和等于原阿代尔简单根和的有限分量。 [Lean 源码 · 分别检查普通项和最后一项](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=75#L71)

### L77 simpleRootSum_ratToAdelic

有理矩阵转入阿代尔时逐项应用环同态。简单根和是指定项的有限和，因此等于有理简单根和在阿代尔中的像。 [Lean 源码 · 环同态保持根坐标的和](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=78#L77)

### L80 norm_selfDualChar

$\psi_f$ 取值在单位圆上。先对输入乘固定的 $-\varpi^{-1}$ 再应用它，输出仍在单位圆上，故模为 $1$。 [Lean 源码 · 自对偶加性特征的模](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L80)

### L82 Membership.mem.ratToInf_mem_unitriangularOn

转到无穷位先应用嵌入，再以非零框架尺度的对角矩阵共轭。指定为零的项保持为零，指定为一的对角项的两个尺度相消。因此所有原三角条件仍成立。 [Lean 源码 · 三角条件在实位框架中保持](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=83#L82)

### L88 besselFn_adelicToInf_mul

设 $u\in\mathcal U(\mathbb A_E)$，$\sigma(u)$ 为其简单根和，记 $z=-\sigma(u)/(g\varpi)$。在无穷位 $v$ 的框架中，相邻两个框架坐标的尺度之比都是 $\kappa_v^{-1}$。因 $\kappa_v=g\Phi_v(\varpi)/(2\pi i)$，该位点的简单根和变成 $-2\pi i z_v$。局部 Bessel 函数的幺幂等变公式乘上 $\mathrm{wave}(c)=\exp(c-\bar c)$，所以无穷位的总相位为 $\exp(-4\pi i\sum_v\Re z_v)$。 [Lean 源码 · 无穷框架中根坐标的换算](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=96#L91) · [局部相位的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l39-wave)

有限格基保持简单根和的有限分量，因此 $u$ 的有限幺幂特征等于 $\psi_f(z_f)$。全局标准加性特征 $\psi(z)$ 是上述无穷相位乘 $\psi_f(z_f)$。于是左乘 $u_\infty$ 对整体 Bessel 函数的作用为

$$
W(u_\infty y)
=\frac{\psi(z)}{\chi_{\mathcal U}(u_f)}W(y).
$$

[全局加性特征的无穷与有限因子](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l32-stdaddchar) · [Lean 源码 · 将无穷位局部等变式相乘](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=96#L85)

### L98 besselFn_ratToInf_mul

对有理 $\gamma\in\mathcal U(E)$，$z=-\sigma(\gamma)/(g\varpi)$ 为对角嵌入的有理元，所以全局标准加性特征取值 $1$。代入上一条，左乘 $\gamma_\infty$ 只留下逆有限幺幂特征 $\chi_{\mathcal U}(\gamma_f)^{-1}$。 [全局特征在有理点上平凡](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l32-stdaddchar "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · Bessel 函数的有理幺幂平移](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=100#L98)

## 从选定位点的约化得到主同余层

### L108 isUnimodular_latMiddle

次数零块的特殊二阶块为 $\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}$，行列式 $-1$。其余是单位块与双曲块。各项都在整环内，各块的逆也整，故整格的 Hermitian 矩阵幺模。 [特殊块的定义](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l17-latmiddlegram) · [Lean 源码 · 格基的幺模性](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=109#L108)

### L111 格基 Gram 矩阵的 Hermitian 非退化性

把上一条用于整个系数环。幺模性同时给出 Hermitian 条件和在该系数环上的可逆性，从而得到所需实例。 [Lean 源码 · 从幺模性得到 Hermitian 可逆矩阵](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=112#L111)

### L114 transpose_splitGram

格基 Gram 矩阵是 Hermitian，且每个矩阵项是自共轭的整数。故共轭转置等于普通转置，得到 $J^{\mathsf T}=J$。 [Lean 源码 · 用 Hermitian 等式去掉转置](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=115#L114)

### L119 idOrInvAdjoint

格基中的 Gram 矩阵记为 $J$。逆转置 $s\mapsto s^{-\mathsf T}$ 是群自同构，因为 $(st)^{-\mathsf T}=s^{-\mathsf T}t^{-\mathsf T}$，且两次逆转置恢复原矩阵。再以 $J^{-1}$ 共轭得到 $s\mapsto J^{-1}s^{-\mathsf T}J$。布尔指标为真时取此自同构，为假时取恒等。 [Lean 源码 · 构造有限一般线性群的两个自同构](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=120#L117)

### L125 reduceAboveG

给定辅助素数的一个选定位点 $w$，布尔指标为假时取 $\mathrm{red}_w$，为真时取 $r\mapsto \mathrm{red}_w(\bar r)$。共轭保持整环，故两者都是到同一个剩余域的环同态。 [Lean 源码 · 选定位点与共轭的约化](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=126#L122)

### L130 intGL_map_reduceAboveG

设 $k\in K$ 的约化为 $s$。由 $\bar k^{\mathsf T}Jk=J$ 与 $J^{\mathsf T}=J$，得 $\bar k=J^{-1}k^{-\mathsf T}J$。$k,k^{-1},J,J^{-1}$ 都整，故在选定有限位点 $w$ 上约化此等式，得到

$$
\mathrm{red}_w(\bar k)=J_w^{-1}s^{-\mathsf T}J_w .
$$

直接约化就是 $s$。布尔指标分别记这两种情况。 [Lean 源码 · 共轭约化及其酉群公式](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=136#L117)

### L138 gIdele_val

$g_{\mathbb A}$ 由正整数 $g$ 视为域单位后取有限阿代尔像。因此忘去单位结构得到的有限阿代尔是对角元素 $g$。 [Lean 源码 · $g$ 对应的 idèle 的值](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L138)

### L140 gIdele_mem

正整数 $g$ 在每个有限位点下都整。因此上一条给出的有限阿代尔属于 $\mathcal O$。 [Lean 源码 · $g$ 对应的有限阿代尔属于整环](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source#L140)

### L142 forall_selfDualChar_mul_eq_one_iff

标准有限特征 $\psi_f$ 的整环对偶为余不同理想，即 $y$ 与所有整阿代尔的配对都为 $1$ 当且仅当 $dy$ 对不同理想的每个 $d$ 都整。将 $y=-a/\varpi$ 代入。不同理想由 $\varpi$ 生成，所以条件等价于对每个整元 $r$ 有 $-ra$ 整，取 $r=1$ 得 $a$ 整。反向由整环对乘积封闭。故自对偶特征的整环对偶正是整环。 [引用引理 · 标准有限特征的对偶理想](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_%CF%88f_mul_eq_one) · [Lean 源码 · 用不同理想生成元缩放特征](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=145#L142)

### L147 selfDualChar_eq_one_of_mem

对整元 $x$，自对偶公式说明它与所有整元配对均得 $1$。取配对的另一因子为 $1$，可知特征在 $x$ 上取值 $1$。 [Lean 源码 · 自对偶公式取整元一](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=148#L147)

### L150 inv_gIdele_smul_mem_iff

对 $r\in\mathcal O$，$g^{-1}r\in\mathcal O$ 等价于 $g\mid r$。选定位点的假设把此整除条件改写为在每个选定剩余域中，$r$ 和 $\bar r$ 的约化均为零。布尔指标遍历这两种约化，因此恰好得到所有 $\mathrm{reduceAboveG}$ 都消去 $r$。 [Lean 源码 · 从有限约化读取整除条件](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=152#L150)

### L154 principalLevel_eq_unitaryLevel

设 $k$ 的所有直接约化为单位。由共轭约化公式，它的共轭约化也为单位。故 $k-I$ 的每个矩阵项在两种约化中都消失，所以上一条给出 $g^{-1}(k-I)$ 各项整。于是 $k$ 属于模 $g$ 的酉层。反过来，若 $k$ 属于模 $g$ 的酉层，则 $g^{-1}(k-I)$ 各项整，因而所有直接约化都为单位，$k$ 在约化核中。两个子群相等。 [Lean 源码 · 双向证实约化核与主同余层相同](/?file=src%2FNew%2FFilling%2FLevelBridge.lean&view=source&end=157#L154)
