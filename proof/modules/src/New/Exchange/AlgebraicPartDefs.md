# 辅助提升的权、秩一 theta 核与代数归一化

先核对行空间与末端权的各项参数，再从秩一群的平凡角色构造可求类和的 theta 提升。[秩一提升的共轭范数](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean#l52-datapairlog_norm_map_norm_sq_triviallift)

### L20 Data.card_Y_le

$Y_j$ 在 $r$ 个原行坐标后增加 $j$ 块、每块 $t$ 个坐标，故秩为 $r+jt$。代入 $r=k+m-1$ 及 $j\le m$，得到 $r+jt\le k+m(t+1)=n_m$。[Lean 源码 · 计算秩](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=21#L20)

### L25 Data.isHCParam_Y

记 $k_0=k-1$、$N=r+mt=k_0+m(t+1)$。固定无穷位，令 $\varsigma_p=\mathrm{rowParameter}(\tau,p)$。按降序位置 $p$ 定义候选参数

$$
L_p=2\bigl(\varsigma_{\min(p,k_0)}-(p-k_0)^+\bigr)
-(h-t-1)\left(2\left\lfloor\frac{(p-k_0)^+}{t+1}\right\rfloor
+\min\!\left((p-k_0)^+\bmod(t+1),1\right)\right).
$$

需要验证它是末端图形列数 $\kappa_Y$ 和行列式指数 $e_m$ 的 Harish–Chandra 参数。$p\ge k_0$ 时，每个长度 $t+1$ 的块在首步及跨下一块时各多一个 $h-t-1$ 的下降，其他步的差为 $2$。这些额外跳步恰对应保留原高度的列和从下一高度降下的列。首段按 $\varsigma$ 的公式计算差。因而全程满足 $L_p-L_{p+1}=2+2\kappa_Y(p+1)$。最后一项等于 $1-t-2w_m$，也等于 $2e_m+1-N$。相邻差和最后一项确定整个参数序列。[末端列数和指数](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l85-datalastentry "从这组定义或引理的第一条中文小节开始") · [由相邻差确定参数](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l25-hcparameter_eq_of_steps)

把网格的 $Y_m$ 指标放进这一序列。首段指标留在原位置，第 $j$ 个块对应一个原行指标和 $t$ 个新增指标，分别放到块起点和后续位置。代入网格参数逐块等于上述 $L_p$。参数互异由网格间隙引理保证，于是满足 $\mathrm{IsHCParam}$ 的两项要求。[Lean 源码 · 按块核对参数](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=38#L23)

### L40 Data.card_V

辅助空间的坐标是原 $r$ 个行坐标和新增的 $t$ 个坐标的不交并，故秩为 $r+t$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=40#L40)

### L42 Data.card_filter_basisNumber

基编号为到 $\{0,\ldots,r-1\}$ 的双射。若所选条件等价于编号落在 $[a,b)$ 且 $b\le r$，重编号后的集合正是该整数区间，基数为自然数差 $b-a$。[Lean 源码 · 通过基编号计数](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=44#L42)

### L46 Data.varsigma_strictAnti

在编号小于 $k-1$ 的首段，$\varsigma_a=\lfloor k/2\rfloor-1-a$，每次下降 $1$。在后段，$\varsigma_a=h_2-w_{a+2-k}$，随编号严格下降。分界处由 $w_1$ 的尺度界保证后一段首值更小。由相邻项严格下降得整个序列严格递减。[Lean 源码 · 核对两段与端点](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=47#L46)

### L49 Data.paramW_lt_iff

$W_j$ 的双倍参数由基编号对应的 $\varsigma$ 乘 $2$。乘正数保持不等号，L46 使参数的严格顺序对应编号的逆序。[Lean 源码 · 等价](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=50#L49)

### L53 Data.card_neg_signsW

记正向切点 $a=\mathrm{posRank}(j)=k+j-1$。负号编号正好在 $[a,r)$。由 L42，其数为 $r-a=m-j$。[Lean 源码 · 计数](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=54#L52)

### L58 Data.fitsParams_auxPair

固定 $W_j$ 的正向切点 $a$，辅助正定目标的秩是 $r+t$。其降序参数从在第 $a$ 个位置插入 $t$ 项来描述。旧编号 $i$ 在目标中为 $p=i$ 或 $p=i+t$，分别对应 $i<a$ 与 $i\ge a$。对应项为 $r+2(\varsigma_i+w_j-a)$。插入块的位置 $a\le p<a+t$ 取 $r+2(\lfloor t/2\rfloor-p)$。用正、负列的截断公式分别计算旧坐标内、分界和插入块内的相邻差，等于相应的 $2+2\kappa(p+1)$。在指定位置直接核对行列式指数后，参数的相邻差引理识别了整个目标序列。[Lean 源码 · 识别插块后的目标参数](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=64#L56)

源参数取负，再把两边按 Weil 权中心化。在匹配的旧坐标，对应的两项互为负数，目标值为 $2(\varsigma_i+w_j)$。正号源坐标有 $\varsigma_i+w_j\ge h_2$，负号有 $\varsigma_i+w_j\le-h_2$，所以乘匹配符号后均大于秩差 $t$。插入项的中心化值是 $t-1-2(p-a)$，绝对值小于 $t$，作为未匹配项。两侧的间隙已由参数构造保证。

同一符号的基编号按 $\pm\varsigma$ 降序，正号从小编号数起，负号从大编号数起。用 L42 计数即得 $\mathrm{ord}$。列高超过对应符号数时，正、负列的截断定义均给零。由此验证 $\mathrm{FitsParams}$ 的各条件。[正负坐标的权界](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l138-datavarsigma_add_w_gap) · [Lean 源码 · 有符号匹配与列高条件](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=71#L65)

[Lean 源码](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=71#L58)

### L76 LevelPlaces.LevelForm.inner_eq_petersson

将两个带层代数形式变成标准空间上的型核形式。把它们的 Petersson 乘积按有限整层类展开。对无穷位紧群用矩阵系数的正交公式，得到 Weyl Gram 配对除以权表示维数。有限点的归一化从极大整层类和改到实际层时，补回相对指数。因此代数内积等于 Petersson 内积乘权表示维数和实际层相对于极大紧群的指数。[Lean 源码 · 展开类积分与 Gram 内积](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=82#L73)

### L86 chosenIndexEmb

非空有限坐标集中选一个坐标，将唯一一点映到它，就得到从秩一指标集的嵌入。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=86#L84)

### L91 LValueData

数据包含层位点、各无穷位的自然数 jet 次数 $d_\tau$、酉角色 $\mu$ 与其驯分量。目标秩 $N>1$，无穷权要求为 $-(d_\tau+\lfloor N/2\rfloor)$。驯分量在层位点支撑外为平凡。[Lean 源码 · 结构](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=96#L88)

[Lean 源码](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=98#L91)

### L101 LValueData.auxPair

从正定线到标准正定 $N$ 维空间，使用 L86 的嵌入。每个无穷位的正列只有高度一，数目为 $d_\tau$，负列全空。有限层和角色沿用原数据。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=103#L98)

### L110 LValueData.kernelValue

对完整 Weil datum $f$ 先施加两端的有限点 $(g,h)$，然后取尺度为 $c$ 的 jet。用目标权的 Schur 算子从 jet 中取出相应齐次分量，再应用于源的常量坐标 $1$，得到目标权向量。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=111#L108)

### L117 LValueData.isLiftWeight

目标只有一行，长度为 $d_\tau$，其余行长为零。源秩一、目标秩 $>1$，图形的列都在允许的高度一。提升权要求两个指数满足 $e=e_b+\kappa(1)$。代入 $\kappa(1)=d_\tau$、$e_b=-d_\tau$ 得 $e=0$，所以各条件成立。[Lean 源码 · 检查单行形状与秩](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=118#L116)

### L120 LValueData.a_hasWeight

源角色是 $\upsilon$ 的指定整数幂，故用 $\upsilon$ 的权公式取幂。所得权为源行列式指数，有限驯分量平凡。[Lean 源码 · 权实例](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=121#L120)

### L123 LValueData.b_hasWeight

目标角色是在 $\mu$ 上作秩扭转。它把权 $-(d_\tau+\lfloor N/2\rfloor)$ 加 $\lfloor N/2\rfloor$，留下 $-d_\tau$。有限驯分量仍是给定的 $\psi$。[Lean 源码 · 权实例](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=124#L123)

### L128 LValueData.liftKernel

用已经验证的提升权与两端角色权实例，构造尺度为 $1$、源有限层为全群的 theta 核。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=129#L126)

### L132 LValueData.conjWeylRep_eq_one

源为秩一。在这一秩，权表示只用低于秩的列，因而只有空图形的 Weyl 坐标。行列式指数为零，所以共轭 Weyl 表示在源无穷群上恒为 $1$。[Lean 源码 · 化为秩一 Schur 公式](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=133#L131)

### L137 LValueData.kernelForm

固定源有限点 $g$，对每个目标有限点 $h$ 取 L110 在尺度 $1$ 和辅助 datum 上的值。辅助 datum 的有限 Weil 变换律给出目标层角色，所以开层上的这个函数光滑。theta 核的有理点变换律使它满足目标有理群不变性。由此是给定权、层和角色的代数形式。[Lean 源码 · 验证光滑、层与有理点条件](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=142#L135)

### L146 LValueData.chosenLevel

在源正定线的整有限点中，要求每个所选位点的剩余值为 $1$。这就是用于取类和的主同余层。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=146#L144)

### L150 LValueData.trivialLift

对源秩一群在 L146 层的类，取目标代数形式 $\operatorname{kernelForm}(g)$ 的标准类和。由于源形式取常量 $1$，所得是平凡角色的提升。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=150#L148)

### L155 LValueData.kernelForm_invariant

在源端左乘有理点时，theta 核的有理变换律保持相应 jet 值。右乘所选位点上约化为单位的整元时，辅助 datum 的 Weil 角色因子为 $1$。所以 $\operatorname{kernelForm}$ 在源端分别左、右不变。[Lean 源码 · 两个群作用](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=159#L152)

### L161 LValueData.trivialLift_eq_stdClassSum_translate

秩一酉群交换，任意右平移保持所选层。由 L155，核函数定义在相应双陪集上。右平移将这些双陪集双射到自身，并保持类和的权，因此平移后的核函数具有相同类和。[Lean 源码 · 对类和换元](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=164#L161)

### L170 LValueData.toPoly_eq_rename_harmonicPoly

源只有一行，故调和多项式的变量可重编号为目标行与唯一列。目标权的两个多项式实现都与 Schur 作用交织。对最高向量，列高只有一，Cartan 嵌入的最高项和多项式的行替换给同一变量单项式。由最高向量生成及交织性，两线性映射处处相等。[Lean 源码 · 最高项与交织唯一性](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=175#L166)

### L178 LValueData.harmonicPoly_eq_schurCoeffPoly

对任意变量值，用 L170 将调和多项式改写成 Weyl 多项式的评价。高度一的子式就是相应的一个变量。单行的 Schur 评价公式把它写成以常量源坐标 $1$ 为输入的 Schur 系数。坐标向量与 Weyl Gram 矩阵配对，利用 Gram 矩阵的对称性将配对写成行向量 $\eta$ 右乘 Gram 矩阵。故得到所述 Schur 系数多项式。[Lean 源码 · 逐点评价与 Gram 对称性](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=183#L177)

### L185 LValueData.theta_pairWeil_fockDatum

将两端 Weil 作用分成有限作用和无穷作用。有限部分按定义给 L110 的 Schur jet，实部分则对 L178 的 Schur 系数多项式施加相应的 Weyl 作用。用 theta 值与 jet 的系数配对公式，结果是 $\overline\eta$ 与经 $\operatorname{conjWeylRep}(y^{-1})$ 变换的核向量的 Gram 配对。[Lean 源码 · 分离 Weil 作用与提取 Schur jet](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=190#L185)

### L195 LValueData.kernelForm_of_jetDeg_eq_zero

若各无穷位的 jet 次数都为零，目标的图形为空，Schur 提取只保留常数项。零阶 jet 是普通 theta 求和，空图形的 Fock 多项式为 $1$。将有限辅助 datum 展开为模 $M^2Q$ 的行列式剩余函数，所得就是相应的 $\operatorname{modKernel}$，两端角色为 $1,b$。[Lean 源码 · 空图形的 Schur 系数与零阶 jet](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=202#L192)

### L204 LValueData.theta_eq_inner_kernelForm

把下降的 theta 配对写成目标层上的类和。按 L185，其被积值是核向量与给定代数形式的 Gram 配对。将共轭核的定义代入，恰是按内积约定共轭核向量的一侧，故下降在 $(x,g')$ 的值等于 $\langle\operatorname{kernelForm}(g'),y\rangle$。[Lean 源码 · 将下降化为类和内积](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=206#L204)

### L211 LValueData.inner_trivialLift

用 L161 将秩一提升写成平移后的核函数类和。内积固定另一侧后可逐项取配对。每个核配对由 L204 等于 theta 下降的值，因此得到下降在源有限点 $ug$ 处的标准类和。[Lean 源码 · 将配对移入类和](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=213#L208)

### L218 LValueData.hookNumber_eq_prod_factorial

每个无穷位的图形只有一行，最高多项式是对应首变量的 $d_\tau$ 次幂，不同位点用不同变量。Fock 单项式的平方配对是各指数的阶乘相乘。因此最高项的 hook 常数等于 $\prod_\tau d_\tau!$。[Lean 源码 · 展开最高多项式并计算 Fock 范数](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=222#L215)

### L227 Data.Pair.HasLiftRank

对一对数据 $(\nu,z)$，要求目标秩 $N=2z$，并有 $z\ge2$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=227#L226)

### L231 Data.Pair.IsFlat

除目标满足 L227，还要求每个无穷位的权参数 $c_\tau=z$。因此各 jet 的次数 $c_\tau-z$ 都为零。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=231#L229)

### L235 Data.Pair.denomBound

记总 jet 次数 $D_{\mathrm{jet}}=\sum_\tau(c_\tau-z)$、所选层范数为 $g$、无穷位数为 $f$。取清分母的整数 $g^{4fz}(gd)^{D_{\mathrm{jet}}}$，其中 $d$ 是数据给定的整数。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=236#L233)

### L242 Data.Pair.lValueData

在扭转 $\vartheta$ 的联合层位点使用 jet 次数 $c_\tau-z$ 和角色 $\nu\vartheta$。由 $z\le c_\tau$，次数为自然数。$N=2z$ 使角色权写成 L91 所需的 $-((c_\tau-z)+\lfloor N/2\rfloor)$，有限驯支撑和 $N>1$ 也由原数据给出。[Lean 源码 · 构造数据并核对条件](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=244#L240)

### L249 Data.Pair.trivialLift

在 L242 数据上先取尺度为 $1$ 的平凡角色提升。再乘

$$
\kappa_0^N(\bar\pi_G\,\mathrm{per})^{D_{\mathrm{jet}}},
$$

其中 $\kappa_0$ 是真空尺度，$\mathrm{per}$ 是 jet 尺度。所得是用于算术比较的提升向量。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=250#L246)

### L254 Data.Pair.intAlgPart

取 L249 向量的平方范数，乘所选有限群阶与 L235 清分母因子的平方，再除以扭转层范数的 $N-1$ 次幂。这个归一化数用来比较不同扭转下的秩一提升。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean&view=source&end=255#L252)
