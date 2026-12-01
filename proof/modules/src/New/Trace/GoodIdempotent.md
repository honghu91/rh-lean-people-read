# 分次空间、主同余层与好幂等元

构造 $Y_j$ 时，先用显式 Gram 矩阵给出有理 Hermitian 型，再校正有限格框架使它在所选位点有指定约化。$Y_0$ 上的主层形式经有限群代数的好幂等元投影，得到行空间。

奇数串上的格基将中央坐标和非串部分的末坐标配成一个整数 Gram 块。在局部群上，用秩一行列式字符作 Hall 乘法的伴随运算，可以证明反射平均消去行空间。[分次格的幺模性](/proof/notes?file=src%2FNew%2FSeesaw%2FFramesForY.lean#l15-isunimodular_gradedlatticebasis_gram) · [反射平均的消去](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l77-reflectionsum_mul_labelidem)

### L16 Shape.besselIndexEquiv

将非串部分的指标逐个保留。串的 $0,\ldots,2\varrho$ 依次对应 $e_0,\ldots,e_{\varrho-1},z,e_{\varrho-1}^*,\ldots,e_0^*$。左右两侧和中点分别进入不相交的指标分量，每个分量中的编号均可逆，故构成双射。[Lean 源码 · 构造](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=19#L14)

### L27 Data.m_eq_two_mul_varrho_add_two

数据有 $m=2^{a+1}\ge2$，为偶数。由 $\varrho=m/2-1$，其中自然数减法因 $m/2\ge1$ 可直接还原，得到 $m=2\varrho+2$。[Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=27#L25)

### L29 串长的对数量级

尺度条件使 $m$ 至少为 $4$，故 $m/4\le\varrho\le m$。设 $X=\log x$。由已有的 $e^{X/2}\le m\le2e^{X/2}$，下界可放宽为 $e^{X/2-4}$，上界可放宽为 $e^{X/2+2}$。这两个界正给出所需对数量级实例。[提升次数的尺度](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l137-datale_m) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=30#L29)

### L34 Data.levelNorm_mem_and_notMem_of_mem_Q

记 $q_Q=\prod_{v\in Q}q_v$。若 $w\in Q$，则 $q_w$ 的整数像在 $w$ 的素理想中，故 $q_Q$ 也在其中。若 $\bar w\in Q$，用 $q_{\bar w}=q_w$ 作同一推导。由数据的互素条件，$gN$ 与 $q_Q$ 生成单位理想，所以 $g$、$N$ 都不在该素理想。又 $\bar\pi_G\pi_G=g$，因此 $\bar\pi_G$ 也不在其中。[Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=36#L34)

### L40 Data.levelPlaces

联合位点把 $g_0,g_1$ 上选出的位点与 $Q$ 合并。所选位点族和 $Q$ 各自与其共轭族不交。L34 说明 $Q$ 及其共轭均避开 $\pi_G\bar\pi_G$ 的支撑，因而联合族也与其共轭不交，且没有重复位点。以这两组索引和自然包含映射构造 $\mathrm{LevelPlaces}$。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=42#L38)

### L46 Data.𝔪

设 $M$ 为所选位点的理想乘积。模数取 $M^c$，布尔值为真时再乘扭转位点的理想乘积 $Q$。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=46#L44)

### L48 Data.nonempty_modulus_places

取 $g_0$ 上一个所选位点 $w$。由所选位点理想乘积的定义，$M\subseteq w$。当 $c>0$ 时，$M^c\subseteq M$，再乘任何整理想仍包含在 $w$ 中。因此 $w$ 属于模数的支撑，证明非空。[Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=50#L48)

### L54 Data.chosenIdele

把 $(\bar\pi_G)$ 作为支撑与其共轭不交的模数。在支撑内逐位点使用规定的均匀化元幂，生成相应局部理想。在支撑外用 $1$。所得有限 idèle 在整阿代尔中生成同一个模数理想。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=55#L52)

### L59 Data.ideleA

令 $a=\alpha/\overline{\mathrm{chosenIdele}}$，其中 $\alpha$ 来自 Weil 数据。分母生成共轭理想 $(\pi_G)$，因此 $a$ 所生成的分式理想是 $\alpha$ 的理想除以 $(\pi_G)$。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=59#L57)

### L62 Data.piIdele

因 $\pi\bar\pi=N>0$，$\pi$ 非零，故可把它视为域的单位并取主有限 idèle。其每个局部分量是 $\pi$ 的自然像。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=62#L61)

### L64 Data.piIdele_spec

主 idèle 保持乘法与共轭，故 $N=\pi_{\mathrm{idele}}\overline{\pi_{\mathrm{idele}}}$。在 $\pi$ 位点，$N$ 的加法赋值为 $1$。$\pi$ 的正赋值与 $\bar\pi$ 的非负赋值之和为此值，所以 $\pi$ 的赋值恰为 $1$。在其余位点 $\pi$ 是单位。因此乘法赋值分别为 $\exp(-1)$ 和 $1$。再用 $\pi$ 位点与其共轭不交，即得分裂无平方因子条件。 [层素数在分裂位点的条件](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l30-dataissplitlevel_piplaces) · [乘积等式](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l182-dataπ_mul_star) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=66#L64)

### L70 Data.latticeScale

以 $a$ 表示 L59 的 idèle，取幺模比 $a/\bar a$ 的 $\lceil(m-j)^+/2\rceil$ 次幂。乘上自身共轭得到 $1$，所以它给出串行的幺模缩放。$j\ge m$ 时指数为零。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=70#L68)

### L74 Data.indexEquivY

若 $j<m$，将 $X_j$ 的指标加 $2\varrho+1-j$ 个串指标。$j=0$ 时取 L16 的显式双射。$j>0$ 时，由 $n_j=k+j(t+1)$、$m=2\varrho+2$ 和 $r=k+m-1$，

$$
n_j+(2\varrho+1-j)=r+jt=|Y_j|.
$$

按此相等的有限基数选择双射。[Lean 源码 · 构造](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=75#L72)

### L80 Data.exists_spaceY

若 $j\ge m$，网格符号全正，取其标准对角空间即可。设 $j<m$。在 L74 的编号下设有理 Gram 矩阵为 $J=\mathrm{gradedGram}(N)$。$Y_j$ 的负向维数正是串长对应的负向数。于是对每个无穷位，显式复框架把 $J$ 化为规定的符号矩阵，从而给出无穷位所需的框架。[全正符号](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l116-datagridsigns_eq_one) · [无穷位框架](/proof/notes?file=src%2FNew%2FSeesaw%2FFramesForY.lean#l29-exists_frame_gradedgram) · [Lean 源码 · 正定和非正定分支](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=84#L77)

有限侧令 $S$ 为用 $a,\pi_{\mathrm{idele}},\mathrm{latticeScale}(j)$ 构造的分次格基。由 $\pi_{\mathrm{idele}}\overline{\pi_{\mathrm{idele}}}=N$，Gram 矩阵 $S^*JS$ 在整阿代尔上幺模。整正交化引理给出整可逆 $l$，使 $Sl$ 是正交框架。为使最终换基在所选位点约化为单位，选择整酉矩阵 $u$，其约化为 $l$ 的约化之逆。$u$ 保持正交性，故令 $k=lu$，最终有限框架为 $Sk$ 且 $k$ 在所选位点约化为 $I$。与上述无穷位框架配合，就得到要求的 Hermitian 空间与格。[整正交化](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l83-exists_orthonormal_ô) · [Lean 源码 · 有限侧校正](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=91#L85)

[Lean 源码](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=91#L80)

### L95 Data.spaceY

从 L80 的存在性中选择一个空间，连同其中指定的 Gram 矩阵和有限框架使用。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=95#L93)

### L97 Data.isStd_spaceY

在选取的 L80 性质中令 $j=m$，标准型分支适用，故末端空间是标准空间。[Lean 源码 · 实例](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source#L97)

### L101 Data.spaceW

取以行指标为基的对角 Hermitian 空间，各对角条目是 $\mathrm{signsW}(j)$。使用标准对角空间附带的整框架。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=101#L99)

### L105 Data.principalForms

由 $V$ 的符号和双倍参数 $2\varsigma$ 确定型核。取型空间中在所选位点主同余层下固定的向量，层字符为平凡字符。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=106#L103)

### L111 Data.principalRep

整有限群在主层形式上作用，主同余核已固定所有向量，故作用经约化商群分解。该商群与所选位点的 $\prod_w\mathrm{GL}_r(\kappa(w))$ 识别，给出其复线性表示。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=111#L108)

### L115 Data.goodForms

将 L111 的有限群表示线性延拓到群代数，让好幂等元 $e_0$ 作用。定义好形式空间为这个线性算子的像。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=115#L113)

### L118 Data.rows

把 L115 用于 $Y_0$。所得好形式的子空间就是行空间。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=118#L117)

### L121 Data.rowDim

定义行数为 $\mathrm{rows}$ 的复线性维数。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=121#L120)

### L125 Data.auxPair

令源为 $W_j$，目标为在原行后增加 $t$ 行的正定空间。源基在正号组用原顺序，在负号组用逆序。固定无穷位，记 $w=w_j(\tau)$。在高度 $h$，正列数取 $\bigl(\varsigma_{h-1}-\max(\varsigma_h,\lfloor t/2\rfloor-w)-1\bigr)^+$，负列数取 $\bigl(\min(\varsigma_{r-h-1},-w-\lfloor t/2\rfloor)-\varsigma_{r-h}-1\bigr)^+$。这相当于用权的两个切点截断相邻行参数的差。模数位点用 L40，字符用第 $j$ 级提升字符与 $\vartheta$ 的乘积。基础及扭转驯分量在联合支撑外平凡，且 $t>0$ 保证源秩严格小于目标秩。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=130#L123)

### L134 末端行空间对应的标准型

由 $k+m=r+1$，$W_m$ 的正向切点是 $k+m-1=r$。所有基编号均小于 $r$，故全取正号，L101 的对角空间于是是标准空间。[Lean 源码 · 实例](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source#L134)

### L138 Data.varsigma_add_w_gap

若 $p+1<k$，则 $\varsigma_p=\lfloor k/2\rfloor-1-p$，用 $w_j\ge h=2h_2$ 和 $k<h_2$ 得 $\varsigma_p+w_j\ge h_2$。这些编号都在正号区间。

其余编号令 $a=p+2-k$，则 $\varsigma_p+w_j=h_2+w_j-w_a$。当 $p<k+j-1$ 时有 $a\le j$，该值至少为 $h_2$。当 $p\ge k+j-1$ 时有 $a\ge j+1$，由 $w_a-w_j\ge h$，得到上界 $-h_2$。[权之间的差](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l108-dataw_add_gap_le) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=141#L136)

[Lean 源码](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=143#L138)

### L145 Data.hasGap_signsY_paramW

在网格间隙引理取 $V$ 原点，偏移和两个节点下标都为零。此处基符号是 $\mathrm{signsY}(0)$、双倍参数是 $\mathrm{paramW}$，故直接得到间隙 $h$。[网格间隙证明](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l121-datahasgap_gridparam) · [Lean 源码 · 实例](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=146#L145)

### L148 Data.hasGap_paramW

互异性与秩奇偶性沿用 L145，它们只涉及参数。若两个基符号在 $\mathrm{signsW}(j)$ 下相反，L138 使一个 $\varsigma$ 至少为 $-w_j+h_2$，另一个至多为 $-w_j-h_2$。于是两个双倍参数相差至少 $4h_2=2h$，恰满足异号间隙条件。[Lean 源码 · 实例](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=149#L148)

### L154 Data.isCuspKernel_paramW

设每个无穷位的参数在给定符号下都有间隙 $h$。尖型核判据在秩 $r$、阶数 $h_2$ 时要求间隙至少 $500r^3+h_2$。数据有 $500r^3\le h_2$，故由 $h=2h_2$ 可应用判据。逐位点型核的乘积因此为阶数 $h_2$ 的尖型核。[尖型核判据](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l84-iscuspkernel_typekernel) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=155#L151)

### L157 主层形式空间有限维

主同余层是开子群。由 L154，所用型核为尖型核。对该开层和尖型核应用固定层空间的有限维性定理，得到 $\mathrm{principalForms}$ 有限维。[Lean 源码 · 实例](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=158#L157)

### L166 Data.isCentralProj_e₀

$e_0$ 是好标签族所对应的张量幂等元之和。各张量幂等元都中心且自伴，不同标签族的乘积为零。展开平方时只有相同标签的平方保留，故 $e_0^2=e_0$。逐项同样得中心性与自伴性。[正交幂等元求和](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l112-iscentralproj_tupleidem "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 应用](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=166#L164)

### L171 Data.reflectionSum_mul_e₀

设 $\chi^{M_\omega}=1$ 且线性形式 $l\ne0$。其有限域标签根满足同一个幂条件，故好元组在该位点的标签多项式没有这个根。局部反射引理给 $\mathrm{reflectionSum}(\chi,l)e_c=0$。在任一好元组的纯张量中，指定因子的乘积为零，故整个张量的乘积为零。将 $e_0$ 写成这些项之和，即得所需消去。 [好标签元组排除的根](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l55-goodtuples) · [局部消去引理](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l77-reflectionsum_mul_labelidem) · [Lean 源码 · 逐项消去](/?file=src%2FNew%2FTrace%2FGoodIdempotent.lean&view=source&end=174#L168)
