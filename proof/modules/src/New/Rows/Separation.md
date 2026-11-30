# 直线比较、平凡提升的高度与良型形式的检测

## 共轭与平坦比较对

### L29 cmSign_star

每个无穷位恰对应 CM 类型中的一个嵌入及其共轭。符号在选定嵌入上为 $1$，在另一嵌入上为 $-1$。复共轭交换两者，故 $\operatorname{cmSign}(\bar\sigma)=-\operatorname{cmSign}(\sigma)$。 [Lean 源码 · 按 CM 类型的两种嵌入取值](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=30#L29)

### L35 isRowType_auxPair

固定 $1\le j\le m$。在嵌入 $\sigma$，第 $q$ 个跳点为 $u=\lfloor t/2\rfloor-\operatorname{cmSign}(\sigma)(\varsigma_q+w_j)$，其中 $0\le q<r$。若 $q+1<k$，则 $\varsigma_q=\lfloor k/2\rfloor-1-q$。将它代入，用 $k\le t$ 得 $|\operatorname{cmSign}(\sigma)u+w_j|\le t$，属于高窗口。其余 $q$ 对应 $i=q+2-k\in[1,m]$，有 $\varsigma_q=h_2-w_i$，所以 $\varsigma_q+w_j=h_2+(j-i)h$。由半间隙和尺度界得 $h_2/2\le |u|\le h_2^2$，属于低窗口。高窗口离零超过 $2h_2^2$，故每个嵌入上绝对值至多 $2h_2^2$ 的跳点数至多 $r+1-k=m$。乘 $k\le r$，得所需低跳点计数界 $rm$。最后，$\sigma$ 与 $\bar\sigma$ 在同一 $q$ 的跳点之和为 $2\lfloor t/2\rfloor\ge0$，故每对至多一个为负。按 $r$ 对计数，两嵌入的负跳点总数至多 $r$。 [低、高跳点窗口及计数条件](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l64-isrowtype) · [行参数的分段公式](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l126-datarowparameter) · [Lean 源码 · 按参数的两段公式估计](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=41#L32)

### L44 Data.eSign

正号的指数 $e_+=m$，负号的指数 $e_-=\lfloor m/2\rfloor$。[Lean 源码 · 指数定义](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=44#L43)

### L47 Data.heckeCount

无符号一项的点为 $7\lfloor m/2\rfloor+\lfloor k/2\rfloor$。由 $m,k$ 均为偶数，它等于 $(7m+k)/2$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=47#L46)

### L51 Data.linePair

固定提升指标 $j$。构造特征标与取值点的三个对。无符号一项取 $\nu=\mu_j^0\upsilon^n$、$z=\mathrm{heckeCount}$，其中 $n=j+\lfloor(t-11m-1)/2\rfloor$，故 $\nu$ 的负权参数为 $w_j(\tau)-n$。符号 $s$ 的一项取 $\nu=\upsilon^{-e_s}\chi^{sj}$、$z=e_s$，负权参数处处为 $e_s$。这些特征标的驯部分在所选位点之外平凡。数据的尺度界给 $1\le z\le t$，且每处负权参数都介于 $z$ 与 $4b$ 之间，所以三个对符合定义。 [Lean 源码 · 三个对及参数界](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=59#L49)

### L63 Data.heckeValueProd

对 L51 的每个 $(\nu,z)$ 取 $\mathrm{lValueProd}((\nu\vartheta^{s})^{-1},z)$，去掉所选位点与扭转位点，再将三项相乘。只有负号一项用 $s=-1$，其余用 $s=+1$。[Lean 源码 · 三项乘积](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=65#L61)

### L73 Data.exists_isFlat

设有限指标集 $n$ 的基数为 $2z$，且 $4\le2z\le t_D$，$\chi$ 为无穷权零且驯部分支撑于所选位点的特征标。取 $\nu=\chi\,\upsilon^{-z}$，其中 $\upsilon=\mathrm{upsilonU1}$ 在每个无穷位的权为 $1$，驯部分平凡。因此 $\nu$ 的无穷权处处为 $-z$，驯部分与 $\chi$ 相同。以 $z$ 为取值点和每处负权参数，得到 $\mathrm{rankTwist}(\nu,n)=\nu\upsilon^z=\chi$。条件 $2z=|n|$ 和给定秩界保证提升秩条件，逐处负权参数为 $z$ 给出平坦条件。余下的权上界由 $z\le t_D$ 和数据尺度保证。 [Lean 源码 · 用权为 1 的特征标修正无穷权](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=78#L71)

## 平凡扭转提供的负高度

### L83 Data.heightLe_norm_trivialLift_sq

**命题。** 对第 $j$ 步的秩一对 $p$，平凡扭转提升 $u_p$ 的平方范数作为常量族，具有高度上界

$$
B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau)).
$$

选一个与 $p$ 提升秩相同且秩扭转为平凡特征的平坦对 $q$。设 $I_q=\mathrm{intAlgPart}_q(1)$，它非零，平凡提升的平方范数也非零。取共同辅助数 $H=I_q/\|u_p\|^2$。在各有限嵌入下，$H\|u_p\|^2=I_q$。整测度引理给 $I_q$ 的局部绝对值至多 $1$，所以局部对数上界均可取零。 [平坦对的构造](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l73-dataexists_isflat) · [整测度在平凡特征标处的取值界](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l40-datatamecharisintegralmeasurenorm_apply_one_le) · [归一化代数部分非零](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l137-datapairintalgpart_ne_zero) · [Lean 源码 · 选平坦对与共同辅助数](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=89#L80)

对任意复域自同构，若它在基虚二次域 $K$ 上为共轭嵌入，则在其输出复合复共轭，便得到固定 $K$ 的自同构，且所有取值的绝对值不变。于是可用同一个固定 $K$ 的自同构计算 $p,q$ 的平凡提升范数。两个对的提升秩相同，范数公式中的公共常数相消。平坦对的权差为零，其误差至多 $4f$，秩一对的误差至少为 $-4f$。因此

$$
\log|\sigma(\|u_q\|^2)|-\log|\sigma(\|u_p\|^2)|
\le 8f-\sum_\tau \operatorname{jetSize}(c_p(\tau)-p.z).
$$

计算 $I_q$ 的归一化，在共轭对数界中加上 $\log(\mathrm{chosenGroupOrder})+8fq.z\log g_{\mathrm{Prod}}$。秩一条件和尺度界给出 $w_0(\tau)\le c_p(\tau)-p.z$。大小比较引理取零附加量，给 $\operatorname{jetSize}(w_0(\tau))$ 不超过相应的减项。又 $\log(\mathrm{chosenGroupOrder})+8f q.z\log g_{\mathrm{Prod}}+8f\le B_0$，所以同一个 $H$ 的所有复共轭下的对数也满足所需高度界。 [同秩平凡提升的对数范数式](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean#l52-datapairlog_norm_map_norm_sq_triviallift) · [固定虚二次域的自同构可用于比较绝对值](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l37-parametersexists_algequiv_norm_eq) · [jet 大小的比较](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l55-datajetsize_le_add) · [Lean 源码 · 归一化与比较 jet 大小](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=95#L87)

[Lean 源码](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=95#L83)

## 扭转核落在同一条直线上

### L107 Data.cosetKernelSum_eq_fNatural

固定选择 $i$，设其剩余矩阵在共同模平方下分解为 $i_1=uw$，其中 $w$ 是用于行固定的矩阵。按填入的正、负指标，将载体与添块的 $W_j$ 重编号为符号分解。特征标满足恒等式

$$
\mathrm{bigChar}(\vartheta,j)\upsilon^m
=\mathrm{twistedChi}(\vartheta,j)\,\mathrm{carrierChar}(j).
$$

又由行列式计数，$\mathrm{DetIndex}$ 的基数给出互补秩交换所需的无穷位权。以 $i$ 所选的短行为上方块应用显式匹配，得到堆叠端的类和与另一端的匹配多项式。对照变量重编号，匹配多项式的负负块给 $\mathrm{linePoly}$ 的负因子，正正块给其中的正子式和短行的成对行列式，合起来正是 $F_i^\natural$ 中的多项式。再用共同载体的类和式及方块求和恒等式，将其周期写成正定端的两重类和。[显式互补秩匹配](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l112-explicit_matching) · [Lean 源码 · 角色相乘与匹配多项式检查](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=125#L101)

正定端有限数据的剩余部分，是对一般线性群求和的迹角色。若 $A$ 固定 $w$，则 $i_1A=uwA=uw$，利用 $\operatorname{tr}(AB)=\operatorname{tr}(BA)$，得这部分数据对 $A$ 的左乘不变。于是用行稳定子换层公式，把原类和改为 $w$ 的行固定层，并把角色压到列数据上。将堆叠多项式按正 Weyl 基展开。每项分成正基多项式和补列系数，后者正是 $\mathrm{linePolyCoords}$。对核作直和分解，将负附加块的常核、平坦块和载体类和认作 $\mathrm{lineMultiplier}$ 的坐标，剩余外层就是该行固定层上的 $\mathrm{cosetKernelSum}$。[行稳定子换层](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l80-stdclasssum_rowstabilizer_eq) · [堆叠多项式按前列坐标展开](/proof/notes?file=src%2FNew%2FFilling%2FFillingData.lean#l26-datastdclasssum_carrierxi_eq_linemultiplier) · [Lean 源码 · 换层与三块核的重新组合](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=148#L126)

平方模比例有三个 $L$ 值分母。两个来自共同载体，按上面的角色恒等式对应正、负符号；第三个来自显式匹配，对应无符号一项。点位、无穷权和驯支撑经代入正是 L51、L63，其余因子与扭转无关。故存在共同 $C$，令 $c_\vartheta$ 的平方模为 $C/\mathrm{heckeValueProd}(j,\vartheta)$，并有 $F_i^\natural=c_\vartheta\,\mathrm{cosetKernelSum}(w,\mathrm{lineMultiplier}_{\vartheta,i})$。[Lean 源码 · 三个 $L$ 值因子的识别](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=155#L149)

[Lean 源码](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=157#L107)

## 用核和乘积检测良型形式

### L163 Data.goodForms_mem_rapidOfLevel

良型形式来自具有尖点核的型空间，所以快速衰减。若 $a$ 为 $\bar\pi_G$ 的倍数，则 $a$ 的主同余层含于已有的选定层，因而仍固定该形式。两项性质给所需快速衰减的层空间。[Lean 源码 · 尖点核和主层包含](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=165#L163)

### L169 Data.mul_fNatural_mem_rapidOfLevel_and_hol

取平凡扭转，以 $u=I,w=i_1$ 应用 L107。这样 $F_i^\natural$ 写成若干正定核的线性组合。将一个核乘良型形式 $F$，在共同模 $\bar\pi_G^2$ 的主层上由核乘积的衰减引理得快速衰减及层不变性，所以 $F F_i^\natural$ 也有这两项性质。另一方面，正 Fock 多项式由相配参数的最高权向量给出全纯型；全空间向量可由最高权向量的紧群作用张成，相关 Weil 作用和字母代入相容。因此整个核和是全纯的，权逐位计算为 $\mathrm{conjHolWeight}-\mathrm{kernelWeight}$。[Lean 源码 · 用平凡扭转恒等式、最高权与型核](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=182#L167)

### L190 Data.tableTheta

对小定号空间的每个模 $\bar\pi_G^2$ 主层双陪集，在其代表上取标准包含 datum。将表项先共轭，再用负 Fock 字母写成多项式。对该核值取共轭，最后对所有类求和，定义 $\theta^\circ(\zeta)$。[Lean 源码 · 表的 theta 函数](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=193#L188)

### L199 Data.eq_zero_of_integral_fNatural_tableTheta

设良型形式 $F$ 对所有 $i,\zeta$ 满足

$$
\int \overline{F F_i^\natural}\,\theta^\circ(\zeta)=0.
$$

用辅助提升的单射性，得到该提升与其伴随在源层空间上的复合单射。源层空间有限维，所以复合满射。于是任意 $F$ 可写成某个目标形式的辅助下降。利用下降的调和多项式和全纯数据的相容性，得到 $\bar F$ 的全纯权 $k=\mathrm{conjHolWeight}$。令 $w=\mathrm{kernelWeight}$，L169 给每个 $F_i^\natural$ 的全纯权 $k-w$。这两权满足隔离所需的优势性、间隙和大小条件。 [辅助提升的单射性](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l147-dataauxlift_injective) · [两种权的间隙与大小界](/proof/notes?file=src%2FNew%2FExchange%2FGridModuli.lean#l78-dataconjholweight_kernelweight_bounds) · [Lean 源码 · 由辅助下降得到复共轭形式的全纯权](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=214#L195)

若 $F\ne0$，给 $\bar F$ 选一个非零近极大点，其模的两倍控制全局模。任一点 $z$ 处的函数模若至少达到该近极大点的函数模，其第一极小值达到载体逼近的阈值。于是可用依赖 $z$ 的 $K=\sum_i c_i F_i^\natural(z\,\cdot)$ 逼近固定的 $K_0$。取 $M_w$ 为权对应的全纯主子式。为应用隔离引理，要证 $\int\overline{\bar F(z u)}K(u)M_w(u)\,du=0$。对应的全局函数由 $F$ 与各 $F_i^\natural$ 的乘积作线性组合，在公共主同余层上均快速衰减。小空间的稳定范围再生公式将无穷位卷积写成有限的全局核周期。对每个类与基多项式，选只在该类上非零的一项表，使其对应指定的 Weyl 基多项式。原假设在取共轭后消去该周期。有限和的各项均可积，故整个卷积为零。 [近极大点的第一极小值界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean#l27-exists_near_max) · [小空间 theta 核的稳定范围再生公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean#l100-reproducing_formula_modkernel) · [Lean 源码 · 近极大点、逼近和稳定范围再生](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=229#L215) · [Lean 源码 · 单类表消去核周期](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=236#L230)

隔离引理遂给 $|K_0(1)|\le(4(5b)^{7\nu}+1)\epsilon$，与载体逼近给出的严格反向界矛盾。因此 $F=0$。[近极大点的隔离](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l62-isolation) · [载体近似中的严格界](/proof/notes?file=src%2FNew%2FRows%2FNaturalFormNear.lean#l65-dataexists_fnatural_approx)

[Lean 源码](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=236#L199)
