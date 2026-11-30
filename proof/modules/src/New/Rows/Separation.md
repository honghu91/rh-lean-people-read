# 直线比较、平凡提升的高度与良型形式的检测

## 共轭与平坦比较对

### L29 cmSign_star

每个无穷位恰对应 CM 类型中的一个嵌入及其共轭。符号在选定嵌入上为 $1$，在另一嵌入上为 $-1$。复共轭交换两者，故 $\operatorname{cmSign}(\bar\sigma)=-\operatorname{cmSign}(\sigma)$。 [Lean 源码 · 按 CM 类型的两种嵌入取值](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=30#L29)

### L35 isRowType_auxPair

固定 $1\le j\le m$。在嵌入 $\sigma$，第 $q$ 个跳点记为 $u=\lfloor t/2\rfloor-\operatorname{cmSign}(\sigma)(\varsigma_q+w_j)$。若 $q+1<k$，则 $\varsigma_q=\lfloor k/2\rfloor-1-q$，从而 $|\operatorname{cmSign}(\sigma)u+w_j|\le t$，属于高窗口。其他 $q$ 对应 $i=q+2-k\in[1,m]$，此时 $\varsigma_q=h_2-w_i$，$\varsigma_q+w_j=h_2+(j-i)h$。由半间隙和尺度，得 $h_2/2\le |u|\le h_2^2$，属于低窗口。高窗口离零的距离超过 $2h_2^2$，所以每个嵌入的低跳点至多 $m$ 个；乘 $k\le r$ 给计数界。最后，$\sigma$ 与 $\bar\sigma$ 在同一 $q$ 的两个跳点相加为 $2\lfloor t/2\rfloor\ge0$，故至多一个为负。逐个 $q$ 计数即得两个嵌入的负跳点总数至多 $r$。[跳点窗口的条件](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l64-isrowtype) · [Lean 源码 · 按参数的两段公式估计](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=41#L32)

### L44 Data.eSign

正号的指数 $e_+=m$，负号的指数 $e_-=\lfloor m/2\rfloor$。[Lean 源码 · 指数定义](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=44#L43)

### L47 Data.heckeCount

无符号一项的点为 $7\lfloor m/2\rfloor+\lfloor k/2\rfloor$。由 $m,k$ 均为偶数，它等于 $(7m+k)/2$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=47#L46)

### L51 Data.linePair

构造三个角色与取值点组成的对。无符号一项取 $\nu=\mu_j^0\upsilon^n$、$z=\mathrm{heckeCount}$，其中 $n=j+\lfloor(t-11m-1)/2\rfloor$，故 $\nu$ 的负权参数为 $w_j(\tau)-n$。符号 $s$ 的一项取 $\nu=\upsilon^{-e_s}\chi^{sj}$、$z=e_s$，负权参数处处为 $e_s$。这些角色都在所选位点之外驯平凡，尺度条件使 $1\le z\le t$ 且 $z$ 不超过逐位负权参数。[Lean 源码 · 三个对及参数界](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=59#L49)

### L63 Data.heckeValueProd

对 L51 的每个 $(\nu,z)$ 取 $\mathrm{lValueProd}((\nu\vartheta^{s})^{-1},z)$，去掉所选位点与扭转位点，再将三项相乘。只有负号一项用 $s=-1$，其余用 $s=+1$。[Lean 源码 · 三项乘积](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=65#L61)

### L73 Data.exists_isFlat

设 $n$ 的基数为 $2z$ 且 $4\le2z\le t_D$，$\chi$ 为无穷权为零的 tame 特征标。取 $\nu=\chi\,\upsilon^{-z}$，其中 $\upsilon=\mathrm{upsilonU1}$ 的无穷权在每个无穷位均为 $1$。于是 $\nu$ 的无穷权处处为 $-z$。$\upsilon$ 的 tame 部分平凡，故 $\nu$ 的 tame 部分仍为 $\chi$ 的 tame 部分。取点 $z$、每处权参数均为 $z$，得 $\mathrm{rankTwist}(\nu,n)=\nu\upsilon^z=\chi$。由 $2z=|n|$ 和秩范围，满足提升秩条件；逐处权参数为 $z$ 就是平坦条件。其余高度界由 $z\le t_D$ 及数据的尺度成立。 [Lean 源码 · 用权为 1 的特征标修正无穷权](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=78#L71)

## 平凡扭转提供的负高度

### L83 Data.heightLe_norm_trivialLift_sq

**命题。** 对第 $j$ 步的秩一对 $p$，平凡扭转提升 $u_p$ 的平方范数作为常量族，具有高度上界

$$
B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau)).
$$

选一个与 $p$ 提升秩相同的平坦对 $q$。设 $I_q=\mathrm{intAlgPart}_q(1)$，取非零辅助数 $H=I_q/\|u_p\|^2$。在各有限位点，$H\|u_p\|^2=I_q$；整测度引理给出 $I_q$ 的绝对值至多为 $1$，所以局部对数上界可取零。 [Lean 源码 · 选平坦对与共同辅助数](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=89#L80) · [引用引理 · 整测度在平凡特征标处的取值](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l40-datatamecharisintegralmeasurenorm_apply_one_le)

对任意复自同构，若它不固定基虚二次域 $K$，与复共轭复合后便固定 $K$，所有取值的绝对值不变。故可对 $p,q$ 使用同一个固定 $K$ 的自同构下的平凡提升范数公式。两个对秩相同，所以该公式中的共同主常数相消。平坦对的权差为零，其误差至多为 $4f$；秩一对的误差至少为 $-4f$。因此有

$$
\log|\sigma(\|u_q\|^2)|-\log|\sigma(\|u_p\|^2)|
\le 8f-\sum_\tau \operatorname{jetSize}(c_p(\tau)-p.z).
$$

计算 $I_q$ 的归一化，产生 $\log(\mathrm{chosenGroupOrder})+8fq.z\log g_{\mathrm{Prod}}$。秩一条件和尺度比较给出 $w_0(\tau)\le c_p(\tau)-p.z$，故由 jet 大小的单调界可将每个减项换成 $\operatorname{jetSize}(w_0(\tau))$。正的三项和 $\log(\mathrm{chosenGroupOrder})+8f q.z\log g_{\mathrm{Prod}}+8f$ 至多为 $B_0$。于是同一个 $H$ 的全部复共轭也满足命题所需的高度界。 [引用引理 · 同秩平凡提升的对数范数](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean#l52-datapairlog_norm_map_norm_sq_triviallift) · [引用引理 · 固定 $K$ 的绝对值比较](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l37-parametersexists_algequiv_norm_eq) · [Lean 源码 · 归一化与比较 jet 大小](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=95#L87)

[Lean 源码](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=95#L83)

## 扭转核落在同一条直线上

### L107 Data.cosetKernelSum_eq_fNatural

固定一项 $i$，设它用于迹角色的矩阵分解为 $i_1=uw$，其中 $w$ 是剩余行固定矩阵。按填入的正、负指标，将载体与添块的 $W_j$ 重编号为明确的符号分解。角色有恒等式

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

先用辅助提升的单射性及有限维性，说明该提升与其伴随的复合在源层空间满射。因此任意 $F$ 可经辅助下降取得。下降的调和多项式与已知全纯数据相容，给 $\bar F$ 的权 $k=\mathrm{conjHolWeight}$；令 $w=\mathrm{kernelWeight}$，L169 给各 $F_i^\natural$ 权 $k-w$。两权满足全纯隔离所需的优势性、间隙和大小条件。[Lean 源码 · 由辅助提升得到共轭形式的全纯型](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=214#L195) · [两权的间隙及界](/proof/notes?file=src%2FNew%2FExchange%2FGridModuli.lean#l78-dataconjholweight_kernelweight_bounds)

若 $F\ne0$，在 $\bar F$ 选近极大点，得到全局模的两倍上界。每个模至少达此处的点 $z$ 都避开尖点，第一极小值达到载体逼近的阈值。于是可选依赖 $z$ 的 $K=\sum_i c_i F_i^\natural(z\,\cdot)$ 近似固定 $K_0$。为应用隔离引理，要证 $\int\overline{\bar F(z u)}K(u)M_w(u)\,du=0$。这里被积的全局部分是良型形式乘这些 $F_i^\natural$ 的线性组合，均为主层上的快速衰减形式。用小空间的稳定范围再生公式，把实卷积写成有限的全局核周期。对于每个类、每个基多项式，选仅在此类有一项的表，以该项读出指定 Weyl 基多项式。原假设取共轭就消去该周期。所有可积项的有限和也为零。[Lean 源码 · 近极大点、逼近和稳定范围再生](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=229#L215) · [Lean 源码 · 单类表消去核周期](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=236#L230)

隔离引理遂给 $|K_0(1)|\le(4(5b)^{7\nu}+1)\epsilon$，与载体逼近给出的严格反向界矛盾。因此 $F=0$。[近极大点的隔离](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l62-isolation) · [载体近似中的严格界](/proof/notes?file=src%2FNew%2FRows%2FNaturalFormNear.lean#l65-dataexists_fnatural_approx)

[Lean 源码](/?file=src%2FNew%2FRows%2FSeparation.lean&view=source&end=236#L199)
