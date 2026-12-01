# 列空间的层、末端分支和限制映射

列空间由正定空间 $X_0$ 上满足给定权和有限层条件的代数形式组成。各级空间 $X_j$ 的秩为 $n_j=k+j(t+1)$。最后一级要将 $X_m$ 上的权限制到少一个维度的 $Y_m$，因此需要同时指定群嵌入、权的分支和一个非零缩放因子。 [列空间与各级代数形式（`Data.card_X`）](#l64-datacard_x) · [列空间与各级代数形式（`Data.classAut_columnLevel_eq_bot`）](#l66-dataclassaut_columnlevel_eq_bot) · [列空间与各级代数形式（`Data.Column`）](#l71-datacolumn) · [列空间与各级代数形式（`Data.Stage`）](#l74-datastage) · [列空间与各级代数形式（`Data.branchExp`）](#l78-databranchexp)

末端分支使用的整数矩阵由置换核构造。其 Gram 范数界只依赖较高列的总盒数。 [构造与范数估计](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [高列控制分母的证明](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l168-polyrepexists_smul_weylkernel_mul_eq_topoly)

## 层素数与列层

### L22 Data.π_ne_zero

所选整元满足 $\pi\bar\pi=N$，而 $N$ 为素数，故右侧非零，推出 $\pi\ne0$。 [数学证明 · 构造 $\pi$ 和其共轭乘积](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l182-dataπ_mul_star) · [Lean 源码 · 由共轭乘积的非零性推出](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source#L22)

### L25 Data.piPlaces

记 $\mathcal P_N$ 为非零主理想 $(\pi)$ 的素理想因子组成的有限集。主理想非零由 $\pi\bar\pi=N\ne0$ 保证。 [Lean 源码 · 选出非零主理想的有限素因子集](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=26#L24)

### L28 Data.mem_piPlaces

$\mathcal P_N$ 按定义是非零主理想 $(\pi)$ 的有限素理想因子集。素位点 $w$ 属于此集，等价于 $(\pi)\subseteq w$，也就是 $\pi\in w$。 [Lean 源码 · 将主理想的因子条件改写为元素成员条件](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=28#L24)

### L30 Data.isSplitLevel_piPlaces

若 $w\in\mathcal P_N$，则 $\pi\in w$，故 $N=\pi\bar\pi\in w$。同余 $N\equiv1\bmod N_1d$ 保证 $w$ 的剩余域大小为 $N$，且 $N$ 在 $w$ 的加法赋值为 $1$。若 $\pi,\bar\pi$ 都属于 $w$，则乘积赋值至少为 $2$，矛盾。因此 $w,\bar w$ 不会同时属于 $\mathcal P_N$。反过来，若 $N\in w$，由素理想性质，$\pi$ 或 $\bar\pi$ 在 $w$ 中，等价于 $w\in\mathcal P_N$ 或 $\bar w\in\mathcal P_N$。这验证了分裂层的四个条件。 [层素数的局部赋值](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l26-datav_n_eq_exp_neg_one) · [数学证明 · 导子同余下的剩余域大小](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l158-parametersq_eq_of_modeq_one) · [分裂层的四个条件](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l25-issplitlevel) · [Lean 源码 · 从 $\pi\bar\pi=N$ 验证这些条件](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=32#L30)

### L35 Data.card_piPlaces

对素数 $N$ 和整元 $\pi$，有 $N\equiv1\bmod N_1d$、$\pi\bar\pi=N\cdot1$。已知的位点双射把无穷位点与同时含 $N,\pi$ 的有限位点对应起来。而每个含 $\pi$ 的位点自动含 $N$，所以右侧恰是 $\mathcal P_N$。因此 $|\mathcal P_N|=f$。 [数学证明 · 由完全分裂和共轭对得到位点双射](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l178-parametersnonempty_infiniteplace_equiv_finplace) · [Lean 源码 · 用 $\pi$ 和 $N$ 实例化该双射](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=38#L34)

### L42 Data.columnLevel

第 $j$ 级列层是 $X_j$ 上的选择层与另一个同余子群之交。后者要求矩阵的最后一行模 $\pi$ 等于标准末行 $(0,\ldots,0,1)$。选择层已规定模 $\bar\pi_G$ 的同余条件。 [Lean 源码 · 选择层与末行同余取交](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=43#L40)

### L45 Data.principalLevel_le_columnLevel

列层要求在 $\bar\pi_G$ 的选定位点满足主同余条件，另要求矩阵的末行模 $\pi$ 与单位矩阵末行相同。若整个矩阵模 $\bar\pi_G\pi$ 与单位矩阵相同，则分别降模到 $\bar\pi_G$ 和 $\pi$，即满足两项条件。因此层 $\bar\pi_G\pi$ 的主同余子群包含在列层中。 [Lean 源码 · 将同余条件分别降到两个因子](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=47#L40)

### L49 Data.isLevel_columnLevel

列层包含非零模数 $\bar\pi_G\pi$ 的开主同余子群，因而开。它又包含于标准格稳定子，因为选定位点的层已经在该稳定子内。这两项正是所需的层结构。 [Lean 源码 · 用主同余子群的开性构造列层实例](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=50#L49)

### L64 Data.card_X

$X_j$ 的指标由 $n_j-1$ 个初始指标和一个末指标组成。$n_j\ge k>0$，故相加得到 $|X_j|=(n_j-1)+1=n_j$。 [Lean 源码 · 计算初始指标与单点的并的基数](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source#L64)

### L66 Data.classAut_columnLevel_eq_bot

第零列层包含于选定位点的整层，其矩阵秩为 $n_0=k\le n_m$。已知在这一秩范围内，每个有限点相对于选定位点层的有理稳定子都平凡。更小的列层的稳定子包含在该平凡稳定子中，故也平凡。 [数学证明 · 选定位点层的稳定子平凡](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l67-dataclassaut_eq_bot_of_le_chosenlevel) · [Lean 源码 · 对列层应用较大层的稳定子结论](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=67#L66)

### L71 Data.Column

列空间 $\mathcal C$ 由 $X_0$ 上权为 $(\kappa,0)$、被第零级列层右作用固定的代数形式组成。 [Lean 源码 · 取权表示的固定子空间](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=71#L69)

### L74 Data.Stage

第 $j$ 级空间由 $X_j$ 上权为 $(\kappa,e_j)$ 的光滑代数形式组成，其中 $e_j(\tau)=\operatorname{lastEntry}(j,\tau)$ 是行列式指数。 [Lean 源码 · 各级代数形式的类型](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=74#L73) · [行列式指数](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l85-datalastentry)

## 最后一级的限制与权的分支

### L54 Data.lastIndexEquiv

$Y_m$ 的指标有 $r+mt$ 个。另一方面，$n_m-1=k-1+m(t+1)=r+mt$，这里用 $k+m=r+1$。所以可取 $Y_m$ 的指标到 $X_m$ 除末指标之外的双射。 [Lean 源码 · 对两边的有限基数取双射](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=54#L52)

### L58 Data.branching

令 $c(h)$ 为保留原来高度的列数，$\gamma_\tau(h)=\kappa_\tau(h)-c(h)$ 为高度降低一格的列数。要应用分支矩阵的存在引理，先验证 $c(h)\le\kappa_\tau(h)$。当 $h=k$ 时，$\kappa_\tau(k)=w_1(\tau)-\lfloor(k+t+1)/2\rfloor$。由 $w_1\ge3h_2$ 和 $k+t+1\le h_2$，它至少为 $c(k)=h_2-(t+1)/2$。当 $h>k$ 且 $h\equiv k\bmod(t+1)$ 时，$\kappa_\tau(h)=2h_2-(t+1)=2c(h)$，其中 $t+1$ 为偶数。其余高度 $c(h)=0$。所以确有 $\kappa=\gamma+c$。 [各高度的列数及保留规则](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l77-data%CE%BA "从这组定义或引理的第一条中文小节开始") · [数学证明 · 秩与间隙的比较](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l210-datak_add_t_add_one_le_h₂)

降一格后的列和保留的列相加，给出目标权 $c(h)+\gamma_\tau(h+1)$。当 $h<k$ 时 $c(h)=0$。目标秩是 $n_m-1$，而 $n_m-1-k=m(t+1)-1$ 不被 $t+1$ 整除，所以 $c(n_m-1)=0$，行列式指数在分支时无需加项。这样验证了分支矩阵引理的全部数值前提，选取所得整矩阵 $\mathrm{br}$。 [引用引理 · 整分支矩阵的存在性及相容关系](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Lean 源码 · 代入保留列、降高列及末行列式指数](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=62#L56)

### L78 Data.branchExp

分支时降一格的每列都给标量末块贡献一次幂。将这些列数与原权的行列式指数相加，得到位点 $\tau$ 的指数
$\operatorname{branchExp}(\tau)=e_m(\tau)+\sum_{1\le h<n_m}(\kappa_\tau(h)-c(h))$。 [Lean 源码 · 对降高权取首行长度并加行列式指数](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=79#L76)

### L83 Data.le_branchExp

分支指数为 $\sum_{1\le h<n_m}\gamma_\tau(h)+e_m(\tau)$，其中 $e_m(\tau)=\lfloor n_{m-1}/2\rfloor-w_m(\tau)$。因为 $k>1$，高度一不属于保留高度，故 $\gamma_\tau(1)=\kappa_\tau(1)$，其余 $\gamma_\tau(h)$ 都非负。又 $w_m(\tau)\le2b$，所以分支指数至少为 $\kappa_\tau(1)-2b$。 [数学证明 · 整数权的 $2b$ 上界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l40-dataw_le_two_mul_b) · [Lean 源码 · 将高度一的列数和行列式指数分开估计](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=84#L76)

### L88 Data.borderU

用 $\mathrm{lastIndexEquiv}$ 将 $Y_m$ 的指标识别为 $X_m$ 的初始指标。有限 adelic 酉群的边界嵌入将 $g$ 送到 $\operatorname{diag}(g,1)$。末分量恒等，所以保持直和的 Hermitian 型。 [Lean 源码 · 块对角同态](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=88#L86)

[Lean 源码](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=90#L88)

### L93 Data.restrictToY

用所选的指标双射，把 $Y_m$ 的点 $g$ 嵌入 $X_m$ 的末端块矩阵 $\operatorname{diag}(g,1)$。将 $X_m$ 上的形式 $\phi$ 限制到这些点，再作用分支矩阵 $\mathrm{br}$，并乘固定标量

$$
s_\pi=\prod_\tau\Phi_\tau(\bar\pi)^{-\operatorname{branchExp}(\tau)}.
$$

这是一个线性映射。限制后的形式仍具有开右稳定子，因为块嵌入连续，取原稳定子的逆像即可。对左侧有理点的变换，分支矩阵的交织公式将原 $X_m$ 权变为 $Y_m$ 权；末块标量是 $1$，因此额外的标量因子等于 $1$。故所得确是 $Y_m$ 上相应权的代数形式。 [Lean 源码 · 块嵌入、缩放以及光滑性和权的验证](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=101#L86)
