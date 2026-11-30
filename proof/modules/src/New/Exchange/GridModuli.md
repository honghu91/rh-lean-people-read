# 辅助提升的权间隙与网格模数

这里先核对一维源的匹配和有限位 Hecke 根，再计算拆开的两部分无穷位权，并整理网格使用的层模数。

### L14 LValueData.fitsParams_auxPair

设目标秩为 $N>1$，在一个无穷位写导数阶为 $d$。源为参数零的正定线，目标形状为长度 $d$ 的单行，行列式扭转为零。目标降序 Harish–Chandra 参数为 $2d+N-1$ 及 $N-1-2i$，$1\le i<N$。两侧都是全正符号，所需间隙条件来自参数的互异性和奇偶性。

在 Fock 匹配中，目标侧的中心化参数比原参数多 $1$，源侧的唯一中心化参数为 $-2d-N$。所以目标首项的中心化值 $2d+N$ 与源项互为负数，且匹配符号为正，满足 $2d+N>N-1$。其余目标中心化项 $N-2i$ 的绝对值严格小于秩差 $N-1$，可作为未匹配项。源只有一项，同号降序编号为零。正列只有高度 $1$，负列全空，两类列高条件都成立。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=18#L14)

### L24 AuxPair.heckePolyOnForms_testValue_eq_zero

设 $w$ 分裂，且 $w,\bar w$ 都在辅助层的支撑以外。设 $y$ 满足源、目标提升的球形 Hecke 特征值关系，记秩差为 $t=\operatorname{rank}(V)-\operatorname{rank}(W)>0$，$\nu$ 为源字符在 $w$ 的 Frobenius 值。目标 Hecke 多项式的标量含有因子 $\prod_{i=0}^{t-1}(1-q_w^i\nu X)$。取 $X=(q_w^{t-1}\nu)^{-1}$，末因子为零。作用于球形向量 $y$ 的算子等于该标量乘 $y$，于是得到零。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=28#L20)

### L33 Data.nStar

以 $f$ 记无穷位数、$t=5r$ 记辅助秩增量。定义参数 $N_*=2ft^3$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=33#L32)

### L35 Data.nStar_bounds

应用数据的对数量级比较，将 $2r$ 的上尺度与 $b$ 的下尺度比较，得到 $2r\le b$。同样将 $300(2ft^3)+t$ 的上尺度与 $h_2=r^8$ 的下尺度比较，得到 $300N_*+t\le h_2$。由于 $f,r$ 为正，$N_*>0$。[由对数上下界比较原数值](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l125-datanat_le_of_haslogbound) · [Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=36#L35)

### L42 Data.orderW

设 $a(c)$ 是辅助对在符号组内的降序编号。将正行的顺序取为 $-1-a(c)$，负行取为 $a(c)$。正行的顺序值全为负，因而排在负行之前。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=43#L40)

### L47 Data.conjHolWeight

在无穷位 $\tau$，用 $W_j$ 的符号和双倍参数 $-\mathrm{paramW}(\tau)$ 构造 Harish–Chandra 参数，取其最低 $K$ 型 $\Lambda=\lambda+\rho-2\rho_c$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=47#L45)

### L51 Data.kernelWeight

小空间 $V^\circ$ 的核权采用辅助对的负列数据，正列数取零。行号仍用 $\mathrm{ord}$，共同平移为 $j-\lfloor m/2\rfloor$。将这些数据交给阶梯子式的权公式即得核的权。[阶梯子式的权公式](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l183-staircaseweight) · [Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=52#L49)

### L59 Data.rank_bounds_card_bigIndex

数据尺度给出 $100m+9<k$，且定义有 $k+m=r+1$、$t=5r$。由 $n_m=k+m(t+1)=r+1+mt$ 及 $m\ge1$ 得 $6r\le n_m$。行指标有 $r$ 个。填充指标有 $j+2m+(m-j)=3m$ 个，平坦指标另有 $6m+1$ 个，故 $\#\mathrm{BigIndex}(j)=r+9m+1$。[行指标的基数](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l274-datacard_rowindex) · [Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=61#L59)

### L63 Data.two_mul_card_detIndex_add_le

列索引的计数等式把 $\#\mathrm{DetIndex}(j,\tau)+\mathrm{bigCharExp}(j)$ 化为 $w_j(\tau)$。由 $w_j(\tau)\le2b$，以及 $m\le r$、$2r\le b$，得到 $2(w_j(\tau)+m)\le5b$。[列索引计数](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l136-datacard_detindex_add_bigcharexp) · [整数权的上界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l40-dataw_le_two_mul_b) · [Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=65#L63)

### L70 Data.conjHolWeight_eq_add_kernelWeight

辅助参数匹配的联合调和定理将 $\Lambda$ 写成使用正、负两套列数的阶梯权。对正行，阶梯项只使用正列数。对负行，它只使用负列数并多出一个等于目标秩的真空项。将目标秩 $r+t$ 拆成 $\#\mathrm{BigIndex}+\#\mathrm{SmallIndex}$，并将公共平移拆成 $w_j-\mathrm{bigCharExp}$ 与 $j-\lfloor m/2\rfloor$。正列高度不超过正向维数，负列高度不超过负向维数，因此缩短对应的求和上限到各自的秩不会删去非零项。逐符号比较阶梯公式，得到 $\Lambda$ 等于大空间的正列权加小空间的负列核权。[联合调和参数给出的最低型](/proof/notes?file=src%2FNew%2FForms%2FAuxiliaryPair.lean#l120-auxpairfitsparamsexists_isjointharmonic) · [Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=76#L67)

### L78 Data.conjHolWeight_kernelWeight_bounds

设 $\Lambda$ 为共轭最低型、$k$ 为 L51 的核权。行参数逐项绝对值至多为 $2w_{m+1}(\tau)$。最低型的通用界给出

$$
|\Lambda(c)|\le 2w_{m+1}(\tau)+r\le 4b+r\le5b.
$$

对同号两行，阶梯权中求和的范围随 $\mathrm{ord}$ 增大而缩短。正行使用减号且 L42 的顺序反转，负行使用加号且顺序保持。这两种情形都使权沿 L42 的顺序弱降，得到 $\Lambda$ 与 $k$ 的 $K$ 支配性。[Lean 源码 · 范数界与支配性](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=85#L78)

若有负行，令 $s=m-j>0$ 为负向维数。每个负行编号小于 $s$，其负列求和都包含高度 $s$ 的列数。设 $p=\mathrm{posRank}(j)$。辅助对的高度 $s$ 负列数是 $\bigl(\min(\varsigma_{p-1},-w_j-\lfloor t/2\rfloor)-\varsigma_p-1\bigr)^+$。参数间隙给出 $\varsigma_{p-1}+w_j\ge h_2$ 和 $\varsigma_p+w_j\le-h_2$，所以该列数至少为 $h_2-\lfloor t/2\rfloor-1\ge300N_*$。核权中，负行与正行的差至少含这一项。$\Lambda$ 又在负行一侧增加非负的真空秩项，在正行一侧减去非负的正列和，故也满足同一间隙。没有负行时，间隙条件无须检验。[行参数与切点的间隙](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l138-datavarsigma_add_w_gap) · [Lean 源码 · 间隙估计](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=87#L86)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=87#L78)

### L91 Data.isPosFirstOrder_orderW

辅助对的 $\mathrm{ord}$ 在正组等于基编号，在负组等于基编号的逆序，所以 L42 在每个符号组内单射。正组的顺序值为负，负组的值非负，故两组之间也不会相等，并且所有正行先于负行。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=92#L91)

### L94 Data.paramW_lt_of_orderW_lt

在同一个符号组内，L42 的顺序值严格递增恰使原基编号严格递减。$\mathrm{paramW}$ 是按原基编号严格下降的行参数的两倍，所以新的顺序值递增时，其参数值严格递增。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=95#L94)

### L97 Data.instFactNeRingOfIntegersEHPowGbOfNat

$\bar\pi_G$ 与其共轭的乘积为非零整数 $g_0g_1$，所以 $\bar\pi_G$ 非零。在整环中任意自然数次幂仍非零，得到所需实例。[Lean 源码 · 实例](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source#L97)

### L102 Data.places_modulus_eq_union

模数是所选位点理想的乘积的 $c$ 次幂，再乘扭转位点的理想乘积。$c>0$ 时取幂保持支撑，理想相乘时支撑取并。展开所选位点的索引族，得到 $\{w:\mathrm{IsChosen}(w)\}\cup Q$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=103#L99)

### L105 Data.isTameFor_of_hasWeight

设字符 $\nu$ 的无穷位权为 $\gamma$，有限驯分量为 $\psi\vartheta$，且基础分量 $\psi$ 恰在所选位点非平凡。模数位点非空。由 L102，模数之外既无所选位点，也无扭转支撑 $Q$，因此两种驯分量都平凡。模数内把分量按 $\mathrm{charOfTamePart}$ 合并，恰是给定的剩余环字符，满足 $\mathrm{IsTameFor}$ 各项条件。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=108#L105)

### L113 Data.isTameFor_twistedChi

对 $1\le j\le m$，$\chi^j\vartheta$ 的权为零。所选位点上的基础驯因子是 $\omega_w^j$，非平凡性由选定的字符阶数和 $j$ 的范围保证。其他位点的基础因子为 $1$。将这一条件代入 L105，可得该字符在 $\mathfrak m(\vartheta,c)$ 上的驯性和剩余环字符公式。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=115#L110)

### L117 Data.instNeZeroNatB₁

数据的尺度比较给出 $1\le b_1$。自然数的这个下界即为 $b_1$ 的非零性。[Lean 源码 · 实例](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source#L117)

### L120 Data.gridLevelGen

选定位点乘积理想的生成元是 $\bar\pi_G$。网格主层的生成元取其 $b_1$ 次幂。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=120#L119)

### L124 Data.gridModulus

网格模数为 $M^{b_1}Q$，其中 $M$ 是所选位点的理想乘积，$Q$ 是扭转位点的理想乘积。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=124#L122)

### L128 Data.gridModulus_one_ideal

平凡扭转的 $Q$ 为单位理想，网格模数的理想变为 $M^{b_1}=(\bar\pi_G)^{b_1}=(\bar\pi_G^{b_1})$，这正是 L120 生成的主理想。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=129#L126)

### L133 Data.triangleModulus

当 $z$ 为假时，用指数 $1$ 并保留扭转，模数为 $MQ$。当 $z$ 为真时，用指数 $b_1$ 与平凡扭转，模数为 $M^{b_1}$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=133#L131)

### L137 Data.reduceToTriangle

从模 $M^{b_1}Q$ 约化到 L133 的模数。若 $z$ 为假，$b_1\ge1$ 给出 $M^{b_1}Q\subseteq MQ$。若 $z$ 为真，$Q\subseteq\mathcal O_E$ 给出 $M^{b_1}Q\subseteq M^{b_1}$。在两种情形下均沿理想包含构造商环约化。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source&end=140#L135)

### L142 Data.piGBar_dvd_gridLevelGen

因 $b_1\ge1$，有 $\bar\pi_G^{b_1}=\bar\pi_G\bar\pi_G^{b_1-1}$，故 $\bar\pi_G$ 整除网格层生成元。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridModuli.lean&view=source#L142)
