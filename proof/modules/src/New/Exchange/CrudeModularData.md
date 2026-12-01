# 定型 theta 链的数据与剩余环上的整性

### L28 Data.isLiftWeight_kappa

第 $j$ 级的秩是 $n_j=k+j(t+1)$。图形列只在高度一、$k$ 及 $k$ 模 $t+1$ 的较高位置出现，故相邻 $n_j,n_{j+1}$ 之间没有列。在起始级，高度 $k$ 的列数为 $w_1-\lfloor n_1/2\rfloor$，与该边的基指数 $\lfloor n_1/2\rfloor-w_1$ 相加恰为零。其后高度 $n_j$ 的列数为 $h-(t+1)$。因为 $w_{j+1}-w_j=h$ 且 $n_{j+1}-n_{j-1}=2(t+1)$，加到基指数后得到 $\lfloor n_{j-1}/2\rfloor-w_j$，恰为 $e_j$。这验证相邻秩的提升权条件。[Lean 源码 · 检查列高和指数](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=31#L25)

### L35 Data.homX

对相邻的 $X_j,X_{j+1}$，各取标准正定 Hermitian 空间，再取两者间线性映射组成的 Hermitian 空间，作为该步 Weil 模型的空间。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=35#L33)

### L40 Data.liftKernel

使用 L28 的提升权、列空间的层和第 $j+1$ 级经驯特征标扭转的链特征标。按源秩与目标秩作两次秩扭转，所得权分别匹配核的两侧指数。以 $\bar\pi_G\,\mathrm{per}$ 为 jet 尺度，构造第 $j+1$ 次 theta 提升的核。 [Lean 源码 · 权实例及尺度](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=44#L37)

### L48 Data.Translations

平移族给每一级指定一个有限阿代尔矩阵。矩阵的行用 $X_{j+1}$ 编号，列用 $X_j$ 编号。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=48#L46)

### L52 Data.translateDatum

取对应 Hom 空间的归一化整真空，再施加有限 Heisenberg 平移 $x_j$。所得向量是该步链的数据。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=53#L50)

### L57 Data.chainComb

对每个平移族 $x$，其数据 $\Phi(x)$ 给出长度 $j$ 的提升链。用有限支撑的系数 $\Psi(x)$ 对这些线性映射取和，得到提升链的线性组合。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=58#L55)

### L62 Data.Bμ

将列形式包含到起始空间，然后用 L57 对平移真空的全长链求加权和，最后限制到 $Y_m$ 的代数形式。这个复合映射是带指定系数的 $B_\mu$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=62#L60)

### L66 span_piGBar

由 $\pi_G\bar\pi_G=g_0g_1$，$\bar\pi_G$ 的有限支撑只能在 $g_0g_1$ 上。所选位点恰是该元素约化为零的位点。由该分解和所选素数的局部重数条件，它在每个所选位点的赋值为一，其他位点为零。所以主理想 $(\bar\pi_G)$ 正是所选素理想各取一次的乘积。[Lean 源码 · 按约化和局部赋值比较理想](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=70#L64)

### L73 Data.inducedPlace

将代表无穷位 $\sigma$ 的嵌入与选定的 $p$ 进嵌入复合，取所诱导的 $E$ 上方素位点。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=73#L72)

### L77 Data.IsMarked

标记族 $\Lambda$ 与其共轭不交。每个标记位点必须由某个顶部无穷位诱导。若有标记，则 $p$ 必须满足已服务素数的条件，并且整个数据要求 $p$ 是指定范围内的非分裂素数。[Lean 源码 · 结构](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=81#L75)

### L85 Data.IsFullMark

在 L77 的条件之外，要求每个顶部无穷位诱导的素位点或其共轭至少有一个被标记。[Lean 源码 · 结构](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=86#L83)

### L90 Data.integralColumns

把给定嵌入下的整形式模拉回列空间。这样得到的列形式在每个群点的值都具有不超过一的 Weyl gauge。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=91#L88)

### L95 Data.evenPlaces

从所有无穷位中筛出其 $p$ 进诱导位点属于 $\Lambda$ 的那些位点。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=95#L93)

### L98 Data.markExponent

数出诱导固定位点 $l$ 的顶部无穷位数，再乘数据中给定的 $a$，定义该位点的指数。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=98#L97)

### L102 Data.lowColumns

在位点 $\tau$，对所有小于 $n_{j+1}$ 的高度求列数之和，去掉高度一的项。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=102#L100)

### L106 Data.lowBoxes

对 L102 计入的列再以各自高度加权，即数出这些列的总盒数。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=106#L104)

### L111 Modulus.card_resRing_le

若正整数 $k$ 在模数理想中，则 $(k)$ 包含于该理想，故其绝对范数被模数理想的范数整除。后者是剩余环的阶，前者为 $k^{[E:\mathbb Q]}$。用全虚域的 $[E:\mathbb Q]=2f$，得到所需不等式。[Lean 源码 · 理想整除及主理想范数](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=113#L111)

### L121 Parameters.smul_vacuumDatum_mem_standardData

假设 $qN$ 在模数理想中，$\Psi$ 的值在 $q$ 之外整，且 $l\nmid q$。对 $\Psi$ 用有限 Fourier 展开，将剩余环上的每个加法字符识别为整真空的一个有限 Heisenberg 平移，允许一个单位根因子。已有展开定理给出清分母因子 $\mathrm N((N))^{nn'}=N^{2f nn'}$，且在 $q$ 之外，每个平移参数乘 $N$ 后的坐标整。

由于 $l\nmid q$，在 $l$ 上的嵌入下，清分母后的每个系数整，且相应平移符合 $\operatorname{standardData}(N)$ 的定义。把各项相加，得到乘上 $N^{2f nn'}$ 的缩放真空 datum 属于该模。[有限 Fourier 展开的清分母公式](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l19-isadmissiblecomb_name) · [Lean 源码 · 将各平移放进标准数据模](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=128#L118)

### L133 Parameters.isAdmissibleComb_vacuumDatum

假设每个 $\Psi(x)$ 的任意复共轭的模至多 $M$。再次用有限 Fourier 展开。每个 Fourier 核值的共轭仍是单位根，且归一化分母正好是 Fourier 指标的总数。因此展开后系数绝对值之和至多 $\sum_x|\sigma(\Psi(x))|$，再用点数乘 $M$ 控制。每个加法字符写成相应真空平移，在矩阵坐标下点数为 $|\mathcal O_E/\mathfrak m|^{nn'}$。这给出所求带共轭大小界的有限组合。[Lean 源码 · 应用展开并计算总系数界](/?file=src%2FNew%2FExchange%2FCrudeModularData.lean&view=source&end=139#L130)
