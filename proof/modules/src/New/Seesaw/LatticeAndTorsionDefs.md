# 分次格基与远离模数的整性

### L16 gradedLatticeBasis

设 $s$ 是串长，$e$ 为非串部分的最后一个基向量。若 $s$ 偶，非串部分保持，前半串乘 $ua^{-1}$、后半串乘 $u\bar a$。若 $s$ 奇，串坐标统一乘 $u$，并把 $e$ 换成 $\bar\pi^{-1}e+u(\pi\bar\pi)^{-1}z$，其中 $z$ 是串的唯一中央坐标。最后把矩阵移到空间给定的基编号。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=19#L13)

### L25 Grading.SpansLattice

要求空间的实际有限框架等于分次格基右乘某个整可逆矩阵。整换基与其逆保持整格，所以该式保证两套框架张成相同的有限阿代尔整格。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=26#L23)

### L30 integralAway

若对每个与 $n$ 互素的素数 $\ell$ 和每个系数同态 $\sigma:\mathbb C\to\mathbb C_\ell$ 都有 $\|\sigma z\|_\ell\le1$，就称 $z$ 在远离 $n$ 处整。$0,1$ 满足此条件。加法由超度量三角不等式保持，乘法由范数乘法性保持，取负保范数，故这些数确实组成子环。[Lean 源码 · 定义与封闭性](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=31#L28)

### L35 IsAdmissibleCoeffs

有限支撑系数族 $r$ 的非零项必须落在集合 $A$ 内。每个系数乘公共因子 $d$ 后，都要在远离 $n$ 处整。若命题 $p$ 成立，还要求每个复数自同构作用后的系数绝对值之和至多为 $B$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=38#L33)

### L46 weightedTranslations

给定每坐标权 $d_i$。在每个不除 $q$ 的有限位 $w$，要求 $d_i x_i$ 的局部分量赋值至多为 $1$。局部整环对加法和取负封闭，且乘固定权是加法映射，故这些条件的交定义加法子群。[Lean 源码 · 定义与封闭性](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=48#L44)

### L52 translations

将 L46 所有坐标的权都取为同一个 $d$，得到以 $q$ 为允许分母处、以 $d$ 加权的平移子群。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=52#L50)

### L58 IsSplitSquarefree

要求有限 idèle $\pi$ 与其共轭相乘为 $N$。在选定位点集 $P$ 上，$\pi$ 的局部阶为 $1$，即乘法赋值 $\exp(-1)$。其余位点是单位。同时要求 $P$ 与其共轭集不相交。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean&view=source&end=59#L56)
