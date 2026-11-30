# 行列振子作用、权重与联合调和条件

变量由行 $r\in R$、列 $c\in C$ 编号，行、列的签名分别为 $\varepsilon,\varepsilon'$。对每个变量，正签名时 $(A,B)=(X,\partial_X)$，负签名时 $(A,B)=(-\partial_X,X)$。 [数学证明 · 这些升降算子如何出现在振子表示的导数中](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l23-hasderivat_realweil)

### L15 canonical_commutation

不同指标上的乘变量和偏导交换。对同一个变量，乘积法则给出 $\partial_X(XP)-X\partial_XP=P$。正签名直接产生 $[B,A]=I$。负签名时 $[X,-\partial_X]$ 同样等于 $I$。因而

$$
[A_a,A_b]=[B_a,B_b]=0,\qquad [B_a,A_b]=\delta_{ab}I .
$$

[Lean 源码 · 分变量和符号核对正则交换关系](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=18#L14)

### L21 pairSign

给定整体符号 $\sigma=\pm1$，位置 $(r,c)$ 的变量符号取 $\sigma\varepsilon_r\varepsilon'_c$。 [Lean 源码 · 以三项符号的乘积定义变量签名](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=21#L20)

### L25 FockDualPair

双对偶的数据包括整体符号 $\sigma$、行列整数参数 $\gamma,\gamma'$，以及行列对到实际变量指标的双射。 [Lean 源码 · 定义签名、扭转和变量指标的双对偶数据](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=25#L23)

### L29 FockDualPair.std

标准构造取 $\sigma=1$、变量指标本身为 $R\times C$，行参数为 $\gamma$，列参数为 $\gamma'+|R|$。列侧移位来自将列作用中的升降算子交换次序。 [数学证明 · 列参数为何增加行数](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l141-oscillatorpair_dettwist) · [Lean 源码 · 定义标准双对偶数据](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=29#L27)

### L37 FockDualPair.swap

交换行与列指标，交换 $\gamma,\gamma'$，并将整体符号变为 $-\sigma$。变量集合不变，变量命名先把新的行列对翻转再用旧双射。 [Lean 源码 · 定义行列交换及签名翻转](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=37#L35)

### L40 FockDualPair.swap_swap

交换参数、翻转指标对、取符号的负值，三者各应用两次都恢复原数据。故双对偶的交换是对合。 [Lean 源码 · 核对两次交换恢复每个字段](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=40#L39)

### L43 FockDualPair.varSign

在行列对坐标下，变量符号就是 L21 的乘积 $\sigma\varepsilon_r\varepsilon'_c$。 [Lean 源码 · 读取双对偶数据所给的行列签名](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=43#L42)

### L47 FockDualPair.η

对实际变量编号 $i$，先用变量双射的逆得到 $(r,c)$，再取 L43 的符号。这给出 Fock 多项式空间使用的签名函数。 [Lean 源码 · 将行列签名沿变量双射传到实际指标](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=47#L45)

### L51 FockDualPair.vacuumWeight

行符号为 $s$ 时，真空权重定义为 $\gamma$ 减去该行负变量的个数。原因是对常数多项式 $1$，每个正变量上的 $A B=X\partial_X$ 贡献零，每个负变量上的 $A B=-\partial_X X$ 贡献 $-1$，再加行角色的常数 $\gamma$。 [Lean 源码 · 计算签名行的真空权重](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=51#L49)

### L55 FockDualPair.relWeight

若 $\Lambda_r$ 是 Harish-Chandra 参数 $l$ 的最低 $K$ 型在第 $r$ 行的权重，相对权重为 $\Lambda_r-\operatorname{vacuumWeight}(\varepsilon_r)$。 [Lean 源码 · 从最低紧型权重扣除真空基准](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=55#L53)

### L58 FockDualPair.centredParam

定义中心化整数参数 $\xi_r=l_r-2\gamma+|C|$。若 $l=2\lambda$，这个数等于 $2(\lambda_r-\gamma+|C|/2)$。 [Lean 源码 · 定义包含行列秩和扭转的中心参数](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=58#L57)

### L64 FockDualPair.oscRows

设 $s_{ab}=1$ 当 $\varepsilon_a=\varepsilon_b$，其余情形为 $\sigma$。在行矩阵单位 $E_{ab}$ 上定义

$$
E_{ab}\longmapsto s_{ab}\sum_c A_{a,c}B_{b,c}+\gamma\delta_{ab}I.
$$

按矩阵项线性延伸。不同列的算子交换。在固定列，由 L15，两个二次算子的交换子为 $\delta_{bd}A_a B_e-\delta_{ea}A_d B_b$，对应矩阵单位 $[E_{ab},E_{de}]$。留下的两个符号系数分别合并为 $s_{ae}$ 与 $s_{db}$，因为通过同一个中间指标时异号次数只按奇偶决定。标量部分在交换子中消去，也等价于矩阵交换子的迹为零。故该线性映射保持 Lie 括号。 [Lean 源码 · 按矩阵单位应用正则交换关系验证行 Lie 代数作用](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=71#L62)

### L75 FockDualPair.fockLaplacian

取 $\sum_c A_{a,c}B_{b,c}$ 中变量 $(a,c)$ 为负签名的项。若 $\varepsilon_a\ne\varepsilon_b$，这样的列里 $(b,c)$ 为正签名，所以这些项为 $-\partial_{a,c}\partial_{b,c}$，得到相应的行 Laplace 算子。 [Lean 源码 · 按负变量筛选二次微分项](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=76#L73)

### L80 FockDualPair.polarisation

给定符号 $s$，对满足 $(b,c)$ 签名为 $s$ 的各列，取 $X_{a,c}\partial_{b,c}\Phi$ 之和。这是在指定符号列中把第 $b$ 行的一个变量次数移到第 $a$ 行的极化算子。 [Lean 源码 · 定义按变量签名筛选的极化](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=81#L78)

### L85 FockDualPair.IsMatchedPair

写 $\xi_r$ 为行的中心参数，$\xi'_c$ 为交换数据下列的中心参数。称 $(r,c)$ 匹配，若 $\xi_r=-\xi'_c$，且 $|\#R-\#C|<\sigma\varepsilon_r\varepsilon'_c\xi_r$。第二个条件选定了相对参数的方向并排除中间区间。 [Lean 源码 · 给出相反中心值与符号阈值两个条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=86#L83)

### L90 FockDualPair.IsHarmonic

行调和性要求在任意同一列 $c$ 上，两个行符号异号时 $\partial_{a,c}\partial_{b,c}\Phi=0$。在复多项式中，这等价于每个单项式不会同时使用该列中两个异号变量，因为对固定变量对的二阶偏导不会把两个不同单项式送成同一个单项式。 [Lean 源码 · 对每个同列异号变量对施加二阶偏导条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=90#L88)

### L94 FockDualPair.IsRowHarmonic

对每对异号行 $a,b$，要求整个算子 $\operatorname{fockLaplacian}(a,b)$ 作用在 $\Phi$ 上为零。这是按列求和的调和条件。 [Lean 源码 · 定义各行 Laplace 算子的共同核](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=94#L92)

### L99 FockDualPair.IsPreJointHarmonic

要求 $\Phi\ne0$，以及行、列两侧的 Laplace 条件。行侧要求最低 $K$ 型的最高权条件，列侧要求被相应紧升算子消去。 [Lean 源码 · 给出初步联合调和条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=100#L96)

### L104 FockDualPair.IsJointHighest

要求 $\Phi$ 非零，满足两侧逐变量对的调和性，并分别是行权重 $\nu$、列权重 $\nu'$ 的紧最高权向量。列侧的条件由交换数据读取。 [Lean 源码 · 定义两侧都指定权重的联合最高向量](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=105#L102)

### L111 FockDualPair.swap_oscRows_E

设一个变量原符号为 $\eta_i$，交换后符号变为 $-\eta_i$。代入升降定义，交换后的升算子为 $-\eta_i B_i$，降算子为 $\eta_i A_i$。对两个同一原行的变量 $(r,a),(r,b)$，符号乘积为 $\varepsilon'_a\varepsilon'_b$。因此在列矩阵单位 $E_{ab}$ 上，两算子的乘积带符号 $-\varepsilon'_a\varepsilon'_b$，交换后的行配对系数在异号处为 $-\sigma$。将这些符号合并，得

$$
E_{ab}\longmapsto
-s_{ab}\sum_r B_{r,a}A_{r,b}+\gamma'\delta_{ab}I,
$$

其中 $s_{ab}=1$ 当列符号相同，其余为 $\sigma$。 [Lean 源码 · 将交换后的升降算子按原签名重写](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=114#L107)

### L124 IsMatch

两侧参数都满足规定的大间隔条件，阈值为 $500(|R|+|C|)^3$。每行要么有一列满足匹配条件，要么其中心值绝对值严格小于 $|R|-|C|$。每列也有对称条件，未匹配时的界为 $|C|-|R|$。这里两个秩差是带符号整数。 [Lean 源码 · 定义参数间隔及匹配或位于剩余区间的条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=128#L121)

### L132 IsJointHarmonic

联合调和数据同时包含两侧参数匹配和多项式的联合最高权性质。两侧指定权重各取对应参数的最低 $K$ 型权重。 [Lean 源码 · 组合参数匹配与两侧最低紧型](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=133#L130)
