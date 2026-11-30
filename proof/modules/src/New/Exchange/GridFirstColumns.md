# 两条首列的下降、层平均和终端周期

从两网格的首列下降到原点，将点数据沿约化拉到共同剩余环，再对节点层的陪集求和。得到的周期可通过方块换边移到末端，并在正定空间用代数类和计算。[网格和末端周期的定义](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l234-dataendperiod)

### L15 约化反映可逆性

从网格模数 $M^{b_1}Q$ 约化到 $V$ 三角形模数 $MQ$。若一个剩余类在后者中可逆，其代表在 $M$ 与 $Q$ 支撑上都是单位。$b_1>0$ 时，模 $M$ 的单位在模 $M^{b_1}$ 仍为单位，再和 $Q$ 的条件合并即得原剩余类可逆。[Lean 源码 · 模幂的单位判据](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=18#L15)

### L22 Data.triangleOrder_eq_mul_levelIndex

设 $N$ 为首列节点的秩。剩余环的约化是满射，故矩阵的各约化纤维等势。由 L15，矩阵可逆当且仅当其约化可逆，可以对可逆矩阵的指示函数作有限平均。于是两个环上的可逆矩阵比例相同，两个一般线性群的阶之比等于环阶之比的 $N^2$ 次幂。在 $V$ 的首列，节点的剩余层是单位群中的平凡子群，故原层指数就是网格环的一般线性群阶。两个模数都含相同的扭转理想 $Q$，环阶之比独立于扭转，得到统一的常数 $C$。[Lean 源码 · 按满射比较有限平均](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=30#L20)

### L35 Data.diagonalPeriodForm_formRep

在对角周期中同时以 $u$ 平移小侧形式、以 $u\oplus1$ 平移大侧形式。由于 $u$ 在有限端，和实点 $g$ 的作用相容，两个平移在被积函数中正对应同一个变量换元 $x\mapsto xu$。自守性保证被积函数在有理商上定义良好，商测度保持右平移，故周期不变。[Lean 源码 · 比较被积函数并换元](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=42#L32)

### L47 Data.exists_restrict_bordered

固定实点 $g$ 和大侧形式 $\phi$。小侧已有共轭核，故 $y\mapsto P(\bar y,\phi)$ 是共轭线性的周期泛函。在小侧所选层固定的有限维空间，用 Petersson 内积取该泛函的表示向量 $r\phi$。伴随构造使 $r$ 对 $\phi$ 线性。

对任一扭转层固定形式 $y$，以所选层的紧群平均投影到上述有限维空间。由于 $r\phi$ 已固定，取其内积时可先平均 $y$。还要验证周期也允许这次平均。给定所选层元素 $u$，选择在无扭转网格模数上提升其剩余逆元的 $v$，使 $v$ 的支撑避开 $Q$。于是 $uv$ 在网格的主同余层中，且 $v$ 属于所选层并在扭转位点平凡，所以固定 $y$。$uv\oplus1$ 固定 $\phi$。由 L35，同时平移不改变周期。因此可把 $u$ 对 $y$ 的平移放进组平均而保持周期，得到所求

$$
\langle y,r\phi\rangle=P(\bar y,\phi).
$$

[Lean 源码 · 伴随构造、紧平均与局部逆提升](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=70#L44)

### L79 Data.formRep_legDescents_tupleAction

假设节点换基族在两起点 $(0,m)$ 为单位。归纳下降到 $b$。若 $b=m$，下降和规定平移为恒等；高于 $m$ 时下降为零。对一步下降，选取上一级节点剩余矩阵的整提升。Weil 的单点数据变换式把两端基变换移到关于形式的平移，并提出该边的行列式角色比。上一级平移由归纳假设给出更短路径的角色积。把这一边乘到该积，正好得到从 $m$ 到 $b$ 的全路径角色。因此用下端剩余矩阵的整提升平移新数据的下降，就等于原下降乘总角色。[Lean 源码 · 逐级移动有限平移](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=92#L75)

### L97 Data.diagonalPeriodForm_tupleAction

在原点，$Z$ 的基变换是 $V$ 的附加恒等维数扩充。取 $V$ 的整提升，对 $Z$ 使用同一个块扩充。由 L35，这两次平移可同时加入周期。再对两网格各用 L79，得到各自首列的边角色积。两条边集不交，角色相乘就是 $\mathrm{path}(0)$ 的总角色。[Lean 源码 · 同时平移后相乘](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=106#L94)

### L110 Data.gridPeriod_eq_endPeriod

在阶段 $m$，路径的竖向部分为空，两网格只沿末行提升。固定网格，逐步把型空间的提升换成标准正定空间的代数形式提升。初始由两个形式空间的等价。每一步用正定 theta 核的代数比较引理，层归一化留下相邻层指数比，真空缩放只给与扭转无关的数。乘起来，第 $j$ 步的系数等于固定数乘末端第 $j$ 层指数除以第零层指数。

在最后节点取两边的周期，再使用整数分支配对把 Petersson 型周期改成代数类积分。$V$ 的起始层因子与 $\mathrm{gridPeriod}$ 中已乘的同一指数相消。其余末端层指数与 $Z$ 侧层指数均独立于扭转。于是所有剩余因子合为只依赖固定数据和实点的 $\beta$，由 $\Lambda$ 线性性提出，得到 $\mathrm{gridPeriod}=\beta\,\mathrm{endPeriod}$。[比较逐级 theta 核](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l58-exists_lift_ofalgform_eq_smul) · [Lean 源码 · 归纳换成代数提升并用分支配对](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=134#L108)

### L138 Data.endPeriod_mem

假设两份起始形式都被各自的末端层固定，且对每个位置有一个向量条件 $S$。起始向量满足 $S$、每个核步骤保持 $S$。假设在最后两节点，满足条件的向量配对乘共同系数 $M$ 后，经 $\sigma$ 的范数至多 $R$。

先检查类和能逐级展开。在各末行节点取一个层元素。最后节点的两组平移须在附加维数上相容。约化到剩余环得到一个容许节点族。在每条边，单点数据随该族换基产生边角色因子；它们与 $\Lambda$ 的等变因子抵消。因此末端配对在所需的层平移下保持。整数分支配对又给最后积分的有理不变性，平滑性给开稳定子。结合这些层的类自同构群平凡，就可按类代表离散展开两条提升链和最后的类积分。[Lean 源码 · 等变性消去边角色](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=168#L145) · [Lean 源码 · 最后配对的类积分条件](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=193#L185)

将 $\Lambda$ 写成 $N$ 项短和，$N\le B^n$。每个非零系数为单位根，故在 $\sigma$ 下的范数为一。每一步的核矩阵把符合 $S$ 的向量送到下一位置的符合条件向量，所以每个末端配对的范数满足给定的 $R$ 界。展开一条链需按该网格的每个源端层取类和，最后类积分再按 $V$ 的第 $m$ 层取一次类和。因而整个数是这类受控项的和，项数为

$$
N\prod_z\prod_{j<m+\mathbf1_{z=V}}
\#\mathrm{StdClasses}(J_{z,j}).
$$

[Lean 源码 · 逐层展开与计数](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=184#L169)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=193#L138)

### L199 Data.exists_isLevelTidy_iotaPlus_eq

对 $b$ 作下降归纳。$b=m$ 时没有下降，取零矩阵族的点评价，短和阶数为零。每将 $b$ 减一，在两网格各增加一条竖边。用网格剩余矩阵的指示函数作新点评价权，条件是它在对应三角形环上的约化等于标准包含。每边有至多 $B$ 个候选矩阵，系数为 $1$。在携带扭转的边上，若约化是标准包含，将新矩阵左乘标准包含的转置，约化结果为单位。由 L15，该乘积在原环上可逆，于是原矩阵有左逆。

位点层的矩阵约化到三角形环为单位，且边角色在其行列式上平凡。因此局部换基保持新指示函数。沿可逆基变换重编号候选矩阵，再用旧数据等变性，可保持层版短数据条件。两条新边各增加一个阶数，故累计为 $2(m-b)$。

三角形的单点下降数据沿约化拉回，等于所有满足指示条件的网格单点数据之和，再乘该三角形层的群阶。将这条等式代入两侧的双线性配对，并用归纳假设，得到两条首列的下降配对等于各层群阶的乘积乘新泛函。[Lean 源码 · 下行归纳、左逆与变换律](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=228#L195) · [Lean 源码 · 下降数据拉回并求和](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=237#L229)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=237#L199)

### L242 Data.exists_isTidy_diagonalPeriodForm_eq

从 L199 在 $b=0$ 给出的层版泛函 $\Phi$ 出发。在两网格首列的每个 $i<m$，取相应剩余群模节点层的陪集代表。在 $(0,0)$，把 $Z$ 侧的代表替换为 $V$ 代表的附加恒等维数扩充。其余节点按定义取单位。记所得节点族为 $t(x)$。对测试函数先代入 $t(x)^{-1}$ 移动后的矩阵族，乘 $t(x)$ 的边角色，再对所有代表选择求和，记新泛函为 $\Lambda$。

容许族 $g$ 将陪集指标 $x$ 置换为 $y$。$g\,t(x)$ 与 $t(y)$ 的差在各节点层中；在配对的原点，由 $V$ 侧节点层平凡和 $Z$ 侧块扩充保证这一点。用 $\Phi$ 的层等变性消去这个差，再用总角色保乘法，得到 $\Lambda$ 的完整容许等变性。每个陪集选择至多有 $B$ 种，共 $2m$ 个节点，因此在原来 $2m$ 阶上至多再增 $2m$。左逆性在可逆基变换下保持，系数乘单位根仍是单位根，故 $\Lambda$ 为阶数 $4m$ 的短数据。[Lean 源码 · 陪集平均、角色与阶数](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=266#L239)

在实际周期上，L97 给 $t(x)^{-1}$ 的逆角色，正好消去平均中的角色权。于是求和只乘所有陪集数的乘积。由 L22，$V$ 的三角形群阶和网格层指数之比独立于扭转。$Z$ 的三角形群阶就是其无扭转层指数。把这些等式代入两条首列群阶乘积，消去新平均的陪集数和 $\mathrm{gridPeriod}$ 所用的起始层指数，剩下共同常数 $C$，得到所需的原点周期式。[Lean 源码 · 周期的角色抵消及层指数化简](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=272#L267)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridFirstColumns.lean&view=source&end=272#L242)
