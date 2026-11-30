# 辅助提升与末端提升的标签刚性

两种提升将源形式单射送入正定群上的代数形式。对层外特征系统使用球形关系，对选定位点使用块抛物作用，再由局部–整体相容性排除第二个本原标签。[本原标签唯一性](/proof/notes?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean#l23-dataoccurringlabels_subsingleton)

### L15 Data.hasParahoricType_chosenGLRep

选定位点 $w$ 上，取剩余矩阵为块三角的整矩阵 $k$，且其 $\iota$ 基块为 $x$。块零集正是 $\iota$ 的像。用于定义 $\mathrm{chosenGLRep}$ 的群元素在选定位点取 $x$，在其他选定位点与扭转位点取 $1$。

块三角条件保证 $k\iota$ 的像外行均为零，像内的基块等于 $\iota x$。于是辅助对的有限作用公式给出来自基块的标量 $\psi_w(\det x)^{-1}$，其余位置的因子均为 $1$。利用前提将 $\pi(k)$ 作用在代数形式上的值换成 $f$ 的右平移，便得到 $\mathrm{HasParahoricType}$ 所需的公式。 [辅助提升的有限作用公式](/proof/notes?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean#l37-auxpairsmul_chosenglrep_eq) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=25#L12)

### L29 Data.HasRigidLabels

这一性质要求，对空间 $V$ 的每个 Hecke 特征系统 $p$ 和每个选定位点 $w$，在该特征部分上出现的本原标签集合至多有一个元素。出现指存在某个特征部分的向量，其相应局部标签投影非零。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=30#L27)

### L34 Data.hasRigidLabels_spaceW

对秩 $r$ 的 $W_j$，用平凡扭转下的辅助提升。它在主层形式上单射，且在层外分裂位点把同一特征系统送到具有共同球形多项式的形式。选定位点的作用由辅助提升的等变性和 L15 给出。补块只有一个字符，因而它的字符族单射。底块驯字符的阶整除 $M_\omega$，这是 $\omega$ 的阶数条件。于是满足标签唯一性定理的所有前提，得到每个 $p,w$ 的本原标签至多一个。[辅助提升的单射性](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l147-dataauxlift_injective) · [Lean 源码 · 应用](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=38#L32)

### L42 Data.hasRigidLabels_spaceY_zero

对 $Y_0$，使用平凡扭转下到 $Y_m$ 的逐级提升及层限制 $\mathrm{iotaAtLevel}$。已知此提升单射，并在层外分裂位点产生由原特征系统确定的共同球形多项式。 [末端提升的单射性](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l53-dataiotaatlevel_injective) · [末端提升的球形多项式](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l91-dataexists_issphericalwith_iota)

选定位点的剩余矩阵按提升链分块。零号块的指标正是原行，逐级提升的块三角作用公式把零号块作用还原为源形式的 $\mathrm{principalRep}$，每个新增块给相应的 $\omega_w^l\circ\det$。底块扭转为平凡字符。全部新增块字符的阶整除 $M_\omega$。若两新增块字符相同而指数不同，其指数之差给出 $\omega_w$ 的平凡幂，指数的绝对值非零且至多为 $8m$，与选定位点上这类幂的非平凡性矛盾。故字符族单射，应用本原标签唯一性得结论。 [选定位点上的幂非平凡性](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l86-dataomega_zpow_ne_one) · [逐级提升的块三角作用](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l111-dataalgformrep_iota) · [Lean 源码 · 应用](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=53#L40)
