# 辅助 theta 对的层数据、联合调和多项式与下降

## 有限位点的测试数据

### L15 LevelPlaces.TwistGL

对扭转位点集合 $Q$，令 $\mathrm{TwistGL}$ 为各位点的有限群 $\mathrm{GL}_n(k_w)$ 的直积。这里只取层位点索引的 $Q$ 一侧。 [Lean 源码 · 扭转位点的有限群](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=16#L13)

### L20 扭转位点直积群有限

$Q$ 的指标有限，每个因子是有限域上的有限秩矩阵群，因此直积有限，可对全群取有限和。 [Lean 源码 · 有限类型实例](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=20#L20)

### L24 LevelPlaces.twistLift

给定 $A=(A_w)_{w\in Q}$，在 $Q$ 的剩余群取 $A_w^{-1}$，在原有选定层 $M$ 取恒等。用剩余群提升映射选一个具有这些约化的极大紧子群元素 $k_A$。 [Lean 源码 · 选择剩余群逆元的提升](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=25#L22)

### L29 AuxPair.levelIndicator

将 $y$ 分别约化到 $M$ 和 $Q$ 的剩余域。指示函数取值 $1$ 要求 $M$ 上每个约化都为指定包含矩阵，$Q$ 上每个约化取包含指标对应的行后都为单位矩阵。任一条件失效时取值为零。 [Lean 源码 · 两组剩余矩阵条件](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=32#L27)

### L39 AuxPair.upsilon_eq_sum

有限数据 $\Upsilon$ 在 $M$ 上筛选包含矩阵，在 $Q$ 上按包含行块的行列式角色加权。对层指示数据施加来源的 $k_A$。有限 Weil 公式把矩阵变量从右乘以该元的约化。它在 $M$ 是单位，在 $Q$ 的第 $w$ 处分量为 $A_w^{-1}$，故包含行块必须为 $A_w$ 才使指示函数非零。来源行列式角色取逆，因而乘子为 $\psi_w(\det A_w)$。 [Lean 源码 · 展开移动后的模数据](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=47#L36) · [辅助数据的剩余矩阵公式](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l80-auxpairresdetdatum)

若所有 $Q$ 行块都可逆，只有取这些行块组成的 $A$ 时有非零贡献，该项等于 $\Upsilon$ 原有的行列式权。若有行块不可逆，所有移动后的指示函数都为零，而原有乘积中此块的行列式角色也为零。逐点求和，故 $\Upsilon$ 等于这些移动后数据之和。 [Lean 源码 · 唯一匹配与奇异块的零贡献](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=50#L48)

[Lean 源码](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=50#L39)

### L55 AuxPair.pairWeil_upsilon

设来源的紧群元为 $k$，目标的为 $k'$，且 $k'$ 的约化是来源第一块的嵌入乘以辅助层元 $j$。在 $M$ 处，Weil 变量替换中的左右作用在包含矩阵上配合。因为 $j$ 固定这些列，所得仍是同一个包含条件，角色乘子为各处 $\psi_w(\det k_w)^{-1}$ 的乘积。 [Lean 源码 · 有限 Weil 作用及包含条件的保持](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=67#L52)

在 $Q$ 处，$j$ 保持规定的抛物分块。替换后包含行块由原行块左乘 $j_{00}^{-1}$、右乘 $k_w$ 得到。右乘所得行列式权抵消 Weil 作用中的逆来源角色，留下 $\psi_w(\det j_{00})^{-1}$。这正合成辅助层角色 $\operatorname{auxLevelChar}(j)$。因此两个紧群元在 $\Upsilon$ 上按这两组角色的乘积作用。 [Lean 源码 · 抛物分块与行列式角色](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=67#L60) · [有限 Weil 作用的变量替换](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l67-pairweil_moddatum_kf)

## 无穷型与联合调和条件

### L74 AuxPair.paramV

按目标基的标准编号，在每个无穷位点读取由权 $\kappa$ 和行列式指数确定的加倍 Harish–Chandra 参数，也就是 $2(\lambda+\rho)$ 的各项。 [Lean 源码 · 目标参数的定义](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=74#L72)

### L79 AuxPair.isHCParam_paramV

标准编号是目标指标和 $\{0,\ldots,\#n-1\}$ 的双射，因此沿编号读取标准参数，仍逐项取得同一个参数族。标准参数引理给各项互异和权的对应关系。 [标准 Harish–Chandra 参数引理](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l19-ishcparam_hcparameter) · [Lean 源码 · 将引理用于辅助对](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=79#L76)

### L85 AuxPair.FitsParams

来源参数 $l$ 须在 Weil 对应下匹配目标参数。两边的权取 $r_-$ 和 $\lfloor n/2\rfloor+\operatorname{wt}_w(\mu)$，其中 $r_-$ 为负号数，$n$ 为目标秩。来源基的同号指标按有符号参数递减编号，每个编号等于同号中有符号参数比它更大的项数。正负两组的列数函数在列高超过该组的秩时为零。 [Lean 源码 · 参数匹配、次序及列高](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=90#L81)

### L97 realPairWeil_fockLetters

给来源第一权取负号数。将 $(1,y)$ 的实 Weil 作用用于按符号 $c$ 写出的 Fock 多项式字母。展开多项式向量中的变量替换，复合替换可按矩阵乘法合并。正号字母给 $y^{\mathsf T}$，负号字母给 $y^{-1}$。因此结果可先在原多项式上作该行替换，再送入同一类 Fock 字母。 [Lean 源码 · Fock 作用与代换的复合](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=101#L94)

### L106 AuxPair.realPairWeil_harmonicPoly

$P_\xi$ 由混合 Cartan 嵌入和正负两类 Fock 字母的张量映射组成。Cartan 嵌入与 Weyl 作用同变。把 Weyl 作用在其中展开后，用前一条在所有正负字母上的变量替换。线性扩张到全体向量，得到 $(1,y)$ 作用于 $P_{\bar\xi}$ 后正是 $P_{\overline{\rho(y)\xi}}$，其中 $\rho$ 是共轭 Weyl 表示。 [Lean 源码 · Cartan 同变性和字母替换](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=115#L103) · [调和多项式的线性构造](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l131-auxpairharmonicpoly)

### L120 AuxPair.FitsParams.exists_isJointHarmonic

固定无穷位点 $w$。用互异的目标参数给矩阵行编号，用适配条件给每类来源列编号。对每个符号 $\eta$ 和每个列高 $j$，取阶梯引理的 $j$ 阶子式，次数是指定的列数。非零列高受相应符号块的秩限制，任一正负两块所用的列高之和不超过来源总秩，进而不超过目标秩。目标最高权由 $\kappa$ 和行列式指数的公式给出，正是阶梯引理要求的权。故这些子式的积是非零的联合最高调和多项式，其来源侧权由阶梯权公式给出。 [Lean 源码 · 用适配条件应用阶梯引理](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=138#L125) · [阶梯子式积的联合最高性](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest)

参数匹配另给标准联合调和多项式。联合最高调和的唯一性使阶梯积与它相差一个非零标量，所以比较对角作用，可识别阶梯权为 $-l_w$ 的最低紧型。最后展开目标最高向量的 Cartan 像和 Fock 字母，按位点与符号组装这些相同子式，直接得到 $P_{v^+}=\prod_w\Phi_w$，每个因子使用自己的变量。 [Lean 源码 · 用唯一性比较最低紧型及展开最高向量](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=138#L125)

[Lean 源码](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=138#L120)

### L145 AuxPair.FitsParams.isEdge

来源非零，且包含映射保证目标非零。上一结论把 $P_{v^+}$ 写成无穷位点各自的联合调和积。对这种积应用联合调和的 Weil 对应定理，得到从来源核 $\operatorname{typeKernel}(l)$ 到目标核 $\operatorname{typeKernel}(O.\mathrm{paramV})$ 的提升边。 [Lean 源码 · 由联合调和多项式产生提升边](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=148#L142) · [联合调和积的提升定理](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l118-isedge_of_isjointharmonic)

## 组合有限与无穷作用

### L153 AuxPair.pairWeil_fockDatum

数据 $J(\bar\xi)$ 的无穷部分是 $P_{\bar\xi}$ 对应的 Fock 向量，有限部分是 $\Upsilon$。实群元 $x$ 由调和多项式的同变关系送到 $\overline{\rho(x)\xi}$。有限层元 $k$ 对来源取恒等时，只留下 $\operatorname{levelChar}(k)$ 的标量。作用在张量两端，合得 $\omega(1,x,k)J(\bar\xi)=\operatorname{levelChar}(k)J(\overline{\rho(x)\xi})$。 [Lean 源码 · 合成两侧的变换公式](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=155#L150)

### L160 AuxPair.conjKernel_equivariant

先把有限层元 $k$ 的右移从 theta 核自变量移到数据上。上条给逆层角色，和向量上所乘的层角色在取共轭时抵消。再把有理元 $\gamma$ 的实权作用经调和数据的同变式移回 theta 核。此时它连同有限自变量上的 $\gamma$ 构成有理群作用，由核的自守性消掉。于是将 $x$ 改成 $\gamma xk$，同时将 $v$ 改成 $\chi(k)\rho(\gamma)v$，共轭核取值保持。 [Lean 源码 · 有限层平移与有理群不变性](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=164#L157)

### L169 AuxPair.theta_eq_smul_star_lift_swap

给定代数形式 $\Xi$。把交换双对后的 theta 下降写成自守商上的积分，并将复共轭移入积分。实群变量经 $J(\bar\xi)$ 的变换公式，只在给定最高向量的 Weyl 轨道上出现。因而可应用代数形式的积分公式。它把实群矩阵系数积分变为共轭核对 $\Xi$ 有限分量的线性求值，归一化系数为 $(\dim\rho\,[K_0:K'])^{-1}$。 [Lean 源码 · 代入最高向量和类积分公式](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=178#L166) · [从矩阵系数积分到类积分](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l58-spaceintegral_mul_eq_classintegral)

由共轭核的同变性，这个有限求值在每个类内满足类积分所需的不变性。将类积分写成带稳定子权的类和，所得就是 $\theta\Xi$ 的定义。移出归一化系数后，得到 $\theta\Xi$ 等于交换双对下降的复共轭乘 $\dim\rho\,[K_0:K']$。 [Lean 源码 · 由类积分得到定义中的类和](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=179#L172)

[Lean 源码](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=179#L169)
