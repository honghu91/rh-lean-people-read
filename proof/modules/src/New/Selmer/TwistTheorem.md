# 从辅助关系得到一个共同反圆分扭转

### L31 exists_isPencil

设 $S\subseteq S_0$，$z$ 为 $S_0$ 中某个不在 $\ell$ 上的位点的惯性元素，$W$ 为 $z$ 的邻域。给定有限族平衡表示 $\rho_i$，固定截断模数 $a\mid\ell^M$。目标是给出统一的 $J_0$，使每个辅助字符指数 $N$ 都有一组系绳配置，指定的 $P_0$ 的 Frobenius 在 $W$ 内，位点数至多 $J_0$，并且各模 $a$、在 $\gamma_i$ 上为零的带系绳 Selmer 模长度至多 $\beta_i$。对 $a$ 的均匀化元次数归纳。若 $a$ 是单位，系数商为零，取单个符合辅助条件的位点 $P_0$，将所有斜率置零即可。 [Lean 源码 · 归纳的起点](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=40#L26)

从 $a$ 推到 $\varpi a$ 时，保留在模 $a$ 下满足全部长度预算的配置。在统一的有限预算内最小化模 $\varpi a$ 的各长度之和，预算计入位点数和长度之和。为证明集合非空，先取归纳给的配置。在其模 $\varpi a$ 的 Selmer 模上，取各新增位点及其共轭的惯性求值。求值的核可移除新增分歧，嵌入只允许基础位点分歧的固定 Selmer 模。每行求值像的长度则由位点数乘每处成对系数模的长度控制。有限坐标呈示给出固定 Selmer 模的有限性，因而这两项提供独立于 $N$ 的统一总预算。 [Selmer 模的有限坐标呈示](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l267-exists_corepresenting_coords) · [Lean 源码 · 有限性和最小化](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=65#L41)

考察最小配置中的第 $i$ 行。若所有模 $\varpi a$ 余循环的坐标都被 $\varpi$ 整除，可除以 $\varpi$ 读成模 $a$ 的余循环，故长度已受 $\beta_i$ 控制。若有一个单位坐标，且所有可加入的新位点都满足旧 Frobenius 值能由放宽后的惯性值实现的条件，共轭关系计数引理也给同样上界。 [Lean 源码 · 两种已经足够的情况](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=74#L66) · [共轭计数推出的长度界](/proof/notes?file=src%2FNew%2FSelmer%2FTiltingLemma.lean#l94-ispencillength_le_of_unseen_class)

余下情形取一个违反上述实现条件的位点 $P$。在第 $i$ 行，暂允许 $P$ 及其共轭分歧，同时保留原系绳。令 $\Phi_0,\Phi_1$ 分别为新位点的成对惯性与 Frobenius 求值。对模 $a$ 和模 $\varpi a$ 各用倾斜引理，从剩余域避开两份合计至多 $4n_i$ 个坏类及零类，取一个单位 $s$。新系绳在第 $i$ 行斜率取 $s^{-1}$，其他行取零。倾斜引理把第 $i$ 行的新长度限在旧模中满足 $\Phi_1$ 落入放宽后 $\Phi_0$ 像的子模长度内，因为 $\Phi_0$ 为零可消去新增分歧。模 $a$ 时长度不增加。模 $\varpi a$ 时，该子模因 $P$ 的选择为真子模，所以长度至少下降一。其余行由新惯性消失直接移回旧模，长度也不增加。新增位点只增加一项计数，仍在总预算内，但模 $\varpi a$ 的长度之和严格减小，矛盾。因此每行均已达预算。 [Lean 源码 · 新位点严格缩短某一行](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=94#L75) · [选取斜率的证明](/proof/notes?file=src%2FNew%2FSelmer%2FTiltingLemma.lean#l206-tilting)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=94#L31)

### L103 exists_anticyclotomic_twist

设各行的平衡预算加上在指定温和惯性元 $z$ 及其共轭逆元上的行列式成本，归一化后至多有限的 $B_i$。另有有限多个插值值族，且其辅助特征在 $z$ 上与 $1$ 之差的赋值至多 $c$。取 $\eta>0$。要选同一个 $\psi$，使 $1\le d\le m$ 时各 $\psi^d$ 都是惯性预算至多 $\eta$ 的辅助扭转，扭转后的模 $\ell^M$ Selmer 长度归一化后至多 $B_i+\eta$，值族的赋值至多比平凡值高 $8c+\eta$。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=111#L98)

**先控制带系绳的平凡点。** 在 $z$ 附近取统一邻域，要求各行在元素及其共轭逆元上的矩阵约化分别与 $z$ 的对应约化相同，且各辅助特征与 $1$ 之差的赋值仍 $\le c$。系绳定理给出统一位点数界 $J_0$。一元测试多项式的总次数由这个位点数界、各行秩和辅助特征数控制，多元测试的总次数则只依赖于幂指数范围。取 $\delta>0$ 使 $(8J_0+2)\delta<\eta$。用单位根引理先定一元指数 $k$，再定共同指数 $N\ge k+2M$，然后按 $N$ 选系绳配置，使 $P_0$ 的 Frobenius 在上述邻域。扩大系数环，纳入所需的根和插值系数。在平凡参数处松掉 $P_0$ 的系绳，增加的成本由 $z$ 及其共轭逆元上的两个行列式支付，所以行 $i$ 的归一化总成本至多 $B_i$。对值族先只加入 $P_0$，由邻域条件付出至多 $8c$。 [系绳的统一位点数界](/proof/notes?file=src%2FNew%2FSelmer%2FTwistTheorem.lean#l31-exists_ispencil) · [松掉系绳的行列式成本](/proof/notes?file=src%2FNew%2FSelmer%2FTiltingLemma.lean#l50-ispencillength_le_of_drop_ties) · [Lean 源码 · 选择邻域、预算和系绳](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=145#L112)

**沿一元直线移动。** 对行 $i$ 用直线参数 $y_v=1+t_{v,i}(u-1)$，其中 $y_{P_0}=u$。对值族只变动 $P_0$ 的参数。取只松掉 $P_0$ 的 Selmer 模的 Fitting 多项式，使它在平凡点实现该模长度的界。值族用只包含这个辅助素数的插值多项式。将各多项式沿直线拉回，对 $u$ 应用一元单位根求值引理，同时控制两类首一测试多项式。第一类是两侧 Frobenius 逆矩阵的特征多项式，乘单位行列式后给出移去各其余系绳的成本 $v(\det(u\rho_i(\phi_v)-1))$ 及共轭侧的对应值。第二类是线性根差，控制其余位点的 Euler 因子。可取 $\ell^k$ 次单位根 $u$，使每个主多项式比平凡点的预算多至多 $\delta$，每个测试成本至多 $\delta$。 [Lean 源码 · 一元直线与测试多项式](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=158#L146)

**给出完全放宽后的参考点界。** 弃掉其余系绳时，每个辅助位点及其共轭各付至多 $\delta$，故行 $i$ 在该直线点的归一化无系绳长度至多 $B_i+(2J_0+1)\delta$。改取完全放宽后的 Fitting 多项式，使它在该点的赋值等于这个模的归一化长度。对值族逐个添加其余位点，它们的 Frobenius 通过原辅助指数读到 $u$，Euler 测试给每步至多 $8\delta$。全体位点的插值多项式因而有参考值界 $v(\operatorname{val}(\varnothing,1))+8c+(8J_0+1)\delta$。直线点坐标满足 $\ell\mid(y_v-1)^{\ell^k}$，从而满足多元求值引理的整除条件。 [直线参数的整除性](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l88-dvd_one_add_mul_pow_sub_one) · [Lean 源码 · 放宽所有系绳并添位点](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=185#L159)

**选共同的一组单位根。** 再用多元单位根求值引理，同时处理所有行的 Fitting 多项式、所有值族的插值多项式和 $1\le d\le m$ 的各次幂。公共参数 $\zeta_v$ 是 $\ell^N$ 次单位根，额外赋值损失至多 $\delta$。首一测试多项式 $X^d-1$ 保证 $v(\zeta_v^d-1)\le\delta$。取 $\psi=\prod_v\zeta_v^{h_v}$，则 $\psi^d$ 对应同一组参数的逐点 $d$ 次幂。其局部惯性预算至多 $J_0\delta\le\eta$，余下两项也因 $(8J_0+2)\delta<\eta$ 得到。Fitting 关系在更大的系数环上仍成立，故长度估计具有命题要求的换系数范围。 [Lean 源码 · 最终共同扭转](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=195#L186) · [多元单位根引理](/proof/notes?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean#l72-exists_roots_of_unity_ellval_le) · [Fitting 多项式的证明](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l64-exists_sharp_fitting_poly)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=195#L103)
