# 从辅助关系得到一个共同反圆分扭转

### L31 exists_isPencil

给定有限族平衡表示 $\rho_i$，固定截断模数 $a\mid\ell^M$。要证存在统一的数目上界 $J_0$，使对任意辅助字符指数 $N$，都能用不超过 $J_0$ 个辅助位点组成系绳，并将各个在 $\gamma_i$ 上为零的 Selmer 模长度压到 $\beta_i$。对 $a$ 按离散赋值环的均匀化元次数归纳。若 $a$ 是单位，余循环模为零，用一个斜率为零的辅助位点即可。 [Lean 源码 · 归纳的起点](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=40#L26)

设已对 $a$ 成立，要处理 $\varpi a$。保留在模 $a$ 下已满足全部长度预算的配置。对这类配置，在一个统一的有限总预算内最小化模 $\varpi a$ 的各长度之和，总预算计入位点数和这些长度。这样的配置存在：先取归纳给的位点。对它们的惯性成对求值之核，可以移除新增分歧，落入一个固定的无辅助位点 Selmer 模。求值像长度则至多位点数乘每处的系数长度。有限呈示保证这些数都有限，并给出与 $N$ 无关的初始总预算。 [Lean 源码 · 有限性和最小化](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=65#L41)

考察最小配置中的第 $i$ 行。若所有模 $\varpi a$ 余循环的坐标都被 $\varpi$ 整除，可除以 $\varpi$ 读成模 $a$ 的余循环，故长度已受 $\beta_i$ 控制。若有一个单位坐标，且所有可加入的新位点都满足旧 Frobenius 值能由放宽后的惯性值实现的条件，共轭关系计数引理也给同样上界。 [Lean 源码 · 两种已经足够的情况](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=74#L66) · [共轭计数推出的长度界](/proof/notes?file=src%2FNew%2FSelmer%2FTiltingLemma.lean#l94-ispencillength_le_of_unseen_class)

否则选一个违反这个实现条件的位点 $P$。在新位点使用一条只有第 $i$ 行斜率非零的系绳。对模 $a$ 和模 $\varpi a$ 分别用线性组合引理，避开至多 $4n_i$ 个剩余类和零类，平衡条件保证仍可选斜率。其余行的斜率为零，故可通过新惯性消失移回旧模，长度不会增加。第 $i$ 行在新位点的 Frobenius 成对值必须落在放宽后惯性求值的像中。选定的位点使这在模 $\varpi a$ 中是真约束，所以该行长度至少下降一。新增位点只增加一项计数，仍在总预算内，和最小性矛盾。因此每行都已达预算，归纳完成。 [Lean 源码 · 新位点严格缩短某一行](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=94#L75) · [选取斜率的证明](/proof/notes?file=src%2FNew%2FSelmer%2FTiltingLemma.lean#l206-tilting)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=94#L31)

### L103 exists_anticyclotomic_twist

设各行的平衡预算加上在指定温和惯性元 $z$ 及其共轭逆元上的行列式成本，至多 $B_i$。另有有限多个插值值族，其辅助特征在 $z$ 附近的 Euler 因子赋值至多 $c$。目标是选择同一个 $\psi$，使 $1\le d\le m$ 时各 $\psi^d$ 都是辅助扭转，Selmer 长度至多 $B_i+\eta$，值族赋值至多比平凡点高 $8c+\eta$。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=111#L98)

**先控制带系绳的平凡点。** 在 $z$ 附近取统一邻域，要求各矩阵约化等于在 $z$ 上的约化，且各 Euler 因子的赋值仍 $\le c$。选择有统一数目界 $J_0$ 的系绳，辅助位点 $P_0$ 的 Frobenius 落在此邻域。取小量 $\delta>0$ 使 $(8J_0+2)\delta<\eta$。先取一元单位根指数 $k$，再取更大的共同指数 $N\ge k+2M$。扩大系数环到含所需的根和插值系数。在平凡点先松掉 $P_0$ 的系绳，对行 $i$ 多出的成本由在 $z$ 与其共轭逆元处的两个行列式支付，总量至多 $B_i$。对值族只先加入 $P_0$，由邻域要求付出至多 $8c$。 [Lean 源码 · 选择邻域、预算和系绳](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=145#L112)

**沿一元直线移动。** 对行 $i$ 用参数 $y_v=1+t_{v,i}(u-1)$，$y_{P_0}=u$。对值族只变动 $P_0$。用 Fitting 多项式记录只松掉 $P_0$ 时的长度，用插值多项式记录只含这个辅助素数的值。对 $u$ 应用单位根求值引理，同时控制这些多项式和两类首一测试多项式。第一类是 Frobenius 逆矩阵的特征多项式，控制移去各其他系绳所需的 $v(\det(u\rho_i(\phi_v)-1))$。第二类是线性根差，控制其余位点的 Euler 因子。于是可选 $\ell^k$ 次单位根 $u$，使一元求值多损失至多 $\delta$，每个测试成本也至多 $\delta$。 [Lean 源码 · 一元直线与测试多项式](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=158#L146)

**在各直线点给完全放宽的预算。** 弃掉剩下的系绳时，前面每个位点及其共轭各付至多 $\delta$。所以行 $i$ 的无系绳长度在这条直线点至多 $B_i+(2J_0+1)\delta$。在该点选对完全放宽后的长度取等的 Fitting 多项式。对值族，每个随后添加的位点的 Frobenius 都读到辅助参数 $u$，故每次增量至多 $8\delta$。插值多项式于是有参考值界 $v(\operatorname{val}(\varnothing,1))+8c+(8J_0+1)\delta$。这些参考点都满足多元单位根引理所需的近 $1$ 整除性。 [Lean 源码 · 放宽所有系绳并添位点](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=185#L159)

**选共同的一组单位根。** 再用多元单位根求值引理，同时处理所有行的 Fitting 多项式、所有值族的插值多项式和 $1\le d\le m$ 的各次幂。公共参数 $\zeta_v$ 是 $\ell^N$ 次单位根，额外赋值损失至多 $\delta$。首一测试多项式 $X^d-1$ 保证 $v(\zeta_v^d-1)\le\delta$。取 $\psi=\prod_v\zeta_v^{h_v}$，则 $\psi^d$ 对应同一组参数的逐点 $d$ 次幂。其局部惯性预算至多 $J_0\delta\le\eta$，余下两项也因 $(8J_0+2)\delta<\eta$ 得到。Fitting 关系在更大的系数环上仍成立，故长度估计具有命题要求的换系数范围。 [Lean 源码 · 最终共同扭转](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=195#L186) · [多元单位根引理](/proof/notes?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean#l72-exists_roots_of_unity_ellval_le) · [Fitting 多项式的证明](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l64-exists_sharp_fitting_poly)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTwistTheorem.lean&view=source&end=195#L103)
