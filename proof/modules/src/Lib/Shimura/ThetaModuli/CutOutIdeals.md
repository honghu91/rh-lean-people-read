# 有限次数判据与平坦闭包的代数步骤

### L16 类型类实例 L16

有限变量中，总次数恰为 $d$ 的指数集有限（finite_of_degree_eq）。取该有限集子类型上的 Fintype 实例。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source#L16)

### L20 IsCutDegree

IsCutDegree 要求对任意单项式理想 $M$，若对每个 $i\le d$，次数 $r^i$ 的单项式中至多 $\sigma(i)$ 个在 $M$ 外，则同样的界对每个 $i$ 成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=21#L20)

### L25 thetaRanks

thetaRanks 先取满足 $r^j y\in T$ 的元素子类型的 Nat.card，再取其自然数平方根，即有限情形下计数开方后的整数部分。这里 $r^j y$ 表示重复相加。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=26#L25)

### L30 eventually_isCutDegree

加强命题。对每个单项式理想 $N$，要有一个统一的充分大次数指标 $d$，使任意 $M\supseteq N$ 在 $i\le d$ 的界推出所有界。由变量有限时单项式理想严格变大的良基性，对 $N$ 作 Noether 归纳。若 $N$ 本身满足所有界，补集随理想增大而缩小，每个 $M\supseteq N$ 都满足。否则选取 $i$ 使 $N$ 在次数 $r^i$ 漏掉超过 $\sigma(i)$ 个单项式。对每个此次数且在 $N$ 外的 $m$，$N+ (m)$ 严格增大，故有归纳所得的界。这样的 $m$ 只有有限多个，取 $d$ 同时超过这些界和 $i$。任何合条件的 $M$ 必含至少一个这样的 $m$，否则在该次数也漏掉所有这些单项式。于是 $M\supseteq N+(m)$，由归纳假设满足所有界。最后取 $N$ 为最小单项式理想。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=37#L30)

### L42 imageMod

imageMod 将给定多项式子模沿商映射 $A[X_J]\to A[X_J]/T$ 的 $A$ 线性映射取像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source#L42)

### L46 IsCutOut

IsCutOut 要求 $X_c-1\in I$。对每个 $j$，次数 $r^j$ 的齐次多项式在商环中的像维数须等于 $\sigma(j)$。对每个 $j\le i$，同一次数的齐次多项式属于 $I$ 当且仅当它在所有 $p(a)$ 处取值为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=49#L46)

### L52 restrictSupport_le_homogeneousSubmodule

次数 $d$ 的齐次子模恰是支撑在次数 $d$ 的指数集内的多项式。将该集合删去 $M$ 后是原集合的子集，应用 restrictSupport_mono。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=54#L52)

### L59 类型类实例 L59

由 homogeneousSubmodule_fg，有限变量中的次数 $d$ 齐次子模有限生成。以此构造 Module.Finite 实例。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source#L59)

### L64 map_eq_and_flat_of_isCutOut

令 $U=T\cap\varphi^{-1}I_0$，其中 $\varphi$ 也表示逐系数映射。令 $W$ 为齐次 $g\in U$ 的非零约化 $g^\varphi$ 的首指数集合。乘 $X^n$ 保持属于 $U$ 及齐次性，使约化的首指数加 $n$，故 $W$ 是单项式理想。记 $S_d$ 为次数 $d$ 中在 $W$ 外的标准指数。

**生成。** 对每个次数 $d$ 且在 $W$ 内的 $m$，选这样的见证 $g_m$。矩阵 $G_{m,m'}=[X^{m'}]g_m$ 经 $\varphi$ 约化后按单项式序下三角，且对角元非零。因此 $\varphi(\det G)$ 非零，在域 $k$ 中可逆。$\varphi$ 是局部同态，故 $\det G$ 在 $A$ 中可逆，$G$ 在任意 $\rho\colon A\to B$ 下的像也可逆。对任一次数 $d$ 的齐次式，用该矩阵解线性方程，减去 $g_m^\rho$ 的一个线性组合以同时消掉所有在 $W$ 内的系数。所得余式仍齐次且支撑在 $S_d$。若 $U$ 的像包含于 $N\subset B[X_J]$，该余式和原式模 $N$ 相同。特别地，在 $\varphi$ 的纤维及各 $\psi_n$ 的纤维，$S_{r^j}$ 的像都生成维数为 $\sigma(j)$ 的齐次部分。

**单项式计数。** 由 IsCutDegree，只需证明 $j\le i$ 时 $|S_{r^j}|\le \sigma(j)$。令 $s=\sigma(j)$，在 $S_{r^j}$ 中选 $s$ 个单项式 $X^{e_b}$，其像构成模 $I_0$ 的齐次部分的一组基。若还有一个未选的 $X^m$，由于 $j\le i$，任何齐次线性组合模 $I_0$ 为零等价于它在所有 $\varphi(P(a))$ 处为零。由 minors_eq_zero_iff 可选 $s$ 个点 $a_\ell$，使 $X^{e_b}$ 在其约化处的求值行列式非零。构造 $g$，以 $(X^m,X^{e_0},\dots)$ 作第一行，以这些单项式在 $P(a_\ell)$ 的求值作余下行。沿第一行展开说明 $g$ 支撑于 $S_{r^j}$，其约化的 $X^m$ 系数恰为上述非零行列式。另一方面，在 $\varphi$ 或任一 $\psi_n$ 下，$s+1$ 个单项式在维数 $s$ 的商空间中线性相关。用同一求值判据，任何再加一点所得的求值行列式都为零，故约化的 $g$ 属于各对应理想。由 $T$ 的定义得 $g\in U$。这样 $g^\varphi$ 的首指数既在 $W$ 也在 $S_{r^j}$，矛盾。

**独立性及理想相等。** 每个纤维中，$S_{r^j}$ 上支撑子模的维数为 $|S_{r^j}|$，而它在商环中生成维数 $\sigma(j)$ 的子空间。由上界，商映射在该支撑子模上单射（disjoint_ker_of_finrank_le）。因此若在 $A$ 上支撑于 $S_{r^j}$ 的多项式在 $T$ 中，它映到每个 $\psi_n$ 纤维都为零。逐系数使用联合单射性 $Z$，原多项式为零。同理，在 $k$ 上支撑于 $S_{r^j}$ 且属于 $I_0$ 的多项式为零。又 $X_c-1\in U$，所以每个总次数至多 $j$ 的多项式可利用 $X_c$ 齐次化到次数 $r^j$（$r>1$），保持它模任一含 $U$ 像的理想的类。接着用生成步骤选标准余式。对 $f\in T$ 在 $A$ 上模 $U$ 取余式，余式属于 $T$，由独立性为零，所以 $f\in U$，得到 $\varphi(T)$ 生成的理想包含于 $I_0$。反过来对 $f\in I_0$ 在 $k$ 上模 $T$ 的扩张理想取余式。由已证包含，余式在 $I_0$ 中，亦为零，故 $f$ 属于扩张理想。

**平坦性。** 对 $A[X_J]/T$ 中任一有限关系 $\sum_\ell b_\ell x_\ell=0$，选代表并取其总次数的共同上界 $j$。同时提升成支撑在同一个 $S_{r^j}$ 的余式 $s_\ell$。$\sum_\ell b_\ell s_\ell$ 属于 $T$ 且有同一支撑限制，故在多项式环中已为零。多项式环作为 $A$ 模自由而平坦，故由 Flat.isTrivialRelation_of_sum_smul_eq_zero，该关系可写成 $s_\ell=\sum_t a_{\ell t}y_t$ 且 $\sum_\ell b_\ell a_{\ell t}=0$ 对每个 $t$ 成立。把 $y_t$ 映入商环，这也给出原关系的平凡分解。Flat.of_forall_isTrivialRelation 完成证明。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean&view=source&end=125#L64)
