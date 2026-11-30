# 形式幂级数代换的链式法则

### L14 mem_range_seriesToCp

来自 $\mathbb C_p$ 的赋值环上的一元级数的每个系数，嵌入 $\mathbb C_p$ 后范数都至多 $1$。反过来，将每个满足此界的系数视为赋值环的元素，在各指数上组装出幂级数。一元指数与单变量多重指数一一对应，逐系数嵌入恰恢复 $f$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=15#L14)

### L17 map_pderiv

逐多重指数比较系数。对指数 $d$，偏导的系数是 $(d_i+1)f_{d+e_i}$。环同态保持乘法与自然数像，故对该系数先取像与先对整级数取像再求偏导相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=18#L17)

### L20 isUnit_integer_iff_norm_eq_one

直接用 `Valued.integer.isUnit_iff_norm_eq_one`。赋值环中的元素及其逆都必须范数至多 $1$，这正等价于该元素的范数为 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=21#L20)

### L23 constantCoeff_linearSeries

`linearSeries` 是各一次变量项的有限和，每项的常数系数均为零，故和的常数系数为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=24#L23)

### L28 pderiv_subst

设被代换的变量只有有限多个，代换族 $a$ 满足 `HasSubst`。要证 $\partial_k(F(a))=\sum_i(\partial_iF)(a)\partial_ka_i$。在系数环取离散拓扑，幂级数取逐系数拓扑。可代换假设使代换关于 $F$ 连续，偏导、乘法与有限求和也连续，故满足等式的 $F$ 构成闭集。多项式在该拓扑中稠密，因此只须对多项式验证。常数两边为零，单变量 $X_i$ 时两边均为 $\partial_k a_i$。等式对和封闭，对积则由两侧的 Leibniz 法则及代换保持乘法得到。按多项式的生成归纳后，由闭性延及所有幂级数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=34#L28)

### L40 jet_subst_linearSeries

记 $G(z)=F(Mz)$。线性代换的常数项为零，故对常数多项式，两边都在原点求值再乘同一常数。两端对 $P$ 都线性。若将 $P$ 乘以第 $k$ 个变量，用 `jet_mul_X` 将它移到级数一侧成为 $\partial_{z_k}$。由 L28，
$$
\partial_{z_k}G=\sum_i M_{ik}(\partial_iF)(Mz).
$$
对每个 $\partial_iF$ 用归纳假设，再把 $\partial_i$ 移回多项式一侧，得到乘子 $\sum_i M_{ik}X_i$，恰为 `linSubst M` 给该变量的像。由多项式归纳成立。 [乘变量与对级数求偏导的对应](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l164-jet_mul_x) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=43#L40)
