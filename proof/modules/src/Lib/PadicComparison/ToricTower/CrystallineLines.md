# 周期数列与晶体测试上的根系直线

### L24 periodicSeq

取这样的 $R$ 值数列。对充分大的 $n$，整个数列以 $n!$ 为周期。对有限个数列可取共同的充分大 $n$，此时逐点和、积、负数仍有同一周期。常数列对每个 $n$ 都具有这个周期，因此构成子代数。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=26#L24)

### L31 periodicSeq.shift

平移定义为 $(\gamma f)(k)=f(k+1)$，保留原来的每个周期。逐点运算表明平移是 $O^\flat$-代数自态射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=33#L31)

### L35 类型类实例 L35

自然数的阶乘始终为正，所以 $n!$ 非零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source#L35)

### L37 periodicSeq.mem_of_periodic

当 $m\ge n>0$ 时，$n\mid m!$。把周期 $n$ 迭代 $m!/n$ 次，得到 $m!$ 也是周期。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=38#L37)

### L43 periodicSeq.koszulExact_shift

在张量前构造分裂短正合列 $R\to\mathrm{periodicSeq}(R)\xrightarrow{\gamma-1}\mathrm{periodicSeq}(R)$。常数包含由在 $0$ 处取值分裂。对 $f$ 的右逆取 $F(k)=\sum_{j<k}f(j)$，差分等于 $f$。若 $f$ 有周期 $n!$，则 $F(k+n!)-F(k)$ 是一个周期的和，与 $k$ 无关。特征为 $p$，重复 $p$ 次得 $pn!$ 为 $F$ 的周期，由 mem_of_periodic 得 $F$ 属于所需代数。对任一数列，差分再取累积和给出原数列减去其起始常数。所有分裂恒等式因而成立。对任意 $M$ 张量保留分裂，经 ab_exact_iff 得单射、固定点在像中以及差分满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=53#L43)

### L58 periodicSeq.exists_eq_eval

取共同周期 $N!$。若每个 $k<N!$ 都有某个 $w_{i(k)}$ 不满足所求的等式，则这些非零差的积在整环 $D$ 中非零。该积是数列 $\prod_{k<N!}(w_{i(k)}-w_{i(k)}(k))$ 的 $\psi$ 像。对任意下标 $x$，取因子 $k=x\bmod N!$，由周期性其值为零，故整个数列为零，矛盾。于是有一个 $k$ 对所有 $i$ 成立。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=63#L58)

### L68 periodicSeq.existsUnique_hom

对 $n$ 写 $t_n=1/n!$。由于 $u(1)=r(1)\ne0$，在 $E$ 的分式域中 $u(t_n)/r(t_n)$ 是 $n!$ 次单位根。$\zeta(t_n)$ 是原根，故存在唯一的 $0\le a_n<n!$ 使 $u(t_n)=\zeta(t_n)^{a_n}r(t_n)$。任意固定非负有理数 $t$ 在 $n$ 充分大时是 $t_n$ 的自然数倍，于是 $u(t)=\zeta(t)^{a_n}r(t)$。

若数列 $y$ 有周期 $N!$，则对充分大的 $n$ 把上一性质应用于 $t_N$，可在整环中消去 $r(t_N)$，由原根性得到 $a_n\equiv a_N\bmod N!$，所以 $y(a_n)=y(a_N)$。定义 $\varphi(y)=f(y(a_N))$。用共同的充分大 $n$ 同时计算各输入及其和、积，由逐点运算得环同态，并显然延拓 $f$。对 $x_t$ 代入假设和上面的稳定等式，得 $s(\varphi(x_t))=u(t)$。若 $\psi$ 是另一延拓，应用 exists_eq_eval 同时评价 $y$ 和 $x_{t_N}$。第二个等式决定该下标模 $N!$ 为 $a_N$，第一个等式便给 $\psi(y)=\varphi(y)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=86#L68)

### L93 PadicTest.isLine_rootSystems

为单位 $v$ 取兼容的正有理次根 $r$，并取 untilt 的一组原像。令 $\zeta(t)$ 为标准根单位特征，对每个 $t$ 取升到倾斜环的周期数列 $x_t(k)$，其 untilt 为 $\zeta(t)^k r(t)$。它有周期 $\operatorname{den}(t)$。倾斜环的 Frobenius 是逐点双射并保留周期，故其周期数列代数 $P$ 完美。

给定 $O^\flat$ 代数映射 $\phi:P\to D^\flat$，限制到常数列，再由倾斜的满忠实性得到测试态射 $f:c\to D$。根系取 $t\mapsto\operatorname{untilt}(\phi(x_t))$。逐个目标分量用 exists_eq_eval 同时评价有关数列，因此逐项成立的 untilt 乘法关系仍成立，包括根系的乘法、单位和在 $1$ 处等于 $f(v)$。反向给 $f$ 和这样一个根系。对目标的每个整环分量用 existsUnique_hom，从常数列及给定根系唯一决定周期数列映射。原根的阶保持，因为 $O_C$ 到该分量的映射单射。若核含非零元素，则它含某个 $p$ 的幂，与该分量的 $p\ne0$ 矛盾。由倾斜与积的相容性合并分量，得到唯一的 $\phi$。两构造自然，得到根系函子的表示。 [有限组周期数列的共同求值](/proof/notes?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean#l58-periodicseqexists_eq_eval) · [从根系唯一确定周期数列映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean#l68-periodicseqexistsunique_hom)

在该表示下，平移数列给根系乘 $\zeta$，由平移后的逐项 untilt 公式验证。表示及 homTiltIso 给出平坦换基。将假定的 IsAcyclicOnPerfect 应用到 $P$，并以周期数列的 koszulExact_shift 处理平移，用 IsLine.of_acyclic 得根系的同伦商具有所需的上同调。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=138#L93)

### L146 rootSystemsAreLines_crysTest

取 $t\in A$ 代表除幂商中的单位，令 $X^a$ 为 $A[\mathbf Q_{\ge0}]$ 的幺半群基，$z=t-X^1$。把指数唯一写作 $a+n$，其中 $0\le a<1$、$n\in\mathbf N$。由 exists_preEnvelope_basis，完备化前有基 $X^a z^{[n]}$，满足 $n!z^{[n]}=z^n$。完备得到除幂包络 $E$。在 $E$ 的除幂商内 $X^1=t$，故 $a\mapsto X^a$ 给出通用根系。 [除幂包络的基](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l20-exists_preenvelope_basis)

任取目标晶体代数 $D$、$A\to D$ 和除幂商中的根系。用 monoidHom_lift_bijective 唯一提升根系至 $D$ 的乘法幺半群，得到幺半群代数到 $D$ 的映射。根系在 $1$ 处的关系使 $z$ 进入 $\mathfrak d(D)$，再用包络的 existsUnique_lift 唯一延拓。反过来每个延拓还原原基环箭头和根系。这给出逐点双射并把根系扭转识别为 $A$ 代数自态射 $\gamma$，满足 $\gamma(X^a)=e(a)X^a$，其中 $e(a)$ 是周期环中相应标准根的 Teichmüller 像。该式在商中成立，由根系提升唯一性得原式。 [从除幂商唯一提升根系](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l37-iscompletetorsionfreemonoidhom_lift_bijective)

应用 koszulExact_pd_line。除幂基和完备化由上述构造给出。$X^1$ 在除幂商中为单位，商映射反映单位，故在 $E$ 中仍为单位。取 $q=\mu=e(1)-1$，周期环假设给出 $p^3\mid q$ 且 $q$ 在 $B_{\mathrm{cris}}$ 中为单位。若 $0<a<1$ 且 $a=m/d$ 既约，$d>1$，令 $x=e(1/d)$。于是 $e(a)-1=(x-1)\sum_{i<m}x^i$ 且 $\mu=(x-1)\sum_{i<d}x^i$。$\sum_{i<d}x^i$ 来自被 $\theta$ 消去的几何和，由周期环假设，其像被 $p$ 整除。$\sum_{i<m}x^i$ 在除幂商中为单位，因为对应的是原 $d$ 次根，且 $(m,d)=1$。由商映射反映单位，它在 $A_{\max}$ 中仍为单位。因此 $p(e(a)-1)\mid\mu$。应用正合引理，再用晶体可表函子的高次上同调消失及 IsLine.of_acyclic，将结论传给根系的同伦商。 [晶体周期环的假设](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l28-crysperiodalgebra) · [除幂直线的 Koszul 正合性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l45-koszulexact_pd_line) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FToricTower%2FCrystallineLines.lean&view=source&end=184#L146)
