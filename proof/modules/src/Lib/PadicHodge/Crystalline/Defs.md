# 晶体表示的固定周期与局部算子

### L16 OverGp

给定素数 $p$ 和群 $\Gamma$，这个类记录群同态 $j:\Gamma\to G_p$，另附一个证明，说明其像在 $G_p$ 中是开子群。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=17#L16)

### L21 GroupOverGp

把群的底类型 $G$、群结构和 $G$ 上的 `OverGp` 结构合装起来，从一个对象即可取出开像同态及其定义域。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L21)

### L32 类型类实例 L32

将一个打包的 `GroupOverGp` 对象视为类型时，直接取它所携带的群的底类型 $G$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L32)

### L36 tensorAction

在 $B$ 上作用 $m$、在 $T$ 上作用 $f$。前者与 $\mathbb Z_p$ 标量交换，后者由限制标量成为 $\mathbb Z_p$ 线性，因此张量积诱导的线性映射在纯张量上为 $b\otimes x\mapsto (m\cdot b)\otimes f(x)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=37#L36)

### L41 fixedPeriods

在 $B\otimes_{\mathbb Z_p}T$ 中取满足下列条件的元素 $x$。沿滤子 $F$，最终所有 $g$ 都满足 $(j(g)\otimes\rho(g))x=x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=42#L41)

### L46 IsAdmissible

用 $B_{\mathrm{cris}}$ 取周期，要求 `fixedPeriods` 给出的固定向量张成整个 $B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$，标量取 $B_{\mathrm{cris}}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L46)

### L49 IsCrystalline

把可容许性条件的滤子取为顶滤子。沿该滤子最终成立就是对每个 $g\in\Gamma$ 成立，因此要求全群的固定向量张成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L49)

### L53 crysCocycles

取所有满足 $1\otimes c(g)=(j(g)\otimes\rho(g))y-y$ 的函数 $c:\Gamma\to T$，其中同一个 $y\in B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ 适用于所有 $g$。零函数可用 $y=0$。两个函数相加时取见证 $y+y'$，因为张量嵌入和群作用都保持加法。对 $a\in R$，令 $M_a$ 为张量积上在 $T$ 因子乘以 $a$ 的映射。$\rho(g)$ 是 $R$ 线性的，故 $M_a$ 与对角作用交换。对原等式施以 $M_a$，便知 $M_a y$ 是 $ac$ 的见证。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=56#L53)

### L60 IsWeilPair

要求 $s^{-1}$ 在 $\overline{\mathbb Q}_p$ 的赋值环的剩余域上诱导 $x\mapsto x^{p^m}$。这给出了 Weil 对的逆 Frobenius 约定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L60)

### L64 isWeilPair_zero_iff

当 $m=0$ 时，$p^m=1$，因此条件就是 $s^{-1}$ 在惯性群中。惯性群对取逆封闭，故等价于 $s$ 在惯性群中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=65#L64)

### L68 χ

定义 $\chi(g)=\chi_p(j(g))$，即 $G_p$ 的 $p$ 进圆分特征与 $j$ 的复合。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L68)

### L70 nearOne

写 $j=\operatorname{toGp}:\Gamma\to G_p$。把 $G_p$ 中单位元的邻域滤子沿 $j$ 拉回到 $\Gamma$，得到 `nearOne`。它以 $j^{-1}(U)$ 为基，其中 $U$ 遍历 $G_p$ 的单位元邻域。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L70)

### L72 eventually_nearOne_apply_eq

对固定 $c\in\overline{\mathbb Q}_p$，由 `isLocallyConstant_smul`，它在 $G_p$ 中的轨道映射局部常值，故将 $c$ 固定的群元构成单位元的一个邻域。沿 $j$ 拉回此邻域，得到在 `nearOne` 中最终有 $j(g)c=c$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=73#L72)

### L77 Dpcris

在 `fixedPeriods` 中取 $B=B_{\mathrm{cris}}$ 并用沿 $j$ 拉回的单位元邻域滤子。所得是对所有映入某个单位元邻域的 $g$ 都固定的向量集合，邻域可依向量选择。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L77)

### L81 IsPotCrys

把 `IsAdmissible` 用于单位元邻域的拉回滤子，要求 $D_{\mathrm{pcris}}(T)$ 在 $B_{\mathrm{cris}}$ 上张成整个周期张量积。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L81)

### L85 HasHodgeTateWeight

规定权为 $u$ 的向量 $y$ 必须对每个 $g$ 满足 $(j(g)\otimes\rho(g))y=\chi_p(j(g))^{-u}y$，这里张量积用 $\mathbb C_p$ 作周期环。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=86#L85)

### L90 hodgeTateMaps

在 $\gamma$ 半线性映射 $f:T\to\mathbb C_p$ 中，取对每个 $x$ 都最终满足 $f(\rho(g)x)=\chi(g)^{-u}j(g)(f(x))$ 的映射，其中最终成立沿 `nearOne` 解释。零映射满足等式，两个映射相加时取各自成立的邻域交集并相加。对 $\overline{\mathbb Q}_p$ 标量 $a$，`eventually_nearOne_apply_eq` 给出 $j(g)$ 最终固定 $a$。把这个条件与 $f$ 在给定 $x$ 处的条件相交，便得到 $af$ 的等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=93#L90)

### L97 jump

取权 $u$ 的半线性映射子空间在 $\overline{\mathbb Q}_p$ 上的 `finrank`，作为该权的跳跃重数。若空间无限维，按 `finrank` 的定义取零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L97)

### L101 HasJumps

对每个整数 $u$，比较在 $\gamma$ 处定义的跳跃重数与 $u$ 在整数多重集 $J$ 中出现的次数，要求相等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L101)

### L105 linearFrob

在 $B_{\mathrm{cris}}$ 线性自同态中用经典选择取一个 $\beta$，要求其在 $D_{\mathrm{pcris}}(T)$ 上等于 $(\varphi^m j(s))\otimes\rho(s)$。有满足条件的自同态时选择满足者，条件无解时经典选择给出任意值。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=106#L105)

### L108 coefEnd

令 $R$ 中的 $r$ 先在 $T$ 上作标量乘法，再将这个 $\mathbb Z_p$-线性算子沿 $B_{\mathrm{cris}}$ 扩张。所得 $B_{\mathrm{cris}}$-线性算子在纯张量上为 $b\otimes t\mapsto b\otimes rt$。原标量作用与 `End.baseChangeHom` 都保持加法、乘法和单位元，故这个合成为环同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=109#L108)

### L113 IsKilledBy

要求表示潜在晶，并要求用 $\beta_{s,m}$ 代入 $P$ 后所得自同态为零。多项式系数 $a\in R$ 通过在张量的 $T$ 因子乘以 $a$ 来作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L113)

### L117 matrixRep

群同态 $r$ 的每个值是可逆矩阵。取其底矩阵，令它从左乘列向量 $R^n$。单位矩阵和矩阵乘法分别给出该作用的单位元法则与复合法则。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L117)
