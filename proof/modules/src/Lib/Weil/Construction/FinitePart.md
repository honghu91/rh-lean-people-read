# Weil 表示的有限部分与整格不变向量

记 $K=\widehat{\mathcal O}_E^n$ 为标准有限整格，$e$ 为阿代尔真空，$R_f(z)=\operatorname{semichar}(z)\varrho(\operatorname{finVec} z)$ 为经相位修正的有限位移。$P^\infty$ 为无穷真空投影，$P^S$ 为有限位置上的平均。 [数学证明 · 位移、有限投影和秩一真空投影](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean)

### L18 Space.finitePart

有限部分 $\mathcal W_f$ 定义为所有 $R_f(z)e$ 张成的复向量子空间，其中 $z$ 遍历有限阿代尔向量。每个元素是有限线性组合。 [Lean 源码 · 以有限真空位移的张成空间定义有限部分](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=18#L16)

### L20 Space.vacElem_mem_finitePart

$R_f(0)$ 是恒等算子，因此 $e=R_f(0)e$ 本身属于生成族。 [Lean 源码 · 取零位移得到真空](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=20#L20)

### L22 Space.finHeisOp_mem_finitePart

有限位移的乘法给出 $R_f(x)R_f(z)e=\lambda(x,z)R_f(x+z)e$，其中 $\lambda$ 是复标量。每个生成元都映入 $\mathcal W_f$，再由算子的线性得到 $R_f(x)\mathcal W_f\subset\mathcal W_f$。 [数学证明 · 有限位移的乘法公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l32-spacefinheisop_finheisop) · [Lean 源码 · 对张成空间作归纳](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=23#L22)

### L28 Space.rho_finVec_mem_finitePart

半特征标取单位模，故 $\varrho(\operatorname{finVec} x)f=\operatorname{semichar}(x)^{-1}R_f(x)f$。右侧由 L22 落在复子空间 $\mathcal W_f$。 [Lean 源码 · 约去有限位移的非零相位](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=29#L28)

### L31 Space.projReal_of_mem_finitePart

$P^\infty e=e$，且实投影与每个有限位移 $R_f(z)$ 交换。因此 $P^\infty$ 固定每个 $R_f(z)e$，由线性固定其张成空间。 [数学证明 · 无穷积分与有限位移交换](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l106-spaceintegrated_finheisop) · [Lean 源码 · 将真空的无穷投影恒等式扩到有限部分](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=32#L31)

### L36 Space.isLocallyConstant_rho_finVec

仅需对生成元 $f=R_f(z)e$ 证明局部常值，因为有限线性组合可取各邻域的交。记 $U(x)=\varrho(\operatorname{finVec}x)$，$\sigma(x)=\operatorname{semichar}(x)$，$\beta_f$ 为归一化有限坐标的 Heisenberg 双字符。固定 $x$，令 $d$ 邻近 $x$，写 $k=x-d$。可要求 $k\in K$，因为 $K$ 开。整格固定真空，故 $\sigma(k)U(k)e=e$。于是

$$
U(d+z)e=\sigma(k)\beta_f(d+z,k)\,U(x+z)e.
$$

再分别展开 $U(x)R_f(z)e$ 和 $U(d)R_f(z)e$，两者只差标量

$$
\frac{\beta_f(x,z)}
{\beta_f(d,z)\sigma(k)\beta_f(d+z,k)}.
$$

这些因子都由有限局部常值加性字符 $\psi_0$ 复合连续的多项式参数给出。因此可再缩小 $x$ 的邻域，使比例等于 $d=x$ 时的 $1$。于是 $U(d)f=U(x)f$ 在该邻域恒成立。 [数学证明 · $\psi_0$ 的局部常值性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l107-islocallyconstant_psi₀) · [数学证明 · 整格固定真空](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l131-spacefinheisop_vacelem) · [Lean 源码 · 选取整格与相位同时稳定的邻域](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=45#L34)

### L47 Space.projOn_mem_finitePart

$P^S e=e$。有限投影公式将 $P^S R_f(z)e$ 写成同一生成元乘一个整盒指标，仍在 $\mathcal W_f$ 中。投影线性，故保持有限部分。 [数学证明 · 有限投影乘整盒指标](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l149-spaceprojon_finheisop) · [Lean 源码 · 在生成元上检验有限投影](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=48#L47)

### L52 Space.omega_mem_finitePart

有限酉元 $g$ 的真空公式将 $\omega(1,g)e$ 写成有限个 $R_f(gy)e$ 的线性组合，故它在 $\mathcal W_f$ 中。由协变公式，$\omega(1,g)R_f(z)e=R_f(gz)\omega(1,g)e$，再用 L22 得每个生成元的像仍在子空间。线性给出 $\omega(1,g)\mathcal W_f\subset\mathcal W_f$。 [数学证明 · 有限酉元的真空陪集和](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l215-spaceomega_vacelem_sum) · [Lean 源码 · 将 Weil 不变性传到全部生成元](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=53#L50)

### L57 Space.exists_eq_smul_omega_vacElem

设 $f\in\mathcal W_f$，且每个 $R_f(gy)$ 在 $y\in K$ 时都固定 $f$。置 $u=\omega(1,g^{-1})f$。L52 给出 $u\in\mathcal W_f$，Weil 协变性给出 $R_f(y)u=u$。对 $K$ 取 Haar 平均，得 $P^{\rm all}u=u$。由 L31，$P^\infty u=u$。联合投影为 $\langle e,u\rangle e$，于是 $u=\langle e,u\rangle e$。作用 $\omega(1,g)$ 得

$$
f=\langle e,\omega(1,g^{-1})f\rangle\,\omega(1,g)e.
$$

[数学证明 · 无穷与有限联合投影的秩一公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l100-spacedatainner_vacelem_smul_vacelem) · [Lean 源码 · 将整格不变性拉回并读取真空系数](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=61#L55)

### L65 Space.eventually_omega_eq_self

先取 $f=R_f(z)e$。有限整格稳定子的标准紧开群 $K_f$ 含单位元，并由 $P^{\rm all}e=e$ 及整稳定子作用公式固定 $e$。对于 $k\in K_f$，$\omega(1,k)f=R_f(kz)e$。由 L36，$U(kz)e$ 在 $k=1$ 的某个邻域恒等于 $U(z)e$。相位同样保持，因为有限酉作用保持 $\operatorname{semichar}$ 的二次型。故某个单位元邻域内 $\omega(1,k)f=f$。一个有限线性组合只用有限个这样的邻域，取交即可。 [数学证明 · 有限整稳定子固定投影后的向量](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l205-spaceω_of_mem_kf) · [Lean 源码 · 对生成元取开邻域再延伸至有限线性组合](/?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean&view=source&end=69#L63)
