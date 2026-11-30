# 子群的商测度与陪集上的积分

在一个轨道上选择质量为一的权重，就可用原空间上的测度表示商积分。对加法群，平移不变性还直接给出字符正交与有限陪集的求和公式。

### L21 Subgroup.Cocpt

子群 $N\subseteq G$ 称为余紧，若存在紧集 $C\subseteq G$，且每个 $g\in G$ 都能左乘某个 $\gamma\in N$ 落入 $C$。等价地，$C$ 与所有左 $N$ 轨道相交。 [Lean 源码 · 用紧代表集定义余紧](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=21#L19)

### L25 Subgroup.FixesLeft

$N$ 左固定 $F$ 表示 $F(\gamma g)=F(g)$ 对所有 $\gamma\in N$、$g\in G$ 成立。 [Lean 源码 · 左作用下的不变性](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=25#L23)

### L28 IsCutoff

设 $H$ 作用在 $X$ 上，$\nu$ 是 $H$ 的测度。可测函数 $\beta:X\to[0,\infty]$ 是截断，若任一 $x$ 都满足 $\int_H\beta(hx)\,d\nu(h)=1$。 [Lean 源码 · 沿每条轨道的质量归一](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=28#L27)

### L32 orbitMeasure

选一条满足归一条件的 $\beta$，以 $\beta$ 为原测度 $\mu$ 的密度，定义轨道测度 $\beta\mu$。对沿轨道恒定的函数，这一测度用来计算商积分。 [Lean 源码 · 用所选截断加权原测度](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=33#L30)

### L37 HasCutoff

该条件断言存在上述可测截断，并把存在性作为后续选择截断的假设。 [Lean 源码 · 给出截断存在的条件](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=38#L35)

### L40 子群在全群上的乘法作用

把 $n\in N$ 当作 $G$ 的元素，以 $g\mapsto ng$ 作用于 $G$。因为包含映射保持乘法与单位元，这满足群作用公理。Lean 直接继承这一子群作用。 [Lean 源码 · 继承子群的乘法群作用](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source#L40)

### L42 子群元素的左乘

子群元素的标量作用取其底层群元素的左乘。所以在 $N$ 作用于 $G$ 时，$n\cdot g$ 与乘积 $ng$ 一致。 [Lean 源码 · 继承左乘的标量作用](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source#L42)

### L46 Subgroup.qms

在轨道测度的定义中令 $H=N$，$\nu$ 取计数测度。归一条件变成 $\sum_{n\in N}\beta(ng)=1$，得到表示 $N\backslash G$ 积分的测度。 [Lean 源码 · 对计数测度使用轨道测度](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=47#L44)

### L53 setIntegral_add_mem

若 $m\in M$，加法平移 $x\mapsto m+x$ 将子群 $M$ 双射到自身，而且保持全群的测度。因此在 $M$ 上换元，$\int_MF(m+x)\,d\nu(x)=\int_M F(x)\,d\nu(x)$。 [Lean 源码 · 平移保测且子群在该平移下不变](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=55#L53)

### L60 setIntegral_char

设 $M$ 开，$\nu$ 是平移不变的 Borel 测度，且 $\chi(x+y)=\chi(x)\chi(y)$。若 $\chi$ 在 $M$ 上恒为一，积分为 $\nu(M)$ 的实数化，测度无穷时按 Lean 的积分约定取零。否则选 $m\in M$ 使 $\chi(m)\ne1$。子群上的平移换元使 $I=\int_M\chi$ 等于 $\int_M\chi(m+x)=\chi(m)I$。由 $\chi(m)-1\ne0$ 得 $I=0$。 [子群上的积分平移不变](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l53-setintegral_add_mem) · [Lean 源码 · 使用子群内的平移比较两个积分](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=63#L57)

### L65 setIntegral_eq_finsum

设环境为 Hausdorff 拓扑加法群，$M$ 紧，$L$ 开。函数 $F$ 取值于实 Banach 空间，在 $M$ 内对 $L\cap M$ 的每个陪集恒定。$M/(L\cap M)$ 是紧离散空间，故有有限个陪集。取代表 $q$，其陪集上的函数值恒为 $F(q)$，而由平移不变性，每个陪集的测度均为 $\nu(L\cap M)$。把积分拆成有限个陪集的和，得到

$$
\int_M F\,d\nu=\nu_{\mathbb R}(L\cap M)\cdot\sum_{q\in M/(L\cap M)}F(q).
$$

这里 $\nu_{\mathbb R}$ 是测度的实数值，乘法为实标量作用。每个陪集是 $M$ 内的可测集，$\nu$ 在紧集上有限，故各常值项可积。 [Lean 源码 · 按有限陪集分解，平移回 $L\cap M$](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=75#L65)
