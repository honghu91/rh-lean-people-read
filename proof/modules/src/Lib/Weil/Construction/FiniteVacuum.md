# 有限整格的自对偶性与真空函数

写 $K=\widehat{\mathcal O}_E^{\,n}$，$\tau$ 是有限整阿代尔迹一元，$\psi_0$ 是归一化有限字符。有限 Heisenberg 字符为 $\beta(x,y)=\psi_0(y^*x/2)$，真空函数是 $\operatorname{semichar}(x)$ 在 $K$ 上的限制，再在外面延拓为零。 [数学证明 · 有限 Heisenberg 字符及真空定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l80-finheis)

### L15 stdLattice.isOpen_stdLattice

有限整阿代尔环是开子群。取有限多个坐标的直积，仍为开子群，故标准整格 $K$ 开。 [Lean 源码 · 由标量整环开放得到向量整格开放](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source#L15)

### L21 stdLattice.mem_stdLattice

标准整格的成员条件是在每个向量坐标都属于整阿代尔环。 [Lean 源码 · 展开整向量定义](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source#L21)

### L23 stdLattice.isCompact_stdLattice

每个坐标的整阿代尔环紧，取积后由乘积紧性得到整格紧。 [Lean 源码 · 逐坐标应用整环紧性](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=24#L23)

### L30 latticeMeasure

标准整格紧且开，尤其有非空内部。以它为归一化紧集取有限向量加法群的 Haar 测度，定义格测度。 [Lean 源码 · 对紧开整格取归一化 Haar 测度](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=32#L28)

### L34 latticeMeasure_stdLattice

Haar 测度以标准整格为归一化集，所以该格的测度等于 $1$。 [Lean 源码 · 应用归一化 Haar 的自测度公式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=35#L34)

### L37 stdLattice.star_mulVec_dot_mulVec

有限酉群的标准型是单位矩阵。由 $g^*g=1$，$(gx)^*(gy)=x^*g^*gy=x^*y$。 [Lean 源码 · 用有限酉矩阵的保型性质](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=38#L37)

### L43 stdLattice.smul_mem_stdLattice

整标量与整向量各坐标的乘积仍整，故整格在整标量下封闭。 [Lean 源码 · 对每个坐标使用整环乘法封闭性](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=44#L42)

### L46 stdLattice.dot_mem

整格内两个向量的共轭点积是各坐标的共轭乘积之和。整环在共轭、乘法和有限加法下封闭，故点积整。 [Lean 源码 · 逐项验整后取有限和](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=47#L46)

### L51 stdLattice.semichar_add

记 $s(x)=\psi_0(\tau x^*x/2)$。展开 $s(x+y)$，再用 $\tau+\bar\tau=1$，则 $s(x)s(y)\beta(x,y)/s(x+y)$ 的字符参数是 $\tfrac12(\bar\tau y^*x-\tau x^*y)$。它与 $\bar\tau y^*x$ 之差为一个数与其共轭的和，故两者有相同字符值。因此

$$
s(x)s(y)\beta(x,y)=\psi_0(\bar\tau\,y^*x)s(x+y).
$$

[数学证明 · 字符忽略共轭和](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l66-psi₀_congr) · [Lean 源码 · 展开二次型的交叉项并合并相位](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=53#L51)

### L55 stdLattice.finVac_add

设 $y\in K$。若 $x\notin K$，则 $x+y\notin K$，等式两侧均为零。若 $x\in K$，则 $y^*x$ 整，而 $\bar\tau$ 也是整元，半字符加法式中的相位为 $\psi_0(\bar\tau\,y^*x)=1$。于是 $\mathrm{finVac}(x)\mathrm{finVac}(y)\beta(x,y)=\mathrm{finVac}(x+y)$。 [半字符加法式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l51-stdlatticesemichar_add) · [Lean 源码 · 用整格平移保持支撑并消去整字符](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=57#L55)

### L59 stdLattice.semichar_mul_self

对整向量 $y$，用真空加法式处理 $-y$ 与 $y$。和为零，$\beta(-y,y)=1$，而半字符只依赖 $y^*y$，故在正负参数上相等。于是 $s(y)^2=1$。 [Lean 源码 · 对相反向量应用真空加法式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=60#L59)

### L62 stdLattice.mem_stdLattice_iff_psi₀

若 $x\in K$，则所有 $y\in K$ 均使 $y^*x$ 为整元，故 $\psi_0(y^*x)=1$。反过来，固定坐标 $i$，令 $y$ 仅在此处取任意整元 $a$ 的共轭，其余坐标为零。于是 $\psi_0(a x_i)=1$ 对所有 $a\in\widehat{\mathcal O}_E$ 成立。归一化字符下整阿代尔环的零化子就是它自身，故 $x_i$ 整。逐坐标得到 $x\in K$。 [归一化字符下整阿代尔环的自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi%E2%82%80_mul_eq_one_iff) · [Lean 源码 · 逐坐标用字符对偶推出整性](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=64#L62)

### L66 integral_psi₀_stdLattice

在 $K$ 上积分字符 $y\mapsto\psi_0(x^*y)$。若它平凡，积分为 $\operatorname{vol}(K)=1$。否则取它在其上不等于 $1$ 的格向量。沿该向量的平移保持 Haar 测度和 $K$，又使积分乘上该字符值，故积分为零。交换配对的两变量使字符值变为其逆，由整格的自对偶性，平凡性等价于 $x\in K$。 [整格的自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [开子群上的字符积分](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l60-setintegral_char) · [Lean 源码 · 用开子群上的字符积分公式和自对偶性](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=68#L66)

### L70 stdLattice.isVacuum_finVac

设 $e=\mathrm{finVac}$。它在紧开整格上是连续的半字符，其余处为零，故连续且可积。零点取 $1$，二次参数使它为偶函数。整格内 $s(y)^2=1$，所以 $e$ 实值。还要证真空的扭卷积等式。对被积项

$$
e(z)\,\beta(z,y)\,\beta(z+y,x)\,e(x-y-z)
$$

只需在 $z\in K$ 计算。此时用 $e(x-y-z)=e(x-y)e(-z)\beta(x-y,-z)$，且 $e(z)e(-z)=1$。合并字符得到

$$
\frac{e(x-y)}{\beta(x,y)}\psi_0(x^*z).
$$

在 $K$ 上积分，字符平均公式给出上式的常数因子乘 $1_K(x)$。若 $x\notin K$，积分和 $e(x)e(y)$ 均为零。若 $x\in K$ 但 $y\notin K$，则 $x-y\notin K$，两者仍为零。若 $x,y\in K$，对 $y,x-y$ 应用真空加法式。双字符的交替性给出 $\beta(y,x-y)=\beta(x,y)^{-1}$，且 $e(y)^2=1$，故 $e(x-y)/\beta(x,y)=e(x)e(y)$。这就证明了真空再生等式。 [整格上的字符平均](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l66-integral_psi%E2%82%80_stdlattice) · [真空函数的加法式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l55-stdlatticefinvac_add) · [Lean 源码 · 验证连续实偶性并把扭卷积化成整格字符平均](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean&view=source&end=80#L70)
