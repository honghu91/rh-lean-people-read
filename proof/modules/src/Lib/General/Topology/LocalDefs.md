# Schwartz–Bruhat 函数与局部导子

### L18 schwartzBruhat

给定拓扑空间 $X$ 及集合 $s$。取在 $X$ 上局部常值、具紧支撑且在 $s$ 外为零的复函数。零函数满足这些条件。有限线性组合仍局部常值，其支撑包含在原紧支撑的有限并内，并在 $s$ 外为零，所以这些函数组成复线性子空间。 [Lean 源码 · 定义函数空间并检查线性组合封闭](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=20#L16)

### L22 schwartzBruhat.comp

设 $X$ Hausdorff，$f:Y\to X$ 连续且有连续左逆 $g$。$f$ 的像是 $fg$ 的不动点集，故为闭集。$f$ 在其像上同胚，故原函数的紧支撑沿 $f$ 拉回是紧支撑。局部常值由连续复合保持。若 $\phi(f(y))\ne0$，则 $f(y)\in s$，由 $g(s)\subseteq t$ 和 $g(f(y))=y$ 得 $y\in t$。这些条件给 $\phi\circ f\in\operatorname{SchwartzBruhat}(t)$。 [Lean 源码 · 用连续左逆得到闭嵌入并传递支撑](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=25#L22)

### L27 schwartzBruhat.isLocallyConstant_curry

设 $f_\gamma:Y\to X$ 有左逆 $g_\gamma$，两族对参数与点联合连续，$\phi$ 局部常值且有紧支撑 $C$。固定 $\gamma_0$。考虑 $(a,b,x)\mapsto\phi(f_a(g_b(x)))$，以复值空间的离散拓扑读局部常值。对 $a,b$ 充分接近 $\gamma_0$，紧性给出该值在整个 $C$ 上统一等于在 $(\gamma_0,\gamma_0)$ 处的值。

若 $\phi(f_b(y))\ne0$，则令 $x=f_b(y)\in C$，并用 $y=g_b(x)$。由上述一致性，以 $(a,b)$ 与 $(b,b)$ 比较得到 $\phi(f_a(y))=\phi(f_b(y))$。若 $\phi(f_a(y))\ne0$ 可对调 $a,b$，而两值都零时等式自然成立。因此在 $\gamma_0$ 的同一个邻域，整份拉回函数对参数恒定。 [Lean 源码 · 在紧支撑上得到一致邻域并用左逆比较拉回函数](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=33#L27)

### L37 integral_mem_of_isLocallyConstant

设参数空间紧，测度有限，$f$ 是取值为复函数的局部常值族。局部常值及紧性使其值域有限，每个取值的原像可测。于是逐点积分等于对这些有限取值求和，每项的系数是对应原像的测度。若每个取值都在复线性子空间 $P$，有限线性组合仍在 $P$。 [Lean 源码 · 按有限值域分解积分并用线性封闭性](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=42#L37)

### L47 SemilocalField

这是有限多个非阿基米德局部域的乘积满足的一组条件。$F$ 是局部紧的可分完备可度量交换拓扑环，配有 Borel 加法 Haar 测度。指定紧开子环 $\mathcal O$，其测度为 $1$。指定 $\varpi\in\mathcal O$，要求它在 $F$ 中可逆，且其正整数次幂趋于零。还要求 $\mathcal O$ 在 $F$ 中满足赋值对条件。 [赋值对的定义](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l382-isvaluationpair) · [Lean 源码 · 半局部域的环、测度和整数子环条件](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=56#L44)

### L61 IsIntegralUnit

称 $x$ 为整数单位，条件是 $x\in\mathcal O$，且存在 $s\in\mathcal O$ 使 $sx=1$。因系数环交换，这就给出 $\mathcal O$ 内的双侧逆。 [Lean 源码 · 定义整数单位](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=61#L60)

### L64 invOnUnits

在整数单位处取 $\chi(x)^{-1}$，在其他点取零，得到定义在整个 $F$ 上的截断逆角色。 [Lean 源码 · 带整数单位条件的逆角色](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=64#L63)

### L68 TameLocalChar

给定 $\chi$，温和条件提供有限剩余环 $R$ 和满射约化 $\pi:\mathcal O\to R$，其核是 $\varpi\mathcal O$。还要有 $R$ 上的本原乘法角色 $\eta$。在整输入上要求 $\eta(\pi(x))$ 等于前述截断逆。因而整数单位的逆角色在这个有限商上可读，非单位的剩余类给零。 [数学证明 · 乘法角色本原性的条件](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l36-isprimitivemulchar) · [Lean 源码 · 温和特征标的约化与本原角色字段](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=72#L66)

### L77 isIntegralUnit_iff_isUnit

对 $u\in\mathcal O$，若其在 $F$ 中的值有一个仍在 $\mathcal O$ 的逆，可把逆提升为子环元素，子环乘积等式随包含映射的单射性成立。反过来，把子环内的单位及其逆嵌入 $F$，就给出整数单位条件。 [Lean 源码 · 沿整数子环的包含映射识别同一单位条件](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=78#L77)

### L81 HasIntegralConductor

加法字符 $\psi$ 的整数环导子条件要求它连续，并要求 $t\mathcal O$ 上的恒等条件 $\psi(ts)=1$ 对所有 $s\in\mathcal O$ 成立，当且仅当 $t\in\mathcal O$。也就是 $\mathcal O$ 在由 $\psi$ 给出的乘法配对下等于自身的零化子。 [Lean 源码 · 定义加法字符的整数环导子](/?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean&view=source&end=82#L80)
