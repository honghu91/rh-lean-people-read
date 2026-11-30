# 代数自守形式、支撑与不变配对

### L19 sub_one_mem_span_iff_atPlace

设 $g\in K_f$，$y$ 是 $g-I$ 的一个矩阵元。由 $g$ 的整性，$y\in\widehat O_E$。有限阿代尔的主理想判据于是把 $y\in a\widehat O_E$ 化为对每个包含 $a$ 的有限处 $u$ 检查 $v_u(y_u)\le v_u(a)$。逐处投影是环同态，$y_u$ 就是 $g_u-I$ 的相应矩阵元。  [有限阿代尔主理想的赋值判据](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l49-mem_span_iff_valuation_le) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=21#L19)

### L23 inf_supportedOn_le_principalLevel

设 $g\in K_f$，且 $g$ 支撑在 $S\cup\bar S$。若 $u$ 含有 $a$，假设排除 $u\in S$；也排除 $\bar u\in S$，因为对 $\bar u$ 应用假设会给出 $a\notin u$。故 $g_u=I$，$g_u-I$ 各项的赋值均为零，满足 L19 的不等式。于是 $g-I$ 的每个矩阵元都在 $a\widehat O_E$，这正是主同余层的成员条件。  [主同余层](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l63-principallevel) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=26#L23)

### L28 block_embFin

标准空间的有限嵌入逐项把 $E$ 中的系数映入有限阿代尔。按 $\varepsilon$ 重排矩阵指标及组成 $\operatorname{diag}(\gamma,1)$ 都与这个映射交换，因为它保持 $0$、$1$，也与取子矩阵交换。逐项比较即得等式。  [标准空间上的有限嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l190-stdspace_embfin) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=30#L28)

### L37 Space.forms

在有限阿代尔群 $G_f$ 上取值于权空间的函数中，取右稳定子为开的函数，并要求对有理 $\gamma$ 满足 $f(\operatorname{embFin}(\gamma)g)=\rho_\kappa(\gamma)f(g)$。这是平滑函数空间与协变条件空间的交。  [平滑形式的定义](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l26-smoothform) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source#L37)

### L41 Space.formTranslation

令 $\pi(a)f(g)=f(ga)$。有理左作用与右平移交换，所以协变条件保持。新右稳定子是原来右稳定子经 $a$ 共轭所得的开子群，故平滑性也保持。右正则作用因此限制成形式空间上的表示。  [平滑形式的右平移表示](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l29-smoothformrep) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=42#L41)

### L47 pairing_mem_smoothInvariants

令 $b(g)=B(\phi(g),\psi(g))$。有理左乘同时以 $\rho_\kappa(\gamma)$ 作用在两个入参上，$B$ 的不变性给出 $b(\operatorname{embFin}(\gamma)g)=b(g)$。两形式右稳定子的交为开子群且固定 $b$，所以 $b$ 的稳定子也开。由此 $b$ 是平滑的左 $\Gamma_f$-不变函数。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=49#L47)

### L54 smoothPairing

把上一节的 $b$ 代入以 $K_f$ 归一化的类积分。逐点配对在第一变量对加法可加、把数乘 $c$ 变成数乘 $\sigma(c)$，在第二变量复线性。类积分保加法，且与复数乘法这个加法映射交换。因此积分后的配对仍具有相应的半线性和线性。  [类积分保加法及与加法映射交换](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l176-classintegral_add "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=56#L54)

### L58 smoothPairing_formTranslation

将两形式同时右平移 $a$ 后，被积函数由 $b(g)$ 变成 $b(ga)$。取类积分的平移公式中的加法映射为恒等，得到积分不变，从而配对不变。  [类积分的右平移公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l180-map_classintegral) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean&view=source&end=59#L58)
