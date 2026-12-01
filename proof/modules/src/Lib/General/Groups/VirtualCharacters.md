# 有限群特征标与虚特征标

### L11 IsChar.mul

取特征标分别为 $\chi,\psi$ 的有限维表示。张量积表示的特征标由 `FDRep.char_tensor` 等于逐点乘积 $\chi\psi$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L11)

### L13 isChar_monoidHom

在一维空间 $\mathbb C$ 上令 $g$ 乘 $l(g)$，幺半群同态的法则给出表示结构。由 `Algebra.trace_self_apply`，该乘法算子的迹为 $l(g)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=14#L13)

### L19 virtualChars

设交换半环 $S$ 通过给定代数结构作用在复数上。取所有特征标的 $S$ 线性张成。常函数 $1$ 是一维平凡表示的特征标，故属于张成，乘以标量也得到所有常标量函数。乘法双线性，而两个特征标的积仍是特征标，所以张成对乘法封闭，给出 $S$ 子代数。 [张量积给出特征标的乘积](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean#l11-ischarmul) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=20#L19)

### L23 isChar_of_mem_virtualChars

两个特征标的和由表示的直和给出，因直和算子的迹为两迹之和。零函数由零维表示给出。特征标因此对有限求和及自然数倍封闭，`span_nat_eq` 说明其 $\mathbb N$ 线性张成中的函数仍是特征标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=25#L23)

### L34 IsChar.comp

将给出 $\chi$ 的表示沿 $p:H\to G$ 预合成。它在 $h$ 处的作用算子和原表示在 $p(h)$ 处的相同，故迹是 $\chi(p(h))$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L34)

### L37 IsChar.mem_virtualChars

$\chi$ 按假设属于定义张成时的生成元集合，因此由 `subset_span` 属于虚特征标子代数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L37)

### L39 IsChar.isClassFunction

表示在 $xgx^{-1}$ 和 $g$ 处给出共轭算子。迹在相似变换下不变，故特征标是类函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L39)

### L43 IsChar.exists_finMean_eq_natCast

取给出 $\chi$ 的表示，用 `average_char_eq_finrank_invariants` 将有限群上的特征标均值等同于不变子空间的复维数，因而是一个自然数的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=44#L43)

### L46 IsChar.exists_sum_addChar_zpowers

设 $C=\langle g\rangle$，写成加法群。对每个加法特征 $l:C\to\mathbb C^\times$，令 $m(l)$ 为 $\chi|_C\, l^{-1}$ 的均值所对应的自然数。该乘积是特征标，由 L34、L13 和 L11，故 L43 给出这些自然数。对任意 $u\in C$，将 $m(l)$ 的均值公式代入 $\sum_l m(l)l(u)$ 并交换两个有限求和。内层是 $\sum_l l(u-v)$，由 `sum_apply_eq_ite`，$v=u$ 时为 $|C|$，其余为零。除以均值分母 $|C|$ 即得 $\chi(u)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=50#L46)

### L52 IsChar.apply_inv

在 $\langle g\rangle$ 上用同一组 L46 的系数分别展开 $\chi(g^{-1})$ 和 $\chi(g)$。该群写成加法后取逆对应取负，每个加法特征满足 $l(-u)=\overline{l(u)}$。自然数系数在共轭下不变，故两式相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=53#L52)

### L55 IsChar.isIntegral

由 L46，在 $\langle g\rangle$ 上把 $\chi(g)$ 写成加法特征值的自然数倍之和。每个特征有有限正阶 $n$，故其值的 $n$ 次幂为 $1$，于是该值是首一整数多项式 $X^n-1$ 的根。整元素对自然数倍和求和封闭，给出结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=57#L55)

### L59 IsChar.star

取原表示的对偶。其作用在 $g$ 处的迹等于原表示在 $g^{-1}$ 处的迹。由 L52，这就是 $\overline{\chi(g)}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=60#L59)

### L64 IsChar.exists_classInner_eq

按 `mem_span_set'` 把 $f$ 写成有限和 $\sum_i a_i\psi_i$，其中 $a_i\in S$，$\psi_i$ 是特征标。由 L59、L11 和 L43，$\overline\chi\,\psi_i$ 的均值是自然数 $m_i$ 的复数像。按 `classInner` 的定义展开并将常数系数移出均值，得到 $\operatorname{classInner}(\chi,f)=\operatorname{algebraMap}(\sum_i a_i m_i)$，右边括号内在 $S$ 中计算。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=68#L64)

### L73 comp_mem_virtualChars

设 $p:H\to G$ 为群同态，$H$ 有限。沿 $p$ 预合成是 $S$ 线性的，且每个特征标生成元被送到特征标。由 `mapsTo_span`，$f$ 的像属于 $H$ 上相应的张成。 [限制表示的特征标](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean#l34-ischarcomp) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=74#L73)

### L77 isClassFunction_of_mem_virtualChars

对 $f$ 在特征标张成中的归属用 `span_induction`。生成元由 L39 共轭不变。零函数、逐点相加及乘以 $S$ 标量都保持逐点的共轭不变等式，故 $f$ 为类函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=78#L77)
