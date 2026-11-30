# Harish–Chandra 参数、最高权系数与形式度

记 $N$ 为秩，$e_\tau$ 为行列式扭转指数，$\kappa_\tau(h)$ 为高度 $h$ 的列数。参数 $l$ 使用两倍 Harish–Chandra 参数的归一化。定号群上，最高向量的矩阵系数由最低紧型的主子式给出，形式度则由 Schur 正交计算。 [Schur 正交的证明](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l94-schur_orthogonality)

最高向量通过递减排位给出评价点。 [最高向量和参数的定义](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l33-highestvector)

### L16 hcParameter_strictAnti

固定无限位，写

$$
H(p)=2\left(e+\sum_{p<h<N}\kappa(h)\right)+N-1-2p .
$$

从 $p$ 增加到 $p+1$，和式只会减少一项非负的 $\kappa(p+1)$，或在 $p+1\ge N$ 时保持不变。末项另减 $2$，所以相邻值严格递减，从而整个序列严格递减。 [Lean 源码 · 检查相邻参数的严格不等式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=17#L16)

### L19 isHCParam_hcParameter

先给基指标选从 $0$ 到 $N-1$ 的编号，再以 $H(p)$ 赋值。由 L16，这个赋值单射，且每个值按定义来自一个合法的参数位置，故满足 Harish–Chandra 参数条件。 [Lean 源码 · 将标准序列沿有限集编号拉回](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=21#L19)

### L25 hcParameter_eq_of_steps

在 $p+1<N$ 时，$H(p)-H(p+1)=2\kappa(p+1)+2$。若整数序列 $L$ 具有同样的相邻差，则 $L-H$ 在所有合法位置上为常数。已知它在某个位置为零，所以对所有 $p<N$ 为零。 [Lean 源码 · 对差序列归纳证明相邻值不变](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=27#L23)

### L32 highestVector_cyclic

设各位点的参数均单射，$v^+$ 是最高向量，满足 $\langle v^+,v^+\rangle=1$。用 Schur 正交计算

$$
\int f(\rho(x)v^+)\,\langle v^+,\rho(x^{-1})u\rangle\,dx
=D^{-1}f(u).
$$

如果 $f$ 消去最高向量的全部轨道，第一因子恒为零。如果 $u$ 在全部转动后都与最高向量正交，第二因子恒为零。任一条件都给 $f(u)=0$，因为维数 $D$ 非零。 [Lean 源码 · 用 Schur 正交将两个轨道消失条件转成线性泛函消失](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=36#L29)

### L40 IsHCParam.eq_hcParameter

参数条件给每个基指标 $i$ 一个位置 $p(i)<N$，使 $l_i=H(p(i))$。由 $l$ 单射及 $H$ 严格递减，位置映射是 $N$ 元有限集到 $\{0,\ldots,N-1\}$ 的双射。又 $l_j>l_i$ 等价于 $p(j)<p(i)$，所以恰有 $p(i)$ 个更大的值。这说明 $p(i)$ 就是递减排位。 [Lean 源码 · 用参数的严格次序计算更大值的个数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=43#L40)

### L45 IsHCParam.exists_decrPosition_eq

给定 $q<N$，由递减编号双射取排名 $q$ 的指标 $i$。L40 给 $l_i=H(q)$。若 $x<l_i$，则 $l_k>x$ 的集合包含全部 $q$ 个严格超过 $l_i$ 的指标以及 $i$，故其基数严格超过 $q$。 [Lean 源码 · 取目标排位并用集合严格包含比较基数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=48#L45)

### L50 IsHCParam.hasGap

参数条件已给单射。由 L40 和 $H(p)$ 的公式，$l_i+(N-1)$ 为偶数。符号恒为 $1$，所以不同符号之间的间隙条件没有需要检查的指标对。故对任意指定间隙 $c$，该定号参数满足间隙类型条件。 [Lean 源码 · 检查单射和奇偶性，利用定号消去异号条件](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source#L50)

### L54 IsHCParam.lowestKType_eq

定号群的根全为紧根，递减排位为 $p$ 的坐标上，两倍半根和为 $N-1-2p$。最低紧型权由 $\lambda+\rho-2\rho_c$ 给出，而此处 $\rho_c=\rho$，所以是

$$
\frac{l_i-(N-1-2p)}2=e+\sum_{p<h<N}\kappa(h).
$$

参数的奇偶性使上述除以 $2$ 是整除。 [Lean 源码 · 用递减排位计算根和，再代入参数式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=56#L52)

### L61 IsHCParam.gramForm_conjWeylRep_eq_dsCoeff

以各位点的递减排位计算最高向量的 Gram 矩阵系数。最高向量被复共轭固定，而共轭 Weyl 表示是在逐项共轭后的矩阵上应用 Weyl 表示。由主子式乘积公式，系数等于最低紧型权的主子式乘积的共轭。L54 识别该权，紧群上的离散级数系数公式给对应的主子式值。因此

$$
\langle v^+,\rho(x)v^+\rangle
=\prod_\tau\overline{\psi_{l_\tau}(x_\tau)} .
$$

[Lean 源码 · 用置换评价向量的权子式和紧群系数公式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=66#L58) · [Weyl 系数的权子式计算](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l78-weylrep_coeff_eq_prod_weightminors)

### L71 IsHCParam.prod_formalDegree

在 Schur 正交中取所有向量为 $v^+$，泛函取 $\langle v^+,\cdot\rangle$。因为表示保持 Gram 型且 $v^+$ 的范数为 $1$，得到

$$
\int\!|\langle v^+,\rho(x)v^+\rangle|^2\,dx=D^{-1}.
$$

由 L61，被积函数是各位点 $|\psi_{l_\tau}|^2$ 的积。按乘积 Haar 测度分离积分，每个积分的倒数就是该点的形式度。于是形式度的乘积为 $D$。 [Lean 源码 · 将 Schur 平均按位点分开并取倒数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=75#L68)
