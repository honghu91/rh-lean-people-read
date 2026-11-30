# 反圆分特征、局部常值余循环和奇部的定义

### L23 UnramCMField

这个类型类组合三个已给结构。$E$ 嵌在 $\Omega$ 中，是 CM 数域，并具有源码的 `StablyUnram` 性质。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L23)

### L26 ellVal

若 $\|x\|=0$，取扩展非负实数的 $\infty$。否则取 $-\log_\ell\|x\|$ 转成扩展非负实数，因此负值截为 $0$。这使 $\ell$ 的值归一化为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L26)

### L29 cmConj

对 $\mathbb Q$ 的实无限处，应用 `exists_isComplexConj` 取得绝对 Galois 群中一个复共轭，用选择的元素定义 $c$。 [复共轭的存在性](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l265-exists_iscomplexconj) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L29)

### L33 isComplexConj_cmConj

L29 的存在性引理同时给出见证的性质，即某个嵌入 $j:\Omega\to\mathbb C$ 满足 $j(cx)=\overline{j(x)}$ 对每个 $x$ 成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L33)

### L36 placesDividing

取所有其素理想包含整数 $N$ 的有限处，故这是 $N$ 上方的有限处集合。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L36)

### L38 类型类实例 L38

由 `finite_natCast_mem`，因为素数 $\ell$ 非零，含 $\ell$ 的有限处组成有限集。将这一有限性转为该集合子类型上的有限枚举实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L38)

### L42 cmConj_cmConj

由 L33，复共轭 $c$ 的平方为单位元。将该群元素等式作用在 $x$ 上，恰得 $c(cx)=x$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L42)

### L46 cmConj_algebraMap

用 L33 取使 $c$ 成为复共轭的嵌入 $j:\Omega\to\mathbb C$。其与 $E\hookrightarrow\Omega$ 的复合是 $E$ 的复嵌入，故把 CM 域的 $\bar x$ 送到 $x$ 的复共轭像。由于 $j$ 单射，$c$ 在 $E$ 上限制为既定共轭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=47#L46)

### L51 conjGal

令 $\theta(g)=cgc^{-1}$，用 $c^{-1}=c$。L46 说明 $c$ 保持 $E$，故若 $g$ 固定 $E$，$\theta(g)$ 也固定 $E$。再由两中间的 $c^{-1}c$ 相消，$\theta(gh)=\theta(g)\theta(h)$，得到所需群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=52#L51)

### L56 IsFromU1

除了要求 $\chi$ 局部常值，还要求存在有限伊代尔特征 $\eta$，在主伊代尔上平凡。对在 $S\cup\bar S$ 外各分量为单位，且在 $I\setminus(S\cup\bar S)$ 处模极大理想同余 $1$ 的伊代尔，也要求 $\eta$ 平凡。最后，若 $[g]=\operatorname{Art}(x)$，则 $\chi(g)=\eta(x/\bar x)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=60#L56)

### L64 twistRep

先逐项用环同态 $e$ 改变 $\rho$ 的矩阵系数，再乘标量 $\psi(g)$。矩阵系数换基映射保留矩阵乘法，而来自交换环的标量可与矩阵相乘并交换，故此映射是表示。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=65#L64)

### L71 locConst

取局部常值函数组成的子模。零函数局部常值。对同一点取两函数的常值邻域之交，证明和仍为局部常值。任一固定标量乘法复合也保留局部常值性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=72#L71)

### L76 selmerModule

对取值于 $B^n$ 的局部常值函数，要求满足三族线性关系。余循环关系给 $c(gh)=c(g)+\rho(g)c(h)$，惯性上的单点评价关系给 $c|_{\mathrm{Ine}(S^\complement)}=0$，并且还须满足 $L$ 中的关系。具体成员判据由 `mem_selmerModule_iff` 给出。 [Selmer 模的成员判据](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerMembership.lean#l17-mem_selmermodule_iff) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L76)

### L83 cycInv

将 $\ell$ 进圆分特征延到系数环 $\Lambda$ 的单位群，取其值的逆，再忘掉单位结构视作 $\Lambda$ 中的元素。逆映射在交换单位群中是同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L83)

### L87 tateTwist

将 L83 的字符取第 $e$ 次幂，再视为一阶标量矩阵，得到作用为 $\operatorname{cyc}^{-e}$ 的秩一表示。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source#L87)

### L91 shaLocalSet

对所有处 $A$ 满足 $|\,\ell\,|_A<1$ 取并。若 $e=0$，取各处惯性群。若 $e\ne0$，取各处分解群中圆分特征为 $1$ 的元素。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=92#L91)

### L96 shaOdd

在系数 $\Lambda/\ell^\nu\Lambda$ 的 L87 扭曲表示上，先取 $S$ 为 $\ell$ 上方处集且无额外关系的 Selmer 模。再要求在 L91 的集合上消失。当 $e\ne0$ 时，额外要求位于 $1+\text{沿共轭拉回}$ 的核，即 $z(g^c)=-z(g)$。两个零条件通过子模相交施加。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean&view=source&end=97#L96)
