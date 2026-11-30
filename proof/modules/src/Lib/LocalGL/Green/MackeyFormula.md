# Hall 乘法与块平均的 Mackey 公式

这个环在所有维数的矩阵相似类上记录复值函数。乘法把同一个线性算子沿其稳定子空间拆成限制和商。块平均则固定这两个类型，对连接两块的所有线性映射平均。Mackey 公式说明块平均与乘法相容。

## 相似类与稳定子空间

### L21 SimClass

从所有 $n$ 的 $k^n$ 线性自映射出发，若有线性同构将一个自映射共轭成另一个，就视为同一类。取所得商类型。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=21#L19)

### L25 Hall

取相似类到复数的函数空间。加法与复数标量逐类定义，拓扑使用函数空间的逐点拓扑。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=26#L23)

### L33 simClassOf

对有限维 $k$ 空间 $V$ 上的 $g$，取一组基，将 $g$ 写成标准坐标空间上的算子，再取相似类。两次选基之间的过渡矩阵给出共轭，所以类只由 $g$ 决定。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=33#L31)

### L35 simClassOf_out

取相似类的选定代表再送回商，只改变表示该代表的基。两种矩阵之间的共轭使它们在商中相等，因此恢复原类。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L35)

### L38 StableSubspace

稳定子空间是带有条件 $g(W)\subseteq W$ 的线性子空间 $W\subseteq V$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=38#L37)

### L41 StableSubspace.endOnSub

由稳定性，$g$ 在 $W$ 上的值仍属于 $W$。因此把原映射限制到 $W$ 即得自映射 $g|_W$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=41#L40)

### L44 StableSubspace.endOnQuot

在 $V/W$ 上将 $[v]$ 送到 $[gv]$。若两个代表之差属于 $W$，其像之差也在 $W$ 内，所以商映射定义良好。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=44#L43)

### L47 SimClass.dim

取相似类中代表算子的空间维数。线性同构保持维数，所以所得与代表无关。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=47#L46)

### L51 SimClass.charpoly

定义相似类的特征多项式为代表的特征多项式。矩阵共轭的特征多项式相同，故这一取值能够通过商定义。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=52#L49)

### L54 Hall 乘法

定义 $(F*H)(g)=\sum_W F(g|_W)H(g_{V/W})$，在 $g$ 的稳定子空间上求和。Lean 将该和写成有限支撑求和，在有限域时所有相关空间都是有限集合。换基给出稳定子空间的双射，并分别保持限制、商的相似类。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=55#L54)

### L59 Hall.constOne

定义函数 $\mathbf1$ 在每个维数的每个相似类上都取 $1$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=59#L57)

### L63 Hall.rankPart

秩 $n$ 的分量保留函数在所有维数恰为 $n$ 的类上的值，其余维数取零。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=63#L61)

### L65 Hall 单位元

取 $\mathbf1$ 的秩零分量。它在零维类取 $1$，正维类取零。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L65)

### L69 Hall.evalGL

将可逆矩阵 $g$ 视为线性自映射，取其相似类后评价 Hall 函数，得到一般线性群上的类函数。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=69#L67)

### L76 simClassOf_eq_iff

标准坐标空间上的共轭关系是等价关系，商中两个类相等当且仅当有线性共轭。对于任意有限维空间，把两边各自选基的同构接在共轭映射前后，即得到原空间间的线性同构 $e$，满足 $eg=g'e$。反向沿原基变换把这样的 $e$ 写到标准坐标，就给出商关系。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=82#L76)

### L84 simClassOf_eq_of_equiv

把给定的线性同构与交织等式代入 L76 的充分条件，得到两个算子相似类相同。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=85#L84)

### L87 exists_equiv_simClassOf_out

由 L35，选出的代表属于原算子的相似类。在这条相等式上用 L76，即得到代表空间到原空间的线性交织同构。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=88#L87)

### L90 dim_simClassOf

L87 的线性同构保持维数，所以相似类的维数恰等于原空间的维数。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=91#L90)

### L93 charpoly_simClassOf

由 L33，代表矩阵是原算子沿基同构共轭的结果。共轭保持特征多项式，故类上的多项式等于原算子的特征多项式。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L93)

### L95 Hall.ext

每个相似类都是某个标准坐标空间上算子的类，故在全部这类算子上的取值相等，就可沿 L35 得到逐类相等，进而函数相等。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=96#L95)

### L98 Hall.mul_apply_eq_zero_of_dim_lt

设 $F$ 在维数小于 $m$ 的类上为零，$H$ 在维数小于 $n$ 的类上为零。若 $\dim V<m+n$，对任意稳定子空间 $W$ 有 $\dim W+\dim(V/W)=\dim V$。因而限制维数小于 $m$ 或商维数小于 $n$。乘积中的每个加数都有一因子为零，故整个值为零。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=100#L98)

### L102 Hall.add_apply

按函数的逐点加法，$(F+H)(c)=F(c)+H(c)$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L102)

### L104 Hall.zero_apply

零 Hall 函数在每个相似类取复数零。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L104)

### L106 Hall.neg_apply

Hall 函数取负由逐类取复数负值得到。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L106)

### L108 Hall.smul_apply

复数标量逐类作用，所以 $(aF)(c)=aF(c)$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L108)

### L110 Hall.one_apply

L65 定义的单位元是秩零分量，展开分量定义即得当 $c$ 的维数为零时取 $1$，其余取 $0$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L110)

### L114 blockTriangularEnd

给定 $a:V\to V$、$b:W\to W$，以及 $x:W\to V$，定义 $W\oplus V$ 上的算子 $T_x(w,v)=(bw,xw+av)$。它的第二块 $V$ 稳定，限制是 $a$，商上的算子是 $b$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=114#L112)

### L116 fintypeStableSubspace

有限域上的有限维空间有有限个向量，所以其子集、子空间以及满足稳定性条件的子空间各构成有限集合。[Lean 源码 · 实例](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=117#L116)

### L119 fintypeLinearHom

有限域上的两个给定有限维空间都是有限集合，全部函数有限，线性映射构成其中的子集，故也有限。[Lean 源码 · 实例](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L119)

### L121 simClassOf_endOnQuot

设满射 $p$ 交织 $g,g'$，且 $\ker p=W$。商空间同构 $V/W\to V'$ 由 $[v]\mapsto p(v)$ 给出。此同构将 $g_{V/W}[v]$ 送到 $p(gv)=g'p(v)$，所以商算子与 $g'$ 相似。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=123#L121)

### L125 simClassOf_endOnSub

设单射 $p$ 交织 $g,g'$，其像为稳定子空间 $U$。将 $p$ 的值域限制为 $U$ 得线性同构。交织关系恰说明它将 $g$ 共轭成 $g'|_U$，故两者同类。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=127#L125)

### L131 StableSubspace.comap

取 $g'$ 稳定的 $U$。若 $p(v)\in U$，则 $p(gv)=g'p(v)\in U$，故 $p^{-1}(U)$ 是 $g$ 稳定的子空间。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=131#L129)

### L135 simClassOf_endOnSub_comap

设 $p$ 单射且 $U\subseteq\operatorname{im}p$。限制 $p$ 得从 $p^{-1}(U)$ 到 $U$ 的线性同构，交织关系在限制后仍成立，故两个限制算子相似。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=137#L135)

### L141 StableSubspace.sum_comap

在线性映射 $p$ 下，包含 $\ker p$ 的子空间与包含于 $\operatorname{im}p$ 的子空间由取像、取原像双射。交织条件使两操作都保持稳定性。在有限求和中沿此双射重编号，即得两和相等。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=143#L141)

### L152 simClassOf_endOnQuot_comap

设 $p$ 满射。先应用 $p$ 再取模 $U$，所得 $V\to V'/U$ 为满射，核为 $p^{-1}(U)$。它仍交织算子，因此由 L121，两边的商算子相似。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=153#L151)

## 环结构和块平均

### L158 Hall.mul_simClassOf

乘法最初在相似类的选定代表上定义。L87 的共轭同构把代表的稳定子空间与原 $g$ 的稳定子空间一一对应，并保存限制和商的类。沿此双射重编号，就得到用原算子 $g$ 表达的求和公式。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=160#L155)

### L163 simClassOf_eq_dualMap

用 $X$ 作用为 $g$ 把 $V$ 看成有限生成挠 $k[X]$ 模。主理想整环上的结构定理把它分解成若干循环模 $k[X]/(P)$。在次数为 $d$ 的一个分量上，用 $\ell$ 提取次数小于 $d$ 的余式的 $X^{d-1}$ 系数，定义双线性形 $B(u,v)=\ell(uv)$。若 $u\ne0$ 的余式次数为 $j$，取 $v=X^{d-1-j}$，乘积最高系数非零，所以 $B$ 非退化。由于乘法交换，乘以 $X$ 对该形自伴。对各分量取直和，就得到 $V\to V^*$ 的线性同构，交织 $g$ 与对偶映射，故两者相似。[Lean 源码 · 循环模与对偶构造](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=173#L162)

### L175 Hall 的交换环结构

乘法对逐点加法分配。用 L65 作左单位时，和式中只有 $W=0$；作右单位时只有 $W=V$。两种括号计算 $(F*H)*J$ 与 $F*(H*J)$ 时，都可按同样的稳定旗标 $U\subseteq W\subseteq V$ 求和，各自取 $U,W/U,V/W$ 上的值。L141 给出稳定子空间与商中的对应，从而两式相同。

为证交换性，将稳定 $W$ 换成 $V^*$ 中的湮灭子 $W^\perp$。对偶空间中在 $W^\perp$ 上的限制是原商映射的对偶，商上的映射是原限制的对偶。由 L163，两种对偶都与原算子相似，所以两个乘法因子互换，整个和不变。[Lean 源码 · 结合律与交换律](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=187#L175)

### L189 Hall.one_sub_constOne_pow_eq_zero

令 $A=1-\mathbf1$，它在秩零处为零。用 L98 按指数归纳，若 $A^m$ 在秩小于 $m$ 时为零，则 $A^m A$ 在秩小于 $m+1$ 时为零。指数零时没有维数小于零的类，故归纳起点成立。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=190#L189)

### L192 Hall 的复代数结构

复数逐点数乘与 Hall 乘法的结合性来自每项的复乘法。将 $a\in\mathbb C$ 送到 $a$ 倍的 Hall 单位元，即给出这个交换环的复代数结构。[Lean 源码 · 实例](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source#L192)

### L196 Hall.isUnit_constOne

令 $A=1-\mathbf1$。由 L189，在维数为 $n$ 的相似类上，$A^m$ 对 $m>n$ 全部为零。因此几何级数 $B=\sum_{m\ge0}A^m$ 逐类只有有限项。评价 $(1-A)B$ 时，限制和商的维数都不超过当前秩 $n$，所以可用同一个截断 $\sum_{m=0}^n A^m$。乘法伸缩得到 $1-A^{n+1}$，其当前坐标等于 $1$ 的坐标。故 $\mathbf1 B=1$，常数函数可逆。[Lean 源码 · 逐类有限的几何级数](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=199#L194)

### L205 Hall.blockAverage

在两个相似类 $a,b$ 的各自代表上，枚举从 $b$ 的空间到 $a$ 的空间的线性映射 $x$。对 $F(T_x)$ 取均匀平均，得到固定两个对角块的块平均函数。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=206#L203)

### L210 Hall.moebius

取 $\mathbf1$ 在 Hall 乘法下的逆 $\mu$。将逆元公式展开在每个相似类上，就得到稳定子空间格中 Möbius 函数的求和递推。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=210#L208)

### L214 Hall.mulMu

定义 $(F\mu)(c)=F(c)\mu(c)$，即把 $F$ 和上一条的 Möbius 函数逐点相乘。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=214#L212)

### L218 Hall.IsCuspidal

当两个对角块的维数均正时，要求 $F$ 的所有相应块平均为零。这个条件定义尖型函数。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=218#L216)

### L222 Hall.rankInner

固定秩 $n$，在 $\mathrm{GL}_n(k)$ 上取 $\overline{F(g)}H(g)$ 的均匀平均，其中两个函数均通过相似类评价。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=223#L220)

### L227 Hall.skew

给定 $F,H$ 及秩 $n$。固定一块 $a$，把另一块 $b$ 上的函数 $H$ 的块平均与 $F$ 作秩 $n$ 内积。得到的新函数以 $a$ 为变量。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=227#L225)

### L233 Hall.brauerLift

对算子特征多项式在 $K$ 中的每个根应用 $\eta$，按重数取和，得到 Brauer 类函数。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=233#L231)

### L237 Hall.greenCuspidal

先把根和函数 $B_\eta$ 与 Möbius 函数逐点相乘，再对 $\mathbf1$ 作 Hall 乘法，得到 $C_\eta=(B_\eta\mu)*\mathbf1$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=237#L235)

### L242 IsCentralProj.isChar

设 $e\in\mathbb C[G]$ 为中心自伴幂等元。左正则表示上，左乘 $e$ 是投影 $P$，中心性使其像保持左平移。像上的字符在 $g$ 处为 $\mathrm{tr}(P\rho(g))$。展开 $P=\sum_h e_h \rho(h)$，正则表示的迹只在 $hg=1$ 时非零，值为 $|G|$。故该字符为 $|G|e_{g^{-1}}$，取对偶表示便得到 $g\mapsto |G|e_g$ 是字符。Lean 用不可约字符的重数等于对应投影的迹来验证同一结论。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=246#L239)

### L253 Hall.blockAverage_simClassOf

从 $a,b$ 的选定代表分别取与原空间的交织同构。用两个同构前后复合，使非对角块在两套坐标之间双射。整个块矩阵随对应的块对角换基共轭，故每项的 $F$ 值不变。沿这个双射重编号，可直接在原空间上取平均。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=256#L253)

### L260 Hall.blockAverage_mul

设 $T_x$ 如 L114。左侧先对 $x$ 平均，再对 $T_x$ 稳定的子空间 $U\subseteq W\oplus V$ 求和。设 $A=U\cap V$，$B=\operatorname{pr}_W U$，则 $A,B$ 分别在 $a,b$ 下稳定。固定 $A,B$ 后，$U$ 由一个线性映射 $B\to V/A$ 确定。取其负映射的延拓与提升 $s:W\to V$，使 $U$ 成为

$$
U=\{(w,v)\mid w\in B,\ v+s(w)\in A\}.
$$

所有给出同一子空间的 $s$ 相差一个属于 $S_{A,B}=\{y:W\to V\mid y(B)\subseteq A\}$ 的映射。选定每个陪集的代表 $s$。剪切变换 $(w,v)\mapsto(w,v+s(w))$ 将 $U$ 送到 $B\oplus A$，并把 $T_x$ 共轭到非对角块为 $y=x+sb-as$ 的 $T_y$。稳定性于是等价于 $y\in S_{A,B}$。因此 $(x,U)$ 与 $(A,B,y,[s])$ 一一对应。给定这些数据可以恢复 $U$ 与 $x=y+as-sb$。[Lean 源码 · 参数化与双射](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=267#L258) · [Lean 源码 · 双射的逆](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=292#L281)

限制到 $U$ 与取商后，各自的两对角块是 $(a|_A,b|_B)$ 与 $(a_{V/A},b_{W/B})$，非对角块是 $y|_B:B\to A$ 与 $\bar y:W/B\to V/A$。从 $y\in S_{A,B}$ 到这两个非对角块的映射线性满射。给定第一块可把它延拓为 $W\to A$，给定第二块可选择其到 $V$ 的提升再经 $W\to W/B$ 复合，二者相加得到原像。因此均匀取 $y$ 时，两块的联合分布是均匀的，平均可拆成两个独立块平均的乘积。由于 $|S_{A,B}|\cdot|\operatorname{Hom}(W,V)/S_{A,B}|=|\operatorname{Hom}(W,V)|$，原来的均匀平均恰好消掉相应计数因子。剩下对 $A,B$ 求和，正是分别在 $a$ 和 $b$ 的变量上取 Hall 乘积。[Lean 源码 · 逐块取均匀平均](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=280#L268)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=292#L260)

### L294 Hall.blockAverage_of_dim_eq_zero

若一个空间是零维，连接两块的线性映射唯一且为零。整个算子沿直和去掉零空间的自然同构识别为另一块的算子，故任一边取零维时平均等于 $F$ 在另一块的值。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=298#L294)

### L301 Hall.charpoly_endOnSub_mul_endOnQuot

取 $U$ 的一组基，并用商空间的基代表补成 $V$ 的基。因为 $U$ 稳定，矩阵为块三角，两个对角块恰是限制和商的矩阵。对 $XI-g$ 作同样拆分，其行列式是对角块行列式之积，所以特征多项式相乘等于原特征多项式。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean&view=source&end=305#L300)
