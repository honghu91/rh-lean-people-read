# 有限域子空间计数、有限 adèle 基变换与 Hilbert 90

## 变量子式和有限域子空间

### L21 letterMinor

给定共同的有限指标集 $l$，令 $i$、$j$ 分别选取行和列。把形式变量 $X_{\tau,i(a),j(b)}$ 放入以 $a,b\in l$ 为指标的矩阵，再取其行列式，得到所指定的子式。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L21)

### L23 letterMinor_ne_zero

若行指标映射和列指标映射都单射，子式矩阵的各位置用的是彼此不同的独立变量。令对角线位置的变量为 $1$，其余位置为 $0$，则行列式的取值为 $1$。所以原来的行列式多项式非零。Lean 将通用矩阵的行列式通过单射重命名为这个子式。 [Lean 源码 · 用单射重命名保持非零性](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=25#L20)

### L28 trivialHecke

对自然数 $q,m$ 和复数 $X$，取 $\prod_{0\le l<m}(1-q^l X)$。当 $m=0$ 时用空积 $1$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L28)

### L32 heckePolyCoeff

设 $d=\dim_k U$，$q=\operatorname{Nat.card}(k)$，则赋给子空间 $U$ 的数是 $(-X)^d q^{\binom d2}$。此处 $\operatorname{Nat.card}(k)$ 在无限域取值 $0$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=33#L32)

### L38 q_binomial_submodule

记 $c_X(U)=(-X)^{\dim U}q^{\binom{\dim U}{2}}$，其中 $q$ 为底域元素数。要证对任意子空间 $W$，

$$
\sum_{U\le W}c_X(U)=\prod_{i=0}^{\dim W-1}(1-q^iX).
$$

$W=0$ 时两边都为 $1$。取 $W$ 的超平面 $H$。包含于 $H$ 的子空间贡献 $\sum_{V\le H}c_X(V)$。对其余子空间 $U$，令 $V=U\cap H$。此时 $U/V$ 是 $W/V$ 中不在 $H/V$ 的一条线。固定 $W/H$ 中一个非零向量，把这条线唯一归一为上述向量的一个提升模 $V$，故每个 $V$ 对应 $q^{\dim H-\dim V}$ 条这样的线。

由于 $\dim U=\dim V+1$，有 $c_X(U)=(-X)q^{\dim V}c_X(V)$。对固定 $V$ 求和得到 $-Xq^{\dim H}c_X(V)$。把两类相加，得到递推式 $\sum_{U\le W}c_X(U)=(1-q^{\dim H}X)\sum_{V\le H}c_X(V)$。归纳即得。Lean 通过对各 $U\setminus H$ 的向量双计数，得出等价的递推。 [Lean 源码 · 按超平面递推和双计数](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=52#L35)

## 整理想的主幂

### L56 exists_ideal_pow_eq_span_singleton

若 $I=0$，取一次幂与生成元 $0$。若 $I\ne0$，它的理想类在有限类群中有有限阶，故取类群的阶作指数后，$I^n$ 的类为单位类。单位类的非零整理想是主理想，得到某个生成元 $y$，使 $I^n=(y)$。 [Lean 源码 · 类群有限及零理想情形](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=58#L54)

### L62 exists_pow_eq_span_inv_lt

设 $N(I)>1$、$r>0$。取充分大的正整数 $M$，对 $I^M$ 再取一个正幂成为主理想 $(a)$。因为理想范数随幂几何增长，可使 $|N_{K/\mathbb Q}(a)|$ 任意大，且 $a$ 非单位。

单位格的有界基本区域说明，任意非零 $x$ 可乘单位 $\varepsilon$，使其各嵌入上的绝对值至多为 $C\,|N_{K/\mathbb Q}(x)|^{1/[K:\mathbb Q]}$，其中 $C$ 只依赖于域。将它用于 $a^{-1}$，并预先使 $C\,|N(a)|^{-1/[K:\mathbb Q]}<r$。于是 $(a)$ 的另一个生成元 $a\varepsilon^{-1}$ 在每个嵌入下的逆绝对值小于 $r$。乘单位不改理想和非单位性，结论成立。 [Lean 源码 · 增大理想幂并用单位调整各嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=73#L60)

## 有限 adèle 的函子性

### L76 FinPlace.mem_comap

位点 $w$ 拉回到基域时，素理想按环同态取逆像。因此 $x$ 属于拉回的素理想，恰当且仅当它在扩张域中的像属于 $w$ 的素理想。 [Lean 源码 · 直接展开理想的逆像](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L76)

### L78 adeleMap_adeleMap

沿域嵌入 $K\to L\to M$ 的两次有限 adèle 映射，与沿复合嵌入的直接映射，在 $K$ 的对角像上相同，因为两者都在那里等于域嵌入的复合。对角像稠密，两侧连续，目标是 Hausdorff 空间，故在全部有限 adèle 上相同。 [Lean 源码 · 在稠密的对角像上核对](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=80#L78)

### L82 adeleMap_id

恒等域嵌入对应的有限 adèle 映射，在对角像上是恒等映射。由稠密性与连续性，在全空间也是恒等映射。 [Lean 源码 · 稠密性](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L82)

### L85 FinPlace.comap_surjective

给定基域的一个非零有限素理想。整数环的扩张是整扩张，故该素理想至少有一个上方素理想。上方素理想含有原素理想中某个非零元素的像，因而也非零，确实定义一个有限位点。其收缩是原位点，故拉回映射满射。 [Lean 源码 · 取上方的非零素理想](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=86#L84)

### L88 FinPlace.exists_gal_comap_eq

在有限 Galois 扩张 $M/K$ 中，Galois 群在同一个基素理想的上方素理想中传递。若两个位点收缩相同，可取自同构将一个素理想送到另一个。由于拉回用的是逆像，取该自同构本身或其逆，便得到所需的拉回等式。 [Lean 源码 · 同底位点上的 Galois 传递性](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=90#L88)

### L92 adeleMap_mem_Ohat

在扩张域的一个位点 $w$ 处，映入的局部元素来自 $w$ 下方的基域位点。局部整数环的逆像是基域的局部整数环，故该分量整等价于基域的相应分量整。每个基域位点都有至少一个上方位点，因此逐点的整性条件对整个有限 adèle 等价。 [Lean 源码 · 展开逐点整性并用位点满射](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=93#L92)

### L99 star_eq_adeleMap

CM 域的有限 adèle 共轭，就是将该域的复共轭自同构按位点及其完备化延拓得到的映射。因此等式按定义成立。 [Lean 源码 · 共轭映射的定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L99)

### L101 below_star

CM 域的嵌入与复共轭交换。取素理想收缩，即对这一嵌入取逆像，因此先共轭再收缩与先收缩再共轭得到同一个素理想。 [Lean 源码 · 用域嵌入与共轭交换核对理想成员](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=102#L101)

### L104 adeleMap_star

两种复合在数域对角像上相同，因为 CM 域的嵌入和共轭交换。两种复合都是有限 adèle 上的连续映射，由对角像稠密性得到它们处处相同。 [Lean 源码 · 由数域上的交换性延拓](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=105#L104)

### L107 adeleMap_injective

若一个有限 adèle 映入零，取基域的任一位点及其一个上方位点。该处完备化之间的域嵌入单射，故基域的这个分量为零。各分量都为零，所以有限 adèle 映射的核平凡，进而单射。 [Lean 源码 · 逐个完备化检查核](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=108#L107)

## 基变换与 Galois 下降

### L110 adeleAlgebra

将基域的有限 adèle 环沿自然包含映到扩张域的有限 adèle 环。这个环同态给出相应的代数结构。 [Lean 源码 · 从包含映射构成代数实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=111#L110)

### L113 algebraMap_eq_finAdeleIncl

上一条的代数结构正是由自然包含映射构造的，因此它的代数映射按定义就是这个包含。 [Lean 源码 · 展开代数实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L113)

### L117 adeleCombination

令 $b_i$ 为 $L/K$ 的一组有限基。将每个 $b_i$ 对角嵌入 $\mathbb A_{L,f}$，并沿 $\mathbb A_{K,f}\to\mathbb A_{L,f}$ 作数乘。于是 $(a_i)$ 的像为 $\sum_i a_i b_i$。有限和对 $(a_i)$ 给出 $\mathbb A_{K,f}$-线性映射。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source#L117)

### L119 adeleCombination_repr

若 $b_i$ 是 $L/K$ 的基，$x\in L$ 的坐标是 $a_i$，则 $\sum_i a_i b_i=x$。沿对角包含将这个等式映入有限 adèle 环，环同态保持有限和及乘积，所以原来的坐标也通过有限 adèle 的线性组合还原 $x$。 [Lean 源码 · 将基的坐标恒等式映入有限 adèle 环](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=120#L119)

### L127 isHomeomorph_adeleCombination

设 $b_i$ 是一组有限域基。映射 $\Xi((a_i))=\sum_i a_i b_i$ 连续。要证明反向坐标连续，取迹配对的对偶基 $b_i^\ast$。对来自数域的系数，若 $\Xi(a)b_i^\ast/N$ 属于整有限 adèle 环，则其迹 $a_i/N$ 也属于整有限 adèle 环。这是因为被迹的对角数域元素是代数整数，迹保持整性。相应的整环条件在拓扑中为闭条件，而对 $\Xi(a)$ 的约束给出零点的开邻域，所以用对角系数的稠密性将该含蕴延到全部系数。令 $N$ 变化，使 $N\widehat{\mathcal O}_K$ 落在任意指定的零点邻域，就证明了原拓扑由 $\Xi$ 诱导。因而 $\Xi$ 是拓扑嵌入。 [Lean 源码 · 用迹对偶控制零点邻域](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=138#L125)

$\Xi$ 是加法群同态，拓扑嵌入也是一致嵌入。定义域的有限乘积完备，所以像闭。由坐标恒等式，像包含 $L$ 的对角像，而后者在有限 adèle 环中稠密。因此像是全空间，$\Xi$ 为同胚。 [Lean 源码 · 完备性使像闭，并用对角像稠密得到满射](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=141#L139)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=141#L127)

### L145 adeleBasis

上一条的同胚由线性组合映射给出，本身线性且双射。其逆给出每个有限 adèle 相对于 $b_i$ 的唯一坐标，因此可取为有限 adèle 的基。 [Lean 源码 · 从线性坐标同构构造基](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=146#L143)

### L150 mem_range_finAdeleIncl_iff

若 $y$ 来自基域，它显然被所有 Galois 元固定。反之，设 $y$ 固定。取 $c\in L$ 使 $\operatorname{Tr}_{L/K}(c)=1$，并用有限 adèle 基写 $cy=\sum_i a_i b_i$，其中 $a_i$ 来自基域。对等式施加每个 $\sigma$ 后求和，左边等于 $(\sum_\sigma \sigma(c))y=y$，右边等于 $\sum_i a_i\operatorname{Tr}_{L/K}(b_i)$。右边来自基域，所以 $y$ 也在包含映射的像内。 [Lean 源码 · 迹一元素和基坐标下降](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=157#L148)

### L161 adeleMap_gal_pow

零次幂对应恒等映射。若 $\sigma^i$ 的有限 adèle 映射等于原映射的 $i$ 次复合，用复合相容性再复合一次，就得到 $i+1$ 次方的结论。 [Lean 源码 · 对幂归纳](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=162#L161)

### L166 hilbert90_finite_idele

设 $\sigma$ 的阶为 $n$，$\prod_{i=0}^{n-1}\sigma^i(u)=1$。令 $T(x)=u\sigma(x)$，这里 $\sigma$ 也表示在 $\mathbb A_{L,f}$ 上诱导的作用。因乘积为 $1$，$u$ 本身为单位，且 $T^n=1$。把 $\mathbb A_{L,f}$ 看作 $L$ 上的向量空间，对 $T$ 用半线性下降引理，取底环 $L$ 的零素理想。有非零 $r\in L$，使所有 $rx$ 都属于 $T$ 的不动向量的 $L$-线性张成。取 $x=r^{-1}$，得 $1$ 在该张成中。 [数学证明 · 不动向量的局部张成](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l104-istameatlevelexists_smul_mem_span_fixedpoints) · [Lean 源码 · 不动向量的局部张成](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=112#L101) · [Lean 源码 · 扭转算子及取 $r^{-1}$](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=171#L164)

再证明集合 $I=\{x:\exists c,\ T(c)=c\ \land\ c\mid x\}$ 对加法及 $L$-标量乘法封闭。若两个见证为 $a,b$，取前者赋值不小于后者的位点集合，用其特征幂等元拼接两组分量，使 $c$ 在每一处取赋值较大的分量。由于 $a,b$ 被扭转算子固定，且 $\sigma$ 置换位点时保持归一化赋值，扭转在每一处把两种赋值乘以同一个非零因子，故大小关系不变。这组位点在 $\sigma$ 下稳定，所以拼出的 $c$ 也不动。各分量上 $|c|\ge|a|,|b|$，取局部商 $a/c,b/c$。在 $c=0$ 的分量上，两个分子均为零，取商为 $0$。这些整商构成有限阿代尔，故 $c$ 共同整除 $a,b$，也整除它们各自倍数之和。乘标量后仍可用同一不动见证。由此 $I$ 包含不动向量的张成，特别包含 $1$。于是有不动的 $c$ 整除 $1$，故 $c$ 是单位且 $u\sigma(c)=c$。 [从逐位赋值不等式构造整商的证明](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l107-exists_eq_mul_iff_v_le) · [Lean 源码 · 用局部大小拼接共同整除见证](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=178#L171)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean&view=source&end=178#L166)
