# Iwahori 双陪集度数与分阶段 Satake 计数

在局部域 $E_w$ 上，令 $\mathcal O$ 为整数环，$\varpi$ 为均匀化元，$q$ 为剩余域基数。记 $\Lambda=\mathcal O^N$，$K=\operatorname{GL}_N(\mathcal O)$，$I$ 为 pro-p Iwahori，$P_I$ 为其归一化平均。$j$ 阶基本双陪集由满足 $\varpi\Lambda\subseteq M\subseteq\Lambda$ 且 $\Lambda/M$ 剩余域维数为 $j$ 的格 $M=g\Lambda$ 描述。 [基本双陪集的剩余空间分类](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l145-basicdoublecoset_eq)

### L24 iwahoriDegree

对对角参数 $t$ 定义复标量

$$
d(t)=\prod_{a<b}|t_b/t_a|_w.
$$

局部绝对值归一化为 $|\varpi|_w=q^{-1}$。参数占优且 $a<b$ 时，比值 $t_a/t_b$ 整，各因子是对应主理想的指数。 [Lean 源码 · 对严格上三角指标取模之积](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=24#L22)

### L29 hecke_dominant_eq_iwahoriDegree_smul

设 $t$ 占优。双陪集 $I D_t I$ 模右 $I$ 的陪集由 $kD_tI$ 给出。对 $k\in I$，Iwahori 分解取上三角幺元 $u\in I$，使 $D_t^{-1}u^{-1}kD_t\in I$，故可取上三角代表。对每个 $a<b$，取 $\mathcal O/(t_a/t_b)$ 的剩余类 $c_{ab}$。用一组固定的提升填入上三角条目，构成 $r(c)$，其对角为 $1$。 [上三角代表的分解定理](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l320-exists_unipotent_conj_mem_proiwahori) · [Lean 源码 · 取各条目的有限商并构造代表](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=47#L26)

对固定的 $u$，比较 $u^{-1}r(c)$ 在各 $(a,b)$ 处模 $(t_a/t_b)$ 的数据。这个映射在有限剩余类直积上单射。按行号从大到小归纳，若两组数据相同，已经处理的后续行使那些行的固定提升相同。在 $(a,b)$ 的乘法展开中，其余贡献相消，只剩 $r(c)_{ab}-r(c')_{ab}$，所以第 $a$ 行的剩余类相同。有限性使该映射也满射，因此恰有一个 $c$ 使 $D_t^{-1}u^{-1}r(c)D_t\in I$。于是 $r(c)D_t$ 正好遍历所需陪集。 [Lean 源码 · 对行逆序归纳证明代表唯一性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=59#L40)

每个商的基数为 $|t_b/t_a|_w$，故总基数为 $d(t)$。在 $I$ 固定的 $x$ 上，Hecke 作用等于各代表作用之和，结果仍固定于 $I$。经 $P_I$ 平均，各项 $P_I\rho(r(c))\rho(D_t)x$ 都等于 $P_I\rho(D_t)x$，得 $d(t)P_I\rho(D_t)x$。 [Lean 源码 · 把有限陪集和变成度数乘紧群平均](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=45#L34)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=59#L29)

### L61 coe_normAbsChar_locField

若 $x\in E_w^\times$，乘法赋值的整数对数为 $-\operatorname{ord}_w(x)$。$\operatorname{normAbsChar}$ 给 $q$ 的这个整数次幂，恰等于局部绝对值 $\|x\|$。 [Lean 源码 · 对照两种归一化的赋值公式](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=62#L61)

### L64 heckeCoset_mulSingle_zero_eq

对角 $t=(\varpi,1,\ldots,1)$ 占优，因为乘法赋值 $v(\varpi)<1$。度数乘积中只有首坐标与后面 $N-1$ 个坐标的比各贡献 $q$，其余因子全为 $1$。代入双陪集度数公式，得 Hecke 算子在 $I$ 固定空间上为 $q^{N-1}P_I\rho(D_t)$。 [占优双陪集度数公式](#l29-hecke_dominant_eq_iwahoridegree_smul) · [Lean 源码 · 计算首坐标相对其余坐标的度数](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=68#L64)

### L72 partialCosets

在 $j$ 阶基本双陪集中，只保留使 $g\Lambda$ 含前 $r$ 个标准基向量的 $g$。条件 $e_b\in g\Lambda$ 等价于 $g^{-1}e_b\in\Lambda$，所以逐项写为 $g^{-1}$ 的前 $r$ 列整。 [Lean 源码 · 对逆矩阵的前几列要求整性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=72#L70)

### L76 partialHecke

令 $T_j^r$ 为 $\operatorname{partialCosets}(r,j)$ 的指标函数给出的 Hecke 算子。在 $K$ 固定向量上，它是对这些格各选一个右 $K$ 陪集代表的作用和。 [Lean 源码 · 用部分陪集的指标函数定义算子](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=76#L74)

### L78 mul_mem_partialCosets_iff

右乘 $K$ 保持 $g\Lambda$。左乘 $P=\operatorname{blockParahoric}(i\mapsto\max(0,i+1-r))$ 时，基本双陪集保持，且 $P$ 在剩余域保持前 $r$ 个基向量的张成。因为 $g\Lambda$ 已包含 $\varpi\Lambda$，含前 $r$ 个基向量的条件等价于其约化含这个张成。故左乘 $P$ 也保持条件。对逆元应用同样推理，得到两个等价。 [Lean 源码 · 用逆矩阵条目验证左、右稳定性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=86#L78)

### L88 hasFiniteCosets_partialCosets

部分陪集包含于基本双陪集，而后者只有有限个右 $K$ 陪集，由有限剩余域的子空间描述。因此部分指标函数也只在有限个右陪集上非零。 [Lean 源码 · 从基本双陪集的有限性取子集](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=90#L88)

### L94 partialHecke_zero_eq_heckeGL

$r=0$ 时没有指定基向量，部分陪集恰为完整的基本双陪集，所以 $T_j^0=T_j$。 [Lean 源码 · 消去空的列条件](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=95#L92)

### L97 partialHecke_top_eq_zero

当 $r=N$ 时，格必须包含整个 $\Lambda$，而基本双陪集又要求格包含于 $\Lambda$。故格等于 $\Lambda$，对正指标 $j+1$ 的余维条件无法成立，指标函数恒零。 [Lean 源码 · 用整逆推出行列式为单位并排除正指标](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=99#L97)

### L103 partialHecke_mem_levelSpace

若 $x$ 被 $K$ 固定，$T_j^r x$ 的陪集和可沿左 $P$ 作用重编号，因为部分指标函数左 $P$ 不变。因此输出被 $P$ 固定。 [部分陪集在抛物子群下的稳定性](#l78-mul_mem_partialcosets_iff) · [Lean 源码 · 从 Hecke 函数的左不变性得层条件](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=104#L103)

### L106 partialHecke_zero_right

$j=0$ 时基本双陪集就是 $K$，只给格 $\Lambda$，包含任意指定基向量。故 $T_0^r=T_0$，它在 $K$ 固定向量上等于恒等，特别有 $T_0^r x=x$。 [Lean 源码 · 整矩阵的逆仍整，零号 Hecke 项返回输入](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=108#L106)

### L115 partialHecke_hyperplane_count

设 $x$ 被 $K$ 固定。用从零开始的编号，取 $b=D_t$，其中 $t_r=\varpi$ 且其余坐标为 $1$。设线性映射 $\psi$ 满足 $\psi\rho(k^{-1})=\psi$，其中 $k^{-1}\in I$ 且 $k$ 在第 $r$ 行之外没有非对角项。所证等式为

$$
q^{N-1-r}\psi\big(\rho(b)T_j^{r+1}x\big)
=q^j\psi\big((T_{j+1}^r-T_{j+1}^{r+1})x\big).
$$

对格 $M=g\Lambda$，$b^{-1}M$ 属于 $T_j^{r+1}$ 的格当且仅当 $M$ 属于 $T_{j+1}^r$ 的格且其第 $r$ 个坐标都在 $\varpi\mathcal O$。事实上后一行条件恰使 $b^{-1}M$ 整。$M$ 含 $\varpi e_r$，故新格含 $e_r$，而前 $r$ 个基向量保持。两者都含所需的 $\varpi\Lambda$，行列式赋值差恰为一步。反向乘回 $b$ 得同一条件。 [Lean 源码 · 判定乘均匀化对角后的格及第 $r$ 行条件](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=122#L112)

在剩余域中选行向量 $u$，其前 $r$ 项为零、第 $r$ 项为 $1$，之后任取。用 $u$ 替换单位矩阵的第 $r$ 行，取相应整提升 $n(u)\in I$。共有 $q^{N-1-r}$ 个选择。由 $\psi$ 的不变性，对每个这样的 $u$ 可将 $\rho(b)$ 换成 $\rho(n(u)^{-1}b)$。用格判据将这些和合并后，固定格 $M$ 的重数是满足 $u|_{\bar M}=0$ 的行 $u$ 的数目。 [Lean 源码 · 对所有后缀行求和，再按格整理](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=143#L123)

若 $\bar M$ 含 $e_r$，不存在所需的 $u$。否则，在 $\bar M$ 的湮灭子空间上，取第 $r$ 个坐标是非零线性映射。该空间维数为 $j+1$，前 $r$ 项已经由 $\bar M$ 含前 $r$ 个基向量而自动为零。第 $r$ 项为 $1$ 的纤维大小为 $q^j$，就是维数 $j$ 的核的大小。出现的格正是 $T_{j+1}^r$ 中剔除 $T_{j+1}^{r+1}$ 的那些，得公式。 [Lean 源码 · 用对偶子空间的坐标泛函和核维数计数](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=152#L136)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=152#L115)

### L159 IsExponent.apply_partialHecke

设 $(\operatorname{torusChar}(\theta),\ell)$ 为指数，$a_i=\theta_i(\varpi)$，$x$ 被 $K$ 固定。结论是

$$
\ell(T_j^r x)=q^{-\binom{j}{2}} e_j(a_r,\ldots,a_{N-1})\,\ell(x)
$$

结论对 $0\le r\le N$ 成立。由 $T^r_0x=x$ 得 $j=0$ 的情形，且在 $r=N$ 时只有零余维的格。设 $r<N$。向量 $T_j^{r+1}x$ 被前述抛物型子群固定。对角元 $b$ 的非占优指标对都在该群所保持的前 $r+1$ 维块内，且赋值恰差一步。因此单项式平移公式给出
$\ell(\rho(b)T_j^{r+1}x)=a_r q^{-(N-1-r)}\ell(T_j^{r+1}x)$。

代入上一条，并约去非零的 $q$ 的幂，得到

$$
\ell(T_{j+1}^r x)=\ell(T_{j+1}^{r+1}x)+q^{-j}a_r\ell(T_j^{r+1}x).
$$

这是由 $e_{j+1}(a_r,\ldots)=e_{j+1}(a_{r+1},\ldots)+a_r e_j(a_{r+1},\ldots)$ 得到的同一递推，因为 $\binom{j+1}{2}-\binom j2=j$。从 $r=N$ 向下归纳即得。 [单项式平移的指数公式](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l117-isexponentapply_monomial_translate) · [Lean 源码 · 将超平面递推与初等对称和的递推比较](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=168#L156)

### L173 partialHecke_dual

设 $r+i+j=N$，令 $D$ 为前 $r$ 项为 $1$、后面为 $\varpi^{-1}$ 的对角。对 $M$ 属于 $T_j^r$ 的格，取标准配对的对偶格 $M^\vee=g^{-{\mathsf t}}\Lambda$。前 $r$ 个坐标整，因为 $M$ 含对应基向量。其余坐标在 $\varpi^{-1}\mathcal O$，因为 $M$ 含 $\varpi\Lambda$。因此 $D^{-1}M^\vee$ 仍在 $\varpi\Lambda$ 与 $\Lambda$ 之间，且含前 $r$ 个基向量。对偶化反转行列式赋值的次数，乘 $D^{-1}$ 加 $N-r$，故新格余维 $N-r-j=i$。映射 $M\mapsto D^{-1}M^\vee$ 是自反的，于是给两类格的双射。

对表示 $\rho\circ(g\mapsto g^{-{\mathsf t}})$ 的 $T_j^r$ 和逐格重编号。若 $h\Lambda=D^{-1}M^\vee$，$g^{-{\mathsf t}}$ 与 $Dh$ 相差右 $K$ 因子。在 $K$ 固定的 $x$ 上，两者作用相同，所以总和为 $\rho(D)T_i^r x$。 [Lean 源码 · 通过逆转置和对角移位比较两个指标函数](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean&view=source&end=179#L170)
