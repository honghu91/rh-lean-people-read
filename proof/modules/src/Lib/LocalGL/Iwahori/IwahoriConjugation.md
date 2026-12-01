# 严格占优 Iwahori 双陪集中的扭转对角化

令 $F$ 为离散赋值域，$v$ 是乘法赋值，$I$ 是 pro-p Iwahori 子群。其元素为整可逆矩阵，模极大理想为对角全 $1$ 的上三角矩阵。对角元的赋值为 $1$，下三角元的赋值严格小于 $1$。 [pro-p Iwahori 的矩阵条件](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l273-mem_proiwahori)

### L18 iwahoriDoubleCoset

对非零坐标族 $t=(t_i)$，写 $D_t=\operatorname{diag}(t)$。定义双陪集 $I D_t I$，即所有 $k_1 D_t k_2$，其中 $k_1,k_2\in I$。 [Lean 源码 · 对角元的双陪集](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=19#L16)

### L21 diagGL_mem_proIwahori

对角矩阵的非对角条件自动成立。若 $v(t_i-1)<1$，非阿基米德等式给 $v(t_i)=1$，于是整性、可逆性及模极大理想的单位对角条件全成立。反向直接读取对角条件。 [Lean 源码 · 比较对角元与 $1$ 的赋值](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=22#L21)

### L24 map_mem_proIwahori_iff_of_isEquiv

若环映射拉回的赋值与原赋值等价，两者对任意元素的 $\le1$ 与 $<1$ 条件一致。把这一点分别用于矩阵元、对角元减 $1$ 及整可逆条件，得映射矩阵属于 pro-p Iwahori 当且仅当原矩阵属于它。 [Lean 源码 · 传递定义中的赋值不等式](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=25#L24)

### L29 eventually_v_mul_pow_le_one

若各 $v(t_i)$ 严格递增，则 $i<j$ 时 $v(t_i/t_j)<1$。因此 $(t_i/t_j)^k$ 趋于零，乘固定 $a_{ij}$ 后仍趋于零。整数环是零点的开邻域，所以该积最终整。指标对有限，故可以对所有 $i<j$ 同时取足够大的 $k$。 [Lean 源码 · 乘固定因子后的幂收敛以及有限交](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=33#L29)

### L35 eventually_pow_mul_mem_dominantTorus

在上一条取 $a_{ij}=s_i/s_j$。结论即 $v(t_i^k s_i)\le v(t_j^k s_j)$ 对所有 $i<j$ 成立，所以 $t^k s$ 最终属于占优对角幺半群。 [Lean 源码 · 把整性写成坐标赋值的比较](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=37#L35)

### L42 exists_twisted_conj_diag

设整数环紧，$\sigma:F\to F$ 为连续保赋值的域自同态，且在相应一般线性群上诱导满射。令 $D=D_t$，各 $v(t_i)$ 严格递增，并取 $g\in I D I$。对 $j\in\mathbb Z$ 定义

$$
H_j=\{h:D^jhD^{-j}\in I\},\qquad X(k)=D^{-1}k^{-1}g\,\sigma(k)
\quad(k\in I).
$$

$H_j$ 的成员条件逐项由原赋值、$t_a/t_b$ 的赋值和单位对角条件给出。$\sigma$ 保持这些赋值，故 $\sigma(h)\in H_j$ 等价于 $h\in H_j$。 [Lean 源码 · 定义各共轭子群并验证在 $\sigma$ 下的等价性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=49#L42)

**向正整数延伸。** $g=k_1Dk_2$ 时，$X(k_1)=k_2\sigma(k_1)\in H_0$。若已能使 $X(k)\in H_j$ 对 $0\le j\le y$ 成立，用 Iwahori 分解取上三角幺元 $u\in I$，使 $u^{-1}X(k)\in H_{-1}$。因为 $D$ 占优，$u\in H_j$ 对所有 $j\ge0$ 成立。取 $z$ 使 $\sigma(z)=u^{-1}X(k)$，则 $z\in H_{j-1}$ 对 $0\le j\le y+1$ 成立，特别 $z\in I$。换成 $kz^{-1}$ 有

$$
X(kz^{-1})=D^{-1}zD\,u\in H_j\qquad(0\le j\le y+1).
$$

[上三角分解及占优对角的共轭](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l320-exists_unipotent_conj_mem_proiwahori "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用满射取修正因子，增加右端一个整数](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=59#L50)

**向负整数延伸。** 若 $X(k)\in H_j$ 对 $-x\le j\le y+1$ 成立，取 $z=D X(k)D^{-1}\in I$，则

$$
X(kz)=D^{-1}z^{-1}D X(k)\sigma(z)=\sigma(z).
$$

因 $z\in H_j$ 等价于 $X(k)\in H_{j+1}$，新条件覆盖 $-(x+1)\le j\le y$。所以对每个有限整数区间都能找到相应的 $k$。 [Lean 源码 · 将 $X(k)$ 共轭一次，再扩大负端范围](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=61#L59)

**取同时满足所有条件的极限点。** $I$ 紧，$X$ 连续，各 $H_j$ 闭。对区间 $[-m,m]$ 取一个 $k_m$，并取其聚点 $k$。每个固定条件 $X(k_m)\in H_j$ 最终成立，所以 $X(k)$ 属于所有 $H_j$。对 $a\ne b$，若 $X(k)_{ab}\ne0$，则其在 $D^j$ 共轭后的赋值为 $v((t_a/t_b)^j)v(X(k)_{ab})$。因 $v(t_a/t_b)\ne1$，某个方向的整数幂必使赋值超过 $1$，与属于 $I$ 矛盾。故 $X(k)=D_d$ 为对角矩阵，且由 $H_0$ 得 $D_d\in I$。由 $X(k)$ 的定义即 $k^{-1}g\sigma(k)=D_{td}$。 [Lean 源码 · 由紧性取聚点并排除每个非对角项](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=70#L62)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean&view=source&end=70#L42)
