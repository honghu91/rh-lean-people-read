# 有限阿代尔的导子与数域的自湮灭性质

有限部分的标准加性特征 $\psi_f$ 用有理代表的迹定义。以下刻画它对整有限阿代尔的湮灭子，并把这一结论与无穷位的迹配对合在一起。 [数学说明 · 有限部分与全阿代尔加性特征的构造](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean)

### L15 isOfFinOrder_ψf

给定有限阿代尔 $x$，清分母取得正整数 $N\ne0$ 使 $Nx$ 整。整有限阿代尔在 $\psi_f$ 的核内，由特征标的加法到乘法性质，$\psi_f(x)^N=\psi_f(Nx)=1$。 [有限阿代尔清分母](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean 源码 · 用非零整数倍整性推出有限乘法阶](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=16#L15)

### L18 continuous_ψf

整有限阿代尔环是零的开邻域，且 $\psi_f$ 在其中恒为一。因此 $\psi_f$ 在零处连续，再用加性特征的乘法法则把连续性平移到任意点。 [Lean 源码 · 用核中的开零邻域证明连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=19#L18)

### L21 continuous_stdAddChar

全阿代尔特征是有限部分的 $\psi_f$ 与无穷部分连续线性实函数的圆周指数相乘，因而连续。 [Lean 源码 · 标准特征两个因子的连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source#L21)

### L25 forall_ψf_mul_eq_one

任意有限阿代尔都可写成 $x=a+x_0$，其中 $a\in E$、$x_0$ 整。对整 $u$，$ux_0$ 仍整，所以 $\psi_f(ux)=\psi_f(ua)$。由于全局整数在整有限阿代尔中稠密且字符连续，要求该值对所有整 $u$ 为一，等价于对 $u\in\mathcal O_E$ 为一。此时字符取迹的圆周指数，故条件成为 [用数域元素代表模整有限阿代尔的类](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l138-exists_sub_mem_%C3%B4)

$$
\operatorname{Tr}_{E/\mathbb Q}(a\mathcal O_E)\subseteq\mathbb Z.
$$

这是 $a$ 属于逆不同理想 $\mathfrak d^{-1}$ 的定义，也等价于 $da\in\mathcal O_E$ 对每个 $d\in\mathfrak d$ 成立。由于每个 $dx_0$ 整，后一个条件恰好等价于每个 $dx$ 整。 [数学证明 · 全局整元在整有限阿代尔中稠密](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l129-dense_ô) · [Lean 源码 · 由迹的对偶理想识别整有限阿代尔的湮灭子](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=30#L23)

### L32 eq_zero_of_forall_mul_integral

设 $xa$ 对每个有限阿代尔 $x$ 都整。零的每个邻域都含形如 $N\widehat{\mathcal O}_E$ 的集合，其中 $N\ne0$。取 $x=N^{-1}$，得 $a\in N\widehat{\mathcal O}_E$。所以 $a$ 在每个零邻域中，由 Hausdorff 性得 $a=0$。 [有限阿代尔的零邻域基](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l95-mem_nhds_zero_finadele_iff) · [Lean 源码 · 对每个零邻域选整数倍整环并代入其逆](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=34#L32)

### L38 eq_of_ψf

若 $\psi_f(ta)=\psi_f(tb)$ 对所有 $t$ 成立，则 $\psi_f(t(a-b))=1$。固定任意 $r$，将 $t$ 取成 $ru$，其中 $u$ 遍历整有限阿代尔。由 L25，对一个固定的非零 $d\in\mathfrak d$ 有 $d r(a-b)$ 整。因 $d$ 在数域中可逆，$dr$ 仍遍历全部有限阿代尔。L32 因而给出 $a-b=0$。 [Lean 源码 · 用不同理想中的非零元素消去整性条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=41#L36)

### L43 ψf_star

在数域的对角像上，$\psi_f(a)$ 由迹定义。共轭是 $\mathbb Q$ 代数自同构，保持迹，所以 $\psi_f(\bar a)=\psi_f(a)$。连续性与数域在有限阿代尔中的稠密性，把等式延伸到全部有限阿代尔。 [Lean 源码 · 先在数域上验证迹不变，再沿稠密嵌入延拓](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=44#L43)

### L48 abs_norm_eq_prod_norm_sq

全虚数域的复嵌入按共轭成对。每个共轭对在范数乘积中的模是 $|\Phi_v(x)|^2$，因此 $|N_{E/\mathbb Q}(x)|=\prod_{v\mid\infty}|\Phi_v(x)|^2$。 [Lean 源码 · 将域范数的嵌入积按无穷位配对](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=49#L48)

### L51 one_le_prod_norm_Φ

非零代数整数的域范数是非零整数，故绝对值至少为一。将 L48 代入并取平方根，得到 $\prod_v|\Phi_v(y)|\ge1$。 [Lean 源码 · 用非零整数范数的绝对值下界](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=54#L51)

### L56 trace_eq_sum_Φ

迹是全部复嵌入值之和。每个无穷位贡献一对互为共轭的值，其和为 $2\Re\Phi_v(x)$。因此 $\operatorname{Tr}_{E/\mathbb Q}(x)=\sum_{v\mid\infty}2\Re\Phi_v(x)$。 [Lean 源码 · 将迹的嵌入和改写为共轭对的实部之和](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=58#L56)

### L62 psi_toAdele

在数域对角线上，有限部分的指数参数是 $\operatorname{Tr}(a)$，无穷部分按 L56 给出其负值。二者抵消，故标准全阿代尔特征在对角线上恒等于一。 [Lean 源码 · 对角嵌入中有限和无穷特征的抵消](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=62#L60)

### L64 exists_eq_emb_of_trace_rat

设 $z=(z_v)_v$ 满足 $\sum_v2\Re(\Phi_v(b)z_v)\in\mathbb Q$ 对每个 $b\in E$ 成立。取 $E$ 的一组有理基 $e_i$。Minkowski 实同构使 $\Phi(e_i)$ 成为无穷位空间的实基，故写 $z=\sum_i c_i\Phi(e_i)$。取与 $e_i$ 关于迹配对对偶的基 $e_j^\vee$。代入 $b=e_j^\vee$ 后，L56 给出上述求和等于

$$
\sum_i c_i\operatorname{Tr}(e_j^\vee e_i)=c_j.
$$

所以每个 $c_j$ 有理。于是 $a=\sum_i c_i e_i$ 是数域元素，且 $z=\Phi(a)$。 [数学证明 · 复位 Minkowski 实同构](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l82-exists_mixedequiv) · [Lean 源码 · 用迹对偶基读出无穷位展开的有理系数](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=70#L64)

### L74 mem_ratAdeles_of_psi

设 $x=(z,x_f)$ 满足 $\psi(bx)=1$ 对每个 $b\in E$ 成立。有限字符 $\psi_f(bx_f)$ 由一个有理迹给出，所以可写为 $\exp(2\pi i q_b)$，$q_b\in\mathbb Q$。于是

$$
\exp\!\left(2\pi i\left(q_b-\sum_v2\Re(\Phi_v(b)z_v)\right)\right)=1.
$$

括号内是整数，故对每个 $b$，其中的实配对和是有理数。由 L64，存在 $a\in E$ 使 $z=\Phi(a)$。这时对角元素 $a$ 的两部分抵消给出 $\psi_f(bx_f)=\psi_f(ba)$ 对所有 $b\in E$。连续性和稠密性将等式延伸到所有有限阿代尔乘子。L38 给出 $x_f=a$ 的对角像，故 $x$ 本身是对角有理点。 [Lean 源码 · 从有限字符取有理相位，再由稠密性和非退化性识别有限坐标](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=77#L72)

### L79 eq_zero_of_forall_stdAddChar_eq_one

若 $\psi(ux)=1$ 对所有全阿代尔 $u$ 成立，先取有理乘子，L74 给出 $x$ 是数域对角像。再取只有有限部分的乘子，得到 $\psi_f(t x_f)=1$ 对所有 $t$ 成立，所以 $x_f=0$。数域嵌入任一有限位完备化是单射，故对角元素只能是零。 [Lean 源码 · 先识别为对角点，再用有限部分的非退化性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=81#L79)
