# 有限一般线性群的 Shintani 提升

基域和扩域的字符通过同一个半直积字符联系。恒等 Galois 分量上的限制给出扩域字符。自同构的固定域等于基域时，该分量上的值由扭曲范数下降到基域。

### L23 sum_evalGL_prod_eq_zero_iff

设 $P$ 为分块抛物子群，$\Xi_P$ 为各块字符的乘积，$\Xi=\operatorname{Ind}_P^G\Xi_P$，后者也由相应 Hall 乘积给出。取由 $A_xv$ 张成的循环空间。假设 $A_gA_xv=A_{gx}v$，故这些算子在循环空间上定义群表示。令 $I=\sum_g\overline{\Xi(g)}g$。因 $\Xi$ 为类函数，$I$ 中心，所以它消去初始生成向量等价于它消去所有 $A_xv$。

由字符平均的消失判据，$I$ 在循环空间上为零，当且仅当 $\Xi$ 与该空间字符的内积为零。Frobenius 互反把内积化成 $\Xi_P$ 与限制到 $P$ 的字符的内积。再用同一个消失判据，得到 $\sum_{p\in P}\overline{\Xi_P(p)}A_{py}v=0$ 对每个 $y$ 成立。所有步骤可逆，故得到全群加权和消失的等价。[字符平均消失判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l63-ischargroupalgelem_eq_zero_iff) · [Lean 源码 · 循环表示和互反](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=38#L20)

### L45 evalGL_detChar

在维数 $n$ 的矩阵相似类上，特征多项式常数项乘 $(-1)^n$ 等于行列式。将这一等式代入 $\mathrm{detChar}$ 的定义，得一般线性群上的取值为 $\chi(\det g)$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=46#L44)

### L57 exists_isChar_descendsTo_labelChar

设 $P$ 是 $k$ 上次数 $d$ 的不可约标签，$x$ 为其根，$L/k$ 是次数 $d$ 的有限域扩张。写 $q=|k|$、$m=[k':k]$、$g=\gcd(d,m)$，令 $N=k'(x)$。将 $P$ 的根列为 $x^{q^a}$ 后，$k'$ 的 Frobenius 每次令 $a$ 增加 $m$。因此共有 $g$ 个轨道，每轨道大小 $d/g=[N:k']$。取轨道代表 $a_j$，它们也各给出 $P$ 在 $k'$ 上的一个不可约因子。

对扩域的标签字符逐因子取秩内积。每个因子提供一个 $N^\times$ 上的环面平均，字符由 $x^{q^{a_j}}$ 命名。对 Hall 乘积用块平均互反，并用 $B\mu$ 的块平均公式。它将对角限制与商的 Möbius 因子分开，使原内积精确等于各环面上的乘积平均。记 $\Xi'$ 为在 $k'$ 上形成的标签函数，$\vartheta_j=\theta_{x^{q^{a_j}},|N|}$，则

$$
(-1)^d\langle \Xi', B\mu\rangle_d
=
\underset{(u_j)\in\prod_j N^\times}{\operatorname{mean}}
\left(\prod_j\overline{\vartheta_j(u_j)}\right)B(m_{(u_j)}),
$$

其中 $m_{(u_j)}$ 是按直和分量进行的标量乘法。符号 $(-1)^d$ 来自各不可约因子的次数相加。[环面平均公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l81-rankinner_greencuspidal_mulmu) · [Lean 源码 · 按不可约因子分解平均](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=75#L61) · [Lean 源码 · 归纳步](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=116#L103)

有限域张量积 $k'\otimes_k L$ 分解为 $\prod_jN$。可取各分量对 $L$ 的嵌入为先嵌入 $k(x)$，再作用 $q$ 次 Frobenius 的 $-a_j$ 次幂。用 $\Phi$ 表示 $N$ 上的 $q$ 次 Frobenius。若 $t$ 的各分量为 $u_j$，将所有 $k'/k$ Galois 变换后的 $t$ 相乘，再沿第零个嵌入评价，得到

$$
\prod_j\prod_{i=0}^{m/g-1}\Phi^{a_j+di}(u_j)
=\prod_j\operatorname{Nm}_{N/k(x)}(u_j)^{q^{a_j}}.
$$

这里 $a_j+di$ 模 $m$ 各出现一次，因为 $a_j$ 枚举模 $g$ 的各类，而 $d/g$ 与 $m/g$ 互素。范数的命名字符公式使 $\theta_x$ 在上述乘积的值等于 $\prod_j\vartheta_j(u_j)$。由环面诱导的下降定理，存在一个半直积字符在基域下降为 $C_{\theta_x}\mu$。其扩域限制与任意 $B$ 的内积恰为上述范数平均。比较内积，识别扩域限制为 $(-1)^d\Xi'\mu$。这就是所求的两条下降关系。[Lean 源码 · 张量分解、范数与两边下降](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=102#L76) · [环面诱导的下降定理](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l363-exists_torus_induced_descendsto)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=116#L57)

### L121 labelChar_gal_map

设 $\sigma$ 在 $k'$ 上为 $q^a$ 次幂。系数逐项作用 $\sigma$ 时，矩阵特征根按 $q^a$ 次幂变换。对于不可约标签 $P$，同样变换标签的根 $x$，得到 $\sigma P$ 的根 $x^{q^a}$。根命名的关系 $\theta_x(z^{q^a})=\theta_{x^{q^a}}(z)$ 把变换移到标签一侧。稳定子空间与商的求和也沿 $\sigma$ 双射重编号，因此这条协变关系保持 Hall 乘积。对标签的不可约因子归纳，得到 $\Xi_c(\sigma g)=\Xi_{\sigma c}(g)$。[根的幂与尖型函数](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l47-rankpart_greencuspidal_pow) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=135#L118)

### L141 lift_detChar

设上域字符 $\chi'$ 的命名单位等于 $\chi$ 的命名单位在扩域中的像。由范数兼容性，$\chi'=\chi\circ\operatorname{Nm}_{k'/k}$。以

$$
(g,\sigma)\longmapsto\chi(\operatorname{Nm}_{k'/k}(\det g))
$$

定义半直积上的一维角色。域范数不随 $\sigma$ 改变，故它保乘法。限制到 $\sigma=1$ 得到 $\chi'\circ\det$。若 $\sigma$ 的不动域为 $k$，半直积的满周期幂的行列式是 $\det g$ 的范数，因此该角色下降到底域的 $\chi\circ\det$。这在每个秩给出真正字符的提升。[字符命名与范数](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l48-thetachar_eq_apply_norm_pow) · [Lean 源码 · 构造](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=150#L137)

### L155 fixed_eq_range_iff_ne_one

素数次域扩张的中间域只有两端。非恒等自同构的不动域是一个真中间域，故等于基域。恒等自同构固定整个扩域，与基域不同，得到等价。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=157#L152)

### L159 DescendsTo.card_mul_classInner

设域扩张次数是素数，Galois 群有 $N$ 个元素。将半直积上的字符内积按 Galois 分量分组。乘 $N$ 后，成为各分量上归一化内积的总和。恒等分量给两个限制字符的内积。每个非恒等分量都由 L155 有基域作为不动域，下降条件与扭曲范数纤维平均让该分量贡献同一个底域秩内积 $\langle F,G\rangle$。其余分量共 $N-1$ 个，故

$$
N\langle\Phi,\Psi\rangle=
\langle\Phi|_{\mathrm{GL}(k')},\Psi|_{\mathrm{GL}(k')}\rangle+
(N-1)\langle F,G\rangle.
$$

[Lean 源码 · 逐 Galois 分量求平均](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=168#L159)

### L174 shintani_lift_labelChar

设有限域扩张 $k'/k$ 的次数为素数，且取忠实的命名字符。Hall 乘积与提升相容，故按标签的不可约分解归纳，只须提升首一不可约因子 $P$。若 $P$ 有根 $1$，则 $P=X-1$，由 L141 的平凡行列式字符得到结论。以下设 $P(1)\ne0$，记 $d=\deg P$、$N=[k':k]$。设底域字符 $F=\Xi_P$、扩域字符 $Y=\Xi_{P'}$，其中 $P'$ 是系数映射后的 $P$。基域与扩域标签都平方自由，Green 字符定理给出不可约性。由 L121，$Y$ 在 Galois 作用下不变。

**先取虚字符并比较两个内积。** 对 $P$ 的根命名 $\theta$，取 Brauer 根和 $B_\theta$ 的虚字符提升 $\beta$，记其扩域限制为 $B'$。用 Möbius 函数的逐点乘法和常数函数的 Hall 乘法，构造一个下降为 $F$ 的虚字符 $\Phi$。它的扩域限制为秩 $d$ 分量

$$
Z=(-1)^d\bigl((B'\mu')*\mathbf1\bigr)_d.
$$

由于 $\langle F,F\rangle=1$，对 $\Phi$ 用 L159 得 $N\langle\Phi,\Phi\rangle=\langle Z,Z\rangle+N-1$。[Lean 源码 · 虚字符及第一个内积](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=186#L174)

**比较扩域限制的重数。** 由 L57，另有真正字符 $J$，它下降为 $C_\theta\mu$，扩域限制为 $(-1)^dY\mu'$。把 L159 用于 $J,\beta$。因为 $P(1)\ne0$，和 $F$ 或 $Y$ 取内积时，Hall 乘常数函数 $\mathbf1$ 可以消去。Möbius 函数为实值，因此可在内积的两侧移动其逐点乘法。由 $C_\theta=(B_\theta\mu)*\mathbf1$，底域项 $\langle C_\theta\mu,B_\theta\rangle$ 等于 $\langle F,F\rangle=1$。同理，扩域项 $(-1)^d\langle Y\mu',B'\rangle=\langle Y,Z\rangle$。所以

$$
N\langle J,\beta\rangle=\langle Y,Z\rangle+N-1.
$$

$J$ 是字符，$\beta$ 是整数虚字符，故 $\langle J,\beta\rangle$ 是整数，得到 $\langle Y,Z\rangle\equiv1\pmod N$。[可消去的常数函数](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l445-rankinner_labelchar_mul_constone) · [Lean 源码 · 重数同余](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=195#L183)

两条内积条件和 $Y$ 的 Galois 不变性允许应用半直积字符扩张判据。把 $\Phi$ 在恒等分量上的值换成 $Y$，其余分量沿用 $\Phi$，所得是真正的不可约字符。它在非恒等分量仍下降为 $F$，在恒等分量的限制恰为 $Y$，所以给出正整数系数的提升。对原标签把各因子的提升相乘，得所求。[半直积扩张判据](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l98-isirrcharextend_semidirect) · [Lean 源码 · 扩张与平凡因子](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=197#L187)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=197#L174)
