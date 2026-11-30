# 一般矩阵的 Frobenius 乘积与系数整除

### L20 TwistingData.frobGenericMatrix

在字母 $s$ 的第 $d$ 步，取字母 $s-d$ 的一般矩阵，逐项施加 $P_0^d$ 次幂。所得矩阵的 $(b,c)$ 元为 $X_{s-d,b,c}^{P_0^d}$。 [Lean 源码 · 字母索引与逐项幂](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=20#L18)

### L25 TwistingData.frobOperator

给定矩阵族 $\psi(s,d)$。在字母 $s$ 的第 $b$ 行，取长度 $m=\ell+\mathbf1_{(b,s)\text{ 为深变量}}$ 的积 $\psi(s,m-1)\cdots\psi(s,0)$。偶字母取此积的第 $b$ 行，奇字母取其转置伴随矩阵的第 $b$ 行。这样先逐行组装每个字母的矩阵，再取 $n$ 次对称幂，最后在所有字母上取 Kronecker 积。 [Lean 源码 · 按行选积长、取对称幂和张量积](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=26#L22)

### L30 TwistingData.letterConj

第 $s$ 个字母上的矩阵共轭送 $M$ 到 $\iota_s(h)M\iota_s(h^{-1})$。中间的两个逆矩阵在相邻乘积中相消，所以共轭保持单位和乘积。 [Lean 源码 · 用互逆关系构造乘法同态](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=31#L28)

### L35 TwistingData.indexWeight

给坐标 $a'$ 权 $P_0^{-\ell}$，给 $a$ 权 $-P_0^{-\ell}$，其余为零。公式用两个指标相减，若两个坐标重合则自动抵销。 [Lean 源码 · 归一化坐标权](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=35#L33)

### L44 TwistingData.frobOperator_map

换标量与矩阵乘积、伴随矩阵和对称幂相容。设 $h$ 按深指标使用的两个坐标块对角。将每个矩阵因子用 $\iota_s(h)$ 共轭，固定长度的乘积也随之共轭。偶字母的行选择同样相容，因为 $h$ 只混合同一块的行，而同一块的行使用同一长度。奇字母取转置伴随，转置改变共轭方向，伴随的行列式因子在 $h$ 与 $h^{-1}$ 间相消，得到 $\iota_s((h^{-1})^{\mathsf T})$ 的共轭；它仍只混合同一块的行。逐字母取对称幂并张量，便得到换标量的 Frobenius 算子是共轭后算子经 $\rho(h^{-1})$ 左乘、$\rho(h)$ 右乘所得。 [Lean 源码 · 兼容伴随矩阵并按分块核对逐行积长](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=56#L41)

### L62 TwistingData.frobOperator_mem

设 $G_t$ 是递减乘法滤过。对各字母 $s$，给第 $d$ 步的坐标 $b$ 权 $\alpha_{s,d}(b)$，每一步权和为零，且 $|\alpha_{s,0}(b)|\le u$。假定 $\psi(s,d)_{bc}\in G_{\alpha_{s,d+1}(b)-\alpha_{s,d}(c)-u}$。在 $m$ 个因子的矩阵乘积中，沿每条中间坐标路径，内部的权一减一加相消，留下 $\alpha_{s,m}(b)-\alpha_{s,0}(c)-mu$。所以每个第 $b$ 行矩阵元都在 $G_{\alpha_{s,m}(b)-(m+1)u}$。 [Lean 源码 · 对积长归纳，按中间坐标相加](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=77#L58)

若字母为奇，转置伴随的第 $b$ 行用到删去第 $b$ 行的余子式。每项取其余 $k-1$ 行各一次，行权和为 $-\alpha_{s,m}(b)$，误差至多 $(k-1)(m+1)u$。偶字母直接取原行权。把两种末行权记为 $x(b,s)=\pm\alpha_{s,m}(b)$，每个矩阵元的统一误差可取 $k(\ell+2)u$。对称幂的第 $\beta_s$ 行按输出指数累计这些权，每字母恰取 $n$ 个因子。所有字母相乘后，第 $\beta$ 行的每个系数属于 $G_{x\cdot\beta-Lnk(\ell+2)u}$。 [Lean 源码 · 余子式的行权及对称幂的逐项滤过](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=83#L67)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=83#L62)

### L85 TwistingData.X_mem_gaussFiltration

变量 $X_v$ 是系数为 $1$ 的单项式，变量部分已经贡献权 $\omega(v)$。在第 $\omega(v)$ 层只需要系数处于零层，故由 $1$ 的整性得到。 [Lean 源码 · 单变量的 Gauss 层](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=86#L85)

### L89 TwistingData.p_dvd_cj_frobenius_sub

在商环 $O/(p)$ 中，逐项取 $P_0^d$ 次幂来自一个环同态。相隔 $d$ 个字母的嵌入满足 $\iota_{s-d}(x)^{P_0^d}=\iota_s(x)$ 于该商。于是先在 $s-d$ 以 $h^{-1}$ 共轭矩阵 $Y$，再取逐项幂，相当于以 $\iota_s(h^{-1})$ 共轭 $Y^{(P_0^d)}$。再在 $s$ 以 $h$ 共轭，两个共轭抵销。提升回原环，结果与未共轭的逐项幂之差逐元被 $p$ 整除。 [Lean 源码 · 在模 $p$ 的环中将幂写成同态并消去共轭](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=96#L88)

### L102 TwistingData.pow_dvd_coeff_conj_frobOperator

设 $a'=a+1$，$\ell\le L$，$Lnk(\ell+2)\le P_0^\ell$。固定字母 $i$，令 $\lambda_b=(\mathbf1_{b=a'}-\mathbf1_{b=a})/P_0^\ell$。给定输入矩阵变量的指数数组 $\nu$ 和输出单项式 $\beta$，记 $C$ 为 $\beta$ 在字母 $i+\ell$ 的超额，$B$ 为 $\nu_i$ 的行权。对 $j\ne i$，假定 $\nu_j$ 的行、列权相等。证明的目标是 $|C-B|>2c+1$ 时相关系数被 $\varpi^c$ 整除。 [Lean 源码 · 系数整除的输入条件](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=107#L98)

**分配变量权。** 取 $\epsilon=\pm1$ 使 $\epsilon(C-B)=|C-B|$。令

$$
A_t(b)=\frac{\epsilon}{2}\lambda_b\frac{P_0^t}{q},\qquad
u=\frac1{2P_0^\ell},\qquad
\alpha_{s,d}(b)=A_{\,d+[s-d-i]_L}(b).
$$

变量 $X_{j,b,c}$ 的权 $\omega_{jbc}$ 在 $j=i$ 时取 $A_L(b)$，其余取 $A_{[j-i]_L}(b)-A_{[j-i]_L}(c)$。$\alpha_{s,d}$ 的权和为零，初始权的模至多为 $u$。若 $j=s-d\ne i$，则 $\alpha_{s,d+1}(b)-\alpha_{s,d}(c)=P_0^d\omega_{jbc}$；若 $j=i$，右侧还要减 $A_d(c)$，而 $|A_d(c)|\le u$。因而未共轭的幂 $X_{j,b,c}^{P_0^d}$ 具有所需的 Gauss 层。 [Lean 源码 · 定义权并比较循环差的两种情形](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=121#L108)

**控制共轭误差。** 先在 $j$ 以 $h^{-1}$ 共轭，逐项取幂，再在 $s$ 以 $h$ 共轭，所得矩阵元与原幂相差一个模 $p$ 为零的多项式。该误差在字母 $j$ 的次数为 $P_0^d$，每个变量的权的绝对值至多 $1/P_0^d$。所以其单项式权至少为 $-1$，同时系数被 $p=\varpi^2$ 整除，总 Gauss 层至少为 $1$，足以满足逐步矩阵乘积的下界。 [引用引理 · 共轭误差被 $p$ 整除](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l89-twistingdatap_dvd_cj_frobenius_sub) · [Lean 源码 · 逐个系数验证 Gauss 层](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=129#L114)

因此可用逐步滤过估计。末端按奇偶读 $\pm\alpha_{s,\ell+\mathbf1_{\rm deep}}$，恰等于字母 $i+\ell$ 的超额权乘 $\epsilon/2$，因为相邻的 $a,a'$ 正好分处两个深度块。从输出权 $\epsilon C/2$ 扣掉 $X^\nu$ 的变量权，后者由其他字母的行列平衡化为 $\epsilon B/2$。总误差 $Lnk(\ell+2)u\le1/2$，故该系数的滤过指标至少为 $(|C-B|-1)/2>c$，得到 $\varpi^c$ 整除。 [Lean 源码 · 识别末端超额、使用行列平衡并估计误差](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=131#L114)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=131#L102)

### L133 TwistingData.degree_le_of_coeff_frobOperator

固定字母 $j$，给该字母的一般矩阵变量权 $-1$，其余权 $0$。系数采用由环元素 $0$ 定义的乘幂滤过，因此正层只含零。用 $\alpha_{s,d}=0$、$u=P_0^\ell$，每个 $\psi(s,d)$ 的矩阵元层数至少为 $-u$，因为 $P_0^d\le P_0^\ell$。逐步滤过估计给最终条目层数至少为 $-Lnk(\ell+2)P_0^\ell$。一个非零系数不能出现在更低的变量权处，故其在字母 $j$ 的次数至多为 $Lnk(\ell+2)P_0^\ell$。 [Lean 源码 · 用零元素滤过将权界转为次数界](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=138#L133)
