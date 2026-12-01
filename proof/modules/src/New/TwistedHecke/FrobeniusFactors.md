# 一般矩阵的 Frobenius 乘积与系数整除

### L20 TwistingData.frobGenericMatrix

在字母 $s$ 的第 $d$ 步，取字母 $s-d$ 的一般矩阵，逐项施加 $P_0^d$ 次幂。所得矩阵的 $(b,c)$ 元为 $X_{s-d,b,c}^{P_0^d}$。 [Lean 源码 · 字母索引与逐项幂](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=20#L18)

### L25 TwistingData.frobOperator

以 $\delta(b,s)$ 表示深变量的指标。给定矩阵族 $\psi(s,d)$，字母 $s$ 的第 $b$ 行取长度 $m=\ell+\delta(b,s)$ 的积 $\psi(s,m-1)\cdots\psi(s,0)$。偶字母取此积的第 $b$ 行，奇字母取其转置伴随的第 $b$ 行。逐行组装每个字母的矩阵，取各矩阵的 $n$ 次对称幂，再对所有字母取 Kronecker 积。 [深变量指标](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l70-twistingdatadeepindicator) · [Lean 源码 · 按行选积长、取对称幂和张量积](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=26#L22)

### L30 TwistingData.letterConj

第 $s$ 个字母上的矩阵共轭送 $M$ 到 $\iota_s(h)M\iota_s(h^{-1})$。中间的两个逆矩阵在相邻乘积中相消，所以共轭保持单位和乘积。 [Lean 源码 · 用互逆关系构造乘法同态](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=31#L28)

### L35 TwistingData.indexWeight

给坐标 $a'$ 权 $P_0^{-\ell}$，给 $a$ 权 $-P_0^{-\ell}$，其余为零。公式用两个指标相减，若两个坐标重合则自动抵销。 [Lean 源码 · 归一化坐标权](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=35#L33)

### L44 TwistingData.frobOperator_map

换标量与矩阵乘积、伴随矩阵和对称幂相容。设 $h$ 按深指标使用的两个坐标块对角。将每个矩阵因子用 $\iota_s(h)$ 共轭，固定长度的乘积也随之共轭。偶字母的行选择同样相容，因为 $h$ 只混合同一块的行，而同一块的行使用同一长度。奇字母取转置伴随，转置改变共轭方向，伴随的行列式因子在 $h$ 与 $h^{-1}$ 间相消，得到 $\iota_s((h^{-1})^{\mathsf T})$ 的共轭；它仍只混合同一块的行。逐字母取对称幂并张量，便得到换标量的 Frobenius 算子是共轭后算子经 $\rho(h^{-1})$ 左乘、$\rho(h)$ 右乘所得。 [Lean 源码 · 兼容伴随矩阵并按分块核对逐行积长](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=56#L41)

### L62 TwistingData.frobOperator_mem

设 $G_t$ 是递减乘法滤过，且 $u\ge0$。给字母 $s$ 的第 $d$ 步坐标 $b$ 权 $\alpha_{s,d}(b)$，每一步诸权之和为零，且 $|\alpha_{s,0}(b)|\le u$。假定对 $d\le\ell$ 有 $\psi(s,d)_{bc}\in G_{\alpha_{s,d+1}(b)-\alpha_{s,d}(c)-u}$。在 $m$ 个因子的积中，每条中间坐标路径的权相加后留下 $\alpha_{s,m}(b)-\alpha_{s,0}(c)-mu$。用初始权的上界，得到第 $b$ 行各项都在 $G_{\alpha_{s,m}(b)-(m+1)u}$。空积时，对角项由 $1\in G_0$ 和初始权的上界得到，非对角项为零。 [Lean 源码 · 对积长归纳，按中间坐标相加](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=77#L58)

奇字母取转置伴随，其第 $b$ 行的余子式删除原矩阵第 $b$ 行。每项取同一积长 $m$ 矩阵的其余 $k-1$ 行各一次，故行权和为 $-\alpha_{s,m}(b)$，误差至多 $(k-1)(m+1)u$。偶字母直接保留原行权。记末权为 $x(b,s)=\pm\alpha_{s,m}(b)$。因为 $m\le\ell+1$，两种情形的统一误差可取 $k(\ell+2)u$。对称幂按输出指数 $\beta_s$ 累计行权，每个字母取 $n$ 个因子。所有字母相乘后，第 $\beta$ 行的各项均在 $G_{x\cdot\beta-Lnk(\ell+2)u}$。 [Lean 源码 · 余子式的行权及对称幂的逐项滤过](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=83#L67)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=83#L62)

### L85 TwistingData.X_mem_gaussFiltration

变量 $X_v$ 是系数为 $1$ 的单项式，变量部分已经贡献权 $\omega(v)$。在第 $\omega(v)$ 层只需要系数处于零层，故由 $1$ 的整性得到。 [Lean 源码 · 单变量的 Gauss 层](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=86#L85)

### L89 TwistingData.p_dvd_cj_frobenius_sub

先约化到 $O/(p)$，此时逐项取 $P_0^d$ 次幂是环同态。Frobenius 同余给出 $\iota_{s-d}(x)^{P_0^d}=\iota_s(x)$。先用 $h^{-1}$ 在字母 $s-d$ 共轭矩阵 $Y$ 后取逐项幂，于模 $p$ 意义下等于用 $\iota_s(h^{-1})$ 共轭 $Y^{(P_0^d)}$。再在 $s$ 用 $h$ 共轭，两个共轭相消。回到原环，所得矩阵与原逐项幂之差的每项都被 $p$ 整除。 [Frobenius 幂与循环字母同余](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l108-twistingdatafrobenius_pow_congr) · [Lean 源码 · 在模 $p$ 的环中将幂写成同态并消去共轭](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=96#L88)

### L102 TwistingData.pow_dvd_coeff_conj_frobOperator

设 $a'=a+1$，$\ell\le L$，$Lnk(\ell+2)\le P_0^\ell$，在 $a'$ 处分块。取 $h\in\mathrm{GL}_k(W)$。字母 $s$ 上的每个因子由字母 $j=s-d$ 的一般矩阵在 $j$ 经 $h^{-1}$ 共轭、逐项取 $P_0^d$ 次幂、再在 $s$ 经 $h$ 共轭所得。固定字母 $i$，令 $\lambda_b=(\mathbf1_{b=a'}-\mathbf1_{b=a})/P_0^\ell$。对输入指数数组 $\nu$ 和输出单项式 $\beta$，记 $C$ 为 $\beta$ 在字母 $i+\ell$ 的超额，$B$ 为 $\nu_i$ 的行权。对 $j\ne i$，假定 $\nu_j$ 的行、列权相等。若 $|C-B|>2c+1$，则输出行 $\beta$ 的每个矩阵元中，$X^\nu$ 的系数都被 $\varpi^c$ 整除。 [Lean 源码 · 系数整除的输入条件](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=107#L98)

**分配变量权。** 取 $\epsilon=\pm1$ 使 $\epsilon(C-B)=|C-B|$。令

$$
A_t(b)=\frac{\epsilon}{2}\lambda_b\frac{P_0^t}{q},\qquad
u=\frac1{2P_0^\ell},\qquad
\alpha_{s,d}(b)=A_{\,d+[s-d-i]_L}(b).
$$

变量 $X_{j,b,c}$ 的权 $\omega_{jbc}$ 在 $j=i$ 时取 $A_L(b)$，其余取 $A_{[j-i]_L}(b)-A_{[j-i]_L}(c)$。$\alpha_{s,d}$ 的权和为零，初始权的模至多为 $u$。若 $j=s-d\ne i$，则 $\alpha_{s,d+1}(b)-\alpha_{s,d}(c)=P_0^d\omega_{jbc}$；若 $j=i$，右侧还要减 $A_d(c)$，而 $|A_d(c)|\le u$。因而未共轭的幂 $X_{j,b,c}^{P_0^d}$ 具有所需的 Gauss 层。 [Lean 源码 · 定义权并比较循环差的两种情形](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=121#L108)

**控制模 $p$ 误差。** 在 $j$ 用 $h^{-1}$ 共轭，再逐项取幂并在 $s$ 用 $h$ 共轭，所得矩阵元与原幂之差的每个系数都被 $p=\varpi^2$ 整除。误差在字母 $j$ 的变量中齐次次数为 $P_0^d$，各变量权的模至多 $1/P_0^d$，故单项式权至少为 $-1$，Gauss 层至少为 $1$。所需的逐步下界至多 $1$，因为上一段的主权 $P_0^d\omega_{jbc}\le1$，而额外偏差由扣除 $u$ 吸收。故误差也满足该层条件。 [引用引理 · 共轭误差被 $p$ 整除](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l89-twistingdatap_dvd_cj_frobenius_sub) · [Lean 源码 · 逐个系数验证 Gauss 层](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=129#L114)

应用逐步滤过估计。按字母奇偶取末权 $\pm\alpha_{s,\ell+\delta(b,s)}(b)$。在 $a,a'$ 两坐标中，深坐标的符号为正，浅坐标的符号为负。令 $t=[s-i-\ell]_L$，代入后深坐标的幂指数为 $1+[t-1]_L$，浅坐标的为 $t$，其余坐标权为零。因此末权恰等于以 $i+\ell$ 为基点的超额权乘 $\epsilon/2$。从输出权 $\epsilon C/2$ 扣除 $X^\nu$ 的变量权。由于其他字母的行、列权相等，它们的贡献抵消，只剩 $\epsilon B/2$。总误差 $Lnk(\ell+2)u\le1/2$，故系数在阶数至少 $(|C-B|-1)/2>c$ 的层中，所以被 $\varpi^c$ 整除。 [Frobenius 乘积的逐步滤过估计](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l62-twistingdatafroboperator_mem) · [超额权的定义](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l81-twistingdataexcessweight) · [Lean 源码 · 识别末端超额、使用行列平衡并估计误差](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=131#L114)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=131#L102)

### L133 TwistingData.degree_le_of_coeff_frobOperator

固定字母 $j$，给该字母的一般矩阵变量权 $-1$，其余权 $0$。系数采用由环元素 $0$ 定义的乘幂滤过，因此正层只含零。用 $\alpha_{s,d}=0$、$u=P_0^\ell$，每个 $\psi(s,d)$ 的矩阵元层数至少为 $-u$，因为 $P_0^d\le P_0^\ell$。逐步滤过估计给最终条目层数至少为 $-Lnk(\ell+2)P_0^\ell$。一个非零系数不能出现在更低的变量权处，故其在字母 $j$ 的次数至多为 $Lnk(\ell+2)P_0^\ell$。 [Lean 源码 · 用零元素滤过将权界转为次数界](/?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean&view=source&end=138#L133)
