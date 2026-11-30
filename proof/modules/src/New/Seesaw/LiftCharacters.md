# 末端分支、层素数的 Fourier 算子与整性

## 分支后的有限与无穷位估计

### L20 Data.GaugeLe.restrictToY_of_diag

固定在素数 $p$ 上的嵌入。设有限酉点 $d$ 在权嵌入下只有末对角元可能不是 $1$，且该元在 $\overline{l(\tau)}$ 属于 $\pi$ 的支集时为 $N$，否则为 $1$。设 $\phi$ 在以 $d$ 平移的格中 gauge 至多为 $c$。计算 $Y_m$ 上 $g$ 的限制值时，将 $g$ 嵌入 $X_m$ 的块对角点，再用分支交织公式把 $d^{-1}$ 移过分支矩阵。此时在位点 $\tau$ 引入末坐标的逆元的 $\operatorname{branchExp}(\tau)$ 次幂。在 $\overline{l(\tau)}$ 除尽 $\pi$ 时，$\Phi_\tau(\bar\pi)$ 与 $N$ 在该 $p$ 进嵌入下局部范数相同，否则前者的局部范数为 $1$。因此交织公式给出的标量范数与限制定义中的 $\Phi_\tau(\bar\pi)^{-\operatorname{branchExp}(\tau)}$ 的范数恰好相等。剩下的分支矩阵系数全整，算子 gauge 至多为 $1$，故在未平移的格上，限制的 gauge 至多为 $c$。 [限制映射及其归一化](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l93-datarestricttoy) · [整数分支矩阵的交织公式](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Lean 源码 · 分支交织、局部赋值比较及整矩阵界](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=33#L20)

### L37 Data.GaugeLe.restrictToY

若 $p\ne N$，则 $p$ 上各嵌入所诱导的位点及其共轭均不在 $\pi$ 的支集内。所需的末坐标对角因子都等于 $1$，故上一条可取 $d=1$，直接保持原格上的 gauge 上界。 [Lean 源码 · 用 $p\ne N$ 排除非平凡对角因子](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=39#L35)

### L41 Data.weylNormSq_restrictToY_le

任一复嵌入都将 $\bar\pi$ 的平方复模送到 $N$，因为 $\pi$ 在虚二次域且 $\pi\bar\pi=N$。限制定义中的缩放使平方范数乘以 $N^{-\sum_\tau\operatorname{branchExp}(\tau)}$。整数分支矩阵在复嵌入下系数不变，且若 $L$ 控制目标权中高度至少 $k$ 的总盒数，其平方算子范数至多为 $L^{6L}$。用各高度的列数、秩及数据尺度给出 $6L\log L\le x^{70}$。两因子相乘，得到限制后的平方范数至多为原取值平方范数乘 $\exp(x^{70}-(\sum_\tau\operatorname{branchExp}(\tau))\log N)$。 [引用引理 · 整分支矩阵的范数界](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Lean 源码 · 高列的盒数与缩放的对数](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=51#L41)

## 用共轭位点描述列层

### L55 Data.nonInducedPlaces

在指定的 $p$ 进嵌入下，对 CM 型中的每个 $\tau$ 取其诱导有限位点 $l(\tau)$ 的共轭，得到有限集合。随后取 $p=N$，记此时的集合为 $S_N=\{\overline{l(\tau)}:\tau\in\Phi\}$。 [权嵌入诱导的有限位点](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l73-datainducedplace) · [Lean 源码 · 取所有诱导位点的共轭像](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=55#L53)

### L57 Data.isSplitLevel_nonInducedPlaces

专取 $N$ 进嵌入。由 $N\equiv1\bmod N_1d$，$N$ 在 $E$ 完全分裂。每个 $w\mid N$ 的剩余域为 $\mathbb F_N$，$N$ 在 $w$ 处的阶数为一次。CM 型给出的诱导位点加上其共轭穷尽 $N$ 上的位点，故 $S_N\cup\bar S_N$ 是所有 $N$ 上位点。两个直接诱导位点不会互为共轭，因为它们在虚二次子域上的限制相同，而 $N$ 在该二次域分裂，两个共轭位点在该子域上的限制不同。因此 $S_N$ 与其共轭不交，满足分裂层的条件。 [分裂层的局部条件](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l25-issplitlevel) · [Lean 源码 · 覆盖、剩余域与共轭不交](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=61#L57)

### L67 Data.diagPointN

定义第 $j$ 级的有限酉点 $d_j$。在 $S_N$ 中同时除尽 $\pi$ 的位点上取 $\operatorname{diag}(1,\ldots,1,N)$，在 $S_N$ 的其余位点取 $1$。另半边的共轭分量由酉条件确定，所有远离 $N$ 的分量为 $1$。 [Lean 源码 · 把分裂处的局部对角阵嵌入有限酉群](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=67#L65)

### L71 Data.conjEmbedGL

先将 $S_N$ 处的一族可逆矩阵嵌入 $X_j$ 的有限酉群，再取 $d_j$ 共轭 $g\mapsto d_jgd_j^{-1}$。 [Lean 源码 · 局部嵌入与共轭合成](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=71#L69)

### L75 Data.nonInducedRep

用上述共轭后的嵌入限制第 $j$ 级光滑形式的右平移表示，得到 $S_N$ 处局部一般线性群在该级形式上的表示。 [Lean 源码 · 限制光滑形式表示](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=76#L73)

### L78 Data.adeleExtension_map_diagN

在位点 $\tau$ 计算权嵌入时，它含复共轭，因此取有限点在 $\overline{l(\tau)}$ 处的分量。该位点已属于 $S_N$。若又属于指定的对角支集 $S$，末对角元为 $N$，否则为 $1$。其余对角元恒为 $1$。 [Lean 源码 · 计算分裂处的分量和权嵌入](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=82#L78)

### L84 Data.lastColDatum_conj_ne_zero_iff

固定 $w\in S_N$。若 $w\mid\pi$，写 $k_w$ 的四块为 $A,b,c,u$，其中 $u$ 是末对角元。共轭后的矩阵为

$$
d_{j,w}^{-1}k_wd_{j,w}=
\begin{pmatrix}A&Nb\\c/N&u\end{pmatrix}.
$$

在 $w\mid\pi$ 时，上式为整且其末列模 $N$ 等于末基向量，当且仅当 $A,b,c,u$ 为整且末行 $(c,u)$ 模 $N$ 等于标准末行。若 $\bar w\mid\pi$，则 $d_{j,w}=1$，需要 $k_w$ 为整且其末列满足同余。酉条件把末列同余转写为 $k^{-1}_{\bar w}$ 的末行同余。每个共轭对恰有一处除尽 $\pi$，所以逐处的这些条件等价于指标非零。 [Lean 源码 · 对角共轭、降模和酉逆的逐项条件](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=95#L84)

### L97 Data.atPlaces_conj_mem_mirabolic

若 $k$ 属于列层，则 $k^{-1}$ 也属于列层。对二者应用指标的局部等价式，可知共轭后的局部矩阵及其逆都为整，且该矩阵的末列模 $N$ 固定末基向量。故它属于所用的 mirabolic 子群。 [Lean 源码 · 分别检查共轭矩阵和其逆](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=101#L97)

### L103 Data.mem_ramified_of_mem_ramifiedColumns

固定 $w\in S_N$，在 $w,\bar w$ 中恰有一处 $v$ 除尽 $\pi$。分歧列可写成 $\psi-z_v\psi$，其中 $z_v$ 是仅在 $v,\bar v$ 可能非平凡的中心标量平移。此标量可由 $S_N$ 处只在 $w$ 非平凡的局部单位给出。标量与 $d_0$ 交换，所以在共轭后的局部表示中仍给出同一差。对每个 $w$ 如此，即得到局部定义所需的分歧条件。 [数学证明 · 对每个位点写成中心平移差](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l207-dataexists_eq_sub_centralgen) · [Lean 源码 · 取共轭对的一方并识别标量作用](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=108#L103)

### L112 Data.fourierOp_mem_column

设 $\phi$ 被列层固定，取列层元素 $k$。它在 $S_N$ 处的分量经 $d_0^{-1}$ 共轭后属于 mirabolic 子群。设 $a,b$ 是 Fourier 换元引理所给的局部元素，$g_a,g_b$ 是它们经共轭嵌入后的整体像。要证明，当 $g_a k g_b$ 的共轭局部分量仍属 mirabolic 时，$g_a k g_b$ 固定 $\phi$。改动 $g_a k g_b k^{-1}$ 支撑在 $N$ 上，其共轭局部分量及其逆均在 mirabolic 子群中。对二者用末列指标的等价式，得到该改动在 $N$ 上为整可逆，且满足 $\pi$ 处的列层同余。选择位点与 $N$ 上位点不交，所以它也属于选择层。于是改动属于列层，$g_a k g_b$ 固定 $\phi$，换元引理遂给出 $k$ 固定 $F\phi$。对所有 $k$ 成立，所以 Fourier 算子保持列空间。 [mirabolic 子群下的 Fourier 和换元](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l178-issplitlevelmirabolic_fix_fourierop) · [支撑在层素数上时的选择层条件](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l166-datamem_chosenlevel_of_supportedon) · [Lean 源码 · 验证改动属于列层](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=123#L110)

### L128 Data.exists_indexDvd_fourierOp_pow

写 $\mathcal A_d$ 为列空间中相对于右平移 $d$ 的整格。对每个初始坐标 $a$，令 $t_a$ 为对全部双陪集和 Weyl 基指标求和的 $a$ 坐标权重，其权重还在无穷位点上求和。记 $a_*$ 为末坐标，$D=d_0$，$d_S$ 为在 $S_N\cap S$ 处给出逆末坐标对角元的有限点。先证

$$
\operatorname{IndexDvd}(\mathcal A_{D d_S},\mathcal A_D,N^{t_{a_*}}).
$$

在双陪集代表上选有理整化坐标，使原整格的规范条件成为 Weyl 系数逐个整。给某个坐标乘 $N$ 的幂，指数取该基指标的末坐标总权重。Weyl 表示在对角矩阵上按填表权重分解，所以这个幂足以吸收 $D d_S$ 到 $D$ 的末坐标差。全体坐标的缩放矩阵为对角阵，行列式是 $N^{t_{a_*}}$，于是从对角整矩阵得到所需的指数见证。 [引用引理 · 行列式给出指数见证](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l68-indexdvdof_det_dvd) · [Lean 源码 · 正规化类代表并计算对角权重](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=151#L132)

取 $S$ 为 $\pi$ 的支集，得从 $\mathcal A_1$ 到 $\mathcal A_D$ 的初始指数界。对 $\phi\in\mathcal A_D$，展开一次 $F$，每项的加法特征标值范数为 $1$，相应整平移不增加 Weyl gauge，共同对角因子使其落在 $\mathcal A_{D d_{S_N}}$。又 $F$ 保持列层。由上式，将一次 $F$ 的输出要求为 $\mathcal A_D$ 中的元素，拉回到输入端至多增加指数 $t_{a_*}$。把这些指数见证依次复合，归纳得到从 $\mathcal A_1$ 到 $F^{\varrho+1}$ 对 $\mathcal A_D$ 的原像的重组满足以 $N^\ell$ 为界的指数整除条件，可取 $\ell=(\varrho+2)t_{a_*}$。 [指数整除允许合成重组矩阵](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l20-indexdvd) · [Lean 源码 · 初始格切换、逐次拉回并展开 Fourier 算子](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=161#L152)

交换两个坐标的置换矩阵使 Weyl 对角表示共轭，所以各 $t_a$ 相等。对所有 $a$ 求和，得到全部填表盒数的和，至多为 $\dim_{\mathbb C}\mathcal C\cdot fa$，这里右端的 $a$ 是数据的高度尺度。因初始秩为 $k$，$t_{a_*}\le\dim\mathcal C\cdot fa/k$。再用尺度条件 $(\varrho+2)a/k\le4mb$，故 $\ell\le4mfb\dim\mathcal C$。 [Lean 源码 · 用坐标对称性平均并吸收尺度](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=169#L162)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=169#L128)

### L171 Data.charUnramifiedAt_rankTwist_of_N_mem

设 $w\mid N$。它和它的共轭都不在选择位点上，而且扭转的附加层也与 $N$ 互素。于是提升特征标的 tame 部分在这里对局部单位平凡。秩扭转所加入的范数型特征标也对局部单位平凡，由此得到基变换后的有限特征标在 $w$ 不分歧。 [Lean 源码 · 排除选择位点和扭转层并应用权公式](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=174#L171)

### L178 Data.spaceChar_rankTwist

$X_j$ 的秩 $n_j=k+j(t+1)$ 为偶数。对任意链指标 $i$，将该秩的秩扭转作用于链特征标，再取对应空间特征标。偶秩使秩扭转加入的半秩指数在形成空间特征标时恰好抵销，余下原链特征标的基变换 $x\mapsto\nu(x/\bar x)$。 [偶秩下取空间特征标消去秩扭转](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean#l16-spacechar_ranktwist) · [Lean 源码 · 用偶秩代入秩扭转恒等式](/?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean&view=source&end=180#L176)
