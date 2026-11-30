# 分裂层上的有限 Fourier 展开与配对提升

## 从局部整数到剩余矩阵

### L25 IsSplitLevel

给定素数 $N$，分裂层选取有限位点集 $P$。要求 $P$ 与其共轭不交，每个 $w\in P$ 的剩余域大小为 $N$，并且 $N$ 在 $w$ 处的加法赋值为 $1$。此外，所有含 $N$ 的有限位点恰好是 $P\cup\bar P$。 [Lean 源码 · 分裂层的四个条件](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=29#L23)

### L33 residueOverN

给定剩余类族 $y\in(\mathbb Z/N)^P$，在 $w\in P$ 选最小非负代表 $\widetilde y_w$，取有限 adele 的 $w$ 分量为 $\widetilde y_w/N$。在其余位点取零。 [Lean 源码 · 从各局部代表构造有限 adele](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=34#L31)

### L37 residueOverN_apply

按支集构造取第 $w$ 个分量。在 $P$ 内得到该位点的 $\widetilde y_w/N$，在 $P$ 外得到零。 [Lean 源码 · 逐位点展开定义](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=38#L36)

### L41 idem_mul_residueOverN

$\mathbf1_P$ 在 $P$ 上取 $1$、其他位点取零。$\operatorname{residueOverN}(y)$ 在 $P$ 外已为零，所以乘 $\mathbf1_P$ 以后不变。 [Lean 源码 · 支集幂等元固定该 adele](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=41#L40)

### L48 IsSplitLevel.diagN

给定另一个位点集 $S$，在 $P\cap S$ 上取对角矩阵 $\operatorname{diag}(1,\ldots,1,N)$，在 $P\setminus S$ 上取单位矩阵。因 $N\ne0$，这些矩阵在局部域上都可逆，因而给出局部域直积上的一般线性群元素。 [Lean 源码 · 选择末坐标的局部单位](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=49#L45)

### L56 IsSplitLevel.residueEquiv

$w\in P$ 的剩余域有素数个元素 $N$，故其素域就是整个域。用素域同构把它识别为 $\mathbb Z/N$。 [Lean 源码 · 用剩余域的素数基数取环同构](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=57#L54)

### L61 IsSplitLevel.reduction

对 $P$ 上整的局部分量逐个约化到剩余域，再用各同构识别为 $\mathbb Z/N$。这些环同态的直积给出 $\operatorname{red}:\prod_{w\in P}\mathcal O_w\to(\mathbb Z/N)^P$。 [Lean 源码 · 对各位点取剩余并组装为直积同态](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=61#L59)

### L64 IsSplitLevel.reduction_eq_iff

$x_w$ 与 $c_w$ 有相同约化，当且仅当 $x_w-\widetilde c_w$ 在 $w$ 的极大理想中。因 $N$ 的局部阶数为 $1$，该理想由 $N$ 生成，所以这又等价于 $(x_w-\widetilde c_w)/N$ 为整。逐位点相合就得到整个约化的等价式。 [Lean 源码 · 用均匀化元描述约化相等](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=67#L63)

### L69 约化同态反映单位

局部整数是单位当且仅当其剩余类非零。环直积中的元素为单位当且仅当每个分量是单位。逐位点使用这两个条件，得 $\operatorname{red}$ 反映单位。 [Lean 源码 · 检查约化的局部同态实例](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source#L69)

### L72 IsSplitLevel.inclGL

把 $\prod_{w\in P}\mathcal O_w$ 嵌入 $\prod_{w\in P}E_w$，逐矩阵元施加此嵌入。整可逆矩阵以及其整逆一同送到局部域矩阵，得到一般线性群的包含映射。 [Lean 源码 · 将整环的包含映射提升到矩阵群](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=73#L71)

### L77 IsSplitLevel.reductionGL

对整可逆矩阵逐项约化模 $N$。矩阵及其逆的乘积仍约化为单位，所以约化后的矩阵可逆，这给出一般线性群上的约化同态。 [Lean 源码 · 将约化应用到一般线性群](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=77#L75)

### L80 IsSplitLevel.liftGL

每个剩余类的最小非负代表给出整提升，所以标量约化满射。逐项提升剩余环上的可逆矩阵，提升矩阵的行列式约化为单位，由约化反映单位可知行列式也为单位。故矩阵约化满射，可选取一个逐矩阵的集合论截面。 [Lean 源码 · 验证标量满射并选择群约化的截面](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=81#L79)

### L87 IsSplitLevel.diagNInv

记 $u_0$ 为所有 $P$ 位点的对角矩阵 $\operatorname{diag}(1,\ldots,1,N^{-1})$。它是 $\operatorname{diagN}(P)$ 的逆。 [Lean 源码 · 对全支集的对角矩阵取逆](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=87#L85)

### L91 IsSplitLevel.psiN

对剩余类族 $y$，有限特征标 $\psi_N(y)$ 是标准格加法特征标 $\psi_0$ 在 $-\operatorname{residueOverN}(y)$ 上的值。 [Lean 源码 · 指定加法特征标的自变量](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=91#L89)

### L94 IsSplitLevel.lastBasisVector

末基向量 $e_*$ 的所有初始坐标为零，末坐标为剩余环中的 $1$。 [Lean 源码 · 在末坐标放置单位](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=94#L93)

### L98 IsSplitLevel.exists_GL_last_col_and_row

设 $y$ 的末坐标 $u$ 为单位。用 $y$ 替换单位矩阵的末列得到 $C$，其行列式为 $u$，故 $C$ 可逆。取 $K=u^{-1}CC^{\mathsf T}$，它可逆且对称。因为 $C^{\mathsf T}e_*=u e_*$，故 $Ke_*=Ce_*=y$。由对称性，$K$ 的末行也是 $y$ 的转置。 [Lean 源码 · 构造对称可逆矩阵并检查其末行和末列](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=102#L96)

### L106 IsSplitLevel.fourierOp

对每个末坐标为单位的剩余向量 $y$，取上条给出的矩阵并提升为整可逆矩阵 $\widetilde K_y$。定义
$F_\rho=\rho(u_0)\sum_{y:\,y_*\in((\mathbb Z/N)^P)^\times}\psi_N(y_*)\rho(\widetilde K_y)$。
这就是后续配对提升中移到列侧的 Fourier 算子。 [Lean 源码 · 先取加法特征标加权和，再施加 $u_0$](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=107#L104)

### L111 IsSplitLevel.mirabolic

取整可逆矩阵中约化后固定 $e_*$ 的子群，再包含到局部域矩阵群。固定 $e_*$ 等价于矩阵末列模 $N$ 为 $e_*$。 [Lean 源码 · 将剩余域中的末基向量稳定子拉回](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=112#L109)

### L116 IsSplitLevel.ramified

形式 $\phi$ 在此处称为分歧，若对每个 $w\in P$，有一个整单位标量 $x$，它在其他 $P$ 位点的剩余类均为 $1$，且 $\phi$ 属于 $1-\rho(xI)$ 的像。等价地，每个 $w$ 都有相应的差表示 $\phi=\psi-\rho(xI)\psi$。 [Lean 源码 · 按位点要求中心平移差表示](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=117#L114)

### L121 IsSplitLevel.liftFn

给定剩余矩阵上的函数 $f$。将它提升为局部矩阵上的函数，若矩阵为整则读 $f$ 在约化矩阵上的值，否则取 $0$。此提升对 $f$ 线性。 [Lean 源码 · 将剩余函数延拓到整矩阵并在外部补零](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=121#L119)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=123#L121)

### L127 IsSplitLevel.lastRowDatum

取整矩阵中末行模 $N$ 为 $e_*^{\mathsf T}$ 的指标函数。 [Lean 源码 · 用约化后的末行取指标](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=128#L125)

### L132 IsSplitLevel.lastColDatum

给定剩余向量 $y$，取整矩阵中末列模 $N$ 为 $y$ 的指标函数，记为 $\mathbf b_y$。 [Lean 源码 · 用约化后的末列取指标](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=132#L130)

### L136 IsSplitLevel.charDatum

给定剩余向量 $y$，在整矩阵上取其末行 $r$ 的约化，并计算 $\psi_N(r\cdot y)$，在非整矩阵上取零。该函数记为 $\mathbf c_y$。 [Lean 源码 · 对末行与 $y$ 的点积取加法特征标](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=136#L134)

### L141 IsSplitLevel.LiftLaw

给定双线性提升 $L$ 和常数 $\gamma$。第一条律要求，对于整可逆的源、目标矩阵 $a,b$，在剩余函数中代入 $\operatorname{red}(b)S\operatorname{red}(a)$，再在源、目标表示中施加 $a,b$，合成后恢复 $L[f]$。第二条律要求 $\rho'(u_0)L[\mathbf e]=\gamma L[\mathbf b_{e_*}]\rho(u_0)$，其中 $\mathbf e$ 是标准末行的指标。它在 $u_0$ 平移下将末行 datum 与末列 datum 对应。 [Lean 源码 · 记录整矩阵等变性和末行末列变换](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=146#L138)

## 末行和末列的 Fourier 恒等式

### L161 IsSplitLevel.lastRowDatum_conj_u₀

将 $S$ 按末坐标写成 $\begin{pmatrix}A&b\\c&u\end{pmatrix}$。源、目标使用各自秩的 $u_0$，则 $u_0^{-1}Su_0$ 的四块为 $A,b/N,Nc,u$。它为整且末行为标准模 $N$，恰要求 $A,c,u$ 整、$b$ 可被 $N$ 整除且 $u\equiv1\bmod N$。这正是 $S$ 为整且末列为标准模 $N$ 的条件，故两指标的值相同。 [Lean 源码 · 逐块读出乘 $N$ 和除 $N$ 后的模条件](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=165#L158)

### L167 IsSplitLevel.exists_inclGL_eq

若对 $g$ 和 $g^{-1}$ 的两个剩余函数提升值都非零，则两矩阵的全部坐标都为整。因此 $g$ 来自整可逆矩阵 $k$。在整矩阵上提升函数取约化值，所以非零性还给出 $f(\operatorname{red}k)\ne0$。 [Lean 源码 · 从两个非零指标得到矩阵及其逆整](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=168#L167)

### L170 IsSplitLevel.lastColDatum_ne_zero

若 $g$ 属于 mirabolic，它来自整可逆矩阵，约化后的末列为 $e_*$。按定义，该末列指标等于 $1$，因而非零。 [Lean 源码 · 展开 mirabolic 的整数提升](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=171#L170)

### L178 IsSplitLevel.mirabolic_fix_fourierOp

设 $g$ 在 mirabolic 中，且当 $agb$ 仍在其中时，有 $\rho(a)T\rho(b)\phi=\phi$。对 $g,g^{-1}$ 应用末行末列的对角共轭公式，得 $u_0^{-1}gu_0$ 来自某个整可逆矩阵 $k$，其约化固定末行。于是 $y\mapsto\operatorname{red}(k)y$ 排列了末坐标为单位的所有 $y$，并保持末坐标及 Fourier 系数。 [Lean 源码 · 从共轭后的两个非零指标取整可逆矩阵](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=185#L175)

设 $q_y=u_0\widetilde K_y$，$y'=\operatorname{red}(k)y$。则 $q_{y'}^{-1}gq_y$ 来自整矩阵 $\widetilde K_{y'}^{-1}k\widetilde K_y$，约化后固定末基向量，故在 mirabolic。用假设得 $T\rho(q_y)\phi=\rho(q_{y'})\phi$。对 $y$ 按原权求和，换元 $y\mapsto y'$ 即得 $TF_\rho\phi=F_\rho\phi$。 [Lean 源码 · 将 Fourier 和按约化矩阵置换重排](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=188#L181)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=188#L178)

### L191 IsSplitLevel.liftFn_comp_eq_sum_smul

设 $r$ 是剩余矩阵到有限集的函数。逐点有 $g(r(S))=\sum_y g(y)\mathbf1_{r(S)=y}$，因为只有 $y=r(S)$ 的项非零。由剩余函数提升及 $L$ 的线性性，这个等式可逐项送入 $L$ 再作用于 $\phi$。 [Lean 源码 · 用有限集的单点指标展开](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=193#L190)

### L198 IsSplitLevel.LiftLaw.eq_zero_of_smul_invariant

取与位点 $w$ 相应的分歧差表示 $\phi=\psi-\rho(xI)\psi$。标量 $x$ 的约化在其他位点为 $1$，在 $w$ 为单位，所以对于 $w$ 分量为零的剩余向量 $y$，条件 $ct=y$ 与 $t=y$ 等价，其中 $c$ 是该标量的约化。若剩余函数 $f$ 对这种标量乘法不变，提升律令 $L[f]\rho(xI)\psi=L[f]\psi$。两项相减，得到 $L[f]\phi=0$。 [Lean 源码 · 用位点支集得到不变性并消去分歧差](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=202#L197)

### L205 IsSplitLevel.LiftLaw.inclGL_lastColDatum

整矩阵 $k$ 左乘矩阵 $S$，将末列按 $\operatorname{red}(k)$ 变换。因为约化的 $k$ 可逆，指标 $\mathbf b_{\operatorname{red}(k)y}(\operatorname{red}(k)S)$ 等于 $\mathbf b_y(S)$。代入整矩阵等变律，得到目标上的 $\rho'(k)L[\mathbf b_y]\phi=L[\mathbf b_{\operatorname{red}(k)y}]\phi$。 [Lean 源码 · 用末列指标的换元应用等变律](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=207#L204)

### L212 IsSplitLevel.LiftLaw.u₀_charDatum_eq_fourierOp

取 $\mathbf b=\mathbf b_{e_*}$、$\mathbf c=\mathbf c_{e_*}$。后者在整矩阵上只取决于末对角元的 $\psi_N$ 值。把它按此对角元的剩余值展开。如果该值不是单位，便有某处的分量为零。这个固定对角元的指标在对应中心平移下不变，故作用在分歧 $\phi$ 上时整组贡献为零。于是可以只在末坐标为单位的向量上展开。 [Lean 源码 · 对固定对角元分组并用分歧消去非单位部分](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=221#L209)

按剩余末列 $y$ 展开时，$\mathbf c$ 剩下的项是 $\psi_N(y_*)\mathbf b_y$。取末列为 $y$ 的整矩阵提升 $\widetilde K_y$，由目标侧等变律，$L[\mathbf b_y]\phi=\rho'(\widetilde K_y)L[\mathbf b]\phi$。乘 $\rho'(u_0)$ 后求和，得到 $\rho'(u_0)L[\mathbf c]\phi=F_{\rho'}L[\mathbf b]\phi$。按末行 $y^{\mathsf T}$ 展开则使用同一矩阵的末行条件，由源侧等变律将每个 $L[\mathbf e_y]\phi$ 改写为 $L[\mathbf e]\rho(\widetilde K_y)\phi$。接着用 $\rho'(u_0)L[\mathbf e]=\gamma L[\mathbf b]\rho(u_0)$，求和得到第二个表达式 $\gamma L[\mathbf b]F_\rho\phi$。 [Lean 源码 · 分别按末列与末行展开并移动 $u_0$](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=225#L217)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=225#L212)

### L233 IsSplitLevel.compUpTo_pairs_eq_smul

把连续两次提升组成一对，第 $i$ 对的算子为 $d_i\rho_{2i+2}(u_0)\sum_yL_{2i+1}[\mathbf c_y]L_{2i}[\mathbf b_y]$。输入保持分歧条件，因为 $L_j[\mathbf b]$ 对中心标量等变，Fourier 算子也与标量平移交换，所以每个位点的差表示可逐步传递。 [Lean 源码 · 配对算子的定义及分歧条件的传递](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=244#L229)

若 $y$ 在某个位点上全为零，$\mathbf b_y$ 在相应中心标量下不变，因此该项消失。其他 $y$ 在每个位点都有非零分量，可以把它补成整可逆矩阵 $k_y$ 的末列。目标侧等变律把 $L_{2i}[\mathbf b_y]$ 写成 $\rho_{2i+1}(k_y)L_{2i}[\mathbf b]$。而 $\mathbf c_y(S)=\mathbf c_{e_*}(S\operatorname{red}(k_y))$，第二个提升的源侧等变律消去 $\rho_{2i+1}(k_y)$。于是每个留下的 $y$ 给出同一个值，取出现次数 $o_i$。 [Lean 源码 · 消去全零分量并用末列补基统一各项](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=255#L249)

由上一条，配对结果为 $d_i o_i F_{\rho_{2i+2}}L_{2i+1}[\mathbf b]L_{2i}[\mathbf b]$。在每次新配对后，将这一份 $F$ 依次向前移过已组成的 $2i+2$ 个 $\mathbf b$ 提升，每移过第 $j$ 个提升就乘 $\gamma_j$，最后作用在初始形式上。归纳到 $q$ 对，输出为普通的 $2q$ 步 $\mathbf b$ 链作用于 $F_{\rho_0}^q\phi$，总标量为 $\prod_{i<q}(d_i o_i\prod_{j\le2i+1}\gamma_j)$。 [Lean 源码 · 归纳移过所有前缀提升并合并标量](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=250#L238)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=255#L233)

## 提升链的等变性与类和

### L269 chain

第 $j$ 个阶段以前的提升链，是依序复合 datum $\Phi_0,\ldots,\Phi_{j-1}$ 给出的线性提升，从第零级送到第 $j$ 级。前缀长度为零时使用恒等映射。 [Lean 源码 · 用逐段复合定义提升链](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=269#L267)

### L275 chain_equivariant

给每阶段取层元素 $a_j\in K_j$。将第 $j$ 个 datum 改为 $\omega(a_j,a_{j+1})\Phi_j$。在第零级，输入被 $a_0$ 固定。若至第 $j$ 级的改动使输出右平移了 $a_j$，下一次提升的等变性会把源侧的 $a_j$ 平移移到目标侧，变成 $a_{j+1}$。逐级归纳，整个改动等价于只在最后输出处右平移 $a_j$。 [Lean 源码 · 从输入的层不变性逐级应用提升等变性](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=277#L273)

### L281 chain₂

将第 $2i$ 和 $2i+1$ 两次提升组成一对，以两个 datum 空间的张量作输入。对纯张量先按相邻两次提升复合，再延拓到全部张量。依序复合前 $q$ 对，得到从第零级到第 $2q$ 级的配对链。 [Lean 源码 · 逐对使用张量提升后作前缀复合](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=281#L279)

### L285 twoKernelAction

对第 $i$ 对 datum，第一因子施加 $\omega(a_{2i},a_{2i+1})$，第二因子施加 $\omega(a_{2i+1},a_{2i+2})$。将两映射取张量积，给出相邻核的联合作用。 [Lean 源码 · 写出相邻两段的张量积作用](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=285#L283)

### L290 chain₂_equivariant

先在一对 datum 的纯张量上证明。若输入已右平移 $a_{2i}$，第一提升的等变性把它转为中间平移 $a_{2i+1}$，第二提升再转为 $a_{2i+2}$。张量的线性性将等式延拓到所有 datum。对前缀对数归纳，最终只保留 $a_{2q}$ 在末级的右平移。 [Lean 源码 · 对配对数归纳并用张量归纳](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=293#L287)

### L295 exists_linear_chain_eq_pure

固定输入 $\phi$ 和末端点 $g$。各次提升对本次 datum 线性，所以链的末端求值对所有 datum 分别线性。张量积的泛性质将它延拓为一个线性映射 $\beta$，在纯张量 $\Phi_{j-1}\otimes\cdots\otimes\Phi_0$ 上的值恰为原链在 $g$ 处的取值。 [Lean 源码 · 将张量提升与点求值复合](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=296#L295)

### L300 IsJointlyInvariant

给定系数映射 $L_x$ 和各阶段 datum $\Phi_{x,j}$。对任一层元素族 $a_j\in K_j$，令 $j\ge m$ 时 $a_j=1$。将每个纯张量的各因子同时改为 $\omega(a_j,a_{j+1})\Phi_{x,j}$，经过任意线性测试 $\beta$ 和对应 $L_x$ 后按 $x$ 相加。若此和始终等于未修改的和，就称这个组合联合不变。 [Lean 源码 · 联合不变性的全称量词及两项有限和](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=302#L298)

### L307 IsJointlyInvariant.sum_chain_mem_nsmul

设第 $j$ 级有逐点性质 $\mathcal P_j$，初始形式每个取值都满足 $\mathcal P_0$，且每个支集项的核从 $\mathcal P_j$ 传到 $\mathcal P_{j+1}$。又假定对同一个线性测试 $\beta$，若所有 $x$ 的张量测试值满足末级性质，则按 $L_x$ 相加属于集合 $A$。要证组合提升属于 $A$ 的 $\prod_{j<m}\#\mathrm{StdClasses}(K_j)$ 重集合和。长度零时，末端求值就是张量线性测试，直接应用对 $A$ 的假设。 [Lean 源码 · 性质的传递条件、集合结论及零级](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=314#L304)

对正长度先把最后一级展开为类积分。取层元素族仅在最后一个积分变量处非平凡，联合不变性与链等变性使被积函数右层不变。左有理点不变性由核和前一级形式的等变律给出。各双陪集的稳定子平凡，所以类积分是每个双陪集代表取一次的和。固定最后的代表，把末级核并入对纯张量的测试 $T_g\beta$。它把前缀的末端性质送到全链的末端性质，故归纳假设说明这一项属于 $A$ 的前缀类数重和。最后在末级类上相加，重数再乘该级类数。 [Lean 源码 · 展开类积分、验证层不变性并对前缀归纳](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=323#L315)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=323#L307)

## 从分裂位点的函数到有限 datum

### L334 scalarFin_atPlace

有限标量矩阵的所有对角元均为同一有限 adele $\nu$。对矩阵逐项取 $w$ 分量，得到对角元为 $\nu_w$ 的局部标量矩阵。 [Lean 源码 · 逐位点映射对角阵](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=335#L333)

### L337 pairWeilFinite_scalarFin

源、目标分别施加 $\nu I,\nu'I$ 时，作用在 Hom 矩阵上是左乘 $\nu'I$、右乘 $(\nu I)^{-1}$，等价于乘标量 $\nu'/\nu$。Weil 作用还含两端指定自守特征标的乘积因子。提出这项后，剩下的作用恰是特征标平凡时，源恒等、目标乘 $(\nu'/\nu)I$ 的 Weil 算子。 [Lean 源码 · 将两标量的 Hom 作用合并](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=340#L337)

### L345 translateSum

对每个模 $N$ 的向量族 $y$，在第一份 Hom datum 的末列平移 $-\operatorname{residueOverN}(y)$，在第二份的末行平移其复共轭。把两个有限 Heisenberg 算子取张量积，再在所有 $y$ 上求和。 [Lean 源码 · 写出末列和共轭末行的两次平移](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=347#L342)

### L351 Space.projOnFinPart

将 $S$ 上的局部分量投影到真空分量。由于真空投影保持有限部分，限制后得到有限 datum 空间的自映射。 [Lean 源码 · 将真空投影限制到有限部分](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=352#L349)

### L358 IsSplitLevel.detCharAt

对局部矩阵族 $g$，取每个位点的行列式，再代入局部特征标与范数幂。所得值为 $\prod_{w\in P}\chi_w(\det g_w)|\det g_w|_w^{-k/2}$，因行列式及各局部因子乘法相容而为特征标。 [Lean 源码 · 将行列式与局部特征标复合](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=358#L356)

### L366 IsSplitLevel.embedGL

给定 $P$ 上的局部可逆矩阵，在各 $w\in P$ 使用给定分量，在 $\bar w$ 使用由酉条件确定的共轭逆转置，在其他位点用恒等矩阵。$P$ 与其共轭不交，所以这些分量可以同时组装成有限酉点。 [Lean 源码 · 在互不冲突的分裂位点组装局部矩阵](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=367#L364)

### L370 IsSplitLevel.atPlaces_embedGL

取组装后的点在 $P$ 上的分量时，每个 $w$ 恢复原来在该处放入的矩阵。对所有 $w$ 比较，得到取分量与嵌入的复合为恒等。 [Lean 源码 · 逐位点读取嵌入的局部矩阵](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=371#L369)

### L374 IsSplitLevel.embedGL_mem_supportedOn

嵌入由各 $w\in P$ 的局部放置映射相乘而成。每个因子只在 $w,\bar w$ 可能非平凡，所以整个点支撑在 $P$ 及其共轭上。 [Lean 源码 · 应用各分裂分量的支集性质](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=375#L373)

### L383 IsSplitLevel.disjoint_star

分裂层要求 $w\in P$ 时 $\bar w\notin P$，这正给出 $P$ 与共轭集合不交。 [Lean 源码 · 从分裂层公理取共轭不交性](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source#L383)

### L385 IsSplitLevel.natCast_mem

每个 $w\in P$ 都属于分裂层覆盖的两半之一。由该层的素理想成员等价式，$N$ 属于 $w$。 [Lean 源码 · 将成员条件代入分裂层公理](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source#L385)

### L387 IsSplitLevel.mem_integralAbove_of_inclGL_eq

假设 $g$ 在 $P$ 的分量来自整可逆矩阵。于是对 $w\in P$，$g_w$ 和其逆都为整。对 $\bar w\in\bar P$，酉条件把它们写成上述局部矩阵的共轭转置，因此也为整。所有 $N$ 上位点都在这两半的并中，故 $g$ 在 $N$ 上处处整。 [Lean 源码 · 分两半检查 $g$ 及其逆的局部整性](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=390#L387)

### L395 IsSplitLevel.reduction_eq_iff_idem_mul_mem

若 $x$ 在 $P$ 上是 $Nu$，原来的约化条件为 $(Nu_w-\widetilde c_w)/N$ 处处整。化简得到 $u_w-\widetilde c_w/N$ 的整性。乘支集幂等元 $\mathbf1_P$ 将其余分量置零，故等价于 $\mathbf1_P(u-\operatorname{residueOverN}(c))$ 是整有限 adele。 [Lean 源码 · 代入 $x=Nu$ 并化简整性条件](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=396#L394)

### L402 IsSplitLevel.exists_embedGL_scalar_eq_scalarFin

取 $\nu$ 在 $P$ 上的局部分量为 $x$。这些分量为整，且 $\nu$ 范数为一，所以其逆为 $\bar\nu$，也为整，因而 $x$ 是整单位。若 $v\in P$ 且 $v\ne w$，共轭不交排除 $v=\bar w$，支集条件给出 $x_v=1$。将 $xI$ 嵌入有限酉群，在 $P$ 恢复 $\nu I$ 的分量，在 $\bar P$ 由范数一条件确定，其他位点均为恒等，因此嵌入值就是 $\nu I$。 [Lean 源码 · 以共轭构造整逆并比较全部分量](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=408#L399)

### L414 IsSplitLevel.name

从给定有限向量读取它在 $P$ 上的矩阵坐标，将局部矩阵函数拉回到这些向量，再用 Schrödinger 模型对应的算子作用于原有限 datum。此构造对矩阵函数和 datum 分别线性，并保持有限部分。 [Lean 源码 · 取局部矩阵坐标并构造双线性 datum 作用](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=416#L412)

### L419 IsSplitLevel.liftFn_eq_residueDatum

给定一个有限向量，若它在 $P$ 的矩阵坐标全整，两个函数都将矩阵逐项约化、经剩余域同构后读取 $f$。否则两个函数都为零。故通过矩阵坐标拉回的剩余函数提升，等于通用的剩余 datum。 [Lean 源码 · 分整与非整两种情形比较](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=421#L418)

### L423 IsSplitLevel.isSchwartzBruhat_liftFn

剩余 datum 只依赖 $P$ 上的矩阵坐标，在每个剩余类上为常数，并且 $P$ 部分的支集落在紧的局部整矩阵积中。因此它满足 $P$ 上 Schwartz–Bruhat 条件。用上一条的函数相等把这些性质传给提升函数。 [Lean 源码 · 由通用剩余 datum 获得 Schwartz–Bruhat 实例](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=425#L423)

### L430 IsSplitLevel.pairWeilFinite_name

设 $g,k$ 是由 $P$ 上的矩阵族嵌入的源、目标有限点。先用取分量公式，恢复该处的 $g,k$。一般的有限 Weil 作用公式将局部函数的变量换成 $k^{-1}Sg$，同时提出源端行列式特征标的逆与目标端行列式特征标的乘积。把通用公式中的两个特征标写成相应秩的 $\operatorname{detCharAt}$，便得到所述局部等变式。 [Lean 源码 · 对支撑在共轭对上的点应用局部 Weil 作用公式](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=436#L427)

### L441 IsSplitLevel.detCharAt_inclGL

若矩阵及其逆都在局部整环中，行列式是局部单位。因此每处的绝对值因子等于 $1$。不分歧的基变换特征标和范数型特征标在局部单位上均平凡，故整个行列式特征标值为 $1$。 [Lean 源码 · 将每处的行列式识别为单位并代入不分歧性](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=445#L438)

### L451 IsSplitLevel.norm_detCharAt_diagN_anti

在对角支集上的行列式是 $N$，该处的局部绝对值为 $N^{-1}$。所以参数 $k$ 带来的实范数幂为 $N^{k/2}$，在 $\iota_N$ 下的 $N$ 进绝对值为 $N^{-k/2}$。增大 $k$ 只会减小此因子。特征标本身的值在两种参数下相同，其余位点的矩阵为单位，故乘积满足所求单调性。 [Lean 源码 · 对末对角因子平方后计算 $N$ 进范数](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=455#L447)

### L460 IsSplitLevel.diagN_eq_sdiff_mul

$P$ 是 $P\setminus S$ 与 $P\cap S$ 的不交并。把对角因子在两个支集上分别放置，则每个 $w\in P$ 恰有一项的末对角元为 $N$，另一项为 $1$，两者相乘给出全 $P$ 的对角因子。 [Lean 源码 · 在各位点比较对角元](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=461#L457)

### L467 IsSplitLevel.exists_sub_residueOverN_mem_iff

若 $z-y/N$ 在 $P$ 整，则乘 $N$ 再加回 $y$ 的整代表，得 $Nz$ 在 $P$ 整。在此情形取 $b=\operatorname{red}(Nz)$，则 $z-y/N$ 在 $P$ 整当且仅当 $y=b$。若 $Nz$ 不整，取任意 $b$，两边的整性条件均失败。 [Lean 源码 · 从整平移推出 $Nz$ 整，并用剩余类的唯一性](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=472#L463)

### L479 IsSplitLevel.translateSum_eq_sum_name

设 $P,S$ 是同一批 $N$ 上共轭对的两种代表集。记 $D$ 在 $P\cap S$ 的末坐标取 $N$，$D'$ 在 $P\setminus S$ 的末坐标取 $N$。需要把在 $S$ 上投影成真空后的一对平移和，改写成在 $P$ 上用 $\mathbf b_z(\,\cdot\,D)$ 和 $\mathbf c_z(D'\,\cdot\,)$ 命名的 datum 和。由于 $\mathbf1_P+\mathbf1_{\bar P}=\mathbf1_S+\mathbf1_{\bar S}$，两套描写作用于相同的共轭闭包。展开有限 Heisenberg 平移及真空投影，在 Schrödinger 模型上验证两个函数张量的逐点求值即可。 [Lean 源码 · 把两边化为 Schrödinger 模型的张量等式](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=497#L476)

**整性决定有限和中的唯一项。** 取两个测试矩阵 $T,R$，令 $t_i$ 为 $T$ 的末列各项，$s_i$ 为 $R$ 的末行各项。左边要求其余矩阵元在 $P$ 整，并要求 $t_i-x_i$ 与 $s_i-\bar x_i$ 在 $P$ 整，其中 $x_i=\operatorname{residueOverN}(y_i)$ 支撑于 $S$。在 $P\cap S$，这些条件等价于 $Nt_i,s_i$ 整，且 $y_i$ 在该处是 $Nt_i$ 的剩余类。在 $P\setminus S$，等价于 $t_i,Ns_i$ 整，且 $y_i$ 在共轭位点由 $Ns_i$ 决定。于是有且仅有一个 $y$ 能留下，前提恰是 $TD,D'R$ 都为整矩阵。右边的末列指标同样只留下唯一的 $z=\operatorname{red}(\operatorname{col}_*(TD))$。 [Lean 源码 · 逐共轭对判定整性并确定唯一剩余向量](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=515#L499)

**核对剩下的加法特征标。** 左侧的 Schrödinger 因子为 $\psi_0(-\mathbf1_P\sum_i(\bar x_i t_i+x_i s_i))$，因为 $x_i\bar x_i=0$。在每个留下的项上，$(t_i-x_i)(s_i-\bar x_i)$ 在 $P$ 整，因此这个因子等于 $\psi_0(-\mathbf1_P\sum_i s_i t_i)$。右侧模 $N$ 的点积是 $N\sum_i s_i t_i$ 的约化，因为每个 $w\in P$ 上恰有一个对角因子提供 $N$。对它取 $\psi_N$，由约化的整性等价式，也得到 $\psi_0(-\mathbf1_P\sum_i s_i t_i)$。于是整性及相位均相同，两边的逐点值一致。 [Lean 源码 · 比较两个相位的整数差](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=521#L511)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean&view=source&end=521#L479)
