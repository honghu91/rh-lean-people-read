# Weyl 核的 Gram 矩阵与 Fischer 配对

记 $F_\kappa$ 为最高权主子式乘积，$b_i$ 为同权的标准子式基。核 $K(X,Y)=F_\kappa(Y^{\mathsf T}X)$ 在两个变量组中都属于同权半不变模。它的双重基展开定义整数矩阵 $G_\kappa$。以下证明 $G_\kappa$ 与行代换相容，并且乘上 Fischer 配对矩阵后等于 hook number 乘恒等元。 [Fischer 配对中的行代换伴随](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l56-fockpairing_rowsubst)

## 评价向量与双重半不变核

### L23 PolyRep.squarePart

在位点 $\tau$，用行编号 $e_\tau$ 选阵列 $Y$ 的前 $n_\tau$ 列，并按行指标类型给列重编号。因此所得方阵的 $(a,b)$ 条目为 $Y_{\tau,a,e_\tau(b)}$。 [Lean 源码 · 用行编号从阵列取整块方阵](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=23#L21)

### L25 PolyRep.schur_squarePart_mulVec

记 $P$ 为编号 $e$ 的置换阵列，$M$ 是 L23 所取的方阵。乘积 $MP$ 在前 $n_\tau$ 列和 $Y$ 相同。填表基只使用这些列，所以两阵列的评价向量一致。等秩时 Schur 代换的行列式指数为零，故 $S_\kappa(M)\operatorname{ev}_P=\operatorname{ev}_Y$。 [Lean 源码 · 用置换阵展开方块的 Schur 评价公式](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=27#L25)

### L32 PolyRep.ext_weylEval

设 $R$ 为整环，目标为自由模。若线性映射 $L,L'$ 在所有满足 $D(Y)\ne0$ 的评价向量上相等，其中 $D$ 是给定的行列式幂乘积，且 $Y$ 的每个坐标取自同一无限集合，则 $D(Y)(L-L')\operatorname{ev}_Y$ 对全体这些阵列为零。

用自由模的坐标线性泛函 $\ell$ 提取任意目标坐标。所得函数是多项式

$$
\sum_i \ell\bigl((L-L')e_i\bigr)\,b_i(Y)D(Y).
$$

这个多项式在无限集合的坐标积上消失。它只涉及有限变量。逐变量使用整环上一元多项式的零点个数上界，得到该多项式为零。由带公共因子 $D$ 的基族的线性无关性，所有 $\ell((L-L')e_i)$ 均为零。坐标泛函分离向量，所以 $L=L'$。 [带统一行列式因子的基族线性无关](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l93-polyreplinearindependent_nablabasis_mul_detpow) · [Lean 源码 · 用评价的单射性和带行列式因子的基坐标比较线性映射](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=38#L29)

### L40 PolyRep.map_weylKernel

Weyl 核由整数系数的最高权多项式和按 $Y$ 指定的线性代换复合得到。系数同态保持两步，因此映射核等于在映射后的 $Y$ 处重新构造核。 [Lean 源码 · 合并最高权多项式和行代换的基变换](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=41#L40)

### L43 PolyRep.rowSubst_highestPoly

在 $F_\kappa$ 的每个高度 $h$ 的主子式内作行代换 $Y^{\mathsf T}$。新矩阵的 $(s,t)$ 条目为 $\sum_aY_{\tau,a,s}X_{\tau,a,t}$，其中 $s,t<h$。对其取行列式、提升到列数所给的幂，再对高度及位点相乘，即为整个代换结果。 [Lean 源码 · 在每个主子式内展开有色行代换](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=45#L43)

### L49 PolyRep.weylKernel_symm

L43 的高度 $h$ 方阵是 $Y_h^{\mathsf T}X_h$。交换 $X_h,Y_h$ 将该方阵转置，行列式不变。逐位、逐高比较各因子，得到 $K(X,Y)=K(Y,X)$，也得到符号核中两组变量互换的等式。 [Lean 源码 · 用行列式的转置不变性交换两组变量](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=50#L47)

### L52 PolyRep.weylKernel_borelMul

固定第二组变量时，$K(X,Y)$ 是 $X$ 上同一权的半不变多项式，因为它来自对最高权多项式作有色行代换。由 L49，这一半不变性也适用于第二组变量。因此在 $Y$ 上作列上三角变换时，核乘以图形权给出的对角特征标。 [Lean 源码 · 用核对称性将第一组变量的半不变性传到第二组](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=55#L52)

### L59 PolyRep.eval_toPoly

向量 $\xi$ 对应的多项式定义为 $\sum_i(G_\kappa\xi)_i b_i$。在 $Y$ 处逐项求值，由 $b_i(Y)=(\operatorname{ev}_Y)_i$，结果为 $\operatorname{ev}_Y^{\mathsf T}G_\kappa\xi$。 [Lean 源码 · 将多项式线性组合的评价写成矩阵乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=60#L57)

### L62 PolyRep.nablaCombination_weylGramOver_mulVec

先用 $G_\kappa$ 乘坐标向量，再按标准基作线性组合，正是向量到多项式的定义。 [Lean 源码 · 展开向量到多项式的映射](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=63#L62)

### L67 PolyRep.blockScalar

对每个位点作 $g_\tau$ 与一维标量块 $s_\tau$ 的块对角和，再沿指标双射把它写在扩大的行指标类型上。 [Lean 源码 · 定义加一维的对角块及重编号](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=67#L65)

### L69 PolyRep.diagramWeight_eq_succ_add

第 $i$ 项的图形权对高度 $i<h<N_\tau$ 求和。第 $i+1$ 项只去掉可能的高度 $h=i+1$，所以相邻两项之差就是这批列的个数。若 $i+1\ge N_\tau$，该贡献为零。 [Lean 源码 · 拆开相邻下标的列高求和](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=71#L69)

### L73 PolyRep.rowSubst_weylKernel_permArray

设 $P$ 是行编号 $e$ 的置换阵，且 $g^{\mathsf T}$ 按 $e$ 排列为上三角。将 $X$ 变成 $gX$，有

$$
K(gX,P)=F_\kappa(P^{\mathsf T}gX)=K(X,g^{\mathsf T}P).
$$

写 $g^{\mathsf T}P=P B$，其中 $B=P^{\mathsf T}g^{\mathsf T}P$ 是在标准列序中的上三角矩阵。由 L52，第二变量乘 $B$ 只带来其对角特征标。按编号换回原行，因子为 $\prod_{\tau,a}g_{\tau,aa}^{\lambda_\tau(e_\tau(a))}$。 [Lean 源码 · 把第一变量的作用换成第二变量的上三角右乘](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=80#L73)

### L85 PolyRep.rankAt_eq_succ

由行指标的双射 $n_\tau\sqcup\{\ast\}\simeq n'_\tau$，扩展后的有限集基数是原基数加 $1$。 [Lean 源码 · 比较双射两端的基数](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=85#L84)

### L91 toPoly_weylEval

先在整数系数的两组变量中考虑 $K(X,Y)$。它在 $X$ 中半不变，因此用 $X$ 的标准基展开为 $\sum_i c_i(Y)b_i(X)$。又由 L52，$K$ 在 $Y$ 中也半不变，故每个 $X$ 单项式系数都在 $Y$ 的半不变模内。用标准基换坐标保持加法系数条件的引理，推出各 $c_i(Y)$ 同样属于该半不变模。再次按 $Y$ 的标准基展开，得到

$$
K(X,Y)=\sum_{i,j} G_{\kappa,ij}\,b_i(X)b_j(Y).
$$

这些整数系数按定义组成 $G_\kappa$。沿整数映射到任意交换环，再在第二组变量取给定的 $y$，系数变为 $(G_\kappa\operatorname{ev}_y)_i$。这就是评价向量所对应的多项式。 [Lean 源码 · 两次取标准基坐标，再在一组变量上评价](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=96#L89) · [子式基换坐标保持加法系数条件](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem)

### L101 PolyRep.weylGram_eq_submatrix

对位点指标作双射重编号，会同时重命名核的两组变量和填表基。核中的各位点因子及其权保持，只改变有限乘积的索引。由 L91，两个重编号前后的矩阵在相应评价向量上给出同一个核。利用 L32 分离线性映射，可知整数 Gram 矩阵只在行列两侧作同样的重编号。 [Lean 源码 · 比较变量重命名前后的核并沿评价向量验证相等](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=105#L98)

### L107 map_toPoly

向量到多项式的映射只使用整数 Gram 系数和通用标准基。系数同态与乘以这些整数、有限求和及基的构造交换，所以可将它直接作用到输入向量。 [Lean 源码 · 逐项映射线性组合的整数系数和基多项式](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source#L107)

## 行代换与 Fischer 逆矩阵

### L111 PolyRep.vecMul_schur_eq_iff

对 $\sum_i c_i b'_i$ 作矩形行代换 $Z$。每个 $b'_i$ 的展开带同一个行列式因子 $D$，合并后新系数行是 $cS_\kappa(Z)$。因此代换结果等于 $(\sum_j x_jb_j)D$ 当且仅当 $cS_\kappa(Z)=x$，因为带因子 $D$ 的基仍线性无关。 [Lean 源码 · 对带行列式因子的基展开比较系数行](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=113#L111)

### L120 toPoly_schur

在特征零整环上，设源、目标秩满足适配条件。由 L32，只须在满足 $D(Y)\ne0$ 的评价向量上比较两种线性映射。对 $\xi=\operatorname{ev}_Y$，矩形 Schur 公式给 $D(Y)S_\kappa(Z)\xi=\operatorname{ev}_{ZY}$。再用 L91，将左边待比较的多项式乘以 $D(Y)$，即得目标秩的 Weyl 核 $K(X,ZY)$。

这个核在各位点对 $Y^{\mathsf T}Z^{\mathsf T}X$ 取主子式乘积。高度小于源秩的子式构成源空间的核 $K(Z^{\mathsf T}X,Y)$。源秩与目标秩之间没有其他允许高度，所以新增因子只可能来自恰等于源秩的整块行列式。该高度处用方阵乘法，将行列式分成 $D(Y)$ 与 $D(Z^{\mathsf T}X)$。于是

$$
K(X,ZY)=D(Y)\,K(Z^{\mathsf T}X,Y)D(Z^{\mathsf T}X).
$$

在整环中消去非零的 $D(Y)$，再沿 L32 推广到任意 $\xi$。得到 $S_\kappa(Z)\xi$ 对应的多项式是先把 $\xi$ 对应的源多项式乘 $D$，再作 $Z^{\mathsf T}$ 行代换。 [Lean 源码 · 在评价向量上按高度拆分核，再将等式推广到所有坐标](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=129#L117) · [矩形 Schur 矩阵作用于评价向量](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l47-schur_mulvec_weyleval)

### L135 fockPairing_toPoly_nablaBasis

记 $P$ 为固定编号的置换阵，$K_P=K(\cdot,P)$。先考虑 $K_P$ 与任一标准基元 $b_i$ 的 Fischer 配对。将某一行乘 $2$，L73 说明 $K_P$ 取得该行图形权次的 $2$ 幂，而 $b_i$ 取得该行在填表中出现次数的 $2$ 幂。该对角代换是 Fischer 自伴的，所以若配对非零，两个指数相等。因为底环是特征零整环，可从两个整数幂不同推出配对为零。

于是适用填表权界的等号判据。它给出 $\langle K_P,b_i\rangle=\langle K_P,K_P\rangle\,b_i(P)$。由行置换保持 Fischer 配对，$\langle K_P,K_P\rangle$ 等于最高权多项式的 Fischer 平方 $H$，即 hook number。 [Lean 源码 · 用对角行缩放与 Fischer 伴随性识别可能非零的权](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=142#L133) · [填表权界的等号判据及其线性泛函公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l65-map_nablabasis_eq_mul_weyleval)

对一般评价阵列 $Y$，用 L23 的方阵 $M$ 使 $MP$ 在有关列上等于 $Y$。因此 $K(\cdot,Y)$ 是对 $K_P$ 作 $M^{\mathsf T}$ 行代换。将这个代换移到 Fischer 配对的第二侧，相当于对 $b_k$ 作 $M$ 行代换。展开后用刚得到的等式，配对就等于 $H$ 乘变换后的 $b_k$ 在 $P$ 的评价，即 $H b_k(Y)$。由 L91 和 L32，评价向量上的等式推广为

$$
\langle\operatorname{toPoly}(\xi),b_k\rangle=H\,\xi_k.
$$

[Lean 源码 · 将任意评价化为置换评价，再用评价向量分离](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=147#L143)

[Lean 源码](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=147#L135)

### L149 fockPairing_toPoly_toPoly

按第二向量的定义展开 $\operatorname{toPoly}(\eta)=\sum_j(G_\kappa\eta)_j b_j$。用 L135 计算与第一向量多项式的逐项配对，得到 $H\,\xi^{\mathsf T}G_\kappa\eta$。 [Lean 源码 · 在第二变量上展开标准基并代入坐标公式](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=151#L149)

### L154 weylGram_isSymm

对标准坐标向量 $e_i,e_j$，L149 给出配对为 $H G_{\kappa,ij}$。交换两个向量并用 Fischer 配对的对称性，得到 $H G_{\kappa,ij}=H G_{\kappa,ji}$。hook number $H$ 是非零整数，因此消去它即得 $G_\kappa$ 对称。 [hook number 非零](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l109-hooknumber_ne_zero) · [Lean 源码 · 在标准坐标向量上比较双侧 Fischer 配对](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=156#L153)

### L162 weylGram_mul_fockPairing

记 $F_{ij}=\langle b_i,b_j\rangle$。将 $\operatorname{toPoly}(e_i)$ 在标准基中展开后与 $b_j$ 配对，得到 $(G_\kappa^{\mathsf T}F)_{ij}$。而 L135 给其值为 $H\delta_{ij}$。利用 $G_\kappa$ 对称，得到 $G_\kappa F=HI$。 [Lean 源码 · 将坐标基向量的配对公式写成整数矩阵乘法](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=164#L158)

### L169 weylGram_mul_schur

等秩时 L120 的行列式指数为零，因此 $S_\kappa(g)\xi$ 对应的多项式就是 $\operatorname{toPoly}(\xi)$ 作 $g^{\mathsf T}$ 行代换。左边多项式的基坐标为 $G_\kappa S_\kappa(g)\xi$。右边按 L111 展开，其坐标为 $S_\kappa(g^{\mathsf T})^{\mathsf T}G_\kappa\xi$。由基坐标的唯一性及 $\xi$ 任意，得到两个矩阵相等。 [Lean 源码 · 用等秩代换识别 Gram 矩阵两侧的系数](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=171#L166)

### L173 toPoly_injective

若两个向量对应多项式相同，对每个 $b_k$ 分别取 Fischer 配对。由 L135，得到两向量坐标乘 $H$ 后相同。特征零整环中 $H$ 非零，故所有坐标本身相等。 [Lean 源码 · 用 Fischer 配对逐坐标恢复输入](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=174#L173)

### L177 weylGram_posDef

整数矩阵 $G_\kappa$ 对称，视为复矩阵即厄米。若 $\xi\ne0$，由 L173，其对应多项式 $p$ 非零。系数共轭与向量到多项式的映射交换，因此 L149 给

$$
\langle\bar p,p\rangle_{\mathrm{Fischer}}
=H\,\xi^*G_\kappa\xi.
$$

左边由 Fischer 正性严格为正，而 $H>0$。所以 $\xi^*G_\kappa\xi>0$，得 Gram 矩阵正定。 [Lean 源码 · 将非零向量送到非零多项式，再用 Fischer 正性](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=179#L176)

### L184 range_toPoly

在复数域上，正定矩阵 $G_\kappa$ 可逆。因此先乘 $G_\kappa$ 后取标准基线性组合，与直接取标准基线性组合有相同的像。由标准基张成定理，这个像恰是指定权的半不变模。 [Lean 源码 · 用 Gram 矩阵可逆性将像归约到标准基张成](/?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean&view=source&end=185#L181)
