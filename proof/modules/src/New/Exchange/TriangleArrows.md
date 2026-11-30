# 三角形中的 theta 提升、下降和伴随

每一行是一条逐级增秩的 theta 提升链。连接相邻两行的是下降。第一条关系允许提升与下降换序，第二条关系在主网格上给出额外的伴随等式，从而能沿整条链分解 Gram 行列式。[网格参数与边的匹配](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l154-dataparamscorrespond_grid) · [提升链的行列式分解](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq)

[单个方块如何换序](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square) · [伴随方块的 Fourier 系数](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l202-squarelawsum_fourier_eq_nextdatum)

### L27 formNegEquiv

给 Hermitian 型取负，酉群的有理点和有限部分通过自然同构识别。无穷位的符号和型核同时变换。对该群同构作拉回，负空间上的相同参数形式恰成为原空间上的形式。商测度在该识别下保持，因此用在 Petersson 内积中的两个函数同时拉回，积分不变。取逆向同构，得到从 $S$ 到 $-S$ 的线性等距同构。[型核与商积分的不变性](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l29-isform_neg_iff_and_integral_neg) · [Lean 源码 · 等距同构](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=30#L25)

### L35 IsEdgeFamily.exists_adjoint_first_arrow

设第一条边从 $S$ 到 $T$，第二条边从 $-S$ 到 $T$。第二条边在秩 $n$ 使用互补角色 $a_n^{-1}\upsilon^n$，其中 $\upsilon$ 是固定的单位酉角色。对第一条边的有限数据 $\Psi$，取负空间的核共轭公式给出

$$
\overline{\theta^{S,T}_{a}[\Psi,P](g,h)}
=c\,\theta^{-S,T}_{a^{-1}\upsilon^{\mathrm{rk}}}
[\overline{\Psi(\eta^{-1}\cdot)},\overline P](g^-,h),
\qquad |c|=1 .
$$

这里 $\eta$ 是剩余环中由范数为 $-1$ 的单位给出的伸缩因子。用第二条边的 Petersson 下降公式，把用 $\overline P$ 的积分换成第二条边自身的下降，并把比例因子吸收到有限数据。若该下降公式的因子为 $\kappa$，源码选用 $\Psi'=c\overline\kappa\,\overline{\Psi(\eta^{-1}\cdot)}$。用 L27 把 $S$ 的积分变到 $-S$，得到

$$
\langle x,\operatorname{Lift}_{\Psi}y\rangle
=\langle\operatorname{Descent}_{\Psi'}x,\operatorname{Neg}y\rangle .
$$

[核共轭](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l105-exists_modkernel_neg_left) · [Petersson 下降公式](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l433-isedgefamilypetersson_descent_eq) · [Lean 源码 · 代入两式](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=45#L32)

### L52 Data.TriForm

固定网格选择 $z$。用 $F_{i,n}$ 表示偏移 $i$、位置 $(0,n)$ 的 Hermitian 空间上、具有双倍参数 $\mathrm{gridParam}(z,i,0,n)$ 所确定型核的形式空间。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=52#L50)

### L57 Data.triLift

从 $F_{i,n}$ 到 $F_{i,n+1}$，选择指标 $n+i$ 的网格角色和相应的联合调和向量。有限数据在三角形模数的剩余环上取标准包含矩阵的指示函数。把二者代入 theta 提升，得到线性箭头 $a_{i,n}$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=60#L55)

### L63 Data.triNegEquiv

从 $F_{0,0}$ 出发，连续 $i$ 次应用 L27 的取负等距同构，得到 $J_i:F_{0,0}\simeq F_{i,0}$。初始 $J_0$ 是恒等。[Lean 源码 · 递归定义](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=64#L61)

### L68 Data.triBase

原点的公共基空间 $V$ 是 $F_{0,0}$ 的层不变部分。$z$ 为假时取数据选定的层 $g$，为真时取由 $\mathrm{gridLevelGen}$ 生成的主同余层。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=69#L66)

### L71 Data.triNegEquiv_formRep

取负同构由群识别下的拉回给出，和同一个有限阿代尔元素的平移交换。恒等也满足这一点，故对 $i$ 归纳，$J_i$ 与有限部分的作用交换。[Lean 源码 · 归纳](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=72#L71)

### L77 Data.hasSum_inner_triLift

设 $i<m$，记 $a=a_{i,0}\circ J_i$。第一条提升满足 Rallis 公式所需的源、目标秩不等式 $2\operatorname{rk}S<\operatorname{rk}T$，参数匹配给出所需的无穷位边。标准包含矩阵有左逆，所以其单点数据满足尖锐条件。以 $R$ 为三角形模数的剩余环，$n_0,n_1$ 为两秩，这种数据的质量是

$$
\frac{1}{|R|^{n_0 n_1}|\mathrm{GL}_{n_0}(R)|}.
$$

两种 $z$ 下的公共基空间均被该模数的主同余核固定，L71 把这一固定性传到源。将质量代入 Rallis 公式，并把其中的 $|\mathrm{GL}_{n_0}(R)|$ 移到左边，得到 $|\mathrm{GL}_{n_0}(R)|\langle ax,ay\rangle$ 的陪集级数。项为同一个常数 $C$ 乘真空系数与 $\langle x,R(\gamma)y\rangle$，再除以 $|R|^{n_0n_1}$。公式同时给出 $ay=0\Rightarrow y=0$，其中 $y\in V$。[Rallis 内积与单射定理](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l250-rallis_inner_product_euler) · [Lean 源码 · 检查数据及级数](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=96#L74)

若 $v$ 满足 $\langle v,x\rangle=\langle ay,ax\rangle$ 对所有 $x$ 成立，还需验证 $v\in V$。给定基空间的层元素 $u$，将其约化嵌为目标的分块矩阵 $\operatorname{diag}(\bar u,1)$，再沿满射选一个整局部提升。源、目标作用对标准包含矩阵保持数据，只产生模为 $1$ 的同一个标量。由于目标作用酉，两内积因子中的标量抵消。用 $u y=y$ 便得到配对在平移测试向量时保持，从而 $u v=v$。若 $v=0$，取 $x=y$ 得 $\|ay\|^2=0$，再由 Rallis 单射性得 $y=0$。[Lean 源码 · 提升分块约化并消去标量](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=106#L93)

[Lean 源码](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=106#L77)

### L113 Data.exists_isTriangle

**构造下降并验证首箭头。** 记 $j_i=J_i|_V$。对第 $i$ 行首箭头的角色 $\alpha_{i,h}$，在秩 $h$ 取互补角色 $\alpha_{i,h}^{-1}\upsilon^h$ 来构造该行各下降。参数匹配为每个斜边提供下降所需的调和向量。对每行第一箭头，用 L35 选择有限数据 $p_0$，使下降 $d_{i,0}$ 是第一提升在 $j_i(V)$ 与 $j_{i+1}(V)$ 间的伴随。随后逐级取 $p_{n+1}=\mathrm{nextDatum}(p_n)$。这个操作把 $p$ 延到分块矩阵，左下块须为 $0$，右下块须为 $1$，其值为 $p$ 在负的左上块上的值除以右上块的可能数目。伴随关系和 L77 表明 $d_{i,0}a_{i,0}j_i y=j_{i+1}v$，其中 $v\in V$，且 $v=0\Rightarrow y=0$。[斜边的参数匹配](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l167-dataparamscorrespond_first_arrow) · [Lean 源码 · 数据递归和首箭头](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=128#L110)

**验证带权方块关系。** 在 $i+n+1<m$ 的方块中，两条路线是先下降再提升，以及先提升再下降。单方块交换定理把两路线在有限数据上的核配对写成一个有限环关系，常数为 $\kappa/c_\vartheta$，且 $|c_\vartheta|^2$ 是固定常数乘相应的 $L$ 值积。符号数、秩差、权不等式和四条边角色的乘积在此由网格计算满足。用 $p_n$ 的分块更新求和公式，令 $w_j=|\mathrm{GL}_{\mathrm{rk}F_{i,j}}(R)|$、$\beta_\vartheta=\overline{c_\vartheta/\kappa}$，则

$$
w_n\langle z,a_{i+1,n}d_{i,n}y\rangle
=\overline{\beta_\vartheta}^{-1}w_{n+2}
\langle z,d_{i,n+1}a_{i,n+1}y\rangle .
$$

其中 $\overline{\beta_\vartheta}^{-1}=\kappa/c_\vartheta$，按 Lean 的约定 $0^{-1}=0$。这一等式适用于两种网格。[单方块交换定理](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square) · [分块数据求和](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l111-squarelawsum_eq_nextdatum) · [Lean 源码 · 验证条件并应用交换定理](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=158#L129)

**主网格的伴随方块与代价。** 当 $z$ 为假，剩余环上的乘法角色及加法角色均本原。令 $x$ 为 $a_{i,n+1}$ 的真正伴随作用于任意测试向量 $z_0$ 得到的向量。共轭并反转核时，有限数据变成共轭的 Fourier 变换，无穷位多项式变为带符号的共轭转置，同时伴随一个酉平移。对另一种方块应用单方块交换定理。Fourier 版分块求和把 $p_n$ 和 $p_{n+1}$ 联系起来，额外的高斯和常数，其模平方为固定的剩余环基数幂。再用两次 Petersson 下降公式，把变换后的核换回原来的下降。平移按酉性从一边移到另一边并抵消相应的标量，得到

$$
\langle a_{i,n+1}y,z_0\rangle=\langle y,x\rangle,\qquad
\langle d_{i,n}x,y'\rangle
=\lambda_\vartheta\langle d_{i,n+1}z_0,a_{i+1,n}y'\rangle .
$$

$\beta$ 的模平方和前一个交换常数的模平方只差一个与扭转无关的因子，故由 $L$ 值积估计成本为一平方。$\lambda$ 来自秩差参数为零时的交换因子、核反转和高斯和归一化。第一项的模平方不随扭转变，另外两项的模平方是剩余环大小的固定整数幂，三者成本均为零，乘积也为零成本。这些关系连同首箭头的伴随和单射性满足三角形的所有条件。[交换常数的成本](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l54-dataexists_istamefor_costssquares_one) · [Fourier 方块求和](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l202-squarelawsum_fourier_eq_nextdatum) · [Lean 源码 · 伴随方块的组装](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=188#L159)

[Lean 源码](/?file=src%2FNew%2FExchange%2FTriangleArrows.lean&view=source&end=188#L113)
