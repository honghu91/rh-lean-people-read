# 有限阿代尔格的本原化与正交补判别式

记 $R\subset A$ 为阿代尔环中的紧开整子环。主要例子是 $R=\widehat{\mathcal O}_E\subset\mathbb A_{E,f}=A$。用 $[a]$ 表示标量的广义指数。$a$ 可逆时，这是乘 $a$ 对加法 Haar 测度的缩放因子的倒数。整列矩阵称为本原，若它另有一个整左逆。 [广义指数的测度定义](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l72-genindex "从这组定义或引理的第一条中文小节开始") · [预像格与整列格](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l94-denomindex "从这组定义或引理的第一条中文小节开始")

判别式中的广义指数也可直接解释为格的商基数或 Haar 测度的推前因子。 [数学证明 · Haar 模与相对指数](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean) · [数学证明 · 阿代尔矩阵换元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean)

### L13 isAdelic_Ô

在含本原 $5040$ 次单位根的 CM 数域中，有限整阿代尔构成紧开子环，由各位点的整数条件知它在共轭下稳定，并已知它与有限阿代尔构成赋值环对。单位根引理给出整元 $i,\tau$，满足 $i^2=-1$、$\bar i=-i$、$\tau+\bar\tau=1$。将它们对角嵌入，加上有限整阿代尔已有的单位 $u$（满足 $\bar u u=-1$），恰好给出该阿代尔结构的全部条件。 [引用引理 · 整阿代尔的赋值环对](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l27-isvaluationpair_ohat) · [引用引理 · 由单位根取得 $i,\tau$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [引用引理 · 范数为 $-1$ 的整阿代尔单位](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l180-weilnormnegone "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 组装阿代尔结构](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=16#L13)

### L22 genIndex_algebraMap

设 $x\in E$。若 $x\ne0$，它的有限对角像是主伊代尔。由局部绝对值的乘积公式，其有限伊代尔绝对值为 $|\operatorname{Nm}_{E/\mathbb Q}(x)|^{-1}$，而广义指数是该绝对值的倒数，所以 $[x_f]=|\operatorname{Nm}(x)|$。若 $x=0$，广义指数与域范数均为零。 [引用引理 · 主伊代尔绝对值与广义指数](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l38-finideleabs_principalidele "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 处理零元并应用乘积公式](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=24#L22)

### L26 genIndex_natCast

对 CM 域，若无穷位数为 $f$，则 $[E:\mathbb Q]=2f$。有理自然数 $m$ 在各嵌入下都为 $m$，因此 $\operatorname{Nm}_{E/\mathbb Q}(m)=m^{2f}$。代入上式得到 $[m_f]=(m^f)^2$。 [Lean 源码 · 在广义指数公式中代入自然数的域范数](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=29#L26)

### L31 Filling.submoduleIndex_dvd_of_le

设 $P$ 为整系数模之间的线性映射，$D\subseteq P^{-1}(K)$，且 $K'\subseteq P(M)+K$。则 $M/(M\cap D)$ 满射到 $(P(M)+K)/K$。另一方面，$K'/(K'\cap K)$ 嵌入 $(P(M)+K)/K$。当第一个商有限时，先对满射取商群阶，再对子群用 Lagrange 定理，得到 $[K':K'\cap K]\mid[M:M\cap D]$。当第一个商无限时，右边按定义取零，整除式仍成立。 [Lean 源码 · 将两个相对指数换成商群的指数](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=36#L31)

### L38 ne_zero_and_le_of_dvd

若自然数 $b\ne0$ 且 $a\mid b$，写 $b=a d$。因为乘积非零，$a,d$ 均非零，故 $d\ge1$、$a\le b$。 [Lean 源码 · 由非零倍数推出除数为正并比较大小](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=39#L38)

### L49 genIndex_det_conj

由行列式的乘法性，

$$
\det(J^* HJ)=\overline{\det J}\,\det H\,\det J.
$$

广义指数乘法性与共轭不变性给出 $[\det(J^*HJ)]=[\det H][\det J]^2$。此处指数函数也定义在非可逆元素上，因此式子适用于奇异矩阵。 [Lean 源码 · 展开行列式后使用指数的乘法性](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=51#L48)

### L53 genIndex_det_conj_of_isIntMatrix

设 $n$ 和 $l$ 均为整矩阵且互逆，则 $n\in\mathrm{GL}(R)$。它与其逆元都保持整向量格，故 $[\det n]=1$。在上一恒等式中以 $n$ 代 $J$，即得 $[\det(n^*Hn)]=[\det H]$。 [整可逆变换的广义指数为一](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l92-genindex_det_eq_one) · [Lean 源码 · 将整换基代入 Gram 行列式](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=58#L53)

### L60 exists_isPrimitiveMatrix_mul_fromBlocks

设 $m$ 的列指标分两组，且 $m$ 有左逆。对两组依次赋权 $0,1$，使用赋值环对上的 Hermite 本原化引理。它给出块上三角的可逆矩阵 $B$，使 $mB$ 本原。因 $B$ 可逆且其左下块为零，两个对角块均可逆，故可写成 $B=\begin{pmatrix}a&z\\0&e\end{pmatrix}$，其中 $a,e$ 可逆。这种换基保留第一组列张成的子空间。 [引用引理 · 按列权本原化并保持三角性](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean 源码 · 分出块上三角换基的两个对角块](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=64#L60)

### L68 exists_preimageLattice_eq_colLattice

若 $m$ 有左逆，选可逆矩阵 $a$ 使 $ma$ 本原，取整左逆 $r$。若 $mv$ 整，则 $a^{-1}v=r(mv)$ 整，故 $v\in aR^s$。反之，若 $v=aw$ 且 $w$ 整，则 $mv=(ma)w$ 整。于是 $m$ 的整格原像恰为 $aR^s$，且 $ma$ 同时是本原列矩阵。 [Lean 源码 · 用整左逆得到预像格的两个包含关系](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=71#L66)

### L76 Filling.jacobi_perp_discriminant

设 $J$ 为整可逆的 Hermitian 矩阵，$F$ 为整列矩阵，$n$ 为本原列矩阵，且 $F^*Jn=0$。两组列数相加等于环境维数。给附加的 $\ell$ 列组成的矩阵 $p$ 及可逆标量 $c$，令

$$
\mathcal M=(F\mid p)^*J(F\mid p)+
\begin{pmatrix}0&0\\0&c I_{\ell}\end{pmatrix}.
$$

假设 $F$ 有左逆，或 $[\det\mathcal M]\ne0$。后一假设使 $\mathcal M$ 可逆，且其第一组列为 $(F\mid p)^*JF$。在左侧乘 $\mathcal M^{-1}$ 再投影到第一组坐标，也给出 $F$ 的左逆。因而总可选 $a$ 使 $Fa$ 本原，且 $F$ 的整格原像是 $aR^s$，其中 $s$ 是 $F$ 的列数。因为 $F$ 整，$R^s\subseteq aR^s$。设 $i=[aR^s:R^s]$，则 $i=[\det a]^{-1}$。 [Lean 源码 · 从带边矩阵非奇异推出 $F$ 有左逆并本原化](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=91#L73)

取 $Fa$ 的整左逆 $r$、$n$ 的整左逆 $l$，置 $P=(Fa)^*J$、$Q=J^{-1}r^*$。则 $PQ=I$、$Pn=0$，故

$$
\begin{pmatrix}P\\l-lQP\end{pmatrix}(Q\mid n)=I.
$$

两边列数互补，$W=(Q\mid n)$ 为方阵，所以此整左逆也是右逆，$W\in\mathrm{GL}(R)$。并且 $W^*JFa=\binom{I}{0}$。若 $n^*Ju=0$，则 $W^*Ju$ 只有第一组坐标，因而 $u=Fa(Q^*Ju)$。这就证明 $n$ 的正交补在 $F$ 的列空间中。 [Lean 源码 · 构造整可逆的拼接基并表达正交补](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=97#L91)

为算判别式，可用两种分块消元比较同一行列式。考虑矩阵

$$
\mathcal B=
\begin{pmatrix}
J^{-1}&Fa&p\\
(Fa)^*&0&0\\
p^*&0&-c I_\ell
\end{pmatrix}.
$$

先消去 $J^{-1}$，得到 $[\det\mathcal B]=[\det a]^2[\det\mathcal M]$，因为 $[\det J^{-1}]=1$，余块是按 $a$ 换基的 $-\mathcal M$。若先消去 $-cI_\ell$，则

$$
[\det\mathcal B]=[c]^\ell\left[\det
\begin{pmatrix}J^{-1}+c^{-1}pp^*&Fa\\ (Fa)^*&0\end{pmatrix}\right].
$$

在后一个矩阵中对第一组坐标作整可逆换基 $JW$。新的左上块为 $W^*(J+c^{-1}Jpp^*J)W$，交叉块为 $\binom{I}{0}$。沿这个单位交叉块展开行列式，忽略绝对指数为 $1$ 的符号，只剩 $n^*(J+c^{-1}Jpp^*J)n$ 的行列式。比较两式并代入 $i=[\det a]^{-1}$，得到

$$
[\det(n^*(J+c^{-1}Jpp^*J)n)]\, i^2 [c]^\ell=[\det\mathcal M].
$$

[Lean 源码 · 经整换基比较带边矩阵和修正后的正交补行列式](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=102#L93)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=102#L76)
