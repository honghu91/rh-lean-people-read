# 有限整 Witt 延拓与带标架空间的运算

有限整标准型为单位型。无穷位标准型按给定的符号向量取对角矩阵。用 $\widehat{\mathcal O}_E$ 表示有限整数阿代尔环。有限整 Witt 延拓使用仓库中 $\operatorname{StablyUnram}(E)$ 的明确假设。 [数学说明 · 数域假设以及共轭差为单位的构造](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l231-stablyunram)

### L24 IsPrimitiveMatrix.exists_map_subtype_eq

若 $X$ 及其左逆 $L$ 的各项都在子环 $\mathcal O$，可把它们逐项视为 $\mathcal O$ 上的矩阵。包含映射单射并保持乘法，故 $LX=I$ 在子环上仍成立。所得 $X$ 在子环的矩阵沿包含映射还原原矩阵。 [Lean 源码 · 将原始矩阵及整左逆搬到子环上](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=26#L24)

### L28 isPrimitiveMatrix_iff

对方阵，整左逆条件给行列式在整数子环中可逆，故是整可逆矩阵。反过来，一个整可逆群元和其逆都整，逆就是所需整左逆。 [Lean 源码 · 在整左逆和整可逆群元之间往返构造](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=30#L28)

### L34 exists_isUnit_sub_star_Ohat

数域假设给整数 $z_0$，使 $z_0-\bar z_0$ 在 $\mathcal O_E$ 中可逆。沿整数到有限整阿代尔的环映射，逆仍存在，且映射与共轭交换。取其像 $z$，即得 $z-\bar z$ 是有限整数阿代尔的单位。 [数学证明 · 选取整数中的共轭差单位](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star) · [Lean 源码 · 沿整阿代尔嵌入保存单位](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=35#L34)

### L42 witt_Ô

设原始框架 $X,Y$ 的 Gram 矩阵相同。先用 L24 在 $\widehat{\mathcal O}_E$ 内工作，取整左逆 $L X=I$、$M Y=I$。定义

$$
a_0=YL+M^*X^*(I-XL).
$$

有 $a_0 X=Y$。又由 $Y^*Y=X^*X$ 及 $Y^*M^*=I$，得 $Y^*a_0=X^*$。置 $u=L^*Y^*$、$v=XM$。因为 $(I-va_0)X=0$ 且 $Y^*(I-a_0u)=0$，对任意整矩阵 $c$，

$$
a=a_0+(I-a_0u)c(I-va_0)
$$

仍满足 $aX=Y$、$Y^*a=X^*$。接下来选 $c$ 使 $a$ 整可逆。 [Lean 源码 · 构造保持两个框架配对式的修正族](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=56#L53)

写 Smith 型 $a_0=P D Q$，$P,Q$ 整可逆，$D$ 对角。取对角幂等矩阵 $e$，在每个有限位和每个对角槽，若 $D$ 的剩余类为零就取 $1$，其余取 $0$。可以在整阿代尔上逐位作此选择。令 $c=P e Q$。固定一个剩余域计算，写 $U=QuP$、$V=QvP$。约化的 $D,e$ 满足 $De=eD=0$，所以

$$
(I+DUe)P^{-1}aQ^{-1}(I+eVD)=D+e.
$$

右边对角项全非零。取行列式，推出 $a$ 在每个剩余域可逆，因而 $\det a$ 是有限整阿代尔的单位，$a$ 整可逆。 [引用引理 · 赋值对上的 Smith 型](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l23-isvaluationpairsmith_normal_form) · [Lean 源码 · 逐有限位填补对角零项并验证可逆性](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=52#L44)

令 $B=a^*a$。它整可逆且 Hermitian，框架等式给 $(B-I)X=0$。整正交归一化引理给 $T=I+W(B-I)$，使 $T^*BT=I$，因此 $TX=X$。令 $g=aT$。它是整酉元，且 $gX=aX=Y$。将子环矩阵嵌入有限阿代尔后，$g$ 正属于 $K_f$。 [数学证明 · 以 $B-I$ 的倍数修正到正交归一标架](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean#l79-exists_fixed_orthonormal_frame) · [Lean 源码 · 固定原框架并把整可逆延拓改成整酉延拓](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=59#L53)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=59#L42)

### L61 witt_Ohat_of_orthonormal

两份有限整框架若均满足 $X^*X=Y^*Y=I$，其共轭转置分别给出整左逆。它们便是同 Gram 的原始框架，应用 L42 得整酉变换。 [数学证明 · 有限整 Witt 延拓](#l42-witt_ô) · [Lean 源码 · 用共轭转置给出整左逆](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=63#L61)

### L67 exists_orthonormal_mul

设 $X$ 有左逆。把环境空间的正定内积沿 $X$ 拉到列坐标空间，因 $X$ 单射，这仍是内积。把列索引按权重 $w$ 排序，用一个固定次序解决相同权重的并列。在该次序对标准基作归一化 Gram–Schmidt。每个新基向量由本项及先前项线性表示，所以换基矩阵 $b$ 在权重分块下上三角。新基在拉回内积下正交归一，故 $(Xb)^*(Xb)=I$。这也给 $b$ 左逆，因而 $b$ 可逆。 [Lean 源码 · 排列权重，将内积拉回并使用 Gram–Schmidt](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=77#L65)

### L83 exists_orthonormal_Ô

设 $B$ 为有限整可逆 Hermitian 矩阵。将它视为有限整数子环上的矩阵，对恒等的额外环自同构应用整正交归一化引理。共轭差为整单位的条件由 L34 提供。得到 $k^*Bk=I$，于是 $k$ 有整左逆，因而在整可逆群中。 [引用引理 · 整 Hermitian 型的正交归一化](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean#l79-exists_fixed_orthonormal_frame) · [Lean 源码 · 沿整数子环嵌入还原 Gram 等式](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=87#L81)

### L91 exists_norm_eq_Ô

若有限阿代尔 $u$ 自共轭，且在每一处的分量都是该处整数环的单位，则它与逐位逆均整，故它是有限整阿代尔环中被共轭固定的单位。L34 的共轭差单位给出共轭作用的温和条件。有限整阿代尔环是 profinite 环，故可用单位范数满射引理，得到满足 $\bar x x=u$ 的整单位 $x$。 [引用引理 · 温和自同构的单位范数](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l170-istameatlevelexists_norm) · [Lean 源码 · 验证整单位与共轭固定后应用范数引理](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=94#L89)

### L110 blockGL

把两可逆矩阵放在块对角线上。其逆由两块的逆作同样的拼接。相乘也逐块进行，因此得到从两个一般线性群的乘积到直和索引线性群的同态。 [Lean 源码 · 构造块对角矩阵和其块对角逆](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=111#L108)

### L114 signMatrix_sum

两符号向量连接后，其对角矩阵在两组索引内部读各自符号，跨组项为零。因此等于两个符号矩阵的块对角和。 [Lean 源码 · 比较矩阵对角项和跨块项](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=115#L113)

### L118 signMatrix_neg

取负后的符号在每个对角槽改变符号，非对角项保持零，故 $\operatorname{diag}(-s)=-\operatorname{diag}(s)$。 [Lean 源码 · 对角符号矩阵与取负交换](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=118#L117)

### L122 reindexGL

按同一索引双射重排行和列。重新索引矩阵乘积中的有限和，得重排保持乘法，逆向双射给逆映射。由此在可逆矩阵上得到群同构。 [Lean 源码 · 将矩阵重排的环同构限制到单位群](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=123#L120)

### L127 U.sum

若 $g,h$ 分别保持 $J,J'$，则 $\operatorname{diag}(g,h)$ 的保型式逐块成为两条原保型式。因此它保持 $J\oplus J'$，并由 L110 的乘法性定义酉群同态。 [Lean 源码 · 将块对角同态限制到保型矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=128#L125)

### L132 U.blockSumOne

在 L127 取两块型都为单位，直和型仍是单位，得到标准有限酉群的块对角同态。 [Lean 源码 · 在单位型上专门化直和构造](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=132#L130)

### L136 U.reindex

给定把 $J$ 同时重排行列后变成 $J'$ 的双射。重排保持矩阵乘积与共轭转置，故把 $g^*Jg=J$ 送到重排后的保型等式。反向同理，所以 L122 的群同构限制成 $U(J)\simeq U(J')$。 [Lean 源码 · 重排矩阵与型并保留保型条件](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=137#L134)

### L141 U.block

先对两块单位型酉元取块对角和，再沿给定双射重排索引。因为重排单位型仍是单位型，两步同态复合得到所需酉群嵌入。 [Lean 源码 · 将直和同态复合索引重排](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=141#L139)

### L143 U.block_val

展开 L141，底层矩阵依次取块对角和与行列重排，所以读取的正是该重排后的块矩阵。 [Lean 源码 · 读出组合块嵌入的底层矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=144#L143)

### L151 G.sum

无穷位的两个局部酉元用 L127 取块对角和，其标准型是连接后的符号型。有限位用单位型上的同态。合并两端得到阿代尔酉群的直和，而且乘法逐位、逐块保持。 [Lean 源码 · 分别在无穷位与有限位组装块对角作用](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=153#L149)

### L155 G.mat_sum

在 L151 的每个分量，矩阵都是两块作用的块对角和。合并为阿代尔矩阵时，分量映射保持块构造，所以整体矩阵同样是块对角和。 [Lean 源码 · 逐分量识别直和群元的矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=155#L155)

### L159 G.neg

无穷位把型 $J$ 改为 $-J$ 时，保型方程两边同时乘 $-1$，同一矩阵仍保型。有限型维持单位型。故每个位都用恒等矩阵映射，将相反符号的阿代尔群识别。 [Lean 源码 · 无穷位同时变号并沿用有限群](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=160#L157)

### L163 stdForm_sum

在每个无穷位由 L114 合并符号，在有限位把两个单位型块合成单位型。于是标准型的块对角和等于拼接符号的标准型。 [Lean 源码 · 分两类位置比较标准型的直和](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=163#L162)

### L165 gram_mkAdelicGL

给定无穷位可逆矩阵族及有限可逆矩阵。假设各无穷位对 $J$ 的 Gram 变换给符号型，有限位给单位型。将局部矩阵合成阿代尔矩阵。逐位取值保持共轭转置与乘法，所以该矩阵对 $J$ 的 Gram 变换每个分量都等于对应标准型。逐位相等即全阿代尔相等。 [Lean 源码 · 对合成矩阵的 Gram 等式逐位置验证](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=168#L165)

### L170 G.mat_neg

L159 的同构在每一位沿用原矩阵，所以变号群元的底层全阿代尔矩阵就是原矩阵。 [Lean 源码 · 逐分量读取变号同构的矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=170#L170)

### L174 G.reindex

若双射把符号向量 $s$ 搬到 $t$，它也把相应各位标准型搬到新的标准型。先把阿代尔酉群识别为全阿代尔标准型的保型群，再用 L136 重排，最后回到局部乘积描述。这样得到所需群同构。 [Lean 源码 · 在全阿代尔标准型上实施重排](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=174#L172)

### L176 G.mat_reindex

L174 只对矩阵的行列作同一双射的重排。用新索引读取时应先沿逆双射回到旧行列，因此底层矩阵是相应的重排子矩阵。 [Lean 源码 · 读取阿代尔重排后的矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=176#L176)

### L180 Weil.normNegOne

固定单位 $-1$ 满足 L91 的条件。选取有限整单位 $\eta$ 使 $\bar\eta\eta=-1$。于是 $\eta^{-1}=-\bar\eta$，可用这两个值组成 Lean 选定的单位。 [数学证明 · 固定单位为有限整范数](#l91-exists_norm_eq_ô) · [Lean 源码 · 选出范数为负一的单位及其逆](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=182#L178)

### L186 star_normNegOne_mul_self

由 L180 的选取，$\bar\eta\eta=-1$ 在有限整数阿代尔环中成立。沿包含映射视为有限阿代尔等式即可。 [Lean 源码 · 读取所选单位的范数公式](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=187#L184)

### L193 normNegOneIdele

将 $\eta$ 放在有限部分，所有无穷分量取 $1$。逐位都可逆，得全阿代尔 idèle，其有限共轭范数为 $-1$。 [Lean 源码 · 将有限单位附上无穷恒等分量](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=193#L191)

### L203 signedSpace

有理 Gram 型取 $\operatorname{diag}(s_i)$。阿代尔标架在 $s_i=1$ 的坐标取 $1$，在 $s_i=-1$ 的坐标取 L193 的 idèle。无穷位标架全为 $1$，所以仍给符号型。有限位，正符号轴的 Gram 项为 $1$，负符号轴的 $-1$ 乘所选单位有限范数 $-1$ 也为 $1$。因此有限 Gram 是标准单位型，定义得到所需带标架空间。 [Lean 源码 · 分正负坐标核对无穷和有限标准型](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=204#L201)

### L212 Space.sum

有理型和阿代尔标架各自取块对角和。直和 Gram 等式分成两条原 Gram 等式，标准型由 L163 拼接，因此得到带连接符号的直和空间。 [Lean 源码 · 组装两份带标架空间的块对角和](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=212#L210)

### L216 Space.reindex

对有理型及阿代尔标架用同一双射重排行列。Gram 等式经重排仍成立，而标准型的重排把符号 $s$ 换成 $t$。于是得到重排后的带标架空间。 [Lean 源码 · 在型和标架上同时重排并保留 Gram 等式](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=216#L214)

### L220 Space.neg

将有理型改为 $-J$，并把标架 $x$ 乘 L193 的 idèle。在无穷位尺度为 $1$，新 Gram 为旧符号型的负。在有限位，型的负号与尺度的范数 $-1$ 抵消，仍给单位型。因此新空间具有符号 $-s$。 [Lean 源码 · 用范数负一的有限尺度保持有限标准型](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=222#L218)

### L225 Space.move

保持有理型 $J$，把标架从 $x$ 改为 $xg$。由于 $x^*Jx=\varepsilon_s$ 且 $g$ 保持该标准型，

$$
(xg)^*J(xg)=g^*\varepsilon_sg=\varepsilon_s.
$$

故移动标架后仍定义同符号的带标架空间。 [Lean 源码 · 复合标架与标准型的保型变换](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=225#L224)
