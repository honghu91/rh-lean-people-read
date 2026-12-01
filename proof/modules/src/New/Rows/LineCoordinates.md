# 扭转比较形式的坐标与行列式界

在小侧空间旁添上正、负块，再用共同载体取得一族与扭转无关的函数。用于比较的向量来自堆叠行列式的 Weyl 坐标。以下给出这些坐标的权、次数、分母和范数。[共同载体的类和恒等式](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l178-stdclasssum_carrierxi_eq_carrierform)

### L24 Data.untwistedModulus

只用基本所选位点乘积 $M$，取 $M^c$ 作为无扭转模数。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=24#L23)

### L26 Data.ideal_untwistedModulus_eq_span

$\bar\pi_G$ 的主理想是所选位点之积 $M$。主理想的 $c$ 次幂由 $\bar\pi_G^c$ 生成，故得到无扭转模数理想的显式生成元。[所选位点之积](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l66-span_pigbar) · [Lean 源码 · 主理想取幂](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=27#L26)

### L29 参数 m 非零的实例

数据给出 $m>0$，故可把它作为 $m\ne0$ 的类型类实例使用。[Lean 源码 · 正性给非零](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=29#L29)

### L33 Data.CarrierIndex

共同载体占据两块，分别有 $2m$、$m$ 个指标，符号在相应空间中为正和负。[Lean 源码 · 指标定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=33#L31)

### L36 Data.FlatIndex

平坦正定空间 $I^\flat$ 的标号集为 $\mathrm{Fin}(6m+1)$。[Lean 源码 · 指标定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=36#L35)

### L39 Data.SmallIndex

小侧比较空间 $V^\circ$ 保留 $W_j$ 的 $r$ 个指标，再添 $t-9m-1-r$ 个指标。[Lean 源码 · 指标定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=39#L38)

### L43 Data.SmallClasses

在 $V^\circ$ 的有限酉群上，对有理点和由 $\bar\pi_G^2$ 生成的主同余层取双陪集。[Lean 源码 · 类空间](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=44#L41)

### L49 Data.basisVec

以 $\min(i,r-1)$ 作基编号，再经编号双射的逆取回 $Y_0$ 的基指标。这使任意自然数 $i$ 都能输入。[Lean 源码 · 取最小值及逆编号](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=49#L46)

### L55 Data.LineChoice

选一个 $I^\flat$ 在模 $\bar\pi_G^2$ 主层的双陪集，再对每个无穷位选 $\mathrm{reducedHalfGap}$ 组长度为 $2m$ 的行指标序列。[Lean 源码 · 选择空间](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=56#L53)

### L60 Data.shortRows

在所选双陪集代表对应的格上，用含导子的微分理想条件选择一个短基。转置基矩阵，得到每行属于该格、且每个复嵌入下坐标受控的可逆矩阵。[Lean 源码 · 选短格基并转置](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=61#L58)

### L67 Data.twistedChi

将固定权零角色的 $j$ 次幂 $\chi^j$ 与扭转 $\vartheta$ 相乘。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=67#L65)

### L69 Data.twistedChi_hasWeight

$\chi$ 与 $\vartheta$ 均为权零，取幂后相乘仍为零权。驯部分同样逐位取幂及乘积，得到 $\mathrm{liftTamePart}(\vartheta,j)$。[Lean 源码 · 权与驯部分的乘法](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=70#L69)

### L74 Data.PadIndex

为 $W_j$ 添 $j$ 个负指标和 $2m+(m-j)$ 个正指标，总数 $3m$。[Lean 源码 · 附加指标](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=74#L72)

### L77 Data.BigIndex

将 $W_j$、附加的 $3m$ 个指标以及 $I^\flat$ 的指标合为 $V''$ 的指标集。[Lean 源码 · 直和指标](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=77#L76)

### L81 Data.padSigns

在 $W_j$ 原指标沿用其符号，在附加的两个块上依次用 $-1$、$+1$。[Lean 源码 · 符号定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=81#L79)

### L85 Data.negIndex

用 $i<m$ 枚举所需负行。$i<j$ 时取第 $i$ 个附加负指标，$i\ge j$ 时取 $W_j$ 基向量中编号 $\mathrm{posRank}(i)=k+i-1$ 的指标。[Lean 源码 · 负行选择](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=86#L83)

### L90 Data.posRowIndex

第 $i$ 行从起点 $h$ 往后取。若 $h+i<\mathrm{posRank}(j)$，取 $W_j$ 中编号 $h+i$ 的正块指标。其余情况取正附加块中的第 $i$ 个指标。[Lean 源码 · 正行选择](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=91#L88)

### L94 Data.untwistedAuxPair

取第 $j$ 步辅助对，并将扭转取为平凡角色。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=94#L93)

### L98 Data.DetIndex

对每个无穷位，每一列高 $h<k+j-1$ 的正权列给一个指标，再加入 $\mathrm{reducedHalfGap}$ 个附加指标。[Lean 源码 · 按列高及附加指标编号](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=99#L96)

### L104 Data.linePoly

对每个位点用 L85 的负行和负列组成子式，取幂 $|\mathrm{DetIndex}_\tau|+|\mathrm{BigIndex}|+m$。再对每个正列高 $h$，用 L90 的正行及相应正列组成子式，取幂 $k^+_\tau(h)$。把这些因子全乘起来。[Lean 源码 · 多项式定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=106#L101)

### L111 Data.bigCharExp

记录大空间上附加的酉角色指数 $j+\lfloor(t+k-1)/2\rfloor$。[Lean 源码 · 指数定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=111#L108)

### L115 Data.carrierChar

取固定平坦角色 $\mu^\flat$ 乘 $\upsilon^{m+\mathrm{bigCharExp}(j)-jh}$，作为载体核的另一角色。[Lean 源码 · 角色定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=115#L113)

### L117 Data.carrierChar_hasWeight

$\mu^\flat$ 的权由固定权给出，且驯部分为一。加上 $\upsilon$ 幂的权后，$jh$ 与固定权之和正好把 $w_0(\tau)$ 换成 $w_j(\tau)$，所以所得权为 $m+\mathrm{bigCharExp}(j)-w_j(\tau)$，驯部分仍为一。[Lean 源码 · 比较两个权](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=118#L117)

### L121 Data.bigChar

取 $j$ 步提升角色 $\mu_j^0\vartheta$ 乘 $\upsilon^{\mathrm{bigCharExp}(j)}$。[Lean 源码 · 角色定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=121#L120)

### L125 Data.MemberIndex

一项索引由两个选择组成。一是基本模 $M^2$ 下、从大指标到载体指标的矩阵，二是 L55 的平坦类及逐位行序列。[Lean 源码 · 索引积](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=126#L123)

### L130 Data.fNatural

在 $W_j$ 的点 $g$，先在附加块取单位、在平坦块取所选类代表。用矩阵索引给出的迹加法角色作有限数据，核的多项式为 L104 乘由选中短行得到的成对行列式。用载体形式乘这个 theta 核，并对载体酉群的商积分，定义 $F^\natural(g)$。两种角色和有限数据都只使用无扭转的选择。[Lean 源码 · 载体积分、有限角色与多项式](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=134#L128)

### L136 Data.card_detIndex_add_bigCharExp

写 $p=k+j-1$、$\varsigma_i=\mathrm{rowParameter}(\tau,i)$。在 $1\le h<p$，正权公式中的截断下界不会生效，因为 $\varsigma_h+w_j(\tau)\ge h_2>\lfloor t/2\rfloor$。所以该处列数为 $\varsigma_{h-1}-\varsigma_h-1$。高度零的列数为零。求和消去中间项，剩

$$
\varsigma_0-\varsigma_{p-1}-(p-1)
= k/2-1-(h_2-w_j(\tau))-(p-1).
$$

加上附加数 $h_2-\lfloor(t+1)/2\rfloor$。因 $k$ 为偶、$t$ 为奇，结果是 $w_j(\tau)-j-\lfloor(t+k-1)/2\rfloor$，加回 L111 即得 $w_j(\tau)$。[正侧参数间隙](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l138-datavarsigma_add_w_gap) · [Lean 源码 · 列数望远镜求和](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=138#L136)

### L141 Data.LPlusIndex

将正附加块、平坦块和正定化的载体指标放在一起，给 $L^+=I_{3m-j}\oplus I^\flat\oplus I_{3m}$ 编号。[Lean 源码 · 指标定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=141#L140)

### L145 Data.regroupEquiv

在 $W_j\oplus I_j^-\oplus L^+$ 的指标和中，将末尾载体块移到最前，并重新结合其余四块，得到载体指标与 $\mathrm{BigIndex}$ 的和。[Lean 源码 · 直和交换与结合](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=146#L143)

### L150 Data.posEquiv

对两侧指标计算基数。由 $p=k+j-1$、$r=k+m-1$ 和 $j\le m$，分别为 $2m+|\mathrm{BigIndex}|$ 和 $p+|L^+|$ 的两数相等。选取一个由基数相等给出的双射。[Lean 源码 · 核对两侧基数](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=151#L148)

### L155 Data.detRows

每个行列式先指定 $2m$ 行常数块。若指标来自列高 $h$，用从正块第 $h$ 行起的单位行，在越过正块时补用正附加块的单位行。若指标来自附加选择，则只在平坦块放入 $Y$ 经无穷位嵌入后的指定短行，别处补零。[Lean 源码 · 两种上方行块](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=158#L153)

### L163 Data.linePolyCoords

将 L155 的行块各自放在同一个变量矩阵上方，按 L150 排列列后取行列式积。对前面的正块列，按无扭转正权取 Weyl 坐标。每个坐标是其余 $L^+$ 列变量上的多项式。[堆叠多项式的坐标](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l342-firstcolscoord) · [Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=164#L160)

### L168 Data.forgetTwist

从模 $M^2Q$ 的剩余环约化到模 $M^2$ 的剩余环，舍去扭转位点的约化条件。[Lean 源码 · 商环同态](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=168#L166)

### L172 Data.lPlusDatum

若输入矩阵的非载体列为标准包含，取最后 $3m$ 列，约化至 $M^2$，再按 $\mathrm{GL}_{3m}(\mathcal O_E/M^2)$ 的右乘对迹角色求和。其他输入给值零。[Lean 源码 · 列条件与有限群加法角色和](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=174#L170)

### L179 Data.lineMultiplier

先计算负附加空间与大空间的 theta 常数。再按正定载体的最大紧层求类和，每项乘 $\mathrm{carrierXi}$ 和 $L^+$ 到 $V''$ 的核。该核有限数据用 L172，无穷位取 L163 的第 $l$ 个坐标，并在附加正块取单位、平坦块取指定类、载体块取求和类。两因子之积给 $h$ 处的第 $l$ 个向量坐标。[Lean 源码 · 坐标定义](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=183#L176)

### L189 Data.card_detIndex

正权在高度 $p$ 的列数为 $h_2-\lfloor(t+1)/2\rfloor$。这是因为 $\varsigma_{p-1}=h_2-w_j$，而从 $p$ 开始的参数已落在 $-w_j-h_2$ 以下。代入正权公式，高度 $p$ 的下端换成 $\lfloor t/2\rfloor-w_j$，再减一。更高的列数为零。因此 L98 的附加指标恰补上高度 $p$ 的列，总数是所有正权列数之和。L136 和 $j\le m$ 给 $|\mathrm{DetIndex}_\tau|\le b_1+b_2+h+mh$。[Lean 源码 · 核对第 $p$ 列及更高列](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=192#L185)

### L201 Data.weylNormSq_linePolyCoords_le

固定 $L^+$ 的变量值 $z$ 和复环同态 $\phi$。先逐个处理堆叠行列式。其前列变量的权只有一列，高度为 $h$，其中 $p-h\le j$。对由正块单位行给出的因子，利用上方单位块作加行操作，可消去后方 $p-h$ 个正列中的可变部分；对平坦短行给出的因子，$h=p$，这些列已无须消去。这样，行列式成为前 $h$ 个活动列与其余固定列 $Z$ 的堆叠式。[Lean 源码 · 分离固定列与活动列](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=226#L198)

用清列引理将此行列式写成 $\gamma\det(YX)$，并有 $|\gamma|^2\det(YY^*)\le\det(Z^*Z)$。因此它由高度 $h$ 的一列 Weyl 评价向量乘 $\gamma$ 表示。评价向量的平方范数是相应行 Gram 行列式，投影到活动行后所得 Gram 矩阵不超过 $YY^*$，故平方范数至多 $\det(Z^*Z)$。在 $\phi$ 后所有相关常数和 $z$ 的绝对值至多 $g_{\rm prod}^4$，于是 $Z$ 的算子范数平方至多 $g_{\rm prod}^9$。固定列数至多 $31m$，而 $Z^*Z$ 的每个特征值至多 $g_{\rm prod}^9$，所以单个向量的平方范数界为 $(g_{\rm prod}^9)^{31m}$。[清列的 Gram 界](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l304-exists_det_fromcols) · [Lean 源码 · 比较 Gram 及算子范数](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=237#L227)

对所有列用 Weyl 分次乘积的范数引理，权相加，平方范数界相乘。L189 使相加的权正好是大空间的正权。最后用 Fock 配对公式读回每个坐标，发现所得向量恰为 $y=\phi\circ\operatorname{eval}_z\circ\mathrm{linePolyCoords}$。因此它的多项式是专门化后的堆叠乘积，且平方范数至多 $(g_{\rm prod}^9)^{31m\sum_\tau|\mathrm{DetIndex}_\tau|}$。[Weyl 乘积的范数](/proof/notes?file=src%2FNew%2FRows%2FSemiInvariantNorm.lean#l13-hasweightnormleprod) · [Lean 源码 · 相加权并读出坐标](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=210#L205) · [Lean 源码 · Fock 坐标比较](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=238#L238)

[Lean 源码](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=238#L201)

### L240 Data.toPoly_linePolyCoords

将系数环中的补列变量在任意 $z$ 处求值。L201 取 $\phi=1$ 的恒等代入后，两边的每个前列单项式系数在 $z$ 处相等。因为这些系数是复数上的多项式函数，所有点的求值相同便得系数相同，再由前列的系数外延性得原等式。[Lean 源码 · 逐个系数在所有点比较](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=243#L240)

### L248 Data.exists_denom_linePolyCoords

记 $n_B=|\mathrm{BigIndex}|$。堆叠乘积的每个行列式有 $n_B$ 行变量，全部变量齐次次数为 $n_B$。若该因子的前列权高为 $h$，其在前列的次数为 $h$，故每个坐标在补列变量上的次数为

$$
d=\sum_{\tau,h}(n_B-h)k^+_\tau(h).
$$

Lean 对变量施加标量代入，用双侧变换律给出精确的 $c^d$。由非零列高满足 $p-h\le j$ 且 $j\le m$，$n_B-h\le31m$，所以 $d\le31m\sum_\tau|\mathrm{DetIndex}_\tau|$。[Lean 源码 · 比较次数与标量作用](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=269#L257)

取互补列高的对偶权，其盒数是 $d$，钩长数 $H$ 满足 $0<H\le d^{3d}$。记原权和对偶权的 Gram 矩阵为 $G,G^\vee$。整数对偶同构给出整数可逆矩阵 $J$，使 $J^{\mathsf T}GJ=G^\vee$。对偶权的整数 Fock 配对矩阵 $B^\vee$ 满足 $B^\vee G^\vee=HI$，这是 Gram 乘 Fock 的公式取转置所得。因此整数矩阵 $R=JB^\vee J^{\mathsf T}$ 满足 $RG=HI$。若系数环包含全部 $\Phi_\tau(Y_{ab})$，堆叠行列式乘积的系数都在该环。用 L240 和整数 Weyl 基的坐标引理，$G\,\mathrm{linePolyCoords}$ 的坐标属于该环。再乘 $R$，得到 $H\,\mathrm{linePolyCoords}$ 的每个系数也属于该环。 [Gram 与 Fock 配对的乘积](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l162-weylgram_mul_fockpairing) · [由整系数得到 Weyl 坐标](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem) · [Lean 源码 · 对偶 Gram 比较](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=256#L248) · [钩长数界](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l112-hooknumber_le) · [Lean 源码 · 从行列式系数到整坐标](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=272#L259)

[Lean 源码](/?file=src%2FNew%2FRows%2FLineCoordinates.lean&view=source&end=272#L248)
