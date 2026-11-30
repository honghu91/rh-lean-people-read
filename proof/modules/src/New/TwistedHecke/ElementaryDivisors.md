# Frobenius 扭转 Hecke 算子的初等因子界

## 赋值环上的分解与指数

### L34 TwistingData.card_le_finrank_translatesIn

若矩阵 $RQ$ 在所选列 $j$ 上等于单位矩阵，则将这些列约化到剩余域后仍线性无关。对约化列的任意零线性组合左乘 $\bar R$，即读出每个系数为零。若这些列分解到各 $x$ 后都满足给定的平移系数条件，换标量相容性说明其约化属于剩余域上的相应子空间。因此所选列数至多是该子空间的维数。 [Lean 源码 · 用约化的左逆验证线性无关](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=40#L33)

### L45 TwistingData.of_pairing

设 $Q,M:O^E\to V$，$R,\beta:V\to O^E$，$RQ=1$，且 $\beta M\equiv aI\bmod aw$，其中 $w$ 为非单位。设每次有 $Qu-Mv=awF$，向量 $F$ 约化后都满足给定的平移系数条件。记满足条件的剩余域空间维数为 $D$。要证 $\operatorname{im}(\beta Q)+zO^E$ 的指数有整除见证 $a^{|E|}z^\ell$，其中 $|E|+\ell\le D$。 [Lean 源码 · 配对与指数的假设](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=49#L42)

由 $RQ=1$，$V$ 分成 $QO^E$ 和 $\ker R$。后者为有限自由模，因为它是有限自由模的直和因子且 $O$ 为局部环。在 $\ker R$ 中对 $M_0=(I-QR)M$ 作 Smith 分解。可用两侧整可逆换基，将其写为 $v_i\mapsto t_i u_i$ 的对角形式。赋值环中任意两个元素整除关系可比较，故可以逐次取整除全部剩余条目的主元，消去相应的行、列。取 $\ell$ 为非零且 $t_i\mid aw$ 的指标数。对这样的 $i$，将 $Q(RMv_i)-Mv_i=-t_i u_i$ 乘 $aw/t_i$，可知 $u_i$ 的约化满足给定条件。$Q$ 的每个基列也满足，因为可在假设中取 $u=aw e_i,\ v=0$。这些列和所选的 $u_i$ 属于同一分解基，故其约化线性无关，得到 $|E|+\ell\le D$。 [Lean 源码 · 对补空间的矩阵作 Smith 分解并选列](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=63#L50)

把 $M_0$ 中其余的对角项记为 $M_0^{\rm div}$，它们都可被 $aw$ 整除。令 $B=\beta(M-M_0^{\rm div})$，则 $B=a(I+wC)$。由于 $w$ 非单位，$I+wC$ 约化为单位阵，行列式为单位。再将 $B$ 的输入基中那 $\ell$ 个所选方向乘 $z$。这样 $B$ 像中来自所选 $t_i u_i$ 的部分落在 $zO^E$，其余部分来自 $\beta Q$。这个整方阵的像在所求子模中，行列式整除 $a^{|E|}z^\ell$。行列式指数引理遂给出结论。 [引用引理 · 方阵的行列式转为重组指数](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l68-indexdvdof_det_dvd) · [Lean 源码 · 单位行列式及所选方向的缩放](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=69#L54)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=69#L45)

### L77 TwistingData.exists_depth_factorization

在分块点 $r$ 上令 $\mathcal P$ 为 parahoric。设指标 $e$ 覆盖每个 $x$ 和每个陪集 $g_e^{-1}\mathcal P$ 的组合。考虑整矩阵 $J$，它在分量 $e$ 上将输入 $\phi$ 送到 $\operatorname{diag}(\varpi^{\mathrm{depth}})\rho(g_e)\phi(s(e))$。如果 $J\phi$ 每项都被 $b$ 整除，相同结论对任意 $x$ 和任意 $g$ 的深度加权取值都成立。事实上可借陪集覆盖更换 $g$，相差的 parahoric 元在深、浅块之间的相关系数被 $p=\varpi^2$ 整除，因此它和深度对角矩阵交换次序时，产生的共轭矩阵仍整。 [引用引理 · parahoric 元的块整除](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l119-twistingdatap_dvd_lettermatrix_of_mem_parahoric) · [Lean 源码 · 从陪集代表传到全部平移](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=96#L73)

**行列式费用。** Hermite 消元给出 $J=Qd$，其中 $Q$ 有整左逆。对方阵 $d$ 作 Smith 分解，记其对角因子为 $t_i$。在相应输入基 $v_i$ 上，$Jv_i$ 被 $t_i$ 整除。所有深度都至多为 $x_0$，所以把这个整除传到单位平移后可知 $\varpi^{x_0}v_i$ 被 $t_i$ 整除，再用输入基的整逆，得到 $t_i\mid\varpi^{x_0}$。若 $t_i\nmid\varpi^\tau$，则 $v_i$ 的约化在每个平移中，深度小于 $\tau$ 的坐标必须为零。否则该系数为单位，深度加权的整除会推出 $t_i\mid\varpi^\tau$。因此这样的 $v_i$ 属于剩余域上的深形式空间，且其约化线性无关。对每个 $\tau<x_0$ 计数，再交换 $i,\tau$ 的求和次序，得到

$$
\det d\mid \varpi^{\sum_{\tau<x_0}\dim(V_\tau^X)}.
$$

这里用到满足 $t_i\mid\varpi^\tau$ 的最小 $\tau$ 恰等于在 $0\le\tau<x_0$ 中整除失败的次数。 [Lean 源码 · 两次消元、深形式约化及交换计数](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=111#L97)

**原始因子的超额条件。** 由于每个 $t_i\mid\varpi^{x_0}$，对任意 $u$ 可将 $\varpi^{x_0}Qu$ 写成 $J\phi$。在分量 $e$ 上，令 $F=\rho(g_e)\phi(s(e))$。对任意平移的系数 $F^g_\alpha$，其 $\varpi$ 整除阶与深度之和至少为 $x_0$，这是前述整除传递结论。要改进为

$$
\operatorname{ord}_{\varpi}(F^g_\alpha)+\operatorname{depth}(\alpha)
-\tfrac12\operatorname{excess}_i(\alpha)\ge x_0
$$

可取权 $\omega=\mathbf1_{\rm deep}-\operatorname{excessWeight}_i/2$，在所有平移中考察整除阶加单项式权的最小值。对于每个单项式，只需将整除阶考察到 $\max(0,\lceil x_0-\omega\cdot\alpha\rceil)$，达到此阈值便已满足不等式。若最小值低于 $x_0$，它必由实际的非零项取得。跨块根 $a<r$ 的两个变量在此权下差介于 $2/5,8/5$，因为深指标之差是 $1$，超额权的区间为 $[-1/5,1]$。对这个最小项在全群中应用根引理，得它的超额至多为零。这样其带权阶数至少为整除阶加深度，后者已知至少为 $x_0$，矛盾。 [引用引理 · 从最小项推出超额不等式](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l88-twistingdataroot_lemma) · [Lean 源码 · 选截断最小项和验证根引理的权](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=134#L112)

两块的 Levi 保持每个字母的深、浅块，所以其表示与深度对角缩放交换。若某坐标的超额超过 $h\ge2c$，上式说明该坐标的深度加权取值可被 $\varpi^{x_0+c}$ 整除。消去 $\varpi^{x_0}$ 后，$Qu$ 的该坐标就被 $\varpi^c$ 整除。这对每个 Levi 平移成立，给出要求的超额条件。 [Lean 源码 · 消去共同幂并验证 Levi 与缩放交换](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=137#L112)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=137#L77)

### L142 exists_tensor_dual

多字母多项式的每个单项式可唯一写成各字母单项式的乘积。对各字母的线性泛函 $\lambda_s$，把这种乘积送到各单项式的取值乘积，再按单项式基线性延拓。所构造的泛函对每个 $\lambda_s$ 分别线性，故给出所需的多线性映射。将各字母的任意多项式逐项展开，就得到对其乘积的取值公式。 [Lean 源码 · 用张量对偶与字母代入构造并求值](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=146#L139)

## 平均得到近似投影

### L153 TwistingData.exists_projector

设 $2\ell=L$，$Lnk(\ell+2)+n+k<P_0^\ell$，且 $p$ 为非单位。令 $A_0=(k+k^2)o_0L^2$。对每个字母使用权对角形，将其权重跨字母相乘，得到对角矩阵 $B=\operatorname{diag}(b_\beta)$，满足 $B\rho(g^{\mathsf T})=\rho(g)^{\mathsf T}B$。又由各多项式组合数的整除关系，可取另一个对角矩阵 $B'$，使 $BB'=p^{ko_0L^2}I$。 [引用引理 · 单字母权对角形](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l57-classmeanexists_invariant_diagonal_form) · [Lean 源码 · 跨字母相乘并验证转置关系](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=164#L153) · [Lean 源码 · 转置关系的逐字母验证](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=208#L207)

取一般 Frobenius 算子矩阵，分别对每个字母的多项式变量施加线性平均。记该多线性操作为 $\mathcal Z$。每字母的次数界 $D_*=Lnk(\ell+2)P_0^\ell$ 满足 $D_*+k<q$，故可用 Levi 平均泛函。取 $\kappa_s^{\rm all}$ 为允许所有行权的平均，$\kappa_s^{\rm high}$ 为只允许行权 $B_s>\theta-(2c+1)$ 的平均，定义

$$
Z=\mathcal Z\bigl((\kappa_s^{\rm all}-\kappa_s^{\rm high})_s\bigr)B'.
$$

两种平均在高行权上取值相同，且各自都消去行权与列权不等的项。 [引用引理 · 整的 Levi 平均](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l80-classmeanexists_mean) · [Lean 源码 · 张量平均与所构造的矩阵](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=185#L163)

**像的超额受控。** 可任取 Levi 平移，因为把平移移到一般矩阵一侧只改变其共轭，而平均在共轭下不变。若输出在字母 $s$ 的超额 $C>\theta$，考察字母 $i=s-\ell$ 的行权 $B_i$。当 $B_i>\theta-(2c+1)$，两种平均的差消去该项。当 $B_i\le\theta-(2c+1)$，有 $C-B_i>2c+1$，其余字母的行列权须平衡，故 Frobenius 系数整除引理使该项被 $\varpi^c$ 整除。对项求和，得到每个输出 $ZF$ 均满足阈值 $\theta$ 的条件。 [引用引理 · 行权与输出超额差过大时的系数整除](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l102-twistingdatapow_dvd_coeff_conj_froboperator) · [Lean 源码 · 移动 Levi 共轭并处理两种行权](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=185#L167)

**对低超额测试恢复恒等。** 全部使用 $\kappa_s^{\rm all}$ 时，平均等于单位矩阵上的求值乘 $p^{k^2o_0L^2}$。一般 Frobenius 算子在这些矩阵都为单位时也是单位矩阵，所以再乘 $BB'$ 后得到 $p^{A_0}I$。从全平均切换到构造 $Z$ 的平均时，逐字母换成差，每步误差可写成在一个字母使用 $\kappa_s^{\rm high}$ 的项。高行权平均由支持在这些高权上的泛函的 Levi 共轭线性组合给出。将共轭移到系数一侧时，其他字母的平均仍不变，左侧测试向量则借助 $B$ 的转置关系作 Levi 平移。若 $y$ 满足阈值 $\theta-(4c+2)$ 的超额条件，过高的测试坐标本身被 $\varpi^c$ 整除。余下坐标与所用高行权之差严格超过 $2c+1$，由同一个 Frobenius 系数界被 $\varpi^c$ 整除。因此每步误差均消失于该模，得到

$$
y^{\mathsf T}BZF\equiv p^{A_0}y^{\mathsf T}F\pmod{\varpi^c}.
$$

[Lean 源码 · 计算全平均并逐字母相减](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=206#L186)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=208#L153)

## 合成 Hecke 的指数

### L217 TwistingData.hasType_twisted_hecke

设 Hecke 分支以 $e=(x,b)$ 编号，$b$ 遍历 parahoric 陪集，且命题给出的目标类与转置陪集标签为单射。因为是同样大小的有限集合，这个标签也是满射。令 $D_0=|X||I|$ 为列坐标总数，$M_n$ 为全部字母的单项式数，因此 $D_0=|X||H|M_n$。以分支的输入和输出两端分别构造深度加权矩阵 $J=Qd$ 和 $J'=Q'd'$，权用 $\varpi^{\mathrm{depth}}$。一端的陪集覆盖来自给定双射，另一端来自 $b$ 本身的遍历。每个原始因子有左逆，且 $\det d,\det d'$ 都整除 $\varpi^{D_{\rm deep}}$，其中维数和的上界给出 $D_{\rm deep}\le(1+z)D_0$。 [引用引理 · 所有坐标系中深形式的维数和](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l210-twistingdatasum_finrank_deepforms_le) · [Lean 源码 · 两侧的陪集覆盖与深度分解](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=235#L225)

取 $c=2A_0+2$、$\theta=y$，并令 $a=p^{A_0}=\varpi^{2A_0}$。将原始矩阵的一侧与近似投影 $Z$ 配对，另一侧用对角权矩阵 $B$。具体地，在辅助分量上使用 Hecke 分支的可逆整矩阵及其逆，它们在乘积中抵销，所以所构造的 $\beta,M$ 满足 $\beta M\equiv aI\bmod\varpi^c$，从而也模 $a\varpi$ 成立。这里用到原始因子满足超额条件，且大小条件 $\theta\ge6c+2$ 保证 $\theta-(4c+2)\ge2c$，可在近似投影中充当测试向量。 [Lean 源码 · 利用投影的配对恒等式验证模 $a\varpi$ 的条件](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=241#L236)

若 $Qu-Mv=a\varpi F$，等式左侧两项都满足模 $\varpi^c$ 的阈值 $\theta$ 条件，分别由原始因子与投影的像性质给出。因为 $a\varpi=\varpi^{c-1}$，逐坐标消去该幂后得高超额系数落在极大理想。这验证了配对指数引理。它给出指数 $a^{D_0}p^{m\ell_0}$，其中 $D_0+\ell_0$ 被剩余域上的超额空间维数控制。评价分支数带来 parahoric 指数这一因子，乘以单分支的维数后，旗标与交错锥的估计使它至多为 $(1+\kappa)D_0$，所以 $\ell_0\le\kappa D_0$。 [引用引理 · 旗标指数乘超额空间维数](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l173-twistingdataindex_mul_finrank_excesscond_le) · [Lean 源码 · 验证整除后的剩余条件并应用配对引理](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=246#L236)

把 $d$ 和 $(d')^{\mathsf T}$ 两次行列式代价与配对代价合并。两次 $\varpi$ 指数相加后，利用 $\varpi^2=p$ 至多付出 $p^{D_{\rm deep}}$，故总 $p$ 指数至多

$$
D_{\rm deep}+A_0D_0+m\ell_0
\le (z+\kappa m+y)D_0,
$$

其中用了 $A_0+1=c/2\le y$。将分解矩阵乘回去，两个深度缩放合成为 $p^{\mathrm{depth}}$，用 $B$ 的转置关系把剩余对角因子移到输入，所得像包含于 Hecke 算子在整坐标上的像。最后沿 $f$ 推前指数见证。由 $Yf=fA$ 且 $A$ 的矩阵元为整，$Y$ 保持 $\operatorname{im}f$。将所证指数应用到 $Y(\operatorname{im}f)+p^m\operatorname{im}f$，得到命题的算子类型界。 [Lean 源码 · 合并行列式、还原 Hecke 矩阵并沿 $f$ 推前](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=261#L247)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=261#L217)
