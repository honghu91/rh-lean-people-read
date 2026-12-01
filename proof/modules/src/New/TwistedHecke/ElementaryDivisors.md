# Frobenius 扭转 Hecke 算子的初等因子界

## 赋值环上的分解与指数

### L34 TwistingData.card_le_finrank_translatesIn

若 $RQ$ 在所选列 $j$ 上等于单位矩阵，则 $Q$ 的相应列约化到剩余域后仍线性无关。对这些约化列的任意零线性组合左乘 $\bar R$，即读出每个系数为零。若各列在每个分量 $x$ 都满足给定的平移系数条件，换标量相容性说明其约化属于剩余域上的相应子空间。因此所选列数至多为这些子空间的乘积的维数。 [Lean 源码 · 用约化的左逆验证线性无关](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=40#L33)

### L45 TwistingData.of_pairing

设 $Q,M:O^E\to V$，$R,\beta:V\to O^E$，$RQ=1$，且 $\beta M\equiv aI\bmod aw$，其中 $w$ 为非单位。设每次有 $Qu-Mv=awF$，向量 $F$ 约化后都满足给定的平移系数条件。记满足条件的剩余域空间维数为 $D$。要证 $\operatorname{im}(\beta Q)+zO^E$ 的指数有整除见证 $a^{|E|}z^\ell$，其中 $|E|+\ell\le D$。 [Lean 源码 · 配对与指数的假设](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=49#L42)

由 $RQ=1$，$V$ 分成 $QO^E$ 和 $\ker R$。后者为有限自由模，因为它是有限自由模的直和因子且 $O$ 为局部环。在 $\ker R$ 中对 $M_0=(I-QR)M$ 作 Smith 分解。可用两侧整可逆换基，将其写为 $v_i\mapsto t_i u_i$ 的对角形式。赋值环中任意两个元素整除关系可比较，故可以逐次取整除全部剩余条目的主元，消去相应的行、列。取 $\ell$ 为非零且 $t_i\mid aw$ 的指标数。对这样的 $i$，将 $Q(RMv_i)-Mv_i=-t_i u_i$ 乘 $aw/t_i$，可知 $u_i$ 的约化满足给定条件。$Q$ 的每个基列也满足，因为可在假设中取 $u=aw e_i,\ v=0$。这些列和所选的 $u_i$ 属于同一分解基，故其约化线性无关，得到 $|E|+\ell\le D$。 [Lean 源码 · 对补空间的矩阵作 Smith 分解并选列](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=63#L50)

把 $M_0$ 中其余的对角项记为 $M_0^{\rm div}$，它们都可被 $aw$ 整除。令 $B=\beta(M-M_0^{\rm div})$，则 $B=a(I+wC)$。由于 $w$ 非单位，$I+wC$ 约化为单位阵，行列式为单位。再将 $B$ 的输入基中那 $\ell$ 个所选方向乘 $z$。这样 $B$ 像中来自所选 $t_i u_i$ 的部分落在 $zO^E$，其余部分来自 $\beta Q$。这个整方阵的像在所求子模中，行列式整除 $a^{|E|}z^\ell$。行列式指数引理遂给出结论。 [引用引理 · 方阵的行列式转为重组指数](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l68-indexdvdof_det_dvd) · [Lean 源码 · 单位行列式及所选方向的缩放](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=69#L54)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=69#L45)

### L77 TwistingData.exists_depth_factorization

设 $O$ 是特征零赋值整环，$a<r$，$\mathcal P$ 是分块点 $r$ 对应的 parahoric，且 $e\mapsto(s(e),g_e^{-1}\mathcal P)$ 满射。令 $D=\operatorname{diag}(\varpi^{\mathrm{depth}})$，则 $J$ 的第 $e$ 个分量把 $\phi$ 送到 $D\rho(g_e)\phi(s(e))$。若 $J\phi$ 的每项均被 $b$ 整除，任取 $x,g$，可由满射性取 $e$ 使 $s(e)=x$ 且 $g=tg_e$，其中 $t\in\mathcal P$。在各字母上，若输出浅而输入深，对应的扭转矩阵元被 $p=\varpi^2$ 整除。在其余三种深浅组合中，输出的深度因子已被输入的深度因子整除。因此可将 $D\rho(t)$ 写成整矩阵乘 $D$，逐字母取对称幂并取张量即得。于是 $D\rho(g)\phi(x)$ 也逐项被 $b$ 整除。 [引用引理 · parahoric 元的块整除](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l119-twistingdatap_dvd_lettermatrix_of_mem_parahoric) · [Lean 源码 · 从陪集代表传到全部平移](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=96#L73)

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

取权 $\omega=\mathbf1_{\rm deep}-\operatorname{excessWeight}_i/2$。对每个指数，在所有平移系数共同可除的幂中取最大阶，截断在 $\max(0,\lceil x_0-\omega\cdot\alpha\rceil)$。若截断阶加权的全局最小值低于 $x_0$，该指数处必未达到截断，且有一个平移系数恰达这一整除阶。跨块根 $a<r$ 的两根变量，深指标差为 $1$，而超额权在 $[-1/5,1]$，故两者的 $\omega$ 权差在 $[2/5,8/5]$。对该最小项应用根引理，得到其超额非正。因此其整除阶加 $\omega$ 权至少等于整除阶加深度的下界 $x_0$，矛盾。 [超额权的取值范围](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l150-twistingdataexcessweight_mem_icc) · [引用引理 · 从最小项推出超额不等式](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l88-twistingdataroot_lemma) · [Lean 源码 · 选截断最小项和验证根引理的权](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=134#L112)

两块的 Levi 保持每个字母的深、浅块，所以其表示与深度对角缩放交换。若某坐标的超额超过 $h\ge2c$，上式说明该坐标的深度加权取值可被 $\varpi^{x_0+c}$ 整除。消去 $\varpi^{x_0}$ 后，$Qu$ 的该坐标就被 $\varpi^c$ 整除。这对每个 Levi 平移成立，给出要求的超额条件。 [Lean 源码 · 消去共同幂并验证 Levi 与缩放交换](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=137#L112)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=137#L77)

### L142 exists_tensor_dual

多字母多项式的每个单项式可唯一写成各字母单项式的乘积。对各字母的线性泛函 $\lambda_s$，把这种乘积送到各单项式的取值乘积，再按单项式基线性延拓。所构造的泛函对每个 $\lambda_s$ 分别线性，故给出所需的多线性映射。将各字母的任意多项式逐项展开，就得到对其乘积的取值公式。 [Lean 源码 · 用张量对偶与字母代入构造并求值](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=146#L139)

## 平均得到近似投影

### L153 TwistingData.exists_projector

设 $2\ell=L$，$Lnk(\ell+2)+n+k<P_0^\ell$，且 $p$ 为非单位。令 $A_0=(k+k^2)o_0L^2$。对每个字母使用权对角形，将其权重跨字母相乘，得到对角矩阵 $B=\operatorname{diag}(b_\beta)$，满足 $B\rho(g^{\mathsf T})=\rho(g)^{\mathsf T}B$。又由各多项式组合数的整除关系，可取另一个对角矩阵 $B'$，使 $BB'=p^{ko_0L^2}I$。 [引用引理 · 单字母权对角形](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l57-classmeanexists_invariant_diagonal_form) · [Lean 源码 · 跨字母相乘并验证转置关系](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=164#L153) · [Lean 源码 · 转置关系的逐字母验证](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=208#L207)

在分块点 $r=a'$，其中 $a'=a+1$，取一般 Frobenius 算子。对每字母的变量施加线性平均，记张量平均为 $\mathcal Z$。每字母次数至多为 $D_*=Lnk(\ell+2)P_0^\ell$。将大小条件乘 $P_0^\ell$ 并用 $2\ell=L$，得 $D_*+k<q=p^{o_0 L}$，故可取截断为 $D_*$ 的 Levi 平均。令 $\kappa_s^{\rm all}$ 允许全部行权，$\kappa_s^{\rm high}$ 只允许行权 $B_s>\theta-(2c+1)$。定义 [一般 Frobenius 算子的逐字母次数界](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l133-twistingdatadegree_le_of_coeff_froboperator)

$$
Z=\mathcal Z\bigl((\kappa_s^{\rm all}-\kappa_s^{\rm high})_s\bigr)B'.
$$

两种平均在高行权上取值相同，且各自都消去行权与列权不等的项。 [引用引理 · 整的 Levi 平均](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l80-classmeanexists_mean) · [Lean 源码 · 张量平均与所构造的矩阵](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=185#L163)

**像的超额受控。** 取任意 Levi 元 $g$。在一般矩阵中代入 $\iota_s(g^{-1})X\iota_s(g)$ 时，各字母的平均取值不变。再在每个 Frobenius 因子外用 $\iota_s(g)$ 共轭，将像上的 $\rho(g)$ 移入系数计算，右侧伴随一个作用于输入的可逆矩阵。若输出字母 $s$ 的超额 $C>\theta$，令 $i=s-\ell$。当行权 $B_i>\theta-(2c+1)$，两种平均之差消去该项。否则 $C-B_i>2c+1$，且其他各字母的行列权必须相等才有贡献，故系数被 $\varpi^c$ 整除。对各项求和，得 $ZF$ 的每个 Levi 平移都满足阈值 $\theta$ 的整除条件。 [Frobenius 算子在分块共轭下的变换](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l44-twistingdatafroboperator_map) · [引用引理 · 行权与输出超额差过大时的系数整除](/proof/notes?file=src%2FNew%2FTwistedHecke%2FFrobeniusFactors.lean#l102-twistingdatapow_dvd_coeff_conj_froboperator) · [Lean 源码 · 移动 Levi 共轭并处理两种行权](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=185#L167)

**低超额测试向量上的恒等。** 取全部 $\kappa_s^{\rm all}$ 时，平均等于在单位矩阵处求值乘 $p^{k^2o_0L^2}$。单位处的 Frobenius 算子是单位矩阵，再用 $BB'$ 得 $p^{A_0}I$。从全平均逐字母改取构造 $Z$ 的差，每一步误差在一个字母 $i$ 使用 $\kappa_i^{\rm high}$。将其写成支持在高行权上的泛函的 Levi 共轭之和。把其中一个共轭移到系数一侧时，其他字母的平均因共轭不变而保持其值。若共轭元是 $g$，则 $B$ 的转置关系将测试向量换成 $\rho((g^{-1})^{\mathsf T})y$。逆转置仍在 Levi 中，所以当 $y$ 满足阈值 $\theta-(4c+2)$ 的条件时，变换后测试向量中超额高于该阈值的坐标都被 $\varpi^c$ 整除。余下坐标在字母 $i+\ell$ 的超额与输入高行权相差严格超过 $2c+1$，其他字母保持行列权平衡，由系数界得这些项也被 $\varpi^c$ 整除。因此每次更换平均都保持模 $\varpi^c$ 的配对，得到

$$
y^{\mathsf T}BZF\equiv p^{A_0}y^{\mathsf T}F\pmod{\varpi^c}.
$$

[Lean 源码 · 计算全平均并逐字母相减](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=206#L186)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=208#L153)

## 合成 Hecke 的指数

### L217 TwistingData.hasType_twisted_hecke

设 Hecke 分支以 $e=(x,b)$ 编号，$b$ 遍历分块 parahoric 的陪集。假定 $e\mapsto(\operatorname{src}(e),(g_e^{\mathsf T})^{-1}\mathcal P)$ 单射。源、目标标签集大小相同且有限，故也是满射。令 $D_0=|X||I|$ 为输入列数，$M_n$ 为全部字母的单项式数，则 $D_0=|X||H|M_n$，其中 $H$ 是辅助坐标集。构造深度加权矩阵 $J=Qd$ 和 $J'=Q'd'$。前者用 $\operatorname{src}(e)$ 和 $g_e^{\mathsf T}$，后者用 $x$ 和代表 $b$ 的逆元。前者的陪集覆盖来自上述双射，后者来自 $b$ 遍历全部陪集。两者都用深度权 $\varpi^{\mathrm{depth}}$。$Q,Q'$ 有整左逆，且 $\det d,\det d'$ 都整除 $\varpi^{D_{\rm deep}}$，其中 $D_{\rm deep}\le(1+z)D_0$ 由各输入分量的深形式维数和得到。 [深度矩阵的分解](/proof/notes?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean#l77-twistingdataexists_depth_factorization) · [引用引理 · 所有坐标系中深形式的维数和](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l210-twistingdatasum_finrank_deepforms_le) · [Lean 源码 · 两侧的陪集覆盖与深度分解](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=235#L225)

取 $c=2A_0+2$、$\theta=y$，令 $a=p^{A_0}=\varpi^{2A_0}$。用 $Z$ 和 $Q'$ 的左逆转置构造 $M$，用 $B$ 和 $Q'$ 的转置构造 $\beta$。两侧在每个分支的辅助坐标分别乘 Hecke 分支的可逆整矩阵和其逆，所以 $\beta M$ 的辅助作用相消。由于 $\theta\ge6c+2$，有 $\theta-(4c+2)\ge2c$，故 $Q'$ 的列满足投影恒等式的测试条件。应用该恒等式，再用 $Q'$ 的左逆关系，得 $\beta M\equiv aI\bmod\varpi^c$，从而模 $a\varpi$ 也成立。 [近似投影与测试恒等式](/proof/notes?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean#l153-twistingdataexists_projector) · [Lean 源码 · 利用投影的配对恒等式验证模 $a\varpi$ 的条件](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=241#L236)

若 $Qu-Mv=a\varpi F$，则左侧两项都满足模 $\varpi^c$ 的阈值 $\theta$ 条件。第一项来自分解，第二项来自 $Z$ 的像性质，分支内辅助坐标的线性组合保留该条件。因 $a\varpi=\varpi^{c-1}$，逐个条件消去该幂后，所需超额系数均落在极大理想。这验证了配对指数引理，给出见证 $a^{D_0}p^{m\ell_0}$，其中 $D_0+\ell_0$ 至多为剩余域上满足条件的空间维数。该维数是单分支维数乘分支数与辅助坐标数。旗标与交错锥的估计将 parahoric 陪集数乘单分支维数限制在 $(1+\kappa)M_n$，故总维数至多为 $(1+\kappa)D_0$，得到 $\ell_0\le\kappa D_0$。 [配对指数引理](/proof/notes?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean#l45-twistingdataof_pairing) · [引用引理 · 旗标指数乘超额空间维数](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l173-twistingdataindex_mul_finrank_excesscond_le) · [Lean 源码 · 验证整除后的剩余条件并应用配对引理](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=246#L236)

把 $d$ 和 $(d')^{\mathsf T}$ 两次行列式代价与配对代价合并。两次 $\varpi$ 指数相加后，利用 $\varpi^2=p$ 至多付出 $p^{D_{\rm deep}}$，故总 $p$ 指数至多

$$
D_{\rm deep}+A_0D_0+m\ell_0
\le (z+\kappa m+y)D_0,
$$

这里用了 $A_0+1=c/2\le y$。乘回分解矩阵，得到 $(d')^{\mathsf T}\beta Qd$。两个深度对角因子与 $B$ 交换，相乘为 $p^{\mathrm{depth}}$；由 $B$ 的转置关系，剩余 $B$ 可移到输入侧。逐分支相加得到 $A B$，其中 $A$ 是给定 Hecke 算子，$B$ 在整输入坐标上逐分量作用。因此所得像包含于 $A$ 的像。沿 $f$ 推前指数见证。由 $Yf=fA$，$Y$ 保持 $\operatorname{im}f$，且前述见证适用于 $Y(\operatorname{im}f)+p^m\operatorname{im}f$，给出所需的算子类型界。 [指数见证在复合下相乘](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l50-indexdvdcomp) · [指数见证沿线性映射推前](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l37-indexdvdmap) · [Lean 源码 · 合并行列式、还原 Hecke 矩阵并沿 $f$ 推前](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=261#L247)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean&view=source&end=261#L217)
