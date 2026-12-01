# 粘合格与比较形式的分块 theta 公式

本节先记录定量的局部 Taylor 系数下界，再构造比较形式使用的粘合点。粘合条件使一个整体 theta 核可以写成两个分块核的乘积和。[比较形式与良型提升的伴随](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l81-inner_adjoint_comparisonform)

### L33 Data.depth_indicator_jet

设每位的次数 $m_\sigma$ 在名义权 $w_\sigma$ 与 $w_\sigma+x^{42}$ 之间。记 $F(p)=\mathrm{forcedPart}(p)$，$D_\sigma=\mathrm{depthLossInt}(m_\sigma)$。要找一个与 $p$ 及其嵌入无关的非零数 $t$，使对每个这样的选择，都有模 $(\bar\pi_G)$ 的一个点 datum 和总次数向量为 $(m_\sigma)_\sigma$ 的 Taylor 系数 $a$ 满足

$$
\left|\iota_p\!\left(\frac{\kappa_0^{12}}{t}
\prod_\sigma m_\sigma!\,a\right)\right|_p\ \ge\ p^{-F(p)}.
$$

同时任一共轭的 $|t|$ 不超过 $\exp(fmb/k)$。固定标准 Hom 空间中归一化真空的一个非零有限值 $t_0$，取 $t=g_{\rm prod}^{24f}(\prod_\sigma D_\sigma)t_0$。真空的共轭界和上升阶乘的界连同 $m_\sigma$ 的范围给出对 $t$ 的要求。[Lean 源码 · 选择独立于素数的缩放](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=48#L27)

**把次数分到十二块。** 固定 $p$ 和嵌入。选 Hermitian 紧框架，将 CM 曲线的 theta 级数代入框架的线性变量，再取幂积，记为 $\Theta$。对指数 $\alpha$，以平移后的 $\wp'$ 级数构成单项式乘 $\Theta$，选使第 $\alpha$ 系数范数最大的单项式，记范数为 $N(\alpha)$。于是由这些级数生成的整级数 $H$ 满足 $H\Theta$ 的各系数都由单份 $N$ 控制。为处理 $\Theta^{-1}$，在 $p$ 进整数中取四个平方和为 $-2$ 的数，存在性由四平方和定理、自然数的稠密性及紧性推出。按这四个数缩放变量。加法公式表明，四个缩放后的 $\Theta$ 的乘积等于 $\Theta^{-2}$ 乘一个属于上述整级数环的单位。再乘 $\Theta$ 并吸收单位的逆，得到 $\Theta^{-1}$ 的五份系数界。将其与 $H\Theta$ 相乘，得到 $H$ 的六份系数界。 [单项式取到最大系数范数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l37-exists_monomial_max_norm_coeff) · [指数代入的有限和公式](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l42-expsubst_sum) · [Lean 源码 · 紧框架、最大系数与逆级数](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=77#L49)

Katz 导数界提供整级数中一个系数的范数下界。若 $p$ 分裂，$F(p)=0$，Katz 下界和零次数的一份可用指数 $(m_\sigma)_\sigma$ 直接给十二份拆分。若 $p$ 不分裂，Frobenius 配对把部分次数成对分配，在六份中给出局部改进项。剩余次数用另一组六份处理。一种配对估计使用紧框架重建生成元的最低单项式，另一种使用 Katz 下界；后一种将阶乘估值以 $n/(p-1)$ 及其显式误差比较。两种选择都使改进项及 $D_\sigma$ 吸收估值损失。精确地，存在十二个指数 $\alpha_b$，逐位和为 $m_\sigma$，且

$$
\prod_{b=1}^{12} N(\alpha_b)
\ \ge\ p^{-F(p)-\sum_\sigma v_p(D_\sigma)+\sum_\sigma v_p(m_\sigma!)} .
$$

[Katz 可达到的导数界](/proof/notes?file=src%2FNew%2FCurve%2FKatzDivisibility.lean#l15-cmlatticekatz_divisibility_limit) · [Frobenius 配对的估值预算](/proof/notes?file=src%2FNew%2FCurve%2FDepthPairs.lean#l29-datadepthlossint "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 分裂与不分裂情形的估值合并](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=115#L78)

**从框架系数取到单点 datum。** 用上面的单项式幂和紧框架构造有限 theta 数据，其十二个变量块的 Taylor 级数正是各选出的级数乘积。块变量互不重叠，故联合指数的系数是十二个局部系数之积。有限真空展开把它写成有限个平移真空的线性组合，再把每个平移展开为模 $(\bar\pi_G)$ 的点评价 datum。平移展开的角色因子是单位；真空归一化与框架展开的分母由 $t_0$ 和 $g_{\rm prod}^{24f}$ 计入。由非阿基米德三角不等式，有限和中至少一个点评价系数保留这个范数下界。乘 $\prod m_\sigma!$、除以 $t$，上述 $D_\sigma$ 与阶乘的指数抵消，得到所需的 $p^{-F(p)}$。[紧框架给出的有限数据](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l89-parametersexists_finitepart_of_istightframe) · [平移真空分解成点数据](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l153-exists_heis_vacelem_eq_sum_moddatum) · [Lean 源码 · 取一项并比较分块系数](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=143#L116)

[Lean 源码](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=143#L33)

### L147 DividedLattice

粘合所用的点 $\gamma$ 在有限端支撑于基本位点及其共轭；若 $\varpi$ 为基本模数 $M$ 的生成元，则 $\varpi\gamma^{-1}$ 逐项整。[Lean 源码 · 数据结构](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=151#L145)

### L159 DividedLattice.reducedInverse

将整矩阵 $\varpi\gamma^{-1}$ 逐项模 $M^2$ 约化，得 $G_L$。[Lean 源码 · 约化定义](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=160#L157)

### L164 DividedLattice.weilScalar

取 $\gamma$ 在基本位点的行列式，其余分量置一，记此 idèle 为 $\delta$。令 $r$ 为 $W$ 的秩。局部 Weil 因子为 $\mathrm{spaceChar}(a,r)(\delta)/\sqrt{|\delta|_{\mathbb A}}^r$。[Lean 源码 · 标量定义](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=165#L162)

### L172 DividedLattice.reduceAt_conj_eq_one

设紧群元素 $j$ 模 $M^2$ 为单位。由 $j^{-1}=j^*$，$j-1$ 也在共轭位点具有相应二阶整性。利用 $M$ 和 $\bar M$ 支撑不交，将 $\gamma^{-1}(j-1)\gamma$ 写成三个矩阵的乘积，其中 $\gamma^{-1}$ 的分母至多 $\varpi$，$\gamma$ 的分母至多 $\bar\varpi$。消去分母后，结果仍被 $\varpi$ 整除。于是 $\gamma^{-1}j\gamma$ 整，且在每个基本位点约化为单位。[Lean 源码 · 用互不相交的模数处理共轭](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=191#L169)

### L194 DividedLattice.exists_reducedInverse_eq

设整矩阵 $C,G$ 满足 $CG=\varpi I$。在 $M$ 的支撑上以 $C$ 作可逆矩阵 $c$，其余处取单位。其逆在 $M$ 上是 $\varpi^{-1}G$。因 $c$ 和其共轭转置支撑不交，两者交换。取 $\gamma=(c^*)^{-1}c$，它酉，并仍在 $M$ 上等于 $C$。在共轭支撑，$\gamma^{-1}$ 的局部矩阵整，所以 $\varpi\gamma^{-1}$ 处处整。在 $M$ 支撑该矩阵等于 $G$，因此模 $M^2$ 的约化就是 $G$ 的约化。[Lean 源码 · 局部截断、酉性与所需逆矩阵](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=208#L193)

### L212 DividedSplitting.stackOverGenScalar

把矩阵 $s$ 放在 $\bar\varpi I_N$ 上方，得到大块的行固定矩阵 $S_0$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=213#L210)

### L219 rowFixingLevel_le_levelOf

若一个层元素固定 L212 的矩阵，则固定其下方 $\bar\varpi I_N$。等式 $\bar\varpi A=\bar\varpi I_N$ 模 $M^2$ 意味着 $A$ 在每个基本位点模 $M$ 为单位。故行固定层含于该层的主约化核。[消去一层模数](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l258-dividedsplittinggenresidue_smul_eq_iff) · [Lean 源码 · 取下方块](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=222#L215)

### L226 DividedSplitting.congruenceGroup

在模 $M^2$ 的 $\mathrm{GL}_r$ 中，取标量矩阵 $\bar\varpi I_r$ 的左乘稳定子。其元素恰在模 $M$ 时为单位。[Lean 源码 · 稳定子定义](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=227#L224)

### L230 DividedSplitting.reduceAt_liftMod_congruenceGroup

余数提升模 $M^2$ 读出原元素。由 L226 的稳定条件，进一步逐位模 $M$ 约化为单位，所以整提升在所有基本位点的剩余矩阵都是单位。[Lean 源码 · 比较两次约化](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=232#L229)

### L236 DividedSplitting.IsGlued

粘合数据包含两个条件。第一，整体方程 $G_L X=\bar\varpi\,\operatorname{inc}(O.\mathrm{incl})$ 的指示函数，等于对 L226 的群元素 $Y$ 求和后对 $XY$ 的两条块条件的指示函数。小块为标准包含，大块乘 $S_0$ 后与固定列相同。第二，存在可逆 $K$，使大块逆列乘 $\bar\varpi K$ 后，在所选划分列之外全为零。[Lean 源码 · 两个粘合条件](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=242#L234)

### L246 DividedSplitting.productForm

将正、负向量作 Cartan 乘积，在分块点 $(h_1\oplus h_2)\gamma$ 上形成点形式。基本位点用标准包含列，扭转位点用大块的固定行。[Lean 源码 · Cartan 乘积与点形式的复合](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=248#L244)

### L251 DividedSplitting.exists_congruenceGroup_inv_eq_one_sub

若 $\bar\varpi Y=0$ 模 $M^2$，则 $Y$ 的每个系数模 $M$ 为零，故 $Y^2=0$ 模 $M^2$。因此 $1-Y$ 可逆，逆是 $1+Y$。两者均模 $M$ 为单位。取 $A=(1-Y)^{-1}$ 即得 $A^{-1}=1-Y$，且 $A$ 在 L226 的群中。[Lean 源码 · 由一次消去推出平方为零](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=256#L250)

### L259 DividedSplitting.exists_isGlued

**构造逆矩阵。** 将 $s$ 提升到整阿代尔矩阵 $\tilde s$，取 $T=[\tilde s;\varpi I_N]$ 的 Hermite 分解 $T=U_{\mathrm{last}}D$，并且 $D=(U^{-1}T)_{\mathrm{last}}$。下方块给 $U_{22}D=\varpi I_N$。令 $E$、$Z$ 为大块固定指标和小块指定指标的包含矩阵，定义

$$
G=\begin{pmatrix}D&-DEZ^{\mathsf T}\\0&\Lambda\end{pmatrix},
\qquad
C=\begin{pmatrix}U_{22}&EZ^{\mathsf T}\\0&\Lambda'\end{pmatrix}.
$$

对角矩阵 $\Lambda$ 在 $Z$ 的指标上取 $\varpi$，其余取 $1$，$\Lambda'$ 则取相反选择。于是 $CG=\varpi I$，其中非对角项由 $-\varpi EZ^{\mathsf T}+EZ^{\mathsf T}\Lambda=0$ 消去。用 L194 构造 $L$，其约化逆为 $\bar G$。 [整矩阵的 Hermite 分解](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l58-isvaluationpairhermite) · [实现指定的约化逆矩阵](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l194-dividedlatticeexists_reducedinverse_eq) · [Lean 源码 · Hermite 分解与构造两个块矩阵](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=272#L258)

**验证指示函数和消列。** 整体方程的下块给出小块的指定方阵模 $M$ 是单位矩阵，其余行模 $M^2$ 为零。这个方阵可逆，其逆是 L226 的群中唯一使小块右乘后等于 $Z$ 的 $Y$。因为 $\bar\varpi Y=\bar\varpi I$，整体方程在右乘 $Y$ 后保持。此时上块方程成为 $\bar D((XY)_N-E)=0$。Hermite 分解及 $U$ 的可逆性使它等价于 $S_0((XY)_N-E)=0$。反之，若两条块条件成立，代回 $\bar G$ 得 $(\bar G X)Y=\bar\varpi\operatorname{inc}(O.\mathrm{incl})$。右乘 $Y^{-1}$ 时右端不变，因为 $Y^{-1}$ 也模 $M$ 同余于单位。这样得到原整体方程，并证明群求和恰计它一次。最后取可逆 $K$，使 $sK$ 在所选列之外为零。由 $\bar\varpi^2=0$，$\bar\varpi\,\bar T K$ 在这些列上为零。左乘 $U^{-1}$ 再取末尾行，便有 $\bar\varpi\,\bar D K$ 的相同消列性质，给出第二个粘合条件。 [模平方下的同余群](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l226-dividedsplittingcongruencegroup) · [可逆换基消去非指定列](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l85-isvaluationpairexists_mul_clear_cols) · [Lean 源码 · 唯一的群元素、指示函数及清列](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=294#L273)

[Lean 源码](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=294#L259)

### L308 DividedSplitting.theta_pointForm

用点形式的核求值公式，将有限点 $h\gamma$ 中的 $\gamma$ 移入有限核数据。局部 Weil 作用给出 L164 的标量，并在基本位点将 $S$ 替换为 $\gamma^{-1}S$。乘模数生成元后，原来模 $M$ 的标准包含条件等价于模 $M^2$ 的 $G_L(S\bmod M^2)=\bar\varpi\operatorname{inc}(O.\mathrm{incl})$。在共轭支撑，用 $\gamma$ 的酉性与分母条件验证整性。在扭转位点 $\gamma$ 是单位矩阵，原行列式角色数据保留。下降因此等于修改后的核乘 Weil 标量再取共轭。 [乘生成元比较模数与模数平方](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l258-dividedsplittinggenresidue_smul_eq_iff) · [点形式的核求值](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l194-theta_pointform) · [Lean 源码 · 有限 Weil 变换和约化检查](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=336#L303)

### L343 DividedSplitting.theta_productForm

假设 $L$ 对 $s$ 粘合且目标角色分解为 $bb'=O.b$。把粘合指示函数代入 L308，展开成对 $Y$ 的有限和。数据中右乘 $Y$ 对应源侧自变量 $g$ 的有限平移 $g\tilde Y$。因 $\tilde Y$ 模各基本位点为单位且在扭转位点平凡，新增的行列式角色为一。每项的有限数据分成大块列数据和小块标准包含的指示函数的乘积。Cartan 乘积的调和多项式也分成两个块的 Fock 多项式。将目标端的核按直和分解，得到

$$
O.\theta(\mathrm{productForm}(y,\eta))(g)
=\overline{\beta_L\sum_Y
\theta_{\rm big}(\bar y)(g\tilde Y,h)\,
\theta_{\rm small}(\bar\eta)(g\tilde Y,h')}.
$$

[Lean 源码 · 指示函数、层平移与调和多项式分解](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=366#L338)

### L372 DividedSplitting.theta_stdClassSum_productForm

将 L343 逐项用于大块中的行固定层类和，令正向量取 $\overline{c\,y(h)}$。因下降线性，先交换有限群求和与类和。小块核与大块代表 $h$ 无关，可移出该类和。大块剩下的就是以 $y(h)$ 作多项式坐标的 $\mathrm{cosetKernelSum}$；取共轭后提出 $\overline{\beta_L c}$。由此得到共同有限平移下两块核的乘积公式。[类和核的定义](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l218-cosetkernelsum) · [Lean 源码 · 交换有限和并提出标量](/?file=src%2FNew%2FRows%2FGluedFormTheta.lean&view=source&end=378#L368)
