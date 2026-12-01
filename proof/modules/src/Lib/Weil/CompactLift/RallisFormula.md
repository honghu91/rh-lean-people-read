# 从代数形式的 theta 提升到 Rallis 内积公式

一般的倍增公式先将 theta 核乘积展开为拉格朗日零项，再把保留下来的图项改写成源群上的积分。 [数学证明 · Rallis 倍增法](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l150-inner_product_formula)

定号情形所使用的代数提升，由 Schur jet 构造的矩阵核给出。 [Schur 矩阵核的有理等变性](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l133-thetakernel)

## 定号群的参数与提升

### L39 IsHCParam.paramsCorrespond_iff

固定一个无穷位。设源秩为 $n$、目标秩为 $m>n$。将 Harish–Chandra 参数按递减次序编号 $p=0,1,\ldots$。适配权条件给出 $e_c=e_b+\kappa(n)$，且 $\kappa(h)=0$ 对 $n<h<m$ 成立。源参数为

$$
l_p=2\left(e_c+\sum_{p<h<n}\kappa(h)\right)+n-1-2p .
$$

在匹配定义中，目标行参数和取负后的源列参数分别中心化为

$$
\xi_r=l'_r-2e_a+n,\qquad
\xi'_c=-l_c+2e_b-m .
$$

对于 $p<n$，若 $l'_p$ 是权 $(\kappa,e_a)$ 的参数，其 $\xi_p$ 等于 $-\xi'_p$，因为 $\sum_{p<h<m}\kappa(h)=\kappa(n)+\sum_{p<h<n}\kappa(h)$。这个公共值至少为 $m-n+1$，满足匹配的严格不等式。对于 $n\le p<m$，中心参数是 $m+n-1-2p$，其绝对值小于 $m-n$。参数的奇偶性和单射性由 Harish–Chandra 形式给出，定号情形没有异号间隙条件。因此这组目标参数满足匹配。 [适配权与中心参数的定义](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l20-isliftweight) · [匹配的前提](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l124-ismatch)

反过来，因 $n-m<0$，每个源列都必须匹配。由中心参数互异，恰确定了 $n$ 个目标行，且取值就是上面的前 $n$ 项。余下 $m-n$ 个目标中心参数的绝对值小于 $m-n$，并且互异、具有共同的奇偶性 $m+n-1\bmod 2$。满足这两个条件的整数恰为 $m-n-1,m-n-3,\ldots,-(m-n-1)$。所以剩余行必为上面的尾项。由此整组目标参数正是权 $(\kappa,e_a)$ 的 Harish–Chandra 参数。逐无穷位应用即得充要条件。 [Lean 源码 · 匹配项与尾项的双向检查](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=51#L36)

### L58 exists_lift_ofAlgForm_eq_smul

设两定号空间的权与参数满足适配条件，jet 尺度为 $c\ne0$。在每个无穷位，相应最高权上的联合调和多项式唯一到标量。阶梯型最高权向量判据构造了一个这样的多项式。把它与两个最高权向量的 Schur 矩阵系数分别代入任意阵列，按子式行列式展开，可将两者识别到同一个固定标量 $\beta_0$。 [阶梯型联合调和最高向量](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest) · [Lean 源码 · 用唯一性和 Schur 矩阵系数识别调和多项式](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=76#L64)

将提升积分写成源层 $K$ 的类积分。先用有限 datum 的开稳定子与核的自守性，保证被积函数满足这个换算的前提。再把上面的 Schur 矩阵系数取值代入，有限部分就是代数形式提升中使用的 jet 矩阵。令 $d$ 为权在目标秩上的格子数，则尺度 $c$ 给出分母 $c^d$。源权空间的矩阵系数积分给出分母 $\dim(\mathrm{WeylIndex})$，类积分换算给出分母 $[K_0:K]$。整理后原提升等于代数提升对应形式乘 $\beta/[K_0:K]$，其中 $\beta=\beta_0/(c^d\dim(\mathrm{WeylIndex}))$ 与有限 datum 和层无关。 [Lean 源码 · 将提升积分换成类积分并核对尺度](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=87#L77)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=87#L58)

### L94 isThetaLift_thetaKernel

对任意所给的权系数泛函，最高权向量的循环性说明它可写成若干最高权系数泛函的平移之线性组合。故只需处理每个平移的项。对该项，先用联合调和多项式给出的箭头，将显式 theta 提升写成目标形式的实卷积；再用上一条将这个显式 theta 提升识别为代数形式提升。实卷积的取值是对实群表示作用的积分，所以对每个平移得到一个取系数的线性泛函。把有限多个泛函相加，就得到 `IsThetaLift` 所要求的泛函。有限和可移入积分，因为定号实群紧，且自守空间中的相关 theta 被积函数可积。 [Lean 源码 · 最高权系数张成、实卷积与有限求和](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=118#L89)

## 周期的换序

### L124 Space.height_reindex

重编号给出坐标格的双射，在每个无穷嵌入处只置换坐标。置换保持二范数，故原格和重编号格的第一极小值相同。高度按这个极小值定义，也相同。 [Lean 源码 · 重编号保持格与二范数](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=127#L124)

### L129 Space.integrable_moderate_mul_forms

第一形式 $f$ 快速衰减，而权函数 $M$ 增长适中。所以 $Mf$ 在相应自守商上可积。第二形式 $y$ 有界可测，将它与连续群映射及右平移复合后仍有界可测。可积的 $Mf$ 乘这个有界因子仍可积，得到所陈述的周期 integrand 的可积性。 [Lean 源码 · 快速衰减、适中权及有界复合](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=132#L129)

### L136 Space.periodPairing

定义

$$
B_r(f,y)=\int_{[U(S)]}M(g)f(g)y(j(g)(r,1))\,dg .
$$

上一条保证所出现的 integrand 可积。固定任一输入，另一个输入的和及标量乘法可逐点展开，再用积分的线性性移到积分外。因此 $B_r$ 在两个变量上均线性，定义中的双线性字段成立。 [Lean 源码 · 两个变量的积分线性](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=140#L134)

### L148 seesaw_periods

设两组 theta 核对一个张成集的多项式匹配，即两个群映射代入各自核后，乘其权函数所得的函数相同。假设在提升一侧，对每个实平移，把周期按给定的有限权重组合所得的向量都属于 $\mathbb C c$。要证下降一侧所求的周期组合同样属于这条线。

先对一个匹配多项式验证。展开下降的周期组合，将其写成两个自守商上的双重积分。快速衰减与适中权保证可积，故可交换积分次序。使用核匹配等式，将 integrand 换成提升侧的核。对于匹配的提升多项式，用适配箭头的实卷积公式，将积分改成对实变量 $r$ 的积分，每个 $r$ 处的内容正是已知的提升周期组合。若该组合是 $\beta(r)c$，实卷积核为 $\alpha(r)$，则整个结果是 $(\int\alpha(r)\beta(r)\,dr)c$。当 $c=0$ 时逐项为零。当 $c\ne0$ 时可用一个非零坐标求 $\beta(r)$，相应积分的可积性由同一换序中的支配界保证。 [Lean 源码 · 两次 Fubini、匹配核及实卷积](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=182#L167)

固定有限 datum，下降周期组合关于无穷处的 Fock 向量连续线性。$\mathbb C c$ 是闭子空间，且匹配多项式张成后其像在 Fock 空间中稠密。因此结论从匹配多项式扩张到所需的全部实 datum，给出下降侧的统一比例常数。 [Lean 源码 · 连续线性周期与稠密性](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=170#L148)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=182#L148)

## Sharp datum 与单射性

### L196 IsSharp.partialIntegral_eq

设有限 datum $F$ 为 sharp，稳定群为 $J$，质量为 $c$。在 $S_0$ 之外整的有限积分域上，有限 Weil 矩阵系数等于 $\langle F,F\rangle$ 乘 $J\cap K_0$ 的指标。因该系数在单位元非零且连续，$J\cap K_0$ 含开邻域，故相对指数有限。它的测度是 $[K_0:J\cap K_0]^{-1}$。乘 $\langle F,F\rangle$ 得 $c\ne0$。 [sharp 的矩阵系数和质量条件](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l86-issharp) · [Lean 源码 · 开性、指数和质量非零](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=206#L192)

将整体矩阵系数分解为实矩阵系数与有限矩阵系数。在有限支集 $J\cap K_0$ 上，源函数 $y$ 的右 $J$ 不变性使该有限变量从 $y$ 的取值中消失。于是有限积分只留下质量 $c$，其余部分为

$$
c\int_{G_\infty}\langle v,\Omega(x)v\rangle
\langle y',R(xu)y\rangle_{\rm Pet}\,dx .
$$

这给出部分积分的分解。 [Lean 源码 · 分解 Weil 矩阵系数并用右层不变性](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=212#L207)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=212#L196)

### L221 integral_eq_zero_of_lift_eq_zero

在 $m>2n$ 的收敛范围，假设 $v\otimes F$ 提升的 $y$ 为零。将 Rallis 内积公式用于这个提升与任意 $y'$ 的辅助提升。每个这样的配对都为零。对逐渐扩大的有限位点集，选与 datum 对偶的有限测试向量，使得它在加入的位点将矩阵系数截断成指定的局部积分。于是这些截断积分逐个为零，并由绝对可积性收敛到 $S_0$ 部分积分。对后者用上一条的分解，得到质量 $c$ 乘所求实积分为零。因为 $c\ne0$，实积分为零。 [引用引理 · 局部对偶 datum](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l245-exists_dual_datum) · [Lean 源码 · 截断、取极限及消去质量](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=228#L214)

### L236 realConv_eq_zero_of_lift_eq_zero

令 $k(x)=\langle v,\Omega(x)v\rangle$，假定它在实群上可积。$y$ 有界，因此 $f=\int k(x)R(x)y\,dx$ 是有界的自守函数。对任何 $y$ 的实右平移，快速衰减仍成立。由上一条，$f$ 与每个这样的平移正交。再用 Petersson 内积对实卷积的积分公式，$\langle f,f\rangle$ 是这些零配对的积分，故为零。自守函数的内积非退化性给出 $f=0$。 [Lean 源码 · 先与各平移配对，再取卷积的自配对](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=243#L230)

### L250 rallis_inner_product_euler

设无穷 datum $v$ 是从类型 $e$ 到 $e'$ 的适配箭头，且 $m>2n$。sharp datum 的质量为 $c$，$y$ 为源空间的右 $J$ 不变形式。若 $Ly=0$，上一节给出实矩阵系数积分为零，取测试形式 $y'=y$。类型 $e$ 的 cusp 核给出 $\langle y,R(x)y\rangle_{\rm Pet}$ 随实平移的标量公式。于是该实积分等于一个固定非零实端常数乘 $\langle y,y\rangle_{\rm Pet}$。非零性来自适配箭头的实端配对条件。因此 $y=0$，即提升在规定的层空间单射。 [引用引理 · 类型固定后的实平移内积](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l176-spaceisformpetersson_real_translate) · [Lean 源码 · 从零提升推出零形式](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=260#L250)

对任意 $y'$，收敛范围的内积公式将 $\langle Ly',Ly\rangle$ 写成 Weil 矩阵系数乘源 Petersson 配对的积分。在 $S_0$ 之外按有限陪集分解被积域。sharp datum 在这些位点外是真空，故可以用该陪集积分的收敛求和公式。每项的局部积分用 `partialIntegral_eq` 给出质量 $c$，实积分用相同的类型公式挑出固定实端常数，剩下的有限平移配对及其局部系数合成 `cosetTerm`。目标自守商的体积乘实端常数为 $A$，非零且不依赖有限 datum。于是

$$
\langle Ly',Ly\rangle_{\rm Pet}
=Ac\sum_\gamma \mathrm{cosetTerm}(y',y;\gamma),
$$

而该级数的收敛性随同陪集积分的公式给出。 [引用引理 · 对陪集的积分求和](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l208-hassum_partialintegral_coset) · [Lean 源码 · 整理共同常数及逐陪集求和](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=266#L261)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=266#L250)
