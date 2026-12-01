# 末层限制、Bessel 坐标与形式度的估计

记 $X=\log x$。行侧的能量估计用到两个量。Bessel 坐标数控制有限列指标的个数，Bessel 形式度则由无穷位点的 Weyl 公式给出。末层还需要把这些无穷表示上的配对写成对正定列形式的限制。 [坐标数、形式度及能量的关系](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l263-fillingbesselkernel "从这组定义或引理的第一条中文小节开始")

将坐标数与形式度的估计代入类数公式后，可得到两个能量的比较、带宽上界和共体积所需的开胞常数界。 [数学证明 · 实位填充的全部数量条件](/proof/notes?file=src%2FNew%2FFilling%2FFillingAdmissible.lean#l40-填充数据满足-isadmissible)

列空间之所以能用类和 Bessel 坐标索引，是因为列型的 Weyl 坐标在每个无穷位都有与 Bessel 函数相容的换基。 [数学证明 · Weyl 到 Bessel 的坐标同构](/proof/notes?file=src%2FNew%2FFilling%2FColumnCoords.lean#l38-weylbesselequiv)

末层的配对用到分支周期公式，它把无穷位的矩阵系数积分化为分支映射。 [分支周期的紧群平均](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l151-integral_algformcoeff_blockemb)

## 末层的内积

### L18 Data.exists_last_stage_map

在末层，$Y_m$ 是标准空间，无穷参数恰与 $(\mathrm{columnsY},e_m)$ 的权相合，故有从该型自守形式到相应代数形式的线性同构。令 $R$ 为先将 $X_m$ 上的代数形式限制到 $Y_m$，再应用该同构的逆。若限制侧的提升等于 $R$ 作用于正定链的组合，转为代数形式便得到 $\iota_\vartheta=B_\vartheta^\Psi$。 [数学证明 · 末端代数限制映射](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l93-datarestricttoy) · [引用引理 · 固定无穷型的形式与代数形式同构](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l64-spaceisform_ofalgform "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 以代数形式同构定义 $R$](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=24#L18)

固定取末层矩阵系数的线性泛函 $t$。对这样的被积函数 $F$，分支周期引理把 $F\bar x$ 的 Bessel 积分写成常数 $C_0$ 乘正定有限陪集和。该和将测试形式 $x$ 对应的 Gram 泛函，与 $\mathrm{br}$ 作用在 $\psi$ 的块限制上的结果配对。末层分级的 Bessel 群就是次数零的标准群，因而对应点正是 $\operatorname{diag}(g,1)$，可直接使用分支周期公式。 [引用引理 · 分支的矩阵系数周期化为有限陪集和](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l151-integral_algformcoeff_blockemb) · [Lean 源码 · 识别末层 Bessel 群的嵌入和配对](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=34#L25)

另一方面，计算 $\langle x,R\psi\rangle$ 时也得到同一个陪集和。代数形式的积分归一化贡献了 Weyl 指标数 $d_W$ 的倒数，而 $\mathrm{restrictToY}$ 贡献固定非零缩放 $s_\pi$。所以原 Bessel 积分等于 $(C_0 d_W/s_\pi)\langle x,R\psi\rangle$。括号中的常数取决于 $t$ 和固定数据，可同时用于所有测试形式 $x$。 [引用引理 · 代数形式的配对及维数归一化](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l49-spacestar_ofalgform "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 比较两个陪集积分并吸收入常数](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=30#L25)

[Lean 源码](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=34#L18)

## 坐标数与形式度

### L42 Data.card_besselCoord_mul_factorial_le

对每个无穷位 $v$，Bessel 系统的坐标可经可逆矩阵与该处的 Weyl 指标对应。$X_0$ 的秩为 $k$，所以只用 $1\le h<k$ 的列数。在这个范围内，只有高度一可能非零，列数 $u=\kappa_v(1)$ 至多为 $a$。因此此处的坐标数就是对称幂 $\operatorname{Sym}^u(\mathbb C^k)$ 的维数

$$
\binom{u+k-1}{k-1}\le(k+a)^k .
$$

此外 $(k-1)!\le k^k$。由 $a\le2xb$、$k\le xb$ 和 $k\le e^{5X+3}$，有 $k(k+a)\le 3e^{6X+3}b\le b^{5/4}$，最后一步用 $B=\log b\ge10^{12}X$。所以把每处坐标数乘 $(k-1)!$，所得至多 $b^{5k/4}$。对全部 $f$ 个无穷位点取积，得到

$$
|\mathrm{BesselCoord}|(k-1)!^f\le (b^{5k/4})^f .
$$

[Bessel 坐标与 Weyl 指标间的可逆矩阵](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l21-fillingisbessel) · [Lean 源码 · 对称幂的二项式计数和乘积上界](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=50#L42)

### L52 Data.rowParameter_sub_mem

写 $\varsigma_i$ 为第 $i$ 个行参数。它是严格递减的整数列，故 $i<l$ 时 $\varsigma_i-\varsigma_l\ge1$。若 $l<k-1$，则两项均在首段 $\varsigma_i=k/2-1-i$，其中 $k$ 为偶数。差为 $l-i\le k-2\le w_0(v)$，且自然数指标 $l+2-k$ 截断为 $0$。若 $l\ge k-1$，有 $\varsigma_l=h_2-w_{l+2-k}(v)$，而所有 $\varsigma_i\le h_2$，故 $\varsigma_i-\varsigma_l\le w_{l+2-k}(v)$。这给出所需区间。 [行参数的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l126-datarowparameter) · [严格递减](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l46-datavarsigma_strictanti "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 分段估计参数之差](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=54#L52)

[Lean 源码](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=56#L52)

### L61 Data.log_filling_besselDegree_mem_Icc

在每个 $v$，行的 Harish-Chandra 参数为加倍后的 $2\varsigma_i$。按指标将其排成递减序列后，Weyl 公式的分子是 $\prod_{0\le i<l<r}(\varsigma_i-\varsigma_l)$，分母为 $\prod_{0\le l<r}l!$。对 $l<k-1$，差是 $l-i$，其乘积正好抵消相应的 $l!$。记 $\deg_B$ 为各 $v$ 的形式度之积，故

$$
\log\deg_B+f\sum_{l=k-1}^{r-1}\log(l!)
=\sum_v\sum_{l=k-1}^{r-1}\sum_{i=0}^{l-1}\log(\varsigma_i(v)-\varsigma_l(v)).
$$

[每个 Bessel 系统的形式度采用 Weyl 公式](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l21-fillingisbessel) · [Lean 源码 · 排序后用首段差的乘积消去阶乘](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=78#L72)

为得下界，对每个 $l\ge k-1$ 取 $j=l+2-k\ge1$，只保留 $0\le i<k-1$ 的项。此时

$$
\varsigma_i-\varsigma_l
=\varsigma_i+(w_0(v)-h_2)+jh
\ge w_0(v)-h_2
\ge w(v),
$$

这里 $w$ 是名义权。由权的定义 $w_j(v)=w_0(v)+jh$，其中 $h=2h_2$。首段最小值为 $1-k/2$，加上 $h$ 仍非负，故上式中的第一道不等式成立。其余项的对数也非负，因为参数差至少为 $1$。$l$ 共有 $m$ 个，故总下界为 $\sum_v m(k-1)\log w(v)$。 [数学证明 · 名义权的取整下界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l29-datanominalweight_le_w_sub) · [Lean 源码 · 只取首段的 $k-1$ 个指标得到下界](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=71#L64)

为得上界，因为 $j=l+2-k\le m$，上一条和权的对数误差给出

$$
\log(\varsigma_i-\varsigma_l)\le\log w_j(v)\le\log w(v)+x^{-1}.
$$

每个 $l$ 至多有 $r$ 个 $i$，故总上界为 $\sum_v mr(\log w(v)+x^{-1})$。 [数学证明 · 取整权的对数误差](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l51-datalog_w_le) · [Lean 源码 · 对全部指标使用同一个对数上界](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=71#L69)

[Lean 源码](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=78#L61)
