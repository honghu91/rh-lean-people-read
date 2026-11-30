# 提升链的逐层展开与非零点的支撑

写 $P_k$ 为在 $Y_k$ 上经过 $k$ 次展开后留下的函数。$P_0$ 是初始列的 Poincaré Bessel 函数。由 $P_k$ 得到 $P_{k+1}$ 时，固定第 $k$ 个无穷参数 $\xi_k$ 与有限点 $y_k$，然后用相邻两空间之间的 theta 核常数项积分。这给出一个只读取先前参数的递归。 [逐层函数的定义](#l21-dataunfoldstage)

单步的赋值控制来自非零常数项所迫使的整矩阵，以及新格对向弦上的约束。 [数学证明 · 单步常数项的双侧赋值界](/proof/notes?file=src%2FNew%2FSeesaw%2FLinesStep.lean#l57-gradinghasnearlinesstep)

偶数层的归纳把两次 Bessel 展开合成一个双 theta 积分，再识别为配对提升。 [数学证明 · 两次周期与双提升的矩阵系数](/proof/notes?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean)

## 递归参数与配对提升

### L21 Data.unfoldStage

对 $0\le k\le2\varrho+2$ 定义第 $k$ 级函数。级数为零时，用初始列坐标形成有理 Bessel 子群上的 Poincaré 级数。后继级以 $\operatorname{unfoldStage}(k)$ 为原函数，使用该步的秩扭转特征标和 datum，再在 $(\xi_k,y_k)$ 上作单步展开。 [Lean 源码 · 按阶段递归定义](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=24#L18)

### L26 Data.unfoldStage_update

修改第 $l$ 个无穷参数和有限点，若 $k\le l$，则 $P_k$ 保持原值。对 $k$ 归纳。起点 $P_0$ 与所有这些参数无关。对 $P_{k+1}$，若 $k+1\le l$，则 $k<l$，故本次附加的 $(\xi_k,y_k)$ 保持原值，而 $P_k$ 由归纳假设保持原值。因此整个下一层函数相同。 [Lean 源码 · 在递归中比较使用的参数下标](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=27#L26)

### L29 Data.isGeneric_unfoldStage

初始 Poincaré Bessel 函数满足给定 Bessel 群的泛性条件，其中包括连续性、有理点左不变和指定的幺幂特征标变换。单次展开保持对应的泛性条件，只把其所在空间、分级和特征标换到下一层。因此对层数递归，每个非末端的 $P_k$ 都对该层分级具有泛性。 [Lean 源码 · 对初始和后继层分别使用泛性定理](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=32#L29)

### L38 Data.unfoldStage_even

固定一组相邻两步的配对 $R$，使它的有限求值是 $\operatorname{pairEvalY}(i)$。目标是在第 $2i+2$ 层的次数零块上，把 $P_{2i+2}$ 写成以 $\operatorname{evaluatedDatum}$ 为数据的 $i+1$ 次配对提升的矩阵系数。证明按配对编号归纳，并让矩阵系数的线性泛函依赖固定的无穷变量而与扭转、列、有限点无关。 [Lean 源码 · 偶数层的陈述及归纳](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=45#L34)

开始第一次配对前，$P_0$ 在次数零块上的限制由 Poincaré Bessel 正规式给出。初始有限点在选定主层内，所以正规式中的 Bessel 坐标由初始列的 Weyl 坐标经固定同构取得。把固定的无穷向量与这些坐标作点积，就给出该限制的线性泛函。对于后续配对，直接取上一组成对归纳得到的线性泛函。 [Lean 源码 · 初始 Bessel 正规式与后一组的归纳输入](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=60#L55)

现在展开两次 $P_{k+1}$ 的定义。其双周期积分可由配对常数项定理改写成在两个正定空间上的双 theta 积分。对有限数据，堆叠频率的 Heisenberg 平移、有限零项和到两个 Hom 因子的识别，合起来正是 $R.\operatorname{finEval}$，即这一组的 $\operatorname{evaluatedDatum}$。对无穷数据，零项引理把它送到一个只依赖固定参数的无穷向量，乘上该配对的固定常数。于是双 theta 积分引理给出新的线性泛函，使结果成为双提升的矩阵系数。按定义，把这次双提升接在之前的配对提升后，便得所断言的第 $2i+2$ 层公式。 [引用引理 · 配对常数项把两个周期合成为一个积分](/proof/notes?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean#l58-arrowpairintegral_consttermatt_mul) · [引用引理 · 双积分给出双提升的矩阵系数](/proof/notes?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean#l27-integral_theta_eq_lift%E2%82%82) · [Lean 源码 · 识别有限求值并合成两次提升](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=55#L46)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=60#L38)

### L62 Data.evaluatedDatum_out

若换用同一有限陪集的另一个代表，每个 $y_j$ 只从右边乘一个属于 $\operatorname{levelY}(\vartheta,j)$ 的元素 $u_j$。对第 $j$ 条边，附加作用来自 $(u_j,u_{j+1})$。它们在所有取名模数对应的剩余域上的约化均为单位矩阵，所以保持块包含矩阵的指示函数。该边的行列式特征标因子也取 $1$。因此每条移动边数据相同，经过配对有限求值后得到的 $\operatorname{evaluatedDatum}$ 也相同。 [引用引理 · 边数据在保持块包含的约化作用下的特征标值](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l52-datathetakernely_omega_upsilony) · [Lean 源码 · 更换代表后逐边消去层元素](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=67#L62)

## 非零点只能有有限的弦赋值变化

### L72 Data.hasNearLines_of_unfoldStage_ne_zero

固定分歧列 $\phi$ 和初始有限点 $y_0\in K(g)$。要证明若 $P_k$ 在给定点非零，该点的有限格具有适应基，其弦赋值与标准分级格相比在扭转位点及其共轭外完全相同，在这些位点上的偏差至多为 $k$。对 $k$ 归纳。第零层由 Filling 的非零支撑定理可经有限 Bessel 群移动到整层，故全部偏差为零。 [数学证明 · 若能移入整层则偏差为零](/proof/notes?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean#l16-gradinghasnearlines_zero) · [Lean 源码 · 初始非零支撑给出基准情形](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=77#L69)

若下一层非零，其定义中有一个积分非零，所以可以选一个积分点，使前一层函数与单步常数项同时非零。前者由归纳假设提供旧的弦赋值界。对后者应用邻近弦的一步传递定理。弦长度减少 $1$，格尺度指数 $\lceil(m-k)/2\rceil$ 按弦的奇偶作相应变化，分级常数 $c$ 的赋值与 $a\bar a$ 相同，其中 $a$ 为 $\mathrm{ideleA}$。 [引用引理 · 弦赋值的单步传递及其前提](/proof/notes?file=src%2FNew%2FSeesaw%2FLinesStep.lean#l57-gradinghasnearlinesstep) · [Lean 源码 · 从非零积分选点并调用归纳与单步传递](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=82#L78)

取 $b$ 为该步模数 $\mathfrak m$ 的生成 idèle，$\gamma$ 为选定理想 $(\bar\pi_G)$ 的生成 idèle。由于 $a=\alpha/\bar\gamma$，有 $\overline{\alpha/a}=\gamma$。又因 $\mathfrak m=(\bar\pi_G)\prod_{w\in Q}\mathfrak p_w$，$b$ 的整数对数赋值逐位点等于 $\gamma$ 的值减去该位点的 $Q$ 指示数，故传递定理的模数前提成立。边的有限数据可通过模数 Fourier 展开写成真空平移的和，其中每个平移 $t$ 满足 $\bar b\,t$ 整。对标准格向量 $z$，$bz$ 也整，故 $bz$ 的平移固定真空。在把它与 $t$ 的平移交换时，出现的相位因 $\bar b\,t$ 与 $z$ 都整而为 $1$。所以该步的有限数据在所有 $bz$ 平移下固定。 [数学证明 · 模数 Fourier 展开及平移的整性](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l19-isadmissiblecomb_name) · [Lean 源码 · 比较模数赋值并由整性验证平移不变](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=94#L83)

还须核对新格适应基的对向弦赋值之和不为正，采用的是均匀化元取 $-1$ 的整数对数记号。配对赋值引理表明，只有新弦为奇长时才需要额外排除一种情形。假设经过某个有限 Bessel 元的移动，次数零块在某个 $w\mid\pi$ 的局部最大紧群，共轭后落入整个空间在 $w$ 的局部最大紧群。下面证明在这种情形下 $P_{k+1}$ 必为零。 [引用引理 · 对向赋值和与需要排除的局部共轭情形](/proof/notes?file=src%2FNew%2FSeesaw%2FLinesStep.lean#l17-gradingisadaptedatidelelogval_add_rev_nonpos) · [Lean 源码 · 将剩余问题转为排除该共轭情形](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=99#L95)

奇长的新弦对应偶数层 $k+1$。把上述 Bessel 移动的逆分解为幺幂元与次数零块的点 $a_0$。泛性让幺幂作用只乘一个相位，所以归约到次数零块上的偶数层矩阵系数。由分歧列定义，对所选 $w$ 可写 $\phi=\psi-R(\nu_w)\psi$，其中 $R(\nu_w)$ 为在初始列上的中心平移。配对提升的等变性将这次中心平移传到末端，而同步移动各级的有限数据只附带行列式特征标。所有相关特征标在 $N$ 上方非分歧，且 $\nu_w$ 属于局部最大紧群，故这些因子均为 $1$。 [数学证明 · 从分歧列中分出 $1-R(\nu_w)$](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l207-dataexists_eq_sub_centralgen) · [引用引理 · 配对提升链的等变性](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l285-twokernelaction "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用非分歧性消去中心移动的数据因子](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=107#L97)

于是对 $\phi$ 的取值是对 $\psi$ 在 $a_0$ 与 $a_0\nu_w$ 的两个取值之差。由上述共轭包含条件，这两个点只差右乘一个支撑在 $w,\bar w$ 的局部最大紧元。该元属于 $\operatorname{levelY}$，因为这一层的选定位点和扭转位点都在 $N$ 以外，所以两个有限陪集相同。求值数据只依赖陪集类，而当前展开也不读取将来层的参数，故两项相等，差为零，与假设非零矛盾。这样排除了额外情形，单步传递定理遂给出新偏差至多 $k+1$。 [数学证明 · 有限求值数据只依赖陪集](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l62-dataevaluateddatum_out) · [Lean 源码 · 用最大紧群包含得到相同陪集并使分歧项抵消](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=112#L106)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean&view=source&end=112#L72)
