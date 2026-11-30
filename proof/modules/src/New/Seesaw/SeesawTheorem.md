# Seesaw 恒等式的有限截断和递推

写 $m=2(\varrho+1)$，$q=\prod_{w\in Q}q_w$ 是扭转 $\vartheta$ 的层，$K_*=g^{f n_m^2}$ 是截断界。目标是把经 $Y_0,\ldots,Y_m$ 的提升链，在非零标量统一缩放后，写成经正定空间 $X_0,\ldots,X_m$ 的提升链的有限线性组合。为此先在每一层找到有限截断集，再用 Bessel 周期递推证明整条链的等式。 [最终恒等式及两条链的定义位置](#l135-dataseesaw)

有限截断中的倒数权重来自覆盖重数，既消去积分中的重叠，也控制扭转层外的分母。 [数学证明 · 覆盖重数如何给出有限积分公式](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l67-gradingexists_integral_eq_sum_over_cut)

有限赋值模式之所以足以选取截断代表，是因为相同弦赋值给出同一个 Bessel 轨道。 [数学证明 · 从相同赋值构造 Bessel 移动](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l84-gradingisadaptedatexists_mem_besselfin) · [数学证明 · 标准格的零赋值变化与列层的整嵌入](/proof/notes?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean)

逐层展开中，分歧列的中心差可以消掉末层的特定局部取值，从而把非零点限制在有限赋值模式中。 [数学证明 · 分歧消去与非零支撑](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l72-datahasnearlines_of_unfoldstage_ne_zero)

末层的内积计算还用到正定空间到 $Y_m$ 的权限制。 [数学证明 · 末层配对的归一化](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l18-dataexists_last_stage_map)

## 构造每一层的截断集

### L39 Data.exists_stage_cut

固定 $k<m$。记 $Y=Y_k$ 的给定分级，$S=Y.\operatorname{besselFin}$，$J=\operatorname{levelY}(\vartheta,k)$。截断引理需要包含 $J$ 的紧开层 $A$、包含 $A$ 的层外整子群，以及该子群中的紧集 $D_0$。每个相关非零点都须能左乘 $S$ 的元素进入 $D_0$。另外，对 $x\in D_0$，需要存在 $r\ge0$，使 $(x u x^{-1})^{q^r}\in A$ 对所有 $u\in J$ 成立。这些条件给出有限集 $T\subset G_f(Y)/J$，它在 $S\cap A$ 下稳定，代表元满足层外整性。定义覆盖重数为 $S/(S\cap A)$ 中使给定点落入平移 $rT$ 的陪集 $r(S\cap A)$ 的个数，若无穷则记为零。对 $T$ 中的点及每个相关非零点，覆盖重数均整除某个 $q$ 的幂。 [由紧集和共轭幂条件得到有限截断](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l26-exists_cut_covermultiplicity_dvd)

**第零层。** 取 $A=D_0=K(g)$，即选定位点处的主同余层。$J$ 包含在此层，$K(g)$ 中的元素处处整，且共轭不改变 $K(g)$，所以可取指数 $r=0$。Filling 的支撑定理保证在初始点 $y_0\in K(g)$ 时，每个非零的 Poincaré 项都能由 $S$ 移入 $K(g)$。第零列层嵌入 $Y_0$ 后包含在 $A$ 中，于是可应用截断引理。 [Lean 源码 · 第零列层的嵌入及非零支撑](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=51#L44)

**正层的紧集。** 取 $A=K_f(Y)$，即标准整格的稳定子。列层的嵌入保持这个格。对每个有限点 $x$ 选适应其格的分块三角基，记弦方向的对角 idèle 为 $\beta_i(x)$。同一局部分量决定这些对角 idèle 的局部赋值。将其与基准点 $1$ 相比，记录扭转位点及其共轭处的整数差

$$
\Phi(x)_{i,w}=\operatorname{logval}_w(\beta_i(x))-\operatorname{logval}_w(\beta_i(1)).
$$

非零支撑引理给出，这些差在 $[-k,k]$ 内，且在扭转位点及其共轭之外为零。于是只有有限种相关的赋值模式。对每个出现的模式选一个代表点，将它截到 $Q\cup\bar Q$，在其余处改为单位。这个截断代表在所有位点的弦对角赋值与相应的非零点相同。适应基的轨道引理表明，相同的赋值使该非零点可以由 $S$ 左乘进入截断代表的右 $K_f(Y)$ 陪集。取这些陪集的有限并作 $D_0$，它是紧的，且其代表在 $q$ 外整。 [引用引理 · 非零时弦赋值只在扭转位点变化且步长有界](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l72-datahasnearlines_of_unfoldstage_ne_zero) · [引用引理 · 相同赋值决定 Bessel 轨道](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l84-gradingisadaptedatexists_mem_besselfin) · [Lean 源码 · 取有限模式的紧代表集并验证覆盖](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=72#L52)

**正层的共轭幂条件。** 对 $x\in D_0$，在扭转位点及其共轭之外，$x$ 和 $J$ 都整可逆，所以共轭已经整。在 $w\in Q$，$J$ 的分量属于主局部同余群。因为当地剩余特征整除 $q$，取 $q^r$ 次幂可以进入任意给定的更深同余邻域。取深度使共轭后的分量落入当地整格稳定子，并在有限个位点取共同的 $r$。对共轭位点由酉关系得到同样的整性。于是 $(x u x^{-1})^{q^r}\in K_f(Y)$ 对所有 $u\in J$ 成立。将这一步与紧集、覆盖和层条件送入截断引理，得到所求的 $T$。 [Lean 源码 · 用局部主同余群的幂和取共轭后的开条件核对各分量](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=75#L63)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=75#L39)

## 将逐层周期积分写成有限组合

### L81 Data.exists_isAdmissibleComb_unfolding

固定 $k\le m$ 及其分级。给定无穷变量的系数函数 $a$ 和有限陪集元组上的向量值函数 $S_0(y)$。设 $\phi$ 为分歧列，$z$ 为相应权的测试形式，$L$ 为线性泛函。假设在初始点属于 $K(g)$、末点为单位时，$z$ 与展开函数的乘积一旦可积，其 Bessel 周期就等于 $a(\xi)L(S_0(y))$。要证第 $k$ 层提升与测试形式的配对积分等于 $\kappa L(w)$，其中 $\kappa$ 只依赖固定数据和 $a$，与扭转和 $S_0$ 无关。$w$ 由以在 $q$ 外整的陪集代表求得的 $S_0(y)$ 作可容许组合，分母参数为 $1$，且扭转支集为空时各复共轭下系数的绝对值和至多 $K_*^k$。在这些取值上实现前 $k$ 层列层作用的任一线性映射都固定 $w$。 [Lean 源码 · 周期假设以及系数与不变性结论](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=89#L77)

**起点。** $k=0$ 时取 $w=S_0(1)$ 与 $\kappa=a(1)$。Poincaré 积分公式将这一层的配对化为初始 Bessel 周期；它在单位元处正是题设的表达式。单项的系数是 $1$，所以分母、大小和空层作用条件均成立。 [Lean 源码 · 第零层用 Poincaré 周期和单项组合](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=94#L90)

**递推一层。** 从第 $k+1$ 层向第 $k$ 层交换 theta 提升与测试形式的配对，使用两侧是箭头的性质。用第 $k$ 层的有限截断 $T_\vartheta$ 和覆盖重数 $\nu(t)$，Bessel 周期积分的截断公式把有限参数函数替换为

$$
S_1(y)=\sum_{t\in T_\vartheta}\nu(t)^{-1}\,S_0\bigl(y[k\leftarrow t]\bigr).
$$

同时无穷积分产生一个新的只依赖无穷变量和固定开层的函数，作为归纳假设的系数函数。这里 $y[k\leftarrow t]$ 表示只替换第 $k$ 个陪集。截断集稳定，非零项上覆盖重数非零，故可用截断公式。各截断陪集有在 $q$ 外整的代表，故替换后的元组仍可用于生成可容许组合。内层 Bessel 展开提供归纳所需的周期等式。应用归纳假设于 $S_1$，得到所需的配对积分。 [交换 theta 提升与测试形式的配对](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l80-isarrowintegral_mul_formlift_swap) · [Bessel 周期的有限截断公式](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l67-gradingexists_integral_eq_sum_over_cut) · [Lean 源码 · 替换第 $k$ 个坐标并将内层周期送入归纳假设](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=114#L95)

因 $\nu(t)$ 正且整除某个 $q$ 的幂，$\nu(t)^{-1}$ 在 $q$ 外整。若 $Q=\varnothing$，截断集由整格稳定子中的陪集组成，并通过取模 $(\bar\pi_G)$ 注入矩阵类。该环有 $g^f$ 个元素，所用方阵的边长至多 $n_m$，故截断集的基数至多 $(g^f)^{n_m^2}=K_*$。每个倒数权重至多 $1$，所以这一层将大小上界从 $K_*^k$ 放宽到 $K_*^{k+1}$。此外，第 $k$ 个列层的像属于 $S\cap A$，它置换 $T_\vartheta$ 且保持覆盖重数。重排有限和后，$S_1$ 的等变性只涉及前 $k$ 层。归纳假设给出最终不变性。 [分母整除层范数幂时的层外整性](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean#l21-div_mem_integralaway) · [覆盖重数的 Bessel 不变性](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean#l19-covermultiplicity_smul) · [Lean 源码 · 用主同余指数计数并重排截断和](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=126#L115)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=126#L81)

## 合并最后一层

### L135 Data.seesaw

末端空间有一个线性限制映射 $R$。末层 Bessel 周期可以通过一个与扭转无关的无穷标量，写成测试向量与 $R$ 所给形式的内积。偶数层展开引理则把末层 Bessel 被积函数的限制写成以 $\operatorname{evaluatedDatum}$ 为数据的配对提升链的矩阵系数。于是可将前一条的周期假设取为这两个结论的复合。在有限变量上取

$$
S_0(y)=\bigotimes_{i=0}^{\varrho}\operatorname{evaluatedDatum}(\vartheta,y,i).
$$

每个 $S_0(y)$ 只依赖它的有限陪集类。前一条给出这一类数据的组合 $w_\vartheta$，分母参数 $1$，大小参数 $K_*^m$，以及一个与 $\vartheta$ 无关的标量 $a$。此时末层的配对等于 $a$ 乘用 $w_\vartheta$ 计算的限制形式与任意测试向量的内积。 [引用引理 · 最后一层的线性限制与配对](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l18-dataexists_last_stage_map) · [引用引理 · 偶数层的展开和陪集代表元独立性](/proof/notes?file=src%2FNew%2FSeesaw%2FUnfoldingStages.lean#l38-dataunfoldstage_even "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 将末层矩阵系数和限制内积合成递推输入](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=141#L135)

配对求值的可容许性给出统一常数 $C$，使每个 $S_0(y)$ 都能以 $C\,\mathrm{reducedVacuum}(t)$ 为生成元、分母参数 $K_*^{2m}$、大小参数 $1$ 展开。把这个展开代入 $w_\vartheta$。取非零单位

$$
c=\operatorname{normUnit}\!\left(\frac{a C}{K_*^{2m}}\right).
$$

将两层组合合并后，$w_\vartheta$ 由 $C\,\mathrm{reducedVacuum}(t)$ 生成，分母参数 $K_*^{2m}$，大小参数 $K_*^m$。在 $c a w_\vartheta$ 的组合中，把 $K_*^{2m}$ 乘到系数上，余下统一因子是 $a C/K_*^{2m}$ 的规范化值。该值为零或有限阶，所以保留层外整性，且各复共轭下的模至多一。于是改用未缩放的 $\mathrm{reducedVacuum}(t)$，分母参数为 $1$，大小至多 $K_*^{3m}$。这个 $c$ 对所有扭转相同。 [配对求值给出的统一分母与常数](/proof/notes?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean#l43-dataexists_isadmissiblecomb_reducedvacuum) · [用规范化单位吸收分母](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l79-isadmissiblecombnormunit_smul) · [Lean 源码 · 复合展开和统一缩放](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=145#L137)

配对求值的等变性把有限陪集上的列层作用送到配对核的作用，所以递推得到的不变性也固定 $c a w_\vartheta$。合适数据的存在引理于是给出 $\Psi$，使对 $c a w_\vartheta$ 作配对提升等于用 $\Psi$ 作正定链的组合。最后，对任意测试向量，用上述内积等式及 Poincaré 的线性性，将 $c$ 移入输入 $\mathcal P(c\phi)$。取所有测试向量，得到末层形式相等。再用限制映射 $R$ 的定义，便有

$$
\iota_\vartheta\bigl(\mathcal P(c\phi)\bigr)=B_\vartheta^\Psi(\phi)
\qquad\text{对所有分歧列 }\phi.
$$

[引用引理 · 配对求值对列层的等变性](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l211-arrowpairfineval_inclxfin) · [数学证明 · 从不变的真空组合提取 $\Psi$](/proof/notes?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean#l121-dataexists_isgooddatum_of_invariant) · [Lean 源码 · 验证共同不变性并用任意内积测试得出恒等式](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=154#L142)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=154#L135)
