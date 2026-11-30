# 原始比较由有限系数提升到周期环

### L17 类型类实例 L17

先用 $p$ 进整数到 Witt 向量的映射，再取第零坐标得到 $\mathbb Z_p\to\mathbb F_p$。与给定的 $\mathbb F_p\to b$ 复合，得到 $b$ 的 $\mathbb Z_p$ 代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitivePeriods.lean&view=source#L17)

### L19 类型类实例 L19

L17 的结构映射就是经 $\mathbb F_p$ 的复合。由 `IsScalarTower.of_compHom`，它与给定的两个标量作用组成标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitivePeriods.lean&view=source#L19)

### L25 exists_primitive_period_comparison

设 $(S,K)$ 是周期环对且 $K$ 在 $S$ 上平坦。对任一 $p$ 进测试环，记 $B$ 为其泛纤维谱上的局部常值 $\mathbb F_p$ 函数环，令 $B^\flat_0=\mathcal O^\flat\otimes_{\mathbb F_p}B$。先把 $W(B)$ 经 $b\mapsto1\otimes b$ 送入 $W(B^\flat_0)$，再送入 $S\otimes_{A_{\inf}}W(B^\flat_0)$ 并取 $p$ 进完备化。这些映射与 $\mathbb Z_p$ 标量相容，因为 Witt 坐标的比较使用来自 $\mathbb F_p$ 的相同标量映射，而到 $S$ 的标量映射经过 $A_{\inf}$。因此经标量延拓得到以 $S\otimes_{\mathbb Z_p}W(B)$ 为源的自然变换 $j$。沿 `cancelBaseChange` 把基变换写成 $K\otimes_S(S\otimes_{\mathbb Z_p}-)$，在 $j$ 后沿 `primitiveMap` 进入倾斜的周期代数，再复合给定同构 $\theta$，定义 $\gamma$。对纯张量，复合中的 Witt 映射由 `locConstToTilt` 诱导。`adicMap_algebraMap` 表明完备化后可用同样的代表，得到所述的 $\gamma_A(a\otimes x)$。 [周期环对的条件](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l239-isperiodringpair) · [局部常值函数到倾斜的映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean#l21-locconsttotilt) · [原始比较映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean#l43-primitivemap)

为证明 $j$ 在上同调上的比较双射，先逐对象比较模 $p$。$B$ 和 $B^\flat_0$ 完美，后者也无 $p^\flat$ 挠，因为它在 $\mathcal O^\flat$ 上自由且 $p^\flat\ne0$。由 `witt_reduction_spec` 取零次 Witt 坐标，张量的右正合性给两侧的模 $p$ 商。$pB=0$，所以 $A_{\inf}\otimes_{\mathbb Z_p}B$ 可用 $A_{\inf}/p=\mathcal O^\flat$ 替换第一因子。再合并标量，得到同构 [Witt 向量对模数的约化](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l218-witt_reduction_spec)
$$
S\otimes_{\mathbb Z_p} B \ \simeq\
S\otimes_{A_{\inf}}(\mathcal O^\flat\otimes_{\mathbb F_p}B).
$$
它在纯张量上与 $j$ 和零次坐标所成的方块交换。因此在完备化之前，源和目标有同一模 $p$ 商。`IsReductionMod.comp_algebraMap` 把这个条件传到完备化后的映射。

由周期环对的条件，$S$ 无 $p$ 挠且完备。每个非零 $p$ 进整数整除某个 $p$ 的幂，因此 $S$ 在离散赋值环 $\mathbb Z_p$ 上无挠且平坦。源 Witt 环无 $p$ 挠且完备。对目标用 `isSMulRegular_tensor_witt` 及完备化的正则性，得到同样的条件。源上同调的有限生成性给有限秩，于是 `FP.isBijective_of_isReductionMod` 把上述模 $p$ 比较提升到整周期系数。用 `Comparison.IsBijective.baseChangeMap_bijective_iff` 和 $N$ 的平坦系数变换性质，把第一个比较再张量到 $K$，仍得双射。 [从模素数的约化提升上同调比较](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l173-fpisbijective_of_isreductionmod)

另一段比较来自 `primitiveMap`。题设给出沿 $\alpha$ 的 almost 系数比较双射。两侧的代数均完美且无 $p^\flat$ 挠，分别由上面对 $B^\flat_0$ 的验证及 `isPerfectTorsionFree_tilt`。利用 $N,N'$ 的平坦系数变换和周期环对条件，`CoeffCompBij.periodAlg_of_almostCoeff` 给出张量到 $K$ 的周期系数比较双射。将两段比较及首尾的系数同构复合，得到 $\gamma$ 在全部次数上的结论。 [从 almost 系数比较提升到周期代数](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l95-coeffcompbijperiodalg_of_almostcoeff) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitivePeriods.lean&view=source&end=67#L25)
