# 过滤余极限与 Čech 连续性

### L21 IsFilteredColimit

对阿贝尔群图形的余锥，要求两条逐元素条件。一个阶段的元素若在余锥顶点变为零，则经某条后继箭头已变为零。顶点的每个元素都来自某个阶段。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=22#L21)

### L26 cohFunctor

对函子族 $\Phi$，将对象 $t$ 送到 $\operatorname{Ext}^n(\Phi(t),F)$。箭头在第一个变量上诱导拉回，故反转方向。拉回保持恒等且反向遵守复合，由 `H.map_comp`，所以得到所述函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=27#L26)

### L31 ContinuousUpTo

对余过滤锥 $c$，先对其顶点和各阶段取自由阿贝尔群再取上同调。反变性给出一个过滤余锥，从而在每个次数有从阶段余极限到顶点上同调的比较映射。按 `BijectiveUpTo` 的定义，次数 $n$ 的映射在 $2n<r$ 时要求单射，在 $2n+1<r$ 时要求满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=32#L31)

### L39 isFilteredColimit_iff_bijective

令 $\eta$ 为从图形的余极限到给定余锥顶点的映射。过滤余极限中每个元素有某个阶段的代表，所以 $\eta$ 满射等价于 L21 的第二个条件。$\eta$ 单射恰当其核为零。在阶段 $j$ 表示的元素在余极限为零，当且仅当沿某条从 $j$ 出发的箭头已经变为零，这用过滤余极限的逐元素相等判据。于是核为零等价于第一条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=43#L39)

### L48 ContinuousUpTo.of_cech

给定箭头范畴上取值为阿贝尔群值函子的函子 $N$，把各阶段得到的第 $n$ 次上同调群作过滤余极限，得到通往锥顶点同次上同调的自然比较映射 $\eta_N^n$。对这些比较映射应用 `cech_descent_step`。 [Čech 下降引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l191-cech_descent_step)

验证逐步四引理的条件。在 Ext 的第一变量中取短正合列，固定系数函子。两边各有反变长正合列。阶段侧先逐点取长正合列，再取过滤余极限。由于阿贝尔群的过滤余极限正合，仍得长正合列，特别零次开头的单射也保留。比较映射与拉回可交换，由 $\eta$ 的自然性，与边界映射可交换，由 `pull_hom_contravariant`。所以得到长正合列的态射。由 `LongExactSeq.Hom.four_lemma`，中间项的 $r$ 级条件和核的 $r-1$ 级条件推出商的 $r$ 级条件。 [反变长正合列](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l67-longexactseqcontravariant) · [边界映射的自然性](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l127-comparisonpull_hom_contravariant) · [逐步四引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l105-longexactseqhomfour_lemma)

覆盖的源 $E$ 满足 $r$ 级条件，所有至少有一个因子的 Čech 纤维幂满足 $r-1$ 级条件。下降引理给出覆盖的像上的 $r$ 级条件。各阶段及锥顶点的覆盖条件使从目标到像的上同调拉回为同构。阶段同构在过滤余极限上仍是同构，因而自然交换方块把 $r$ 级条件从像传到目标。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=68#L48)
