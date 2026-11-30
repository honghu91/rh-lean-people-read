# 过滤余极限与 Čech 连续性

### L21 IsFilteredColimit

对阿贝尔群图形的余锥，要求两条逐元素条件。一个阶段的元素若在余锥顶点变为零，则经某条后继箭头已变为零。顶点的每个元素都来自某个阶段。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=22#L21)

### L26 cohFunctor

对函子族 $\Phi$，将对象 $t$ 送到 $\operatorname{Ext}^n(\Phi(t),F)$。箭头在第一个变量上诱导拉回，故反转方向。拉回保持恒等且反向遵守复合，由 `H.map_comp`，所以得到所述函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=27#L26)

### L31 ContinuousUpTo

对余过滤锥 $c$，先对其顶点和各阶段取自由阿贝尔群再取上同调。反变性给出一个过滤余锥，从而在每个次数有从阶段余极限到顶点上同调的比较映射。要求这些映射满足前 $r$ 条交替的单射与满射条件，按 `BijectiveUpTo` 的定义。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=32#L31)

### L39 isFilteredColimit_iff_bijective

令 $\eta$ 为从图形的余极限到给定余锥顶点的映射。过滤余极限中每个元素有某个阶段的代表，所以 $\eta$ 满射等价于 L21 的第二个条件。$\eta$ 单射恰当其核为零。在阶段 $j$ 表示的元素在余极限为零，当且仅当沿某条从 $j$ 出发的箭头已经变为零，这用过滤余极限的逐元素相等判据。于是核为零等价于第一条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=43#L39)

### L48 ContinuousUpTo.of_cech

对任意可取上同调的函子 $N$，把各阶段 $N$ 的第 $n$ 次群作过滤余极限，得到到锥顶点同次群的自然比较 $\eta_N^n$。我们把 `cech_descent_step` 应用于这些比较映射。

验证其逐步四引理条件。对系数函子中的短正合列，两边各有反变长正合列。阶段侧先逐点取长正合列，再取过滤余极限。由于阿贝尔群的过滤余极限正合，仍得长正合列，特别零次开头的单射也保留。比较映射与通常的拉回可交换，由 $\eta$ 的自然性，与边界映射可交换，由 `pull_hom_contravariant`。所以构成长正合列的态射，`LongExactSeq.Hom.four_lemma` 提供前 $r$ 项和前 $r-1$ 项的传递条件。

现在对锥上的覆盖，$E$ 一侧有前 $r$ 项，所有阶的 Čech 纤维幂有前 $r-1$ 项。下降引理给出覆盖的像上的前 $r$ 项条件。每一阶段及锥顶点的覆盖条件使从像到目标的上同调映射为同构。用自然交换方块及阶段同构在过滤余极限上仍为同构，将前 $r$ 项条件传到原目标。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=68#L48)
