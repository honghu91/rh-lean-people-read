# 倾斜结构层的 almost 无上同调

### L24 Comparison.IsBijective.transfer

设两个比较都以 $Y$ 上的 $G$ 为目标，$\gamma$ 是两个表示对象上的系数值之间的双射，并且逐点给出相同截面。用 `isBijective_reprBy_iff` 分开零次与正次数。正次数要求同一个 $Y$ 及系数 $G$ 的上同调消失，可直接沿用。零次比较是从表示对象上的系数取值到 $Y$ 上的截面。题设逐点等式给出交换方块，值域一侧是恒等，另一侧是 $\gamma$。因此，把已知双射与 $\gamma$ 的逆复合即得另一比较双射。 [表示对象上的比较双射判据](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l126-comparisonisbijective_reprby_iff) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean&view=source&end=28#L24)

### L32 IsAcyclicOnPerfect

对每个完美的 $\mathcal O^\flat$-代数 $b$，取 p 进测试 $S\mapsto\operatorname{Hom}(b,S^\flat)$ 及系数 $F(S^\flat)$。要求这项比较在零次给出 $F(b)$，所有正次数消失。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean&view=source#L32)

### L39 isAcyclicAt_perfectTilt

设 $N$ 为被 $p^\flat$ 消去的 $\mathcal O^\flat$ 模，$\mathfrak m$ 为 $\mathcal O^\flat$ 的极大理想。对任意完美代数 $b$，用系数 $S^\flat\otimes N\otimes\mathfrak m$ 计算测试点函子的上同调，目标为零次识别成 $b\otimes N\otimes\mathfrak m$ 且正次数消失。用 `forall_bijective_iff_bijectiveUpTo` 把目标改写成对每个长度 $r$ 的条件，即比较映射前 $r$ 条交替的单射、满射。对 $r$ 归纳，$r=0$ 没有条件。

在后继步，对任意完美 $b$ 找 $b\to b'$，使 `Hom` 到测试的倾斜上逐点满射，且 $b'$ 的比较已经全次数成立。若 $b$ 有测试点，通过 `homTiltIso` 将它的点函子认作对一个普通环求测试点。`HasCoveringPoints.exists_surjective_point` 给出一个测试 $c$，所有这些点都经 $c$ 分解。取 $b'=c^\flat$，借同一自然同构得到逐点满射。又倾斜全忠实，故 $b'$ 的测试点函子由 $c$ 表示，系数的比较为恒等，代表性给出其无上同调。若 $b$ 没有测试点，取 $b'$ 为零环。其点函子也为空，零次比较两侧为零，正次数由自由阿贝尔群函子的恒等为零而消失。

由 $p^\flat N=0$ 及 `isCover_of_points`，这个逐点满射是该系数意义下的覆盖。各阶 Čech 纤维幂由完美代数表示，见 `exists_repr_cech`，故用归纳假设比较前 $r$ 项，并沿表示同构传回。由 `bijectiveUpTo_of_cech_pred`，覆盖源各次数的比较加上这些纤维幂的前 $r$ 项给出 $b$ 的前 $r+1$ 项。归纳完成。 [逐点满射给出覆盖](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean#l210-iscover_of_points) · [Čech 纤维幂的完美代数表示](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean#l84-exists_repr_cech) · [由 Čech 后退一步的比较判据](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l148-comparisonbijectiveupto_of_cech_pred) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean&view=source&end=55#L39)

### L62 isAcyclicAt_almostCoeff

对完美代数 $b$，从 $b$ 到倾斜测试代数的普通代数同态与完美代数满子范畴中的同态逐点相同，且此对应自然。把 L39 沿这个点态双射预合成，再用 L24 在系数取值上的恒等双射转移，得到在全体 $\mathcal O^\flat$-代数范畴表述的结论。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean&view=source&end=64#L62)
