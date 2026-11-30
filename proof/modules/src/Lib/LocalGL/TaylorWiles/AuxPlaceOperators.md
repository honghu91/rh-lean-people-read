# 辅助处的局部作用与 Higman 算子

### L26 BaseLevel.reindexAux

用 $n\simeq\operatorname{Fin}(|n|)$ 同时重编号行和列。对每个 $j$ 取该重编号在一般线性群上所给同构的逆，再逐分量取积，得到从以 $\operatorname{Fin}(|n|)$ 标号的剩余域矩阵群到以 $n$ 标号的矩阵群的同构。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=29#L26)

### L33 BaseLevel.localOps

取所有这样的整层端同态 $a$。存在辅助处 $w_j$ 的局部群代数算子 $b$，使二者在每个层形式上的底层值相同。若两个算子分别以 $b_1,b_2$ 作见证，那么其和以 $b_1+b_2$ 作见证。其复合以 $b_1b_2$ 作见证，因为各限制算子都把层形式送回层空间，允许再用另一个算子的相等式。零、单位、来自 $O$ 的标量分别用 $0,1,r\cdot1$ 作见证。这给出所述子代数。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=35#L33)

### L39 BaseLevel.residueRep

对剩余域矩阵族先按 L26 重编号，再用 `levelRep` 沿模主同余层的提升作用。提升的平移取在 $S\cup\bar S$ 之外的分量，故与支撑在 $S$ 一侧的平移交换，由基准层数据保持 $D.Y$。`levelRep` 保持主层的不变性。用于作用的元素在各有限处整，故右乘保持在 $\ell$ 上方整的点，平移也保持整形式。单位与乘积的等式逐形式由 `levelRep` 的单位与乘积等式得到。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=44#L39)

### L50 BaseLevel.mem_baseLevel_iff_residueRep_fixed

若主层形式已属于基准层，它受所有 $K_f$ 元素的离 $S\cup\bar S$ 平移固定，特别受 L39 所用的剩余域矩阵提升固定。反过来，设它受所有剩余域矩阵固定。任取 $K_f$ 中的元素 $k$，将它在辅助处的剩余域像沿 L26 逆向重编号得到 $g$。`apply_liftResidue_eq` 说明 $k$ 与所选提升在主层形式上的作用一致，因为二者有相同约化。余域作用固定形式，所以所有这样的 $k$ 均固定它。与原有的 $D.Y$ 条件合起来就是基准层条件。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=53#L50)

### L55 BaseLevel.localOps.commute_heckeAction

选 $b$ 为局部群代数中的见证算子。由 `Isotypic.map_mem`，$b$ 保持各同型空间，因此 $a$ 也保持同型空间与层空间的交。Hecke 作用在该交上按 L46 乘以复标量，与复线性的 $a$ 交换。由 `formEnd_ext`，两个复合在整个层空间相同，故在整层端同态代数中也交换。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=57#L55)

### L61 BaseLevel.residueRep_mulSingle

局部整矩阵 $k$ 经分裂处嵌入，所得 $K_f$ 元素在 $j$ 处约化为 $k$ 的约化，在其余辅助处约化为 $1$，因为辅助处互异且互不共轭。由 `apply_liftResidue_eq`，用它代替 L39 的所选提升不改变对主层形式的作用。又 $w_j,\bar w_j$ 均不在 $S$，此局部元素的离 $S\cup\bar S$ 分量就是自身。用 `repOff_eq_of_mem_trivialOn` 改写即得所述局部平移。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=65#L61)

### L67 BaseLevel.residueRep_mem_localOps

给定剩余域矩阵 $g$，由 `reduceGL_surjective` 取局部整矩阵提升 $k$。L61 将该单分量作用认作由分裂处嵌入的局部平移，它是局部群代数的生成元，因而是 L33 所需的见证。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=68#L67)

### L73 BaseLevel.exists_localOps_aeval_hecke

记 $I$ 为 pro-Iwahori 子群，$T$ 为 $G$ 在双陪集 $IgI$ 的 Hecke 算子上的求值。由 `heckeFun_mem_localGroupAlgebra`，该 Hecke 算子在局部群代数中。双陪集指示函数的双 $I$ 不变性又使算子保持 $I$-不变空间。局部群代数与 $I$-不变空间的保持代数之交是子代数，故同样含有 $T$。

令 $b(y)=T(a(y))$。$T$ 与集中在 $S$ 的平移交换，所以保持 $D.Y$。对主层中的 $k$，将其离 $S\cup\bar S$ 的分量写成 $w_j$ 的局部因子乘以在 $w_j,\bar w_j$ 平凡的因子。前一个因子的约化为 $1$，所以属于 $I$。它固定 $a(y)$，也固定 $T(a(y))$，因为假设给出 $a(y)$ 的 $I$-不变性，而 $T$ 保持此空间。后一个因子与 $T$ 交换，由 $a(y)$ 原有的主层不变性得其固定 $T(a(y))$。因此 $b(y)$ 仍为主层形式。$w_j\nmid\ell$，故 `localGroupAlgebra_le_endPreserving` 保证 $T$ 保持整性。于是 $b$ 是整层端同态。若 $b_0$ 见证 $a$ 属于局部算子代数，则 $Tb_0$ 见证 $b$ 属于同一代数。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=94#L73)

### L101 BaseLevel.exists_higman_operator

令 $\pi$ 是所有辅助处的约化，$\psi$ 是 $\varphi$ 经 L26 重编号后的同态。在 $G_f/\Gamma_f$ 上取 $\pi^{-1}(\psi(\Delta))$ 的轨道，每一轨道选代表 $o(q)$。对代表的完整 $K_f$-稳定子，先取其 $\pi$ 像，再沿 $\psi$ 取原像。所得有限子群的阶数整除原稳定子的阶数，前者因 $\psi$ 单射而可以视为像的子群，像的阶数由群同态的阶数公式整除原群的阶数。原稳定子嵌入共轭的层自同构群且阶数整除 $c$，由 $D.\mathrm{card\_aut\_dvd}$。取 $w$ 为 $c$ 除以所得子群阶数。

令 $u(q,d)=w(o(q))$，若存在 $k\in K_f$ 使 $kq=o(q)$ 且 $\pi(k)=\psi(d)$，否则令 $u(q,d)=0$。送 $q$ 到 $o(q)$ 的元素组成稳定子的陪集，这些约化在 $\Delta$ 中恰给出前述子群的一个陪集，故 $\sum_d u(q,d)=c$。若 $\pi(y)=\psi(d^{-1})$，改变见证 $k$ 为 $ky$ 并使用 $o(y^{-1}q)=o(q)$，得到 $u(y^{-1}q,1)=u(q,d)$。

取 $\Psi$ 为逐点乘 $u([g^{-1}],1)$ 的算子。该权函数在主层作用下不变，因为该层的约化是 $1$，因此仍给出光滑、满足原有有理等变性的形式。它与在 $S$ 的平移交换，也与主层的离 $S\cup\bar S$ 平移交换，故保持 $D.Y$ 和层空间。将提升投影到 $S\cup\bar S$ 之外不改变 $\pi$，这里用到各辅助处均离开 $S$。权值为自然数，故保持整性。最后逐点计算 $\rho(\varphi(d^{-1}))\Psi\rho(\varphi(d))$ 的作用，以剩余域作用的逆消去两边平移，留下标量 $u([g_f^{-1}],d)$，其中 $d\in\Delta$、$g_f$ 是求值点。对 $d$ 求和即得 $c$ 倍恒等。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=134#L101)
