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

取见证局部群代数算子 $b$，它保持每个同型空间，所以所给整算子 $a$ 保持同型空间与层空间的交。Hecke 作用在该交上按复标量相乘，与复线性的 $a$ 交换。由于这些交张成层空间，两个复合在整个层空间相等，故也在整层端同态代数中相等。 [局部群代数保持同型空间](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l87-isotypicmap_mem) · [同型分量上的标量作用](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean#l46-baseleveldiagop_apply) · [在同型分量上判别算子相等](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean#l59-baselevelformend_ext) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=57#L55)

### L61 BaseLevel.residueRep_mulSingle

局部整矩阵 $k$ 经分裂处嵌入，所得 $K_f$ 元素在 $j$ 处约化为 $k$ 的约化，在其余辅助处约化为 $1$，因为辅助处互异且互不共轭。由 `apply_liftResidue_eq`，用它代替 L39 的所选提升不改变对主层形式的作用。又 $w_j,\bar w_j$ 均不在 $S$，此局部元素的离 $S\cup\bar S$ 分量就是自身。用 `repOff_eq_of_mem_trivialOn` 改写即得所述局部平移。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=65#L61)

### L67 BaseLevel.residueRep_mem_localOps

给定剩余域矩阵 $g$，由约化满射取局部整矩阵提升 $k$。单分量作用就是在该分裂位嵌入的局部平移，它是局部群代数的生成元，故给出局部算子条件的见证。 [整矩阵约化的满射性](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l41-reducegl_surjective) · [单分量作用的局部公式](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean#l61-baselevelresiduerep_mulsingle) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=68#L67)

### L73 BaseLevel.exists_localOps_aeval_hecke

设 $a$ 是局部算子，其在每个层形式上的输出均受 pro-Iwahori 子群 $I$ 固定。令 $T$ 为整系数多项式 $G$ 在双陪集 $IgI$ 的 Hecke 算子上的求值。该 Hecke 算子在局部群代数中，且指标函数的双 $I$ 不变性使其保持 $I$ 不动空间。这两个保持条件组成一个子代数，故也含 $T$。 [Hecke 算子属于局部群代数](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l76-heckefun_mem_localgroupalgebra)

令 $b(y)=T(a(y))$。$T$ 与 $S$ 一侧的平移交换，故保持 $D.Y$。对主层元素 $k$，将其在 $S\cup\bar S$ 外的分量写成 $w_j$ 的局部因子乘以在 $w_j,\bar w_j$ 平凡的因子。前者的约化为一，故在 $I$ 内，固定 $a(y)$ 并由 $T$ 保持 $I$ 不动空间而固定 $T(a(y))$。后者与 $T$ 交换，而 $a(y)$ 受 $k$ 的外部分量和前者固定，所以也受后者固定。故两个因子都固定 $T(a(y))$，它仍为主层形式。$w_j\nmid\ell$ 保证局部群代数保持整性。若 $b_0$ 见证 $a$ 为局部算子，则 $Tb_0$ 见证 $b$ 也为局部算子。 [互补支撑的局部算子交换](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l72-commute_of_mem_localgroupalgebra) · [辅助位的局部群代数保持整性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l160-baselevellocalgroupalgebra_le_endpreserving) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=94#L73)

### L101 BaseLevel.exists_higman_operator

记 $K_f$ 为最大紧子群，$\pi$ 为它在各辅助位的联合约化，$\psi$ 为有限群的单射 $\varphi$ 经重编号后的同态。在 $G_f/\Gamma_f$ 中取 $\pi^{-1}(\psi(\Delta))$ 的轨道，每轨道选代表 $o(q)$。令 $J(o(q))$ 为该代表的 $K_f$ 稳定子在 $\pi$ 下的像经 $\psi$ 的逆像。因 $\psi$ 单射，$|J(o(q))|$ 整除约化像的阶，进而整除原稳定子的阶。若 $o(q)=g\Gamma_f$，原稳定子是 $K_f\cap g\Gamma_f g^{-1}$，共轭于 $g^{-1}K_f g\cap\Gamma_f$，其阶按基准层假设整除 $c$。故可置整数权 $w(o(q))=c/|J(o(q))|$。

令 $u(q,d)=w(o(q))$，若存在 $k\in K_f$ 使 $kq=o(q)$ 且 $\pi(k)=\psi(d)$，否则令 $u(q,d)=0$。送 $q$ 到 $o(q)$ 的元素组成稳定子的陪集，这些约化在 $\Delta$ 中恰给出前述子群的一个陪集，故 $\sum_d u(q,d)=c$。若 $\pi(y)=\psi(d^{-1})$，改变见证 $k$ 为 $ky$ 并使用 $o(y^{-1}q)=o(q)$，得到 $u(y^{-1}q,1)=u(q,d)$。

取 $\Psi$ 为逐点乘 $u([g^{-1}],1)$ 的算子。该权函数在主层作用下不变，因为该层的约化是 $1$，因此仍给出光滑、满足原有有理等变性的形式。它与在 $S$ 的平移交换，也与主层的离 $S\cup\bar S$ 平移交换，故保持 $D.Y$ 和层空间。将提升投影到 $S\cup\bar S$ 之外不改变 $\pi$，这里用到各辅助处均离开 $S$。权值为自然数，故保持整性。最后逐点计算 $\rho(\varphi(d^{-1}))\Psi\rho(\varphi(d))$ 的作用，以剩余域作用的逆消去两边平移，留下标量 $u([g_f^{-1}],d)$，其中 $d\in\Delta$、$g_f$ 是求值点。对 $d$ 求和即得 $c$ 倍恒等。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean&view=source&end=134#L101)
