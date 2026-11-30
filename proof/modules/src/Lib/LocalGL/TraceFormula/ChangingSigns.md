# 有限框架类与椭圆类的符号变换

### L20 finite_isSignedFrame_classes

设 $x$ 是某个带符号框架，取其有理 Gram 矩阵 $J$。它在一个 $v\ne v_0$ 的无穷位正定，因而 $J$ 可逆。由有限端的框架等式及共轭包含的单射性，$J$ 在各无穷位均为 Hermitian。对任何可逆 Hermitian 矩阵 $B$，连续函数演算取 $a=|B^{-1}|^{1/2}$，则 $a^*Ba$ 在实谱上的函数值为 $\lambda/|\lambda|$，所以酉。对各无穷位这样选 $a_w$，拼成全阿代尔矩阵 $y=(a,x)$。$y^*Jy$ 的无穷部分酉，有限部分为整的有理单位标量。它及其逆的矩阵条目都落在用于 `exists_finite_gram` 的紧集界内。

该引理给出有理矩阵 $Z_0$、向量 $d$，记 $W=(Z_0^*J)^{-1}$。当 $d_i,d_j\ne1$ 时，$(Z_0^*JZ_0)_{ij}=0$。但在上述正定位点，$Z_0^*JZ_0$ 的每个对角元严格为正，故对每个 $i$ 都有 $d_i=1$。因此引理中的 $W\operatorname{diag}(d)$ 就是 $W$，$W^*JW$ 只取有限多个值，且 $(W^{-1}y)_f$ 落在固定紧集内。开子群 $V$ 的陪集商中，这个紧集的有限部分投影只有有限多个像。对每个 Gram 值和 $V$-陪集，若有相应的框架，就选一个代表 $g$。原框架经 $W^{-1}$ 平移得到的框架与 $g$ 同属该陪集；由 `IsFrameFor.mul_iff`，二者的商还在 $\mathrm{GU}$ 中。因此代表和 $x$ 落在同一个 $\mathrm{GL}_n(E)$ 左、$\mathrm{GU}\cap V$ 右双陪集里，得到所需有限性。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=44#L20)

### L50 roots_eq_map_numberedRoots

基变换后的特征多项式仍可分且在 $\mathbb C$ 上分裂，根多重集无重根，其基数等于多项式次数 $|n|$。因此可选从 $n$ 到根集的双射，视为到 $\mathbb C$ 的单射。对 `numberedRoots` 中的选择应用 `Classical.epsilon_spec`，将无重集合的等式还原为多重集的等式，得到所有根恰编号一次。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=53#L50)

### L57 isRoot_numberedRoots

L50 将嵌入后的特征多项式根多重集写成全部编号根的像。给定 $i$，其编号值属于该多重集，故由 `isRoot_of_mem_roots` 是根。用 `charpoly_map` 将这个多项式认作逐项映射矩阵的特征多项式。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=58#L57)

### L62 eval_interpolate_univ_node

有限全集包含 $i$，且插值节点 $r$ 为单射。对该节点应用 `eval_interpolate_at_node`，其插值多项式在 $r(i)$ 的值就是 $f(i)$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=63#L62)

### L67 IsEllipticSimilitude

这个谓词要求 $y$ 的特征多项式不可约，$\nu\ne0$，$y^*\beta y=\nu\beta$，且经每个所选 CM 型嵌入后，多项式的每个复根 $r$ 都满足 $r\bar r=\nu$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=68#L67)

### L73 HasSignType

要求存在矩阵 $\beta$，使 $(\nu,y,\beta)$ 满足 L67，且有限端 Gram 矩阵 $x^*\beta x$ 属于 $F$。在每个无穷位 $w$，取在编号根 $r_{w,i}$ 上取值为 $\varepsilon_{w,i}$ 的插值多项式 $p_w$，另要求 $\Phi_w(\beta)p_w(\Phi_w(y))$ 正定。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=75#L73)

### L80 exists_eigenbasis_diag_form

记 $x_i$ 为按指定排列编号的根。不可约性在特征零给出可分性，由 L57 和 `isConj_diagonal_of_isRoot_charpoly`，可取 $k$ 使 $gk=k\operatorname{diag}(x_i)$。令 $M=k^*Bk$。相似条件给出 $(\bar x_i x_j-\nu)M_{ij}=0$，而 $\bar x_i x_i=\nu\ne0$。当 $i\ne j$ 时 $x_i\ne x_j$，所以 $M_{ij}=0$。写 $M=\operatorname{diag}(d_i)$。多项式求值与交织关系相容，故 $k^*Bq(g)k=\operatorname{diag}(d_i q(x_i))$，可逆合同保持正定，得到第一个判据。

若每个 $d_it_i>0$，取 $c_i$ 使 $\bar c_i c_i=d_it_i$，因严格正性有 $c_i\ne0$。把 $k$ 的第 $i$ 列乘以 $t_i/c_i$。这个可逆对角缩放与 $\operatorname{diag}(x_i)$ 交换，故仍给出同一对角特征值，其 Gram 对角元变成 $d_i/(\bar c_i c_i)=t_i$，正是所需符号矩阵。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=96#L80)

### L105 exists_hasSignType_mul_iff

固定特征多项式 $P$ 与标记 $\mu$。若具有该多项式的矩阵从不满足任一侧的符号条件，取单位算子即可。否则由一个见证得到 $P$ 不可约、有非零相似因子 $\nu$，且每个复嵌入下所有根都满足 $r\bar r=\nu$。这里从 CM 型的代表扩及其共轭时使用共轭下根多重集的变换公式。于是 `adjoinRoot_cm_presentation` 给出 CM 域 $L=E[X]/(P)$，在有限阿代尔上也有同样的多项式商表示。扩张 $E$ 的各所选嵌入由逐一指定编号根给出，每个 $L$ 的无穷位恰出现一次，因为共轭会改变限制到 $E$ 的所选嵌入。

把 $\eta_{\mu,w,i}$ 按这些无穷位赋给 $L$，其总乘积为 $1$。用 `exists_eq_principalIdele_mul_norm` 在单位 idèle 上求得 $\delta\in L^\times$ 与有限 idèle $v$，满足 $\delta_f v\bar v=1$，且 $\delta$ 在相应实位的值乘以 $\eta_{\mu,w,i}$ 严格为正。将 $v^{-1}$ 提升为有限阿代尔系数的多项式，对任一特征多项式为 $P$ 的 $y$ 求值得到 $U$。由于 $P(y)=0$，求值经多项式商，故 $U$ 可逆。同样用 $E$ 上代表 $\delta$ 的多项式得到可逆 $\delta(y)$。

对任一可能的相似因子，若有符合条件的 $\beta$，它由任一非零根的 $r\bar r$ 确定，因而等于上述 $\nu$。在 Gram 等式中 $y^*\beta=\nu\beta y^{-1}$，而在根域中 $\bar X=\nu/X$。因此阿代尔商表示把共轭转成相对于 $\beta$ 的移项，即 $U^*\beta=\beta\bar U$，这里 $\bar U$ 表示共轭多项式的商类求值。由范数等式，$(Ux)^*\beta(Ux)=x^*(\beta\delta(y))x$。乘上右因子 $\delta(y)$ 也保留 L67 的相似等式，因为它可逆且与 $y$ 交换。无穷位上用 L80、L62 检验正定性。对每个编号根，乘 $\delta(y)$ 将该对角项再乘以根处的 $\delta$ 值，它与对应 $\eta$ 的乘积为正，所以 $\beta$ 的 $\varepsilon$ 判据恰等价于 $\beta\delta(y)$ 的 $\varepsilon\eta$ 判据。$\beta\mapsto\beta\delta(y)$ 是双射，给出整个符号条件的当且仅当。

最后每个 $(P,\mu)$ 只选一个多项式。故 $U$ 与 $y$ 的中心化子交换，并在有理共轭下满足 $U_{zyz^{-1},\mu}=\operatorname{toFinGL}(z)U_{y,\mu}\operatorname{toFinGL}(z)^{-1}$。分纤维左乘 $U$ 有逆，且与有理群的三元组作用相容，因此下推为轨道集上的排列。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=145#L105)
