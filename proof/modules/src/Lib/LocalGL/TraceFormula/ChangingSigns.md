# 有限框架类与椭圆类的符号变换

### L20 finite_isSignedFrame_classes

设 $V$ 是有限阿代尔一般线性群的开子群。对带符号框架 $x$，取其有理 Gram 矩阵 $J$。在某个 $v\ne v_0$ 的无穷位，$J$ 的像正定，故 $J$ 可逆。有限端框架等式给出 $J$ 自共轭转置，嵌入后在每个无穷位仍为 Hermitian。对可逆 Hermitian 矩阵 $B$，用连续函数演算取 $a=|B^{-1}|^{1/2}$，则 $a^*Ba$ 在实谱上的取值为 $\lambda/|\lambda|$，所以是酉矩阵。在每个无穷位取这样的 $a_w$，拼成全阿代尔矩阵 $y=(a,x)$。$y^*Jy$ 的无穷部分酉，有限部分是整有理单位的标量矩阵。它和它的逆逐项都落在规约引理所需的统一紧集内。 [带符号框架的定义](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l90-issignedframe)

有限 Gram 值引理给有理矩阵 $Z_0$、向量 $d$，置 $W=(Z_0^*J)^{-1}$。当 $d_i,d_j\ne1$ 时，$(Z_0^*JZ_0)_{ij}=0$。但在上述正定位点，$Z_0^*JZ_0$ 的对角元全严格为正。因此所有 $d_i=1$，引理中的 $W\operatorname{diag}(d)$ 就是 $W$，所以 $W^*JW$ 只取有限多个值，而 $(W^{-1}y)_f$ 落在固定紧集。紧集在开子群 $V$ 的离散右陪集商中只取有限多个像。对每个 Gram 值和 $V$ 的右陪集，若有框架实现，就选代表 $g$。归一化框架 $W^{-1}x$ 与 $g$ 同右陪集，又因框架对应同一 Gram 值，其商属于 $\mathrm{GU}$。这使 $x$ 与 $g$ 处于同一个 $\mathrm{GL}_n(E)$ 左、$\mathrm{GU}\cap V$ 右双陪集，故双陪集有限。 [规约后 Gram 值的有限性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l66-exists_finite_gram) · [保持框架的相似群条件](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l43-isframeformul_iff) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=44#L20)

### L50 roots_eq_map_numberedRoots

设特征多项式可分。变系数后仍可分，且在 $\mathbb C$ 上分裂。根多重集无重复，基数等于次数 $|n|$，所以有从 $n$ 到根集的双射，可看成到 $\mathbb C$ 的单射。这说明 numberedRoots 所用的选择存在；由于根无重，选出的编号也给出多重集等式。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=53#L50)

### L57 isRoot_numberedRoots

编号根的多重集等于变系数后的根多重集。对给定 $i$，其编号值属于此多重集，故是根。变系数的特征多项式就是逐项映射矩阵的特征多项式。 [编号根的多重集](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l50-roots_eq_map_numberedroots) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=58#L57)

### L62 eval_interpolate_univ_node

有限全集包含指标 $i$，插值节点 $r$ 为单射。因此 Lagrange 插值多项式在节点 $r(i)$ 的值就是 $f(i)$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=63#L62)

### L67 IsEllipticSimilitude

这个谓词要求 $y$ 的特征多项式不可约，$\nu\ne0$，$y^*\beta y=\nu\beta$，且经每个所选 CM 型嵌入后，多项式的每个复根 $r$ 都满足 $r\bar r=\nu$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=68#L67)

### L73 HasSignType

要求有矩阵 $\beta$，使 $(\nu,y,\beta)$ 为椭圆相似且有限端 Gram 矩阵 $x^*\beta x\in F$。对每个无穷位 $w$，令 $p_w$ 是在编号根 $r_{w,i}$ 上取值 $\varepsilon_{w,i}$ 的插值多项式，还要求 $\Phi_w(\beta)p_w(\Phi_w(y))$ 正定。 [椭圆相似的条件](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l67-isellipticsimilitude) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=75#L73)

### L80 exists_eigenbasis_diag_form

用指定排列给特征根 $x_i$ 编号。不可约性在特征零推出可分，故特征基引理给可逆 $k$，满足 $gk=k\operatorname{diag}(x_i)$。置 $M=k^*Bk$。相似关系给 $(\bar x_i x_j-\nu)M_{ij}=0$，而 $\bar x_i x_i=\nu\ne0$。两式及根互异说明 $i\ne j$ 时 $M_{ij}=0$。写 $M=\operatorname{diag}(d_i)$。多项式求值与交织相容，故 $k^*Bq(g)k=\operatorname{diag}(d_i q(x_i))$。可逆合同保持正定，所以正定等价于所有这些对角值为正。 [由互异特征根构造特征基](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l58-isconj_diagonal_of_isroot_charpoly)

若每个 $d_it_i>0$，取 $c_i$ 使 $\bar c_i c_i=d_it_i$，因严格正性有 $c_i\ne0$。把 $k$ 的第 $i$ 列乘以 $t_i/c_i$。这个可逆对角缩放与 $\operatorname{diag}(x_i)$ 交换，故仍给出同一对角特征值，其 Gram 对角元变成 $d_i/(\bar c_i c_i)=t_i$，正是所需符号矩阵。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=96#L80)

### L105 exists_hasSignType_mul_iff

固定特征多项式 $P$ 与标记 $\mu$。若具有该多项式的矩阵从不满足任一侧的符号条件，取单位算子即可。否则由一个见证得到 $P$ 不可约、有非零相似因子 $\nu$，且每个复嵌入下所有根都满足 $r\bar r=\nu$。这里从 CM 型的代表扩及其共轭时使用共轭下根多重集的变换公式。于是 `adjoinRoot_cm_presentation` 给出 CM 域 $L=E[X]/(P)$，在有限阿代尔上也有同样的多项式商表示。扩张 $E$ 的各所选嵌入由逐一指定编号根给出，每个 $L$ 的无穷位恰出现一次，因为共轭会改变限制到 $E$ 的所选嵌入。

将 $\eta_{\mu,w,i}$ 按这些无穷位赋给 $L$，其总乘积为 $1$。对单位 idèle 用 CM 范数分解定理，得 $\delta\in L^\times$ 与有限 idèle $v$，满足 $\delta_f v\bar v=1$，且 $\delta$ 在相应无穷位的值乘 $\eta_{\mu,w,i}$ 严格为正。将 $v^{-1}$ 提升为有限阿代尔系数的多项式，在任一特征多项式为 $P$ 的 $y$ 上求值得到 $U$。因 $P(y)=0$，求值经过商环，所以 $U$ 可逆。同样用 $E$ 上代表 $\delta$ 的多项式得到可逆的 $\delta(y)$。 [添根域在有限阿代尔上的表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l37-adjoinroot_cm_presentation) · [带指定符号的 CM 范数分解](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm)

任何使符号条件成立的相似因子都由一个根的 $r\bar r$ 确定，故等于上述 $\nu$。相似关系给 $y^*\beta=\nu\beta y^{-1}$，根域中有 $\bar X=\nu/X$。由商环表示，作用于多项式的根域共轭因此对应相对于 $\beta$ 的移项，给出 $U^*\beta=\beta\bar U$，这里 $\bar U$ 是共轭多项式的求值。由 $\delta_f v\bar v=1$，得 $(Ux)^*\beta(Ux)=x^*(\beta\delta(y))x$。乘右因子 $\delta(y)$ 保留相似关系，因为它可逆并与 $y$ 交换。在无穷位特征基中，乘 $\delta(y)$ 在各特征线上乘 $\delta$ 的对应实值。该值的符号是 $\eta_{\mu,w,i}$。故 $\beta$ 的 $\varepsilon$ 正定判据等价于 $\beta\delta(y)$ 的 $\varepsilon\eta$ 判据。映射 $\beta\mapsto\beta\delta(y)$ 是双射，所以得到所需的双向符号变换。 [特征线上的正定判据](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l80-exists_eigenbasis_diag_form) · [插值节点的取值公式](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l62-eval_interpolate_univ_node)

最后每个 $(P,\mu)$ 只选一个多项式。故 $U$ 与 $y$ 的中心化子交换，并在有理共轭下满足 $U_{zyz^{-1},\mu}=\operatorname{toFinGL}(z)U_{y,\mu}\operatorname{toFinGL}(z)^{-1}$。分纤维左乘 $U$ 有逆，且与有理群的三元组作用相容，因此下推为轨道集上的排列。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean&view=source&end=145#L105)
