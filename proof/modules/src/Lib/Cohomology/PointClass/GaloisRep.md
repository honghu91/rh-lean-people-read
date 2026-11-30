# 点类的 Hodge–Tate 像、局部项与 Hecke 附随表示

### L46 linearIndepOn_hodgeTateMap_pointClass

固定点类 $\operatorname{cl}(z)$。若其 Hodge–Tate 像在其他点类的像的张成中，取参与这项关系的有限点集 $S$，其中每个点类均不同于 $\operatorname{cl}(z)$。用给定射影嵌入在 $z$ 处取具有齐次坐标的 étale 图表。图表约化且 Noether，在该点的素理想下取极小素理想 $\mathfrak q$；以其余零子条件给出的元素 $\gamma$ 局部化，使这张图只见所选分支。对分支泛点的齐次坐标作 Noether 正规化 $\Lambda$。再使第零个正规化坐标可逆，把齐次坐标按单位规范到该坐标为 $1$。所得仿射坐标代换 $k[X_1,\ldots,X_n]\to R_0$ 单射：将可能的核多项式齐次化，用 Noether 正规化的代数独立性消去。正规化给在剩余域中的代数性，代数闭包中取得的图表提升与正规化泛点表示同一点；图表的点识别性质使两种专门化相等，从而 $R_0$ 在正规化分式域上代数。特征零给泛点的 étale 性，再在一个非零元素处局部化得 étale 图表 $U$。两图的 Kähler 微分基给 $n=d$。

由 exists_mem_open_of_isUnit，用一个齐次多项式切出落在 $U$ 的开条件。这个多项式在规范坐标的值非零且对正规化坐标代数。取它满足的、具有非零常数项的多项式关系，再选该常数项非零的仿射点 $Q$ 于 $\mathbf P^d(k)$。将关系齐次化后，任何满足泛点齐次关系且投影到 $Q$ 的点，其切开多项式都不能为零，因此在 $U$ 内。同时，满足这些齐次关系的点若来自 $S$ 中某个域值点，则其全部全局函数取值与 $z$ 相同。这里用齐次正规化对全局函数的恒值判据和 pointClass_eq_of_functions_eq；这和 $S$ 的选择矛盾。

取正规化坐标的图 $\Gamma\subset Y\times\mathbf P^d$，其到 $Y$ 的投影单射，因为两组极大生成的齐次坐标只相差单位。在图上限制为避开 $S$、且投影在 $Q$ 上的域值点落于 $U$ 的开子函子 $O$。上述两个判据使正规化分支的全部所需点仍在 $O$。$O$ 有 étale 图表覆盖，投影到 $Q$ 的纤维在 $U$ 的坐标中由坐标等式切出，平方零提升由 étale 唯一性确定。于是 exists_isCoincidenceSet 给有限约化一致点集。用 exists_diagonal_pointClass，$Q$ 的点类拉回为该纤维各点类之和。对每个纤维点，它在 $Y$ 的像的点类就是 $\operatorname{cl}(z)$，并且该点的像在 $O$ 中只有这一个拉回点。相反，$S$ 中所有点类的拉回为零，因为 $O$ 避开它们。因此将原线性关系限制到 $O$，利用 Hodge–Tate 映射的自然性，得到 $Q$ 的点类的 Hodge–Tate 像在 $O$ 上为零。IsNoetherNormalization.pullback_injective 给投影在所需泛系数上同调的拉回单射，与 hodgeTateMap_pointClass_ne_zero 矛盾。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FGaloisRep.lean&view=source&end=162#L46)

### L174 ellAdicCohom.woods_hole

固定比较态射 $c$ 和满足切空间条件的 $P_y$。由 L46 取线性泛函 $\varphi$，在所有点类的 Hodge–Tate 像上取值 $1$。取 exists_diagonal_local_terms 的对角类 $\delta$，再将取 $h$ 次系数的线性泛函延拓到在标量 $t$ 上的各点求值组成的空间；这是因为无限域上的多项式由各 $t$ 值唯一确定。对每个在 $b$ 支撑的 $u_i$，IsTangentPoly.hasJacobianRatio 与 exists_isCoincidenceSet 给有限约化的一致点集合，并给每点缩放图的比值 $P_y(t)/P_y(1)$。故整个一致点集有限。对角类沿缩放图拉回是带这些比值的点类和。应用 $\varphi$，再在参数 $t$ 中取 $h$ 次系数，就得到待证的归一化局部项和。

这个操作作为对角类上的加法泛函，只需在 Künneth 给出的外积生成元上验证为零。外积沿缩放图的拉回由 cup_map 分成沿 $u_i$ 与 $c$ 的两个拉回。应用 Hodge–Tate 映射的乘积及缩放公式后，$t$ 的幂只来自被缩放一侧的 Hodge 次数。若该次数不等于 $h$，取系数给零，特别包含 $h>d$ 的情形。若等于 $h$，对 $i$ 的加权和在这一因子上由 $h_F$ 为零，另一个因子与 $i$ 无关。因此泛函杀掉每个外积，进而杀掉 $\delta$，得到 IsNullFamily。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FGaloisRep.lean&view=source&end=211#L174)

### L225 Model.exists_galois_rep

用模型的真性、射影性、光滑图表及 L107 的覆盖基变换结论，使基底和各深层覆盖可用上同调比较。transfer 给深层覆盖拉回的单射及其不变类的下降。选每个安全位置处的充分深层，使 Hecke 平移存在；用 exists_commuting_tau_ops 得由这些平移诱导、彼此交换的上同调算子。它们与 Galois 作用交换，可在覆盖拉回后由自然性核对。以 $\iota_\ell\theta$ 为特征系统，用 exists_isEigenQuotient 取上同调的特征商 $r$；原上同调的连续性传给该商。

固定安全位置 $w$ 及其上方赋值环 $A$。局部化 $R$ 的分母在 $A$ 中是单位，故 $R\to\Omega$ 的像在 $A$ 内。对 $w$ 的剩余特征异于 $\ell$ 的情形，用 galoisAction_eq_one_of_inertia 得惯性在上同调、故在特征商上平凡；剩余特征为 $\ell$ 时，用 isCrystalline_and_linearFrob_rel 的晶体性和 IsEigenQuotient.isCrystalline。若要求中的某个跳跃缺失，exists_word_kill_of_jump_eq_zero 给在特征系统取值 $1$ 的有限 Hecke 词组合，同时杀掉各上同调的相应 Hodge–Tate 权。将系数沿选定嵌入送回 $\mathbb C$，在足够深层用 Hecke 词的平移表达式及 Hodge–Tate 向量比较，把这个消去性质用于 L174。于是每个 $b$ 所乘的该词组合在此权上满足 Model.isNullHecke_of_isNullFamily 的结论，与 OccursInWeight 矛盾。因此要求的跳跃出现。

最后用模型的 congruence 将 Frobenius 幂和 Hecke 对应的关系写在深层覆盖上。在 $w\nmid\ell$ 时，由 ellAdicCohom.congruence_relation 拉回上同调，利用覆盖拉回单射与特征商的生成条件，将对应换成 $\iota_\ell\theta$ 的标量，给剩余 Frobenius 的消灭多项式。在 $w\mid\ell$ 时，用 isCrystalline_and_linearFrob_rel 比较晶体 Frobenius；平坦基变换保持覆盖拉回单射，再用 IsEigenQuotient.isKilledBy 把算子关系传至特征商。所得好约化条件、跳跃条件和两种消灭公式组成 SphericalClause。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FGaloisRep.lean&view=source&end=285#L225)
