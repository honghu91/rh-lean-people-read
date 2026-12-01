# 用短 Selmer 模控制提升投影的分母

### L26 exists_cycChar_pow_sub_one_dvd

要选 $\gamma\in G_E$ 与 $h\le v_\ell(D.\mathrm{chosenGroupOrder})$，使 $0<a<D.t$ 时 $\chi_\ell(\gamma)^a-1$ 整除同一个 $\ell^h$。若 $\ell>D.h_2^2$，在 $\ell$ 上方取惯性元素，使它的模 $\ell$ 圆分特征值生成 $\mathbb F_\ell^\times$。数据的圆分导子小于 $\ell$，因此与 $\ell$ 互素，惯性固定其单位根，从而固定 $E$。由数据的大小界，$a<\ell-1$，故该生成元的 $a$ 次幂不为 $1$。相减得到 $\mathbb Z_\ell$ 的单位，取 $h=0$。 [指定模素数圆分值的惯性元素](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l44-exists_inertia_cycchar_eq) · [Lean 源码 · 大素数](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=36#L23)

若 $\ell\le D.h_2^2$，取一个不在 $\ell$ 上方的选定位点 $w$，其剩余域大小等于指定素数 $g_i$。取该位点的算术 Frobenius，其圆分值为 $g_i$。因 $1\le a\le D.rD.t$，$g_i^a-1$ 整除 $D.\mathrm{chosenGroupOrder}$。在 $\mathbb Z_\ell$ 中该群阶与 $\ell^{v_\ell(D.\mathrm{chosenGroupOrder})}$ 相差一个单位，取 $h=v_\ell(D.\mathrm{chosenGroupOrder})$ 即可。 [避开系数素数的选定位点](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l33-exists_chosen_notmem_placesdividing) · [群阶整除公式](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l15-g_pow_sub_one_dvd_chosengrouporder) · [Lean 源码 · 小素数](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=40#L36)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=40#L26)

### L47 denominatorLe_rowBudget

记 $B=\mathrm{rowBudget}(D,\ell)$、$M_k=D.\mathrm{chosenGroupOrder}$。辅助扭转及其温和惯性预算满足 [IsAuxTwist](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l166-isauxtwist)。$Z$ 由其中带适用标签的形式张成，每个标签的投影像包含在群代数作用的像内。每个生成形式有一个提升，且提升的对应行扭转后在模 $\ell^{\lfloor D.rB\rfloor+1}$ 时满足 [SelmerLengthLe](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l34-selmerlengthle)。设 $d=\dim_{\mathbb C}Z$，$y_a,y'_b$ 各有 $d$ 个。左族 $y_a$ 在 $\ell$ 上的每个嵌入处都整，右族 $y'_b$ 在指定的 $\iota_\ell$ 处整，还须正交于所有允许的分裂位点的 Hecke 测试子空间与 $Z^\perp$、群代数作用像的交。目标是证明

$$
\left|\iota_\ell\det\big(\langle y_a,\operatorname{pr}_Z y_b'\rangle\big)\right|_\ell
\le \exp\big(\dim(Z)\,\#r\,B\log\ell\big).
$$

应用 Gram 行列式引理，足以对每个非零生成提升构造一个在生成提升上逐点为标量的算子，证明它在指定提升上的本征值范数下界，并证明它对投影后测试形式的配对整性。 [分母条件](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l50-denominatorle) · [Lean 源码 · 约化到算子估计](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=59#L42) · [Gram 行列式引理](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l111-norm_gram_det_le_of_operators)

**固定标签和特征系统。** 固定待保留的非零生成提升及其标签 $c$。标签 $c$ 的幂等算子消去其他标签。留下的生成提升各在一个 Hecke 同型空间内。固定一个容纳这些形式的基底层，在其有限多个特征系统上记归一化 Galois 表示为 $N_x$。稳定格给出各特征多项式的系数整性。令 $\mathcal S$ 为对所有 $g$、$N_x(g)$ 的特征多项式都以 $1$ 为根的特征系统集合。生成提升的归一化迹为扭转行的迹加 Tate 字符串。对 $g$ 的各次幂使用同一公式，特征多项式分解出相应的 Tate 因子，其中含平凡字符。所以这些提升的特征系统属于 $\mathcal S$。 [由幂迹得到特征多项式分解](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l70-charpoly_eq_mul_of_trace_pow_add) · [Lean 源码 · 标签和基底层](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=83#L60) · [基底层的构造与局部惯性条件](/proof/notes?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean#l23-exists_baselevel)

**区分缺少根 $1$ 的特征系统。** 取有限支撑的正规化线性组合，令 $b_x$ 为它作用于矩阵差 $N_x(g)-1$ 所得的行列式。对于 $x\notin\mathcal S$，有某个 $g$ 使 $N_x(g)-1$ 可逆。向正规化量加入该矩阵差的一个非零固定倍数再乘整数参数，行列式是参数的多项式，最高项系数非零。先前已非零的有限多个行列式的常数项非零，因此可同时避开各自有限的坏参数。对有限个 $x$ 归纳，可使所有 $x\notin\mathcal S$ 的 $b_x\ne0$。取以这些 $b_x$ 为根的有限乘积多项式，清去系数的分母，得到整多项式 $P$。它的常数项非零，因为各 $b_x$ 都非零。这样 $P(b_x)\ne0$ 就保证 $x\in\mathcal S$。 [Lean 源码 · 同时选择正规化量和多项式](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=97#L82)

**辅助素数与 Ribet 系数。** 用圆分特征分离引理和行的标量惯性元素选取三角辅助素数。在保留系统与另一个系统模极大理想同余时，其特征多项式也系数同余。若该系统还满足 $P(b_x)\ne0$，Hecke 字符串引理便给所需的根串和整多项式补因子。对同一辅助位点将有限个补因子相乘，各因子在 $1$ 处为 $1$，故共同补因子也如此。选足够大的 $\nu$，使 $\ell^\nu$ 吸收模数条件中的固定因子，使用了 $P(0)\ne0$。现在可以应用辅助层的整性引理。其迹理想上的输入由 Ribet 行列式定理给出，关键系数 $d$ 满足 $v_\ell(M_k^3d)\le\#r B$。该引理产生一组 Hecke 对角算子本征值 $s_x$，在待保留系统上仍有 $v_\ell(M_k^3 s_x)\le\#r B$。 [Lean 源码 · 辅助素数及共同补因子](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=119#L98) · [Lean 源码 · 应用 Ribet 系数和辅助层引理](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=138#L120) · [三角辅助素数的选择](/proof/notes?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean#l24-exists_isprimetriangle) · [从特征值 $1$ 到完整 Hecke 根串](/proof/notes?file=src%2FNew%2FSelmer%2FHeckeString.lean#l68-eventually_heckepoly_eq_string_mul) · [Ribet 系数的预算](/proof/notes?file=src%2FNew%2FSelmer%2FRibetElement.lean#l122-ribet_columns) · [辅助层怎样推出整性](/proof/notes?file=src%2FNew%2FPatching%2FOnePrimeTie.lean#l190-baselevelexists_diagop_mem_ellintegralforms)

**把整性传给投影。** 使用对角算子与标签幂等算子的复合。它在生成提升上按标量作用，标量估计已由上一步保证。辅助层整性引理允许把标签下的 $y_b'$ 换成 $\operatorname{pr}_Z y_b'$，只要它们在 $P(b_x)\ne0$ 的特征系统上相同。两者之差在该标签下属于 $Z^\perp$。取基底层外的一个分裂位点，所有 $P(b_x)\ne0$ 的系统均在 $\mathcal S$ 中，其 Hecke 多项式在测试值处有根。故它们在这个差上的分量既处于测试子空间，又与该子空间正交，必为零。换用投影后，辅助层引理给出整性。把局部规范和配对中的类自同构数换到共同整数 $M_k$，得到所需的 $M_k^3$ 倍配对为整。由待保留本征值的范数下界 $|\iota_\ell(s_x)M_k^3|_\ell\ge\exp(-\#r B\log\ell)$，Gram 行列式引理即给目标界。 [Lean 源码 · 测试形式和投影](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=162#L139) · [Lean 源码 · 共同整数和配对整性](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=166#L163)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=166#L47)
