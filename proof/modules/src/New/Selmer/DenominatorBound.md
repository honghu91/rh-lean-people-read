# 用短 Selmer 模控制提升投影的分母

### L26 exists_cycChar_pow_sub_one_dvd

要选 $\gamma\in G_E$，使 $0<a<D.t$ 时 $\chi_\ell(\gamma)^a-1$ 都整除同一个 $\ell^h$，且 $h\le v_\ell(D.\mathrm{chosenGroupOrder})$。若 $\ell>D.h_2^2$，取模 $\ell$ 的圆分特征等于 $\mathbb F_\ell^\times$ 生成元的惯性元素。惯性固定导子所需的与 $\ell$ 互素的单位根，故此元素属于 $G_E$。由 $a<D.t<\ell-1$，其 $a$ 次幂模 $\ell$ 不等于 $1$，于是相减为单位，取 $h=0$。 [Lean 源码 · 大素数](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=36#L23)

若 $\ell\le D.h_2^2$，选一个避开 $\ell$ 的指定分歧位点，取该处 Frobenius。圆分特征值由此位点的范数给出。指定素数的幂减一整除 $D.\mathrm{chosenGroupOrder}$，所以在 $\mathbb Z_\ell$ 中也整除 $\ell^{v_\ell(D.\mathrm{chosenGroupOrder})}$。取该赋值为 $h$ 即可。 [Lean 源码 · 小素数](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=40#L36)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=40#L26)

### L47 denominatorLe_rowBudget

记 $B=\mathrm{rowBudget}(D,\ell)$、$M_k=D.\mathrm{chosenGroupOrder}$。辅助扭转及其温和惯性预算满足 [IsAuxTwist](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l166-isauxtwist)。$Z$ 由其中带适用标签的形式张成，每个标签的投影像包含在群代数作用的像内。每个生成形式有一个提升，且提升的对应行扭转后在模 $\ell^{\lfloor D.rB\rfloor+1}$ 时满足 [SelmerLengthLe](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l34-selmerlengthle)。设 $d=\dim_{\mathbb C}Z$，$y_a,y'_b$ 各有 $d$ 个。左族 $y_a$ 在 $\ell$ 上的每个嵌入处都整，右族 $y'_b$ 在指定的 $\iota_\ell$ 处整，还须正交于所有允许的分裂位点的 Hecke 测试子空间与 $Z^\perp$、群代数作用像的交。目标是证明

$$
\left|\iota_\ell\det\big(\langle y_a,\operatorname{pr}_Z y_b'\rangle\big)\right|_\ell
\le \exp\big(\dim(Z)\,\#r\,B\log\ell\big).
$$

应用 Gram 行列式引理，足以对每个非零生成提升构造一个在生成提升上逐点为标量的算子，证明它在指定提升上的本征值范数下界，并证明它对投影后测试形式的配对整性。 [分母条件](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l50-denominatorle) · [Lean 源码 · 约化到算子估计](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=59#L42) · [Gram 行列式引理](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l111-norm_gram_det_le_of_operators)

**固定标签和有限个特征系统。** 固定待保留的生成提升及其标签 $c$。$c$ 的幂等算子消去其他标签，其余生成提升是相应 Hecke 同型空间的特征向量。固定一个容纳这些特征系统的基底层，并对它们使用归一化 Galois 表示 $N_x$。整格保证其特征多项式系数为整。将所有 $N_x(g)$ 均有根 $1$ 的特征系统组成集合 $\mathcal S$。提升的迹是扭转行的迹加上 Tate 字符串，故归一化后含平凡字符，属于 $\mathcal S$。 [Lean 源码 · 标签和基底层](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=83#L60) · [基底层的构造与局部惯性条件](/proof/notes?file=src%2FNew%2FSelmer%2FBaseLevelOfLabel.lean#l23-exists_baselevel)

**区分缺少根 $1$ 的特征系统。** 取有限支撑的正规化线性组合，令 $b_x$ 为它作用于矩阵差 $N_x(g)-1$ 所得的行列式。对于 $x\notin\mathcal S$，有某个 $g$ 使 $N_x(g)-1$ 可逆。向正规化量加入该矩阵差的一个非零固定倍数再乘整数参数，行列式是参数的多项式，最高项系数非零。先前已非零的有限多个行列式的常数项非零，因此可同时避开各自有限的坏参数。对有限个 $x$ 归纳，可使所有 $x\notin\mathcal S$ 的 $b_x\ne0$。取以这些 $b_x$ 为根的有限乘积多项式，清去系数的分母，得到整多项式 $P$。它的常数项非零，因为各 $b_x$ 都非零。这样 $P(b_x)\ne0$ 就保证 $x\in\mathcal S$。 [Lean 源码 · 同时选择正规化量和多项式](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=97#L82)

**辅助素数与 Ribet 系数。** 用圆分特征分离引理和行的标量惯性元素选取三角辅助素数。在保留系统与另一个系统模极大理想同余时，其特征多项式也系数同余。若该系统还满足 $P(b_x)\ne0$，Hecke 字符串引理便给所需的根串和整多项式补因子。对同一辅助位点将有限个补因子相乘，各因子在 $1$ 处为 $1$，故共同补因子也如此。选足够大的 $\nu$，使 $\ell^\nu$ 吸收模数条件中的固定因子，使用了 $P(0)\ne0$。现在可以应用辅助层的整性引理。其迹理想上的输入由 Ribet 行列式定理给出，关键系数 $d$ 满足 $v_\ell(M_k^3d)\le\#r B$。该引理产生一组 Hecke 对角算子本征值 $s_x$，在待保留系统上仍有 $v_\ell(M_k^3 s_x)\le\#r B$。 [Lean 源码 · 辅助素数及共同补因子](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=119#L98) · [Lean 源码 · 应用 Ribet 系数和辅助层引理](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=138#L120) · [三角辅助素数的选择](/proof/notes?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean#l24-exists_isprimetriangle) · [从特征值 $1$ 到完整 Hecke 根串](/proof/notes?file=src%2FNew%2FSelmer%2FHeckeString.lean#l68-eventually_heckepoly_eq_string_mul) · [Ribet 系数的预算](/proof/notes?file=src%2FNew%2FSelmer%2FRibetElement.lean#l122-ribet_columns) · [辅助层怎样推出整性](/proof/notes?file=src%2FNew%2FPatching%2FOnePrimeTie.lean#l190-baselevelexists_diagop_mem_ellintegralforms)

**把整性传给投影。** 使用对角算子与标签幂等算子的复合。它在生成提升上按标量作用，标量估计已由上一步保证。辅助层整性引理允许把标签下的 $y_b'$ 换成 $\operatorname{pr}_Z y_b'$，只要它们在 $P(b_x)\ne0$ 的特征系统上相同。两者之差在该标签下属于 $Z^\perp$。取基底层外的一个分裂位点，所有 $P(b_x)\ne0$ 的系统均在 $\mathcal S$ 中，其 Hecke 多项式在测试值处有根。故它们在这个差上的分量既处于测试子空间，又与该子空间正交，必为零。换用投影后，辅助层引理给出整性。把局部规范和配对中的类自同构数换到共同整数 $M_k$，得到所需的 $M_k^3$ 倍配对为整。由待保留本征值的范数下界 $|\iota_\ell(s_x)M_k^3|_\ell\ge\exp(-\#r B\log\ell)$，Gram 行列式引理即给目标界。 [Lean 源码 · 测试形式和投影](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=162#L139) · [Lean 源码 · 共同整数和配对整性](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=166#L163)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FDenominatorBound.lean&view=source&end=166#L47)
