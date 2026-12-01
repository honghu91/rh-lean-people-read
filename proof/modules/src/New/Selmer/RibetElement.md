# Ribet 行列式的系数预算

### L36 rowBudget

设 $X$ 为奇部分长度定理给出的整数，$c_\ell=v_\ell(D.\mathrm{chosenGroupOrder})+2^{-\ell}$。每单位行秩的预算定义为

$$
B_\ell=D.h_2^{27}\big(c_\ell+v_\ell(X)\big)+4D.f\,\operatorname{loss}(D,\ell).
$$

第一项控制全局和辅助位点成本，第二项控制 $\ell$ 上各块的晶体缺陷。 [奇部分的长度界](/proof/notes?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean#l69-exists_length_shaodd_le) · [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=37#L34)

### L42 obeyingCocycles.mem_selmerModule

设模非零截断元 $a$ 的余循环 $c$ 满足所有矩阵差关系及附加关系 $L$，且各列 $u_x$ 连续、在允许集外非分歧。图子表示引理给出 $k$，使所有点 $((u_x(g)-1)_x+a^kv,c(g))$ 都进入同一个子表示，且第一坐标投影单射。若 $g$ 属于允许集外的惯性群，则每个 $u_x(g)=1$。取 $v=0$，和单位元对应的图点比较，得到 $c(g)=0$。 [图子表示的证明](/proof/notes?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean#l22-obeyingcocyclesexists_graph_subrepresentation) · [Lean 源码 · 惯性消失](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=48#L42)

固定 $g$，用所有 $u_x$ 的连续性和有限列族，取使 $u_x(h)\equiv u_x(g)\pmod{a^k}$ 的开邻域。可选择图点中的 $v$ 使两点的第一坐标相同，故 $c(h)=c(g)$。由此 $c$ 局部常值。再加上一余循环恒等式、惯性消失和附加关系，正好满足 Selmer 模的定义。 [Lean 源码 · 局部常值和成员判据](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=50#L47)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=50#L42)

### L55 isTraceIdeal_withConjInv

对每个辅助位点的原惯性与 Frobenius 元素，再加入共轭逆元，并让两份都用同一个变量。对任意指数 $i$，共轭自对偶把 $\operatorname{tr}u((a^{-c})^i g)$ 写成 $\operatorname{tr}u(a^i(g^c)^{-1})$ 乘圆分特征的因子，循环不变性允许在迹内调整乘积次序。在惯性元素上，这个因子只依赖 $g$。在 Frobenius 元素上，多出的幂因子模 $\ell^\nu$ 同余于 $1$，因为辅助位点的范数满足模数条件。 [Lean 源码 · 新元素的迹](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=63#L52)

因此共轭逆元对应的关系等于原关系乘一个圆分标量，再加若干 $\ell^\nu$ 倍的迹。两部分均属于原迹理想，变量和特征多项式的条件保持，故增添共轭逆元后仍有迹理想条件。 [Lean 源码 · 新的理想生成关系](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=70#L64)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=70#L55)

### L80 sum_blockLoss_le

设列族具有统一的跳跃、额外层和归一化适配标签，标签另乘 $(X-1)^t$。在充分大的整系数环上，指定一列由秩 $r$ 的行块和 $t$ 条 Tate 线直和组成，且行块在 $\ell$ 上各分解群与原行的稳定格一致。限制到各分解群，列的局部类型和跳跃给出共同晶体测试类，块的等变嵌入使各块属于同一类。在指定分歧素数上，惯性标签的根给共同的温和消去多项式。其他 $\ell$ 上的位点具有晶体性。被分解的列嵌入这些块的直和，因而其每个实际跳跃至少出现在一个块中。 [惯性标签给共同消去多项式](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l40-exists_inertia_eigenvalues) · [Lean 源码 · 逐位点识别块](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=110#L80)

全局晶体关系是各分解群关系的交，因此相对长度至多局部缺陷之和。局部对偶引理把块的扭性余循环缺陷界为 Tate 对偶的杯积缺陷。于是对位点 $v$，行块付出至多 $I_v r\operatorname{loss}$，每条 Tate 线付出至多 $I_v\operatorname{loss}/D.t$，其中 $I_v$ 是完备化群的指标。各位点对应的复嵌入集两两不交，$\sum_v I_v\le2D.f$。又 $t\le D.t$、$r\ge1$，所以总预算至多

$$
(2D.f)\big(r+t/D.t\big)\operatorname{loss}\le4rD.f\,\operatorname{loss}.
$$

[完备化群指标与复嵌入数](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l98-iscompletiongroupindex_eq_card_range) · [Lean 源码 · 局部对偶与总和](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=114#L98) · [扭性余循环的局部对偶界](/proof/notes?file=src%2FNew%2FSelmer%2FRowBalanced.lean#l73-rellength_obeyingcocycles_le) · [一个位点的完整估计](/proof/notes?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean#l15-block_defect_le_at_place)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=114#L80)

### L122 ribet_columns

设 $\mathcal X$ 为真正提升的指标集。归一化列的迹是扭转行的迹加 $t$ 个 Tate 字符的迹。给定适配标签、预算内的辅助扭转、三角素数及迹理想，且各 Hecke 补因子在 $1$ 处取 $1$。取截断指数 $m_0>\lfloor D.r B_\ell\rfloor$。固定 $\pi\in\mathcal X$，用 $\gamma_\pi$ 和 $y_\pi$ 表示该行的 Selmer 长度见证。用三角素数给出的字符分离元素 $a$ 和有限支撑系数 $\theta_g$ 定义

$$
\omega=[\gamma_\pi a]-y_\pi[a]+\ell^{m_0+D.h_2h}\sum_g\theta_g[g],
\qquad
\beta_x=\det\sum_g\omega_g\big(u_x(g)-1\big).
$$

要在含辅助变量 $X_j$ 的迹理想中，得到乘子 $f$ 使 $f\beta$ 落入该理想，并使 $f$ 在真正提升的分量上无严格整除 $\prod_jX_j$ 的项，其在 $\pi$ 的该次数系数 $d$ 满足 $v_\ell(D.\mathrm{chosenGroupOrder}^3d)\le rB_\ell$。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=133#L116) · [Ribet 元素的定义](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l75-isribetelement)

**把列写成统一的整矩阵代数。** 选足够大的系数环，容纳所有列格、迹理想的补因子系数及行的长度见证。在 $x\in\mathcal X$ 上，行的全矩阵张成用矩阵单位检测行块，再检查 Tate 线，得到候选块对角表示的迹非退化性。用两表示的迹相等和迹形式上的共轭引理，将列的格选成扭转行块与 Tate 线的直和。其他列任取已存在的整格。这样把全族写在同一系数环上，同时保留所有特征多项式和迹条件。 [Lean 源码 · 选择整格并按迹分解](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=169#L134)

**建立一阶引理的局部关系。** 三角素数给 Tate 字符在 $a$ 处的分离整除性。把辅助惯性和 Frobenius 元素的共轭逆元纳入迹理想，仍用原位点的变量。各补因子在 $1$ 处取 $1$，而 Tate 字符的 Frobenius 值模 $\ell^\nu$ 同余于 $1$，故补因子的相应取值也同余。在扭转辅助位点，惯性矩阵由 $(X-1)(X-\psi(g))$ 消去。在指定分歧素数的非 $\ell$ 位点，惯性根的阶整除某个 $q^d-1$，进而整除 $M_k=D.\mathrm{chosenGroupOrder}$，所以可用 $X^{M_k}-1$ 消去。两种多项式各去掉一个 $X-1$ 因子，余因子在 $1$ 处的成本分别由 $v_\ell(\psi(g)-1)$ 和 $v_\ell(M_k)$ 控制。 [共轭逆元的迹理想条件](/proof/notes?file=src%2FNew%2FSelmer%2FRibetElement.lean#l55-istraceideal_withconjinv) · [群阶吸收剩余域幂差](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l15-g_pow_sub_one_dvd_chosengrouporder) · [Lean 源码 · 迹理想、字符分离和消去关系](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=204#L171)

**逐块估计长度。** 对行块模 $\ell^{m_0}$ 的余循环，施加全体晶体关系，并要求在 $\gamma_\pi$ 和三角惯性上为零。图子表示给原允许集外的非分歧，再由三角惯性值为零移除三角位点的分歧，故所得模包含在假设的短 Selmer 模内。加入晶体关系所失去的长度由块缺陷界控制。两项的归一化和至多 $r B_\ell<m_0$，得到一阶引理的严格截断条件。对 Tate 线，按三角素数所给次序施加关系，将剩余长度交给奇部分的 $X$ 的赋值界。 [Tate 扭转的三角关系估计](/proof/notes?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean#l28-hastrianglecost_tatetwist) · [Lean 源码 · 行和 Tate 块的长度](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=210#L184)

应用一阶 Ribet 引理，得到 $f$ 以及完整平方自由单项式处的系数 $d$，且它的严格因子对应的系数都为零。真正提升有平凡 Tate 线，故每个矩阵差在该线上为零，$\beta$ 也在这些提升上为零。将局部惯性、三角素数、奇部分及共同整数的赋值成本相加。用选定位点数界、辅助惯性预算、$h\le v_\ell(D.\mathrm{chosenGroupOrder})$ 及 $t\le D.t$ 后，系数比较用到 $4+D.t(2+10D.f+6D.h_2^{22})+D.h_2^{22}+D.h_2\le D.h_2^{27}$，合得 $rD.h_2^{27}(c_\ell+v_\ell(X))$。块缺陷总成本至多 $4rD.f\,\operatorname{loss}(D,\ell)$。因此 $v_\ell(D.\mathrm{chosenGroupOrder}^3d)\le rB_\ell$。 [Lean 源码 · 最终赋值预算](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=223#L209) · [一阶 Ribet 引理](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l91-ribet_first_order)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=223#L122)
