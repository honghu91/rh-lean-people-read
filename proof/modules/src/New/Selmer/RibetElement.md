# Ribet 行列式的系数预算

### L36 rowBudget

设 $X$ 为奇部分长度定理给出的整数，$c_\ell=v_\ell(D.\mathrm{chosenGroupOrder})+2^{-\ell}$。每单位行秩的预算定义为

$$
B_\ell=D.h_2^{27}\big(c_\ell+v_\ell(X)\big)+4D.f\,\operatorname{loss}(D,\ell).
$$

前半项支付全局和辅助位点的成本，后半项支付 $\ell$ 上各块的晶体缺陷。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=37#L34)

### L42 obeyingCocycles.mem_selmerModule

给定满足所有矩阵差关系的余循环 $c$，且 $c$ 满足附加关系 $L$。图子表示引理给 $k$，使点 $((u_x(g)-1)_x+a^kv,c(g))$ 都属于某个子表示，其第一坐标投影单射。若 $g$ 在允许集之外的惯性群中，则全部 $u_x(g)=1$，图点的第一坐标可取零。和单位元的图点比较得 $c(g)=0$。 [图子表示的证明](/proof/notes?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean#l22-obeyingcocyclesexists_graph_subrepresentation) · [Lean 源码 · 惯性消失](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=48#L42)

固定 $g$，用所有 $u_x$ 的连续性和有限列族，取使 $u_x(h)\equiv u_x(g)\pmod{a^k}$ 的开邻域。可选择图点中的 $v$ 使两点的第一坐标相同，故 $c(h)=c(g)$。由此 $c$ 局部常值。再加上一余循环恒等式、惯性消失和附加关系，正好满足 Selmer 模的定义。 [Lean 源码 · 局部常值和成员判据](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=50#L47)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=50#L42)

### L55 isTraceIdeal_withConjInv

对每个辅助位点的原惯性与 Frobenius 元素，再加入共轭逆元，并让两份都用同一个变量。对任意指数 $i$，共轭自对偶把 $\operatorname{tr}u((a^{-c})^i g)$ 写成 $\operatorname{tr}u(a^i(g^c)^{-1})$ 乘圆分特征的因子，循环不变性允许在迹内调整乘积次序。在惯性元素上，这个因子只依赖 $g$。在 Frobenius 元素上，多出的幂因子模 $\ell^\nu$ 同余于 $1$，因为辅助位点的范数满足模数条件。 [Lean 源码 · 新元素的迹](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=63#L52)

因此共轭逆元对应的关系等于原关系乘一个圆分标量，再加若干 $\ell^\nu$ 倍的迹。两部分均属于原迹理想，变量和特征多项式的条件保持，故增添共轭逆元后仍有迹理想条件。 [Lean 源码 · 新的理想生成关系](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=70#L64)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=70#L55)

### L80 sum_blockLoss_le

假定列族中指定一列，在选好的整格分解下由一个秩 $r$ 的行块和 $t$ 个 Tate 线块组成。对每个 $\ell$ 上位点，限制这些表示到分解群。块的嵌入和投影等变，所以各块及整列满足同一由局部类型和跳跃给出的类条件。在指定分歧素数处，从列的温和惯性特征值构造温和消去多项式。其他位点上各列都晶体。整列的每个实际跳跃来自至少一个块，因为它嵌入块的直和且投影联合单射。 [Lean 源码 · 逐位点识别块](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=110#L80)

全局晶体关系是各分解群关系的交，因此相对长度至多局部缺陷之和。局部对偶引理把块的扭性余循环缺陷界为 Tate 对偶的杯积缺陷。于是对位点 $v$，行块付出至多 $I_v r\operatorname{loss}$，每条 Tate 线付出至多 $I_v\operatorname{loss}/D.t$，其中 $I_v$ 是完备化群的指标。各位点对应的复嵌入集两两不交，$\sum_v I_v\le2D.f$。又 $t\le D.t$、$r\ge1$，所以总预算至多

$$
(2D.f)\big(r+t/D.t\big)\operatorname{loss}\le4rD.f\,\operatorname{loss}.
$$

[Lean 源码 · 局部对偶与总和](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=114#L98) · [扭性余循环的局部对偶界](/proof/notes?file=src%2FNew%2FSelmer%2FRowBalanced.lean#l73-rellength_obeyingcocycles_le) · [一个位点的完整估计](/proof/notes?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean#l15-block_defect_le_at_place)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=114#L80)

### L122 ribet_columns

设 $\mathcal X$ 是真正提升对应的列，归一化的迹是扭转行的迹加 $t$ 个 Tate 字符的迹。固定要保留的 $\pi\in\mathcal X$。取 $\gamma_\pi$ 和 $y_\pi$ 为该行的 Selmer 长度见证。以三角素数提供的字符分离元素 $a$，形成有限正规化量

$$
\omega=[\gamma_\pi a]-y_\pi[a]+\ell^{m_0+D.h_2h}\sum_g\theta_g[g],
\qquad
\beta_x=\det\sum_g\omega_g\big(u_x(g)-1\big).
$$

要在含辅助变量 $X_j$ 的迹理想中，得到乘子 $f$ 使 $f\beta$ 落入该理想，并使 $f$ 在真正提升的分量上无严格整除 $\prod_jX_j$ 的项，其在 $\pi$ 的该次数系数 $d$ 满足 $v_\ell(D.\mathrm{chosenGroupOrder}^3d)\le rB_\ell$。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=133#L116) · [Ribet 元素的定义](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l75-isribetelement)

**把列写成统一的整矩阵代数。** 选足够大的系数环，容纳所有列格、迹理想的补因子系数及行的长度见证。在 $x\in\mathcal X$ 上，行的全矩阵张成用矩阵单位检测行块，再检查 Tate 线，得到候选块对角表示的迹非退化性。用两表示的迹相等和迹形式上的共轭引理，将列的格选成扭转行块与 Tate 线的直和。其他列任取已存在的整格。这样把全族写在同一系数环上，同时保留所有特征多项式和迹条件。 [Lean 源码 · 选择整格并按迹分解](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=169#L134)

**建立一阶引理的局部关系。** 三角素数提供 Tate 字符在 $a$ 处的分离整除性。把惯性和 Frobenius 元素连同共轭逆元纳入迹理想，变量仍与原位点相同。补因子在 $1$ 处取 $1$，所以在各 Tate 字符的 Frobenius 值处也满足所需模数同余。在扭转辅助位点，矩阵被 $(X-1)(X-\psi(g))$ 消去。在指定分歧素数的非 $\ell$ 位点，惯性特征值的阶整除共同整数 $D.\mathrm{chosenGroupOrder}$，可用 $X^{D.\mathrm{chosenGroupOrder}}-1$ 消去。除去共同的 $X-1$，余因子在 $1$ 的赋值成本分别由 $v_\ell(\psi(g)-1)$ 和 $v_\ell(D.\mathrm{chosenGroupOrder})$ 控制。 [Lean 源码 · 迹理想、字符分离和消去关系](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=204#L171)

**逐块支付长度成本。** 对行块模 $\ell^{m_0}$ 的余循环，先加上所有晶体关系，再用在 $\gamma_\pi$ 和三角惯性处消失的条件。满足这些条件的模包含于假设给出的短 Selmer 模；加入关系前多出的长度由上面的块缺陷界支付。两项相加仍小于 $m_0$，这是一阶引理所需的严格截断条件。对 Tate 线，三角引理让偶部分的条件按辅助位点依次消去，剩余的奇部分由 $X$ 的赋值估计。 [Lean 源码 · 行和 Tate 块的长度](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=210#L184)

应用一阶 Ribet 引理，得到 $f$ 与 $d$，以及上述最低可能次数处的系数性质。真正提升含平凡 Tate 线，所以 $\beta$ 在它们上为零。把局部惯性、三角素数、奇部分和共同整数的赋值项相加，数据的尺度条件将它们合并进 $rD.h_2^{27}(c_\ell+v_\ell(X))$。块缺陷总项至多 $4rD.f\,\operatorname{loss}(D,\ell)$。故 $v_\ell(D.\mathrm{chosenGroupOrder}^3d)\le rB_\ell$，可用于投影分母界。 [Lean 源码 · 最终赋值预算](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=223#L209) · [一阶 Ribet 引理](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l91-ribet_first_order)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=223#L122)
