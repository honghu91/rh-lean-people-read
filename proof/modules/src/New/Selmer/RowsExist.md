# 为所有扭转选同一个行表示

### L29 exists_row_for_all_twists

设未扭转辅助对的标签适配。令 $R$ 为秩 $\#r$、无额外分歧层的带标签列，其跳跃多重集记作 $J_\sigma$。假设球形 Hecke 系统 $b$ 的一次系数沿趋向每个 $g$ 的 Frobenius 滤子收敛到 $\operatorname{tr}R(g)$。以 $O.a^{-1}$ 的代数角色扭转 $R$，用整数参数 $a=(\#r-t)/2$，其中 $t=O.\mathrm{rankDiff}$。适配性保证所需奇偶性。扭转将惯性标签归一化，在 $\sigma$ 处将每个跳跃减去 $a-\operatorname{cmSign}(\sigma)O.\mathrm{weight}(\sigma)$。题设要求所得跳跃满足行型条件。由带标签列成为行的引理，得到只依赖原始 $R$ 和未扭转辅助对的行表示 $T$。 [列的扭转](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l167-islabelledcolumntwist_avatar) · [从带标签列得到行](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l67-islabelledcolumnisrow) · [Frobenius 滤子](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l58-mostfrobeniiat) · [Lean 源码 · 选定行表示](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=36#L24)

对任意扭转 $\vartheta$，取一个相应的提升本征形式，其附着表示归一化后为 $N_\vartheta$。在通常的分裂位点，球形 theta 对应给出完整的 Hecke 生成式等式，一边是提升的生成式，另一边是来源生成式与平凡部分因子的乘积。将变量置为 $0$ 读出常数归一化，再取 $0$ 处的负导数读出一次系数，因为 $\sum_i(-X)^i q^{\binom i2}T_i$ 的负导数在 $0$ 处恰为 $T_1$。代入两个代数角色在 Frobenius 上的值，来源项变成 $\vartheta_\ell^{-1}\operatorname{tr}T$ 所对应的一次系数，平凡因子的对数一次贡献为 $1+q+\cdots+q^{t-1}$。 [Lean 源码 · Hecke 生成式在零点的两次求值](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=55#L40)

沿趋近任意 $g$ 的 Frobenius 滤子取极限。提升的一次系数由附着性收敛到归一化迹。来源的一次系数由假设收敛到原表示的迹，再按上一步的扭转换成行迹。圆分特征和代数角色都连续。由极限唯一性，

$$
\operatorname{tr}N_\vartheta(g)
=\vartheta_\ell^{-1}(g)\operatorname{tr}T(g)
 +\sum_{0\le e<t}\operatorname{cyc}_\ell(g)^{-e}.
$$

同一个 $T$ 因此满足所有扭转所需的迹等式。 [Lean 源码 · 迹等式的极限](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=54#L36) · [行所满足的完整等式](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l108-hasrow)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=55#L29)

### L61 exists_hasRow_auxPair

给定在良形式中实际出现的 Hecke 特征系统 $p$，选交空间中的非零形式 $z$。良投影是有限个标签投影之和，因 $z$ 非零，至少一个良标签投影在 $z$ 上非零。将 $z$ 送到标准自守形式空间，带入无穷型参数和所选层。实现映射与局部平移及 Hecke 作用相容，所以所得形式仍有系统 $p$，并且对应标签分量仍非零。 [Lean 源码 · 选取非零形式并保留本征值](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=74#L57)

对第 $j$ 个未扭转辅助对，该良标签适配。非零的局部标签分量给相应乘积标签，球形相容和附着表示构成一个秩 $\#r$ 的带标签列。附着表示的特征多项式系数沿 Frobenius 逼近，取次高次系数的相反数即得到迹收敛。最后用参数的降序位置识别无穷型的跳跃，平移后恰是行型引理所列的多重集。于是上一结论给 $p$ 所需的行，对任意扭转都适用。 [Lean 源码 · 核对标签、迹和跳跃](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=89#L74) · [良标签对辅助对的适配性](/proof/notes?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean#l22-isapt_auxpair) · [行的跳跃计算](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l35-isrowtype_auxpair) · [所有扭转共用的行](#l29-exists_row_for_all_twists)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRowsExist.lean&view=source&end=89#L61)
