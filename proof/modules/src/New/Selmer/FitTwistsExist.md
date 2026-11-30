# 为每个有限位点选出控制分母的扭转

## 同时控制各步提升

### L24 exists_isFitFamily

**命题。** 对任何可用数据 $D$，存在扭转族 $\theta_\iota$，其中 $\iota$ 遍历素数 $\ell$ 以及域同构 $\mathbb C\simeq\overline{\mathbb Q}_\ell$。每个扭转的层范数与相应的 $\ell$ 互素。其第 $j$ 次幂在 $1\le j\le m$ 的每一步同时满足良形式提升像和秩一提升直线的分母界，并且分歧对的逆 $L$ 值比的高度不超过 $x^{999}$。这些条件就是 `IsFitFamily`。 [条件定义](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l250-datab%E2%82%80 "从这组定义或引理的第一条中文小节开始") · [分母测试与扭转族条件](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l256-dataisfitfamily)

**在同一个嵌入处选同一个扭转。** 固定 $\iota$。对秩一比较线，用平凡特征系统的行存在性引理得到适用于所有扭转的行表示。对良形式，在固定步骤和每个实际出现的 Hecke 特征系统上用行存在性引理得到相应的行表示。两个指标族均有限。把它们合在一起，在截断模数指数 $\lfloor r\,\mathrm{rowBudget}(D,\ell)\rfloor+1$ 处应用同时缩短 Selmer 长度的扭转定理。所得一个 $\theta_\iota$ 同时控制这两个有限族及各步 $j$，并且层范数与 $\ell$ 互素。 [Lean 源码 · 两类行的准备及共同扭转的选择](/?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean&view=source&end=37#L24) · [行的通用构造](/proof/notes?file=src%2FNew%2FSelmer%2FRowsExist.lean#l29-exists_row_for_all_twists) · [为良形式选择行](/proof/notes?file=src%2FNew%2FSelmer%2FRowsExist.lean#l61-exists_hasrow_auxpair) · [共同扭转的 Selmer 长度界](/proof/notes?file=src%2FNew%2FSelmer%2FTwistForRows.lean#l14-exists_mfoldtwist_selmerlengthle)

**局部预算可以求和。** 写 $b_\ell=\mathrm{rowBudget}(D,\ell)$、$c_\ell=\mathrm{crudeUnit}(\ell,D)$，给分母取 $\beta_\ell=b_\ell\log\ell$，给分歧逆比取 $9c_\ell\log\ell$。要对每个有限素数集 $T$ 证明

$$
\sum_{\ell\in T}\beta_\ell\le B_0,\qquad
\sum_{\ell\in T}9c_\ell\log\ell\le x^{999}.
$$

按定义，$c_\ell=v_\ell(\mathrm{chosenGroupOrder})+2^{-\ell}$，而 $b_\ell$ 由 $h_2^{27}(c_\ell+v_\ell(X))$ 与 $4f\,\mathrm{loss}_\ell$ 相加得到，$X$ 是奇部分 Selmer 长度定理给出的整数。$\mathrm{loss}_\ell$ 是 $g_{\rm Prod}$ 和阶乘及有限整数乘积的赋值按固定系数相加。对每个出现的整数 $M$，用素因数分解给出 $\sum_{\ell\in T}v_\ell(M)\log\ell\le\log^+M$。几何尾项由 $\log\ell\le\ell$ 和 $\sum_{n\ge1}n2^{-n}=2$ 控制。对 $X$ 用奇部分长度界，再以类数的粗界和判别式控制其中的类数。把阶乘、有限乘积放宽为其最大因子的幂后，数据的尺度比较把 $b_\ell$ 的两部分分别控制在 $B_0/2$ 内，并给 $9c_\ell$ 的总和界。 [局部预算定义](/proof/notes?file=src%2FNew%2FSelmer%2FRibetElement.lean#l36-rowbudget) · [阶乘和局部损失](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l74-lambdaloss "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 对有限素数集求和](/?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean&view=source&end=54#L38) · [类数粗界的证明](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean)

**把 Selmer 长度界送到所需子空间。** 固定 $j$。对每个良 Hecke 特征形式和良标签，其提升有对应的行及刚选的 Selmer 长度见证。由良形式提升的像分解，这些提升张成需要控制的空间，所以可应用分母引理，给出参数 $\beta_\ell$ 的分母界。对秩一提升，直线由相应的独立生成元张成，秩一行应用同一引理给出相同的分母参数。最后对分歧逆比，来自共同扭转的局部界是 $e^{9c_\ell\log\ell}$，以 $1$ 作共同辅助数并用上面的第二个求和界，得到 $x^{999}$ 的高度上界。因此逐嵌入选择的族满足全部条件。 [良形式提升的像分解](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l75-datarange_goodlift_le) · [由 Selmer 长度推出分母界](/proof/notes?file=src%2FNew%2FSelmer%2FDenominatorBound.lean#l47-denominatorle_rowbudget) · [Lean 源码 · 组装 `IsFitFamily`](/?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean&view=source&end=65#L55)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean&view=source&end=65#L24)
