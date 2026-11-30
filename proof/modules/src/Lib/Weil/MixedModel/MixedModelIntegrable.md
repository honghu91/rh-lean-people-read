# 混合系数的连续性与可积性

混合系数由沿双曲标架取商平均构造。 [数学证明 · 零项的构造](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l535-spacesplittingexists_zeroterm) · [数学证明 · 有理混合系数的求和界](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le)

### L15 Space.Splitting.continuous_mixedTerm

混合系数 $f[x]$ 是先按 $l x$ 作 Heisenberg 平移，再应用有界零项算子所得。参数到 $l x$ 连续，Heisenberg 作用连续，取零项也连续，故 $x\mapsto f[x]$ 连续。 [Lean 源码 · 复合 Heisenberg 平移和零项算子](/?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean&view=source&end=16#L15)

### L20 Space.Splitting.integrable_mixedTerm

把 $\|f[x]\|$ 的全阿代尔积分展开成在加法商 $\mathbb A_E^p/E^p$ 上对周期化和的积分。固定 $x$，混合模型作用律说明

$$
\sum_{\xi\in E^p}\|f[x+\xi]\|
=\sum_{\xi\in E^p}\|(\varrho(lx)f)[\xi]\|
\le M\|\varrho(lx)f\|=M\|f\|.
$$

中间一步用有理混合系数的统一求和界，最后一步用 Heisenberg 平移保持数据范数。加法商测度有限，故全阿代尔范数积分有限。加上上一条的连续性，得到向量值函数可积。 [数学证明 · 轨道积分的展开原理](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l91-lintegral_orbitmeasure_lintegral) · [引用引理 · 零项混合系数的和界](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Lean 源码 · 用均匀格点和界积过整个加法商](/?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean&view=source&end=25#L18)
