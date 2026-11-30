# 行空间的维数与质量

## 参数的次序

### L10 Data.decrPosition_paramW

`decrPosition` 计数参数中严格大于给定项的项数。`paramW` 随 `basisNumber` 严格递减，因此大于第 $i$ 项的恰是编号严格小于 $\mathrm{basisNumber}(i)$ 的项。编号给出到 $\{0,\ldots,r-1\}$ 的双射，故项数是 $\mathrm{basisNumber}(i)$。 [严格次序](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l42-datacard_filter_basisnumber "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 应用编号计数](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=11#L10)

## 用质量控制维数

### L15 Data.finrank_rows_le_mass

**命题。** 记 $D_0=\dim_{\mathbb C}\mathcal R$，$\deg_{\rm B}$ 为 Bessel 系统的度数乘积，$\mathrm{mass}_r$ 为 $\mathcal O_E^r$ 所属格属的质量。则 $D_0\le|\mathcal G|\deg_{\rm B}\,\mathrm{mass}_r$。

**证明。** 用交换良形式的迹恒等式，将 $\mathcal R$ 的维数换成某一步 $W_j$ 上良形式的维数。这个空间包含于该步的全层形式空间，故只需界全空间的维数。参数的间隙条件给出相应的 Harish–Chandra 权。标准模型下的形式等价将全空间识别为此权的代数形式空间。 [良形式维数转移](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l116-datafinrank_rows_eq_finrank_goodforms) · [Lean 源码 · 通过参数构造代数形式等价](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=21#L17)

选择层的稳定子平凡，故全空间的维数是双陪集个数乘以每个双陪集上的权表示维数。双陪集数等于该层对常量 $1$ 的加权类和。由层指数公式，这一类和是 $|\mathcal G|$ 乘以最大紧层的类和，后者就是 $\mathrm{mass}_r$。权表示维数由各无穷位的形式度数相乘给出，参数匹配将此乘积识别为 $\deg_{\rm B}$。三个因子相乘即得上界。 [层空间的维数公式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l134-finrank_levelspace_smoothformrep) · [稳定子平凡时的加权类和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l108-card_classes_eq_classsum) · [标准格的质量公式](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l182-classsum_stdratpoints_eq_mass) · [Lean 源码 · 双陪集数、质量与形式度数](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=25#L21)

[Lean 源码](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=25#L15)
