# 分裂的复合、零项换基与双曲分解

### L25 Space.ratMap_mul_toAdele

设有理矩阵 $i$ 的阿代尔坐标是 $X_V^{-1}iX_{V_0}$。乘 $X_{V_0}^{-1}k$ 时，中间标架相消，得到 $X_V^{-1}(ik)$，其中有理矩阵逐项嵌入阿代尔。 [Lean 源码 · 消去中间标架](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=26#L25)

### L28 Space.ratMap_mul_ratMap

两有理线性映射的阿代尔坐标相乘时，中间空间的标架与逆相消。故先在有理坐标下复合再换标架，等于先分别换标架再复合。 [Lean 源码 · 合并复合映射的阿代尔坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source#L28)

### L30 Space.map_mulVec_mem_ratVectors

有理向量 $v$ 的阿代尔像逐项嵌入。对有理矩阵 $c$，逐项嵌入保加法和乘法，因此阿代尔矩阵 $c$ 作用后的向量是有理向量 $cv$ 的像。 [Lean 源码 · 用坐标嵌入的矩阵乘法相容性](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=31#L30)

### L38 Space.Splitting.comp_kAdelic

复合分裂的有理 $k$ 标架由第一步的 $k$ 和第二步的 $k'$ 经余空间嵌入 $i$ 后的列组成。逐块换到标准阿代尔坐标，得拼接的 $k_{\mathbb A}$ 与 $i_{\mathbb A}k'_{\mathbb A}$。 [Lean 源码 · 对复合标架的两个列块分别换坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=39#L37)

### L44 Space.Splitting.zeroTerm_comp

对给定余空间坐标，复合分裂的零项是沿 $k_{\mathbb A}b+i_{\mathbb A}k'_{\mathbb A}b'$ 取加法商平均。两组坐标上的有理周期格的直积，就是复合分裂的有理格。由有理点积商和 Haar 概率测度的相容性，这一平均等于先沿 $b$ 平均、再沿 $b'$ 平均。于是 $Z_{D\circ D'}=Z_{D'}Z_D$。 [数学证明 · 乘积商空间的两次平均](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l60-quotmean_quotmean) · [Lean 源码 · 将复合零项展成两组商坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=47#L41)

### L52 Space.Splitting.zeroTerm_congr

设两分裂的余空间嵌入相同，且 $k^*Jk'=0$。在第一分裂的坐标中，$k'$ 与 $k$ 正交使其 $l$ 分量为零。又因为 $k'$ 与公共余空间正交，其余空间分量也为零，所以 $k'$ 的列在 $k$ 的列空间内。反向用同一论证，得到两列空间相等。两组坐标之间于是有互逆有理换基，保持有理周期格。固定相同的余空间参数后，对加法商取 Haar 概率平均，沿该换基作换元就给出相同的零项算子。 [数学证明 · 有理商的平均换坐标](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l70-quotmean_comp) · [Lean 源码 · 用交叉正交条件建立坐标互逆](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=58#L49)

### L65 Space.exists_splitting

设 $k$ 是有左逆的有理全各向同性标架，有 $p$ 列。要把它放入完整的双曲坐标。先在任一无穷位取 $k$ 的标准坐标 $X$。它的秩为 $p$，且 $X^*\varepsilon_V X=0$。将行分为正号和负号两组，分别得到 $X_+,X_-$。各向同性给出 $X_+^*X_+=X_-^*X_-$，而二者之和为 $X^*X$，其秩是 $p$。因此两组投影都至少有 $p$ 个坐标。 [Lean 源码 · 用两个符号方向的 Gram 秩得到维数条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=75#L63)

从符号指标中各选 $p$ 个正、负坐标。用 $p$ 个双曲平面配上余下符号的标准空间，得到与 $V$ 同符号的空间。Landherr 定理给出它与 $V$ 的有理等距，因此先取得一组同秩的双曲标架。其 $k_0$ 与原给定 $k$ 都独立且 Gram 为零。再用 Witt 延拓将 $k_0$ 送到 $k$，同时搬运对偶标架和余空间，便得所求分解。 [引用引理 · 同符号空间的 Landherr 等距](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l82-spacelandherr) · [引用引理 · Witt 延拓](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l58-spacewitt) · [Lean 源码 · 取得标准模型并把标架移到给定的 $k$](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=84#L76)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=84#L65)

### L88 IsBaseAdapted

将分裂的 $l,k,\iota$ 阿代尔列并为一个矩阵。若它在每个无穷位的列是标准 Euclidean 内积下的正交归一组，且有限分量各矩阵项均整，就称该分裂适配标准坐标。 [Lean 源码 · 对拼接后的阿代尔标架施加正交与整性条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=90#L86)

### L93 removePlanes

对 $p$ 个标准双曲平面与 $V$ 的直和，取双曲空间内的两组坐标列作 $k,l$，取第二个直和因子的嵌入作 $\iota$。双曲块的两个对角 Gram 块为零、交叉块为单位矩阵，且与 $V$ 正交，于是这给出余空间为 $V$ 的分解。 [Lean 源码 · 用直和坐标给出分解的三个标架](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=94#L92)

### L96 标准去双曲平面分裂的适配性

标准双曲空间的阿代尔标架及其逆在无穷处正交、有限处整。将其与 $V$ 一侧的单位矩阵作块直和，再按分裂列的顺序重排，仍有同样性质。于是标准去双曲平面的分裂适配。 [引用引理 · 双曲标架及其逆的正交整性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l34-isorthointegral "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 对双曲标架和单位块使用直和构造](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=98#L96)
