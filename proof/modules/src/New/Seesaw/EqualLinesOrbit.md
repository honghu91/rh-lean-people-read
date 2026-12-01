# 适应格基的弦赋值与 Bessel 轨道

把格的基指标分为次数零块 $X$ 与长度 $s$ 的弦。弦的第 $i$ 个向量次数为 $s-1-2i$，且只与反向指标 $\operatorname{rev}(i)=s-1-i$ 配对。为了写分块三角矩阵，将 $X$ 的指标共同排序为 $2s$，弦指标 $i$ 排为 $4i+1$。记 $F$ 为次数非负的弦指标，即 $i\le\operatorname{rev}(i)$。 [Gram 矩阵和次数](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l22-gradedgram "从这组定义或引理的第一条中文小节开始") · [三角排序及适应格基的条件](#l18-flagorder "从这组定义或引理的第一条中文小节开始")

## 适应基及其可比较的量

### L18 flagOrder

用分次的指标双射将格基划成次数零块和弦。将弦的第 $i$ 个指标标为 $4i+1$，次数零块的全部指标共同标为 $2s$。各弦指标的标签互异，并与次数零块的偶数标签分开。 [Lean 源码 · 指定分块三角性使用的顺序](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=18#L16)

### L24 mul_apply_string_of_blockTriangular

设 $A,B$ 对上述排序均为分块上三角矩阵。计算同一弦指标 $i$ 的对角元 $(AB)_{ii}$。若项 $A_{ij}B_{ji}$ 非零，三角性要求 $j$ 的排序同时不小于和不大于 $i$ 的排序，故两者相等。弦指标的排序彼此不同，也与 $X$ 的偶数排序不同，所以只能有 $j=i$。因此 $(AB)_{ii}=A_{ii}B_{ii}$。 [Lean 源码 · 弦指标的排序唯一，矩阵乘积只保留对角项](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=27#L22)

### L31 Grading.IsAdaptedBasis

称 $b$ 为格 $x\widehat{\mathcal O}_E^\iota$ 的适应基，如果 $b$ 按指定顺序分块上三角，$b^{-1}x$ 为整可逆矩阵，且每个弦坐标的对角元等于指定的 $\beta_i$。第二项保证两组列张成同一个整格。 [Lean 源码 · 三角性、整换基和弦对角元](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=34#L29)

### L38 Grading.IsAdaptedAt

对有限群点 $y$，先在原空间的有限标架 $x_f$ 中表示其格，即取 $x_fy$ 的列张成的格。对这个格使用适应基条件。 [Lean 源码 · 在有限点给定的格上实例化适应基](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=38#L36)

### L42 Grading.HasNearLines

给定尺度 $a$、位点集 $Q$、整数 $n,k$。要求存在适应基，其第 $i$ 个弦对角元 $\beta_i$ 的对数赋值接近 $(a/\bar a)^n c_i$ 的赋值。奇长弦取 $c_i=1$，偶长弦的前半取 $a^{-1}$、后半取 $\bar a$。在 $Q\cup\bar Q$ 内允许绝对误差 $k$，在其余位点要求赋值完全相等。 [Lean 源码 · 对每个弦指标和位点限定赋值差](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=44#L40)

### L46 Grading.exists_isAdaptedAt

写 $M=V.x_{\!f}y$，它可逆。将整本原矩阵引理用于 $M^{-1}$，得到分块三角的可逆矩阵 $b$，使 $M^{-1}b$ 整且有整左逆。因为矩阵为方阵且在有限阿代尔中可逆，整左逆就是它的逆。所以 $b^{-1}M$ 整可逆，$b$ 的列生成 $M$ 的格。对每个弦指标，$b$ 与 $b^{-1}$ 的分块三角性给出它们的对角元乘积为 $1$。所以 $b$ 的弦对角元是有限 idèle，可作为适应基的 $\beta_i$。 [引用引理 · 右乘分块三角矩阵得到整本原矩阵](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean 源码 · 将该引理用于格基的逆并定义 $\beta_i$](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=49#L46)

### L54 Grading.IsAdaptedAt.gram_string_entry

设 $b$ 是适应于 $y$ 的基，$k=(b^{-1}V.x_{\!f}y)^{-1}$。于是 $b=V.x_{\!f}yk$，而 $V.x_{\!f}y$ 把标准酉形式等距映到有理坐标的 Gram 矩阵 $J$，所以 $b^*Jb=k^*k$。当 $j\le\operatorname{rev}(i)$ 时，展开 $(b^*Jb)_{ij}$。第 $i$ 列的弦分量只在编号不大于 $i$ 的位置出现，第 $j$ 列同理。两个弦分量发生非零配对必须有编号和 $s-1$。因为 $i+j\le s-1$，这只可能由两个对角元贡献。两个列也无法同时在 $X$ 上有分量，否则 $4i+1$ 与 $4j+1$ 都至少为 $2s$，推出 $i+j>s-1$。因此

$$
(k^*k)_{ij}=J_{ij}\,\bar\beta_i\beta_j .
$$

[Lean 源码 · 用 Gram 等式与分块三角性只保留弦对角项](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=60#L54)

### L62 Grading.IsAdaptedBasis.inv

若 $b$ 是分块三角的，则 $b^{-1}$ 也是分块三角。对弦指标，乘积公式给出 $(b^{-1})_{ii}\beta_i=1$，所以弦对角元是 $\beta_i^{-1}$。而 $b^{-1}$ 对它自身的格的换基矩阵是单位。故 $b^{-1}$ 与 $\beta^{-1}$ 给出所需的适应基。 [Lean 源码 · 用逆的三角性和对角乘积公式](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=64#L62)

### L68 Grading.IsAdaptedBasis.ideleLogVal_le

设 $b,b'$ 分别适应于 $g,g'$，并且在 $w$ 处 $g^{-1}g'$ 的矩阵元整。由于

$$
b^{-1}b'=(b^{-1}g)(g^{-1}g')\bigl((b')^{-1}g'\bigr)^{-1},
$$

而两侧换基矩阵均整可逆，右侧在 $w$ 处整。它的第 $i$ 个弦对角元是 $\beta_i^{-1}\beta'_i$，故其乘法赋值至多 $1$。取相应的整数对数，得到 $\operatorname{logval}_w(\beta'_i)\le\operatorname{logval}_w(\beta_i)$。 [Lean 源码 · 以适应基比较两个格并取弦对角元](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=73#L68)

### L75 Grading.IsAdaptedBasis.ideleLogVal_eq

若 $g$ 与 $g'$ 在 $w$ 的分量相同，两种方向的局部换基矩阵均为单位矩阵。将上一条用于两个方向，两个弦对角赋值互相不大于对方，因而相等。 [Lean 源码 · 双向应用局部比较](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=77#L75)

## 从弦赋值构造有限 Bessel 移动

### L84 Grading.IsAdaptedAt.exists_mem_besselFin

设 $E$ 稳定无分歧。设 $x,x'$ 有适应基 $b,b'$，且每个 $i\in F$ 的弦对角元逐位点赋值相同。于是对 $i\in F$，比值 $\beta_i/\beta'_i$ 是整 idèle 单位。用此比值缩放 $b'$ 的对应列，格及三角性都保持，且两组基在 $F$ 上的对角元精确相等。 [Lean 源码 · 以整坐标缩放使指定弦对角元相同](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=92#L81)

写 $k=(b^{-1}V.x_{\!f}x)^{-1}$，$k'=((b')^{-1}V.x_{\!f}x')^{-1}$。两者都整可逆，因此截取 $F$ 对应的列后仍有整左逆。对 $i,j\in F$ 有 $j\le\operatorname{rev}(i)$，所以两组列的 Gram 矩阵由前面公式和相同的对角元确定，彼此相等。应用整 Witt 延拓引理，得到整酉矩阵 $u$，将 $k$ 的这些列送到 $k'$ 的相应列。 [引用引理 · 相同 Gram 的整本原框架可由整酉矩阵匹配](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l42-witt_%C3%B4) · [Lean 源码 · 验证子框架本原并应用整 Witt 延拓](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=98#L93)

令 $R_0$ 为 $x'u x^{-1}$ 在有理坐标中的矩阵。列等式表明对每个 $i\in F$，$R_0$ 将 $b$ 的第 $i$ 个弦列送到 $b'$ 的对应列。因 $4i+1<2s$，这两列只含第 $0,\ldots,i$ 个弦向量，且在第 $i$ 个向量处系数同为 $\beta_i$。因此 $R_0$ 保持由前 $i+1$ 个弦向量张成的旗标，在相邻商上为恒等。对每个次数非负的弦基向量，$R_0$ 与恒等的差于是只含次数更高的弦向量。由有限 Bessel 群判据，所取 $u\in K_f$ 满足 $x' u x^{-1}\in\operatorname{besselFin}$。 [有限 Bessel 群的条目判据](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l117-gradingmem_besselgroup_iff_sub_one) · [Lean 源码 · 用格基的比较验证 Bessel 群的矩阵条件](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=106#L99)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean&view=source&end=106#L84)
