# Hermitian 标架、酉相似群与反射

## 有限标架及其换基

### L17 CMBase

`CMBase E` 继承 CM 型的数据，包括为每个无穷位 $w$ 指定复嵌入 $\Phi_w$。它还要求无穷位类型有至少两个不同元素，并指定其中一个位 $v_0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L17)

### L27 AdelicTorsion

标准整格 $\widehat{\mathcal O}_E^n$ 对加法与 $\mathcal O_E$ 的标量乘法封闭，取商得到 $\mathcal O_E$-模 $\mathbb A_{E,f}^n/\widehat{\mathcal O}_E^n$。当坐标指标集有限时，每个向量的所有有限阿代尔坐标可由同一个非零有理整数乘为整向量。因此每个商类都被非零整元消去，商模是挠模。 [对有限族统一清除分母](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean 源码 · 整格子模及商模结构](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=28#L25)

### L35 IsFrameFor

令 $\beta_f$ 是 $\beta$ 经 $E\to\mathbb A_{E,f}$ 的逐项像。称 $x$ 为 $\beta$ 的标架，条件是存在 $\widehat{\mathbb Z}^{\times}$ 中的 $\varepsilon$，使 $x^*\beta_f x$ 等于将 $\varepsilon$ 传入 $\mathbb A_{E,f}$ 后乘以单位矩阵。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L35)

### L39 IsScalarFrame

对有理数 $c$，标量标架要求 $c>0$，且 $x$ 是将 $c$ 送入 $E$ 后所得标量矩阵 $cI$ 的标架。因此标架等式为 $cx^*x=\varepsilon I$，其中 $\varepsilon$ 来自 $\widehat{\mathbb Z}^{\times}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L39)

### L43 IsFrameFor.mul_iff

设 $x^*\beta x=\varepsilon I$，$\varepsilon$ 是 $\widehat{\mathbb Z}$ 的单位。对可逆有限矩阵 $g$，计算得

$$
(xg)^*(c\beta)(xg)=\varepsilon c\,g^*g .
$$

左端是有理整单位乘 $I$，当且仅当 $c\,g^*g$ 是有理整单位乘 $I$，因为可在单位群内乘或除以 $\varepsilon$。所以 $xg$ 是 $c\beta$ 的标架恰等价于 $g$ 是 $cI$ 的标架。 [Lean 源码 · 用原 Gram 等式换基并约去单位](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=46#L41)

### L52 abelianDim

定义 $\operatorname{abelianDim}$ 为矩阵指标的基数乘以 $E$ 的无穷位数。对 CM 域，后者等于极大全实子域的有理数域次数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L52)

### L56 GU

酉相似群由存在正有理数 $c$ 使 $c\,g^*g=\varepsilon I$ 的有限可逆矩阵组成，$\varepsilon$ 是有理整单位。单位矩阵取 $c=\varepsilon=1$。若还有 $d\,h^*h=\delta I$，则 $(h^{-1})^*h^{-1}=(d/\delta)I$，所以

$$
\frac c d(gh^{-1})^*(gh^{-1})=(\varepsilon/\delta)I.
$$

$c/d>0$，$\varepsilon/\delta$ 仍为整单位。因而该集合含单位元并对 $gh^{-1}$ 封闭，确为子群。 [Lean 源码 · 用正有理标量与整单位验证子群条件](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=58#L54)

### L62 GUPlus

在酉相似群中再要求逆矩阵的各项都整。单位矩阵满足该条件。若 $g^{-1},h^{-1}$ 都整，则 $(gh)^{-1}=h^{-1}g^{-1}$ 的各项也是整元的和及积，故仍整。这个条件给出子幺半群。它等价于 $g^{-1}$ 将标准整格映入自身，也等价于 $g$ 的像格包含标准整格。 [Lean 源码 · 酉相似群与整逆矩阵条件的交](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=63#L60)

### L71 torsionClass

在 $(\mathbb A_{E,f})^n$ 中，整向量 $(\widehat O_E)^n$ 是一个 $O_E$-子模。由 `Submodule.mkQ` 取对此子模的商映射。它是 $O_E$-线性的，把有限阿代尔向量送到其模整向量的类。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=72#L71)

### L74 指定位点给出复数代数结构

指定的无穷位 $v_0$ 有代表嵌入 $\Phi_{v_0}:E\hookrightarrow\mathbb C$。沿这个环同态令 $E$ 在 $\mathbb C$ 上作用，就得到所用的 $E$-代数结构。 [Lean 源码 · 从指定的复嵌入构造代数结构](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L74)

## 反射与带符号标架

### L77 toFinGL

由 $E\to\mathbb A_{E,f}$ 对矩阵逐项取像，也对其逆逐项取像。环同态保持乘法及单位矩阵，因此保持两条互逆等式和矩阵乘法，得到给定的群同态。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=78#L77)

### L82 IsReflection

定义反射为存在两个向量 $u,w$ 使 $w^{\mathsf T}u=2$，且 $J=uw^{\mathsf T}-I$。此时 $Ju=u$，而 $w^{\mathsf T}z=0$ 蕴涵 $Jz=-z$。由于 $w^{\mathsf T}u=2\ne0$，这条直线和该核给出直和分解。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L82)

### L86 IsSignedFrameFor

要求 $x$ 是 $\beta$ 的标架，并在每个无穷位加入正定性。非基准位要求 $\Phi_w(\beta)$ 正定，基准位要求 $\Phi_{v_0}(\beta)J$ 正定。源码用同一个条件式选择右乘 $I$ 或 $J$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L86)

### L90 IsSignedFrame

称 $x$ 对 $J$ 有符号标架，条件是存在 $E$ 上的矩阵 $\beta$，同时满足上一条中的标架等式和所有无穷位的正定性要求。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L90)

### L94 ratConj

先经 $\Phi_{v_0}$ 将 $z$ 逐项传入复可逆矩阵群，再让它对 $J$ 作共轭作用。所得矩阵为 $\Phi_{v_0}(z)J\Phi_{v_0}(z)^{-1}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L94)

### L96 IsReflection.conj

设 $J=uw^{\mathsf t}-I$ 且 $w^{\mathsf t}u=2$。对可逆复矩阵 $z$，有 $zJz^{-1}=(zu)(w^{\mathsf t}z^{-1})-I$，且 $(w^{\mathsf t}z^{-1})(zu)=2$。所以共轭后的矩阵仍有反射定义要求的形式。 [Lean 源码 · 对列向量和行向量作相反的换基](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=98#L96)

### L100 IsFrameFor.conj_iff

矩阵乘法结合律与伴随的乘积公式给出 $x^*(z^*\beta z)x=(zx)^*\beta(zx)$。两边要求它等于同一个有理整单位乘 $I$，所以 $x$ 是 $z^*\beta z$ 的标架等价于 $zx$ 是 $\beta$ 的标架。 [Lean 源码 · 结合矩阵乘积并移动伴随](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=101#L100)

### L105 IsSignedFrame.mul

设 $\beta$ 为 $(x,J)$ 的带符号标架所见证的形式。取有理可逆矩阵 $z$ 与酉相似变换 $g$，其中 $c\,g^*g=\delta I$、$c>0$。令新形式为 $\beta'=c(z^{-1})^*\beta z^{-1}$。若 $x^*\beta x=\varepsilon I$，则

$$
(zxg)^*\beta'(zxg)=\varepsilon\delta I ,
$$

所以 $zxg$ 是 $\beta'$ 的有限标架。在 $w\ne v_0$，新形式是原正定形式经 $z^{-1}$ 换基并乘正数 $c$，仍正定。在 $v_0$ 写 $Z=\Phi_{v_0}(z)$、$B=\Phi_{v_0}(\beta)$，用 $J'=ZJZ^{-1}$ 作为新符号矩阵，则

$$
\Phi_{v_0}(\beta')J'=c(Z^{-1})^*(BJ)Z^{-1}.
$$

$BJ$ 已知正定，故右边也正定。因此新标架满足同一组符号条件。 [Lean 源码 · 变换有限标架并逐无穷位保留正定性](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=109#L103)
