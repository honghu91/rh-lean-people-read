# 闭浸入分解、关系下降和常值函数

### L15 le_ker_iff_factors

若 $I\subseteq\ker\gamma$，商环泛性质给出 $S/I\to B$，取谱便得分解。反过来，分解使 $\gamma$ 等于先取商再施以分解箭头所诱导的环映射，$I$ 在商中已变成零，故被 $\gamma$ 消去。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=17#L15)

### L22 exists_ideal_le_ker_iff_factors

沿 $a:\operatorname{Spec}S\to X$ 拉回闭浸入 $i$。拉回仍为闭浸入，因此等同于某个 $\operatorname{Spec}(S/I)\to\operatorname{Spec}S$。若 $i$ 局部有限表示，拉回也如此，商映射是满射的有限表示环映射，故其核 $I$ 有限生成。对任意 $\gamma:S\to B$，拉回的泛性质将经 $i$ 的分解等同于经这个闭子概形的分解，再由 L15 把后者改写为 $I\subseteq\ker\gamma$。 [通过闭子概形分解的核判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean#l15-le_ker_iff_factors) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=29#L22)

### L36 exists_hom_of_rel

在 $A$ 上取筛 $D$，由有一个相关 $W$ 点的所有箭头 $y:T\to A$ 组成。关系在拉回下保持，故它是筛。题设的 fpqc 覆盖包含在筛内，所以 $D$ 在典范拓扑中覆盖。若 $R(x,y)$ 和 $R(x',y)$，由相减得 $R(x-x',0)$。核条件和 $f$ 的加法性给 $f(x)=f(x')$。因此在每个 $D$ 的箭头 $y$ 上可以指定 $f(x)$，其值与相关见证无关。拉回稳定性保证这些值在重合的拉回上相等。可表层的粘合性质给 $F:A\to B$，并使每个相关对都满足 $F(y)=f(x)$。

为验证加法，在 $A\times_S A$ 上分别沿两投影的和及第二投影拉回 $D$，取这两个覆盖筛的交。在此覆盖上的每个测试中，取 $x,x'$ 分别与 $y+y'$、$y'$ 相关。相减给 $x-x'$ 与 $y$ 相关，故
$F(y+y')=f(x)=f(x-x')+f(x')=F(y)+F(y')$。
可表层的分离性把该等式传到整个 $A\times_S A$，所以 $F$ 是加法同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=49#L36)

### L55 HasConstFunctions

要求任一全局正则函数 $c$ 在任意测试环 $B$ 的两点上取同一值，只要两点沿 $s$ 的复合相等。取值用对应的全局截面评价映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=56#L55)

### L60 hasConstFunctions_of_isPullback

$A$ 整且真，因此 `isField_of_universallyClosed` 给 $\Gamma(A,\mathcal O_A)$ 为域。零截面给从此域到 $k$ 的单射，并左逆于结构映射 $k\to\Gamma(A,\mathcal O_A)$。因此结构映射也是满射。底换映射 $k\to C$ 平坦，因为 $k$ 是域。用 `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right` 及 `isIso_pushoutSection_iff`，由底空间仿射和 $A$ 准紧、准分离，得到全局截面的推出，其中 $\Gamma(A)$ 与 $C$ 沿 $k$ 推出到 $\Gamma(X)$。满射所给的范畴满态射在推出下保持，所以从 $C$ 到 $\Gamma(X)$ 的箭头为满态射。两点在底上相等使它们的评价映射在 $C$ 上相等。用该满态射消去，知两个评价映射相等，故全局函数在这两点上同值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=69#L60)
