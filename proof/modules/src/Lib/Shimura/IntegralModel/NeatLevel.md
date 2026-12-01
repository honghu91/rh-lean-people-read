# 定号酉群的同余层与平凡稳定子

设 $E$ 为 CM 域。记 $x$ 为有限 adèle 矩阵，$\beta$ 为 $E$ 上的矩阵。称 $x$ 为 $\beta$ 的标架，如果 $x^*\beta x=\varepsilon I$，其中 $\varepsilon\in\widehat{\mathbb Z}^\times$。对于带符号的标架，在所有无穷位 $w\ne v_0$ 要求 $\Phi_w(\beta)$ 正定，在指定位置 $v_0$ 要求 $\Phi_{v_0}(\beta)J$ 正定。这里 $J$ 是指定的复矩阵。 [有限标架定义](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l35-isframefor "从这组定义或引理的第一条中文小节开始") · [无穷位的正定条件](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l86-issignedframefor "从这组定义或引理的第一条中文小节开始")

同一个有限标架在乘矩阵后对应的形式，由直接展开 Gram 矩阵得到。 [数学证明 · 有限标架的换基公式](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l43-isframeformul_iff)

## 分裂位点及三元组作用

### L26 IsSplitPrimeToDisc

要求存在 $b\in\mathbb Z$，使 $x=c_0(d)-b=(1+\sqrt{-d})/2-b$ 落在有限位 $u$ 的素理想中，并且 $x,\bar x$ 互素。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=27#L26)

### L31 IsSplitPrimeToDisc.star_ne_and_prime_norm

设二次域中有 $x=c_0-b\in w$，且 $x,\bar x$ 互素。若 $w=\bar w$，则 $w$ 也含 $\bar x$，不可能同时包含互素的两元。因此 $w\ne\bar w$。设 $p$ 是下方的有理素数，在 $p$ 上方已有两个不同共轭素理想。二次域的素理想分解公式说明两者的剩余域大小都为 $p$，并且它们是全部上方位点。 [数学证明 · 二次域中的素理想分解](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l108-quadfieldprime_inert_or_eq_mul) · [Lean 源码 · 由共轭元互素排除位点自共轭](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=34#L24)

### L38 HasQuadSubfield

这个类型类同时提供 $d\equiv3\bmod 4$ 的证据以及 $E$ 上的 $\mathbb Q(\sqrt{-d})$ 代数结构。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=39#L38)

### L43 SplitFinPlace

取满足分裂条件的有限位的子类型，即有限位 $w$ 连同 $w$ 与其共轭不同的证据。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L43)

### L53 numberedRoots

从所有单射 $n\hookrightarrow\mathbb C$ 中对谓词「其在全指标集上的像多重集等于 $(P.map\,t)$ 的根」作经典选择。单射类型非空，因为 $n$ 有限而 $\mathbb C$ 至少可数无限。若谓词有满足者，选择给出一份这样的编号，否则给任意单射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=54#L53)

### L58 eigenReflection

当 $\varepsilon$ 成立时，在 $\Phi(v_0)$ 下特征多项式的已选根编号上作 Lagrange 插值，第 $i$ 个节点取 $1$，其余取 $-1$，然后把 $\Phi(v_0)(y)$ 代入。若 $\varepsilon$ 不成立，代入常数多项式 $1$，得单位矩阵。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=59#L58)

### L68 MarkedTriple

以 $(xK,y,z)$ 为一个标记三元组，第一项为有限阿代尔一般线性群模 $K$ 的陪集，第二项为 $\mathrm{GL}_n(E)$ 的元素，第三项属于标记类型 $Z$，默认 $Z=\mathbb C$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L68)

### L70 有理矩阵在标记三元组上的作用

对 $\gamma\in\mathrm{GL}_n(E)$，在第一项用其有限 adèle 像左乘陪集，在第二项用 $\gamma$ 共轭，在第三项保持标记。因此 $(xK,y,z)$ 变为 $(\gamma xK,\gamma y\gamma^{-1},z)$。每个分量都是群作用，故它们的直积也是群作用。 [Lean 源码 · 组合左乘、共轭和恒等作用](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=71#L66)

### L75 γ

先把 $y^{-1}$ 经对角嵌入送到有限阿代尔一般线性群，再以 $x$ 共轭为 $x^{-1}y^{-1}x$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L75)

### L79 conjAtSplit

先对局部矩阵取逆转置，再用 `atSplit` 放入有限阿代尔酉群并忘掉酉性证明。所得分量在 $v$ 为 $g^{-T}$，在 $\bar v$ 为 $g$ 的逐项共轭，其他有限位为 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=80#L79)

### L84 dualComponent

先在 $v$ 取局部分量，再施以逆转置自同构的逆。于是复合 L79 回到原局部矩阵。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L84)

### L90 IsCuspidalType

要求对每个不同于 $0,1$ 的幂等矩阵 $\epsilon$，存在 $j\in J$ 及矩阵 $Y$，使 $j=1+\epsilon Y(1-\epsilon)$ 且 $\chi(j)\ne 1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=91#L90)

### L100 unifNorm

取在 $v$ 处为所选一致化元、在其他有限位为 $1$ 的有限 idèle，再用 $E/\mathbb Q(\sqrt{-d_0})$ 的阿代尔范数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L100)

### L104 centralScalar

先把二次子域的有限 idèle 嵌入 $E$ 的有限 idèle，取共轭，再以该单位作标量矩阵。复合中的每一步都保持乘法和单位。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=105#L104)

### L111 IsSafe

写 $u$ 为 $w$ 在二次子域下方的位。要求 $u$ 满足 L26，水平 $\mathfrak N$ 不属于 $w$ 的素理想，而且对每个在 $\bar u$ 上方的有限位 $v$，$\mathfrak N$ 也不属于 $v$ 的素理想。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=112#L111)

### L121 SafePlace

在分裂有限位的子类型中，再取满足 L111 的位。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L121)

### L125 heckeIsogeny

令 $r=\dim_{k_v}U$。取 $\operatorname{unifNorm}(v)^r$ 的共轭标量矩阵并取逆，左乘到把 $U$ 的标准陪集代表转置后经 `conjAtSplit` 所得的矩阵。乘积的因子顺序如上。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=126#L125)

### L138 levelGU

取阿代尔酉相似群与模 $\mathfrak N\widehat{\mathcal O}_E$ 的主同余子群的交。成员是两个条件同时成立的矩阵。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L138)

### L142 heckeSum

遍历维数为 $j$ 的剩余域子空间 $U$，把 L125 对应的阿代尔矩阵视为群代数中的基元并求和。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=143#L142)

### L147 heckeAlgebra

取群代数中由有限阿代尔酉相似变换的子幺半群 $\mathrm{GU}^+(E)$ 的基元张成的子模，其中的矩阵具有整逆。再与 `fixedToEigen` 指定的子模相交。这里左右水平相同、特征平凡，所以条件是对每个表示，群代数元素把 $K$ 固定向量送到 $K$ 固定向量。对陪集表示，这使对应的陪集函数左 $K$ 不变。支持只含单位元的单位基元满足这两个条件。两个元素的积仍满足支撑条件（`spanOn.mul`），且其作用是保持固定向量的算子的复合。所以该交是子代数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=149#L147)

### L157 heckeCosetFn

使用 `cosetFn` 把底层群代数元素 $\sum_g a_g[g]$ 送到水平 $K$ 的陪集函数 $\sum_g a_g\mathbf 1_{gK}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=158#L157)

### L163 countTerm

从轨道选一个三元组代表 $(q,y,i)$，再从陪集 $q$ 选 $x$。若 $x$ 对指定的特征反射满足 `IsSignedFrame`，取 $f$ 的陪集函数在 $x^{-1}y^{-1}xK$ 的值乘 $\omega(P_y,i)$，其中 $P_y$ 是 $y$ 的特征多项式。否则取 $0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=166#L163)

### L170 IsRegularHecke

对所有 $y\in\mathrm{GL}_n(E)$ 和有限阿代尔矩阵 $x$，如果陪集函数在 $x^{-1}y^{-1}xK$ 的值非零，要求 $y$ 的特征多项式可分。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=172#L170)

### L176 IsLieRoot

若嵌入 $t$ 属于指定无限位 $v_0$，在 $t=\Phi(v_0)$ 时条件为 $r=\mu$，在其另一个嵌入时为 $r\ne\bar\mu$。若 $t$ 属于其他无限位，条件为 $t$ 是该位选定的嵌入。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=177#L176)

### L181 lieRoots

对 $(\sigma P)$ 的每一个根 $r$，若 L176 成立就以多项式 $rX$ 替代，否则以常数多项式 $r$ 替代。用多重集映射保留出现的重数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L181)

### L185 localTerm

把编号中第 $j$ 个根记作 $\mu$。第 $j$ 个 Lagrange 基多项式在 $\mu X$ 处求值，给各其他编号根 $r$ 的因子 $(r-\mu X)/(r-\mu)$ 之积。再乘上所有 $i,\sigma$ 及 L181 的多重集中各项 $\eta$ 对应的 $1-\sigma(\alpha_i)\eta$，得到局部项。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=186#L185)

### L198 无穷位数大于一

满足 StablyUnram 条件的 $E$ 含本原 $5040$ 次根，故 $[E:\mathbb Q]\ge\varphi(5040)>2$。因为 $E$ 全虚，次数是无穷位数的两倍，所以无穷位集至少有两个元素。 [Lean 源码 · 圆分次数下界与无穷位数](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=200#L198)

## 标架确定 Hermitian 形式

### L204 mem_GU

设 $x^*x=aI$，其中 $a$ 是有理数域的有限 idèle。因为 $\mathbb Q$ 类数为 $1$，可将 $a$ 写成主有限 idèle $s_f$ 乘 $\widehat{\mathbb Z}^\times$ 中的单位 $u$。有限 idèle 的模为 $c=|s|^{-1}>0$，因为局部单位的模为 $1$。所以 $c a=\operatorname{sgn}(s)\,u$ 仍为整单位，从而 $x^*(cI)x$ 是整单位乘 $I$，这验证 $x$ 是标量形式 $cI$ 的标架，并给出其酉相似变换结构。 [Lean 源码 · 有理有限 idèle 分解并调整标量](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=212#L202)

### L214 mem_GUPlus_of_mem_levelGU

主同余层中的元素首先是酉相似变换。其同余群条件要求它是整矩阵环中的可逆矩阵，所以其逆也整。两条条件验证它属于源码的 $GU^+$。 [Lean 源码 · 从整可逆性取逆矩阵的整性](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=215#L214)

### L217 IsFrameFor.isHermitian_map

若 $x^*\beta x=\varepsilon I$，则右端由有理有限整单位给出，被共轭转置固定。对左端取共轭转置，再消去可逆的 $x$ 和 $x^*$，得 $\beta^*=\beta$。有限 adèle 的对角包含单射，所以它在 $E$ 上已经成立。任一复嵌入与 CM 共轭相容，故嵌入后的矩阵是 Hermitian 矩阵。 [Lean 源码 · 从 Gram 等式恢复 Hermitian 性](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=220#L217)

### L229 isSignedFrameFor_one

有限酉矩阵 $g$ 满足 $g^*g=I$，所以它是单位形式的标架，取 $\varepsilon=1$ 即可。无穷端取 $J=I$，则各位置的矩阵均为 $I$，正定性成立。 [Lean 源码 · 单位形式和单位符号矩阵](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=230#L228)

### L232 IsFrameFor.exists_intCast_eq

若 $x\in GU^+$，则 $x^{-1}$ 的矩阵项全整。给定 $x^*(cI)x=\varepsilon I$，可改写为 $cI=\varepsilon(x^{-1})^*x^{-1}$。右端的矩阵项都整，故任一对角项 $c$ 在所有有限位点都整。由于 $c\in\mathbb Q$，这意味着 $c$ 是整数。这里矩阵指标非空，保证可取对角项。 [Lean 源码 · 逆矩阵的 Gram 等式与有理整性](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=235#L232)

### L237 IsScalarFrame.eq_one_of_mem_levelGU

若 $x$ 属于主同余层，$x$ 与 $x^{-1}$ 都在 $GU^+$。若 $x^{-1}$ 是 $cI$ 的标量标架，上一条给出 $c\in\mathbb Z$。将 $c(x^{-1})^*x^{-1}=\varepsilon I$ 取逆，再在左侧乘 $x^{-1}$、右侧乘 $x$，得到 $c^{-1}x^*x=\varepsilon^{-1}I$。所以 $x$ 是 $c^{-1}I$ 的标架，$c^{-1}$ 同样为整数。由 $c>0$ 得 $c=1$。 [Lean 源码 · 对矩阵和逆矩阵分别应用整性](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=242#L237)

### L244 levelGU.isScalarFrame_inv_one

主同余层是子群，故 $x^{-1}$ 同样在其中。其酉相似变换结构先给出某个正的标量 $c$，而上一条说明该 $c$ 为 $1$。 [Lean 源码 · 对逆取标量标架并识别标量](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=245#L244)

### L249 IsFrameFor.unique

若 $x$ 同时是 $\beta,\beta'$ 的标架，写 $x^*\beta x=\varepsilon I$、$x^*\beta'x=\delta I$。在有限 adèle 上得到 $\beta'=\lambda\beta$，其中 $\lambda=\delta/\varepsilon\in\widehat{\mathbb Z}^\times$。取迹，得 $\operatorname{tr}\beta'=\lambda\operatorname{tr}\beta$。在指定无穷位上，$\beta$ 正定，所以迹非零。在一组 $\mathbb Q$-基中，取 $\operatorname{tr}\beta$ 的一个非零坐标。有限 adèle 的基变换使这个坐标等式在 $\mathbb A_f(\mathbb Q)$ 中成立，因此 $\lambda$ 是两个有理坐标的比，实际属于 $\mathbb Q^\times$。同时 $\lambda\in\widehat{\mathbb Z}^\times$，故 $\lambda=\pm1$。两矩阵在同一位置正定，迫使标量为正，故 $\lambda=1$，得到 $\beta'=\beta$。 [数学证明 · 用域基给出有限 adèle 坐标](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l127-ishomeomorph_adelecombination) · [Lean 源码 · 取迹、读基坐标并利用正定性](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=260#L247)

### L265 IsSignedFrameFor.conj_eq_smul

令 $q=x'^{-1}yx$，并给定 $q^{-1}$ 是 $cI$ 的标架。将它乘在 $x$ 的右边，$xq^{-1}$ 就是 $c\beta$ 的标架。另一方面 $yxq^{-1}=x'$，所以它还是 $y^*\beta'y$ 的标架。取一个异于 $v_0$ 的无穷位。在该处 $\beta,\beta'$ 都正定，$c>0$，且 $y$ 可逆，故两新形式也都正定。由标架的唯一性，得到 $y^*\beta'y=c\beta$。 [Lean 源码 · 比较同一标架给出的两个形式](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=270#L262)

### L275 IsSignedFrameFor.similitude_and_root_norm

取上一条的 $\beta'=\beta$、$x'=x$，得到 $y^*\beta y=c\beta$。在每个无穷位 $w$，取正定矩阵 $B_w=\Phi_w(\beta)$，但在 $w=v_0$ 取 $B_{v_0}=\Phi_{v_0}(\beta)J$。给定 $y$ 保持 $J$，即其在该位点的矩阵与 $J$ 交换。因此每处都有 $Y_w^*B_wY_w=cB_w$，其中 $Y_w=\Phi_w(y)$。对一个非零特征向量 $u$ 令 $Y_wu=\lambda u$，则

$$
|\lambda|^2 u^*B_wu=c\,u^*B_wu .
$$

因 $u^*B_wu>0$，消去它可得 $|\lambda|^2=c$，对所有无穷位及所有特征根均成立。 [Lean 源码 · 相似变换关系和正定形式下的特征根](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=284#L272)

## 用迹和范数排除稳定子

### L289 IsSignedFrameFor.eq_one_of_congr_large_norm

设 $y$ 保持 $J$，其有限共轭 $x^{-1}yx$ 整且模有限整 adèle 的理想 $J_f$ 等于单位矩阵。假设逆矩阵是 $I$ 的标量标架，并设 $J_f\cap\mathcal O_E\subseteq I$。要证当 $N(I)>(2n)^{[E:\mathbb Q]}$ 时 $y=1$。

令 $a=\operatorname{tr}(y-I_n)$。迹在共轭下不变，而 $x^{-1}yx-I_n$ 的各项属于 $J_f$。因此 $a$ 的有限 adèle 像属于 $J_f$，它本身为代数整数且 $a\in I$。本项标量为 $1$，由上一条每个复嵌入下 $y$ 的特征根都在单位圆。迹是特征根的和，所以每个嵌入下 $|\sigma(a)|\le2n$，从而

$$
|N_{E/\mathbb Q}(a)|\le(2n)^{[E:\mathbb Q]}<N(I).
$$

若 $a\ne0$，则因 $a\in I$，正整数 $|N(a)|$ 是 $N(I)$ 的倍数，矛盾。故 $\operatorname{tr}(y)=n$。 [Lean 源码 · 用同余条件得到迹的整除，再比较其范数](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=302#L286)

取 $w\ne v_0$，令 $B=\Phi_w(\beta)$、$Y=\Phi_w(y)$。$B$ 正定，且 $Y^*BY=B$。于是

$$
\begin{aligned}
\|B^{1/2}(Y-I)B^{-1/2}\|_{\rm HS}^2
&=\operatorname{tr}\!\left(B^{-1}(Y-I)^*B(Y-I)\right)\\
&=2n-2\operatorname{Re}\operatorname{tr}(Y)=0.
\end{aligned}
$$

所以 $Y=I$，再用嵌入单射性得到 $y=1$。Lean 用等价的 Kronecker 积正定形式判断这个平方范数为零。 [Lean 源码 · 正定迹等式推出矩阵为单位](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=306#L303)

[Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=306#L289)

### L311 IsNeat

要求 $\mathfrak N\ne0$。此外任给有符号框架 $(x,\ell)$ 和 $y\in\mathrm{GL}_n(E)$，只要 $x^{-1}yx$ 在有限阿代尔的主水平 $K(\mathfrak N)$ 内，且 $y$ 在指定嵌入下的共轭作用固定 $\ell$，就要求 $y=1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=312#L311)

### L316 eventually_isNeat

绝对范数有界的有限位点只有有限个。因此在余有限意义下可取 $w$ 使 $Nw>(2n)^{[E:\mathbb Q]}$。给定非零整数 $\mathfrak n\in w$，其主理想 $I=(\mathfrak n)$ 包含于 $w$，故 $N(I)\ge Nw$。模 $\mathfrak n$ 的主同余层使 $J_f=\mathfrak n\widehat{\mathcal O}_E$，收缩到整数环得到 $(\mathfrak n)$，因为 $a/\mathfrak n$ 在所有有限位点整恰意味着它是全局整数。其逆矩阵是单位标量的标架，由前面的结论，任何保持 $J$ 的有理矩阵若在该同余层，即为单位。于是这样的非零 $\mathfrak n$ 都给出 neat 层。 [Lean 源码 · 选大范数位点、收缩同余理想并应用稳定子判据](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=320#L308)

### L328 classAut_eq_bot

在标准定号酉空间中取 $\beta=I$、$J=I$，任何有限酉矩阵 $g$ 都给出上述标架。若有理酉矩阵 $y$ 稳定 $gK$，则 $g^{-1}yg\in K$。它的逆是单位形式的标量标架，且在每个指定的 $w_i$ 处的约化都是单位矩阵。因此同余理想收缩到 $\mathcal O_E$ 是 $\bigcap_i w_i$。各 $w_i$ 不同，故它们两两互素，该交等于 $I=\prod_i w_i$，范数 $N(I)=\prod_i q_{w_i}$。给定的严格范数下界正是前面的迹判据所需。因此 $y=1$，所有稳定子都平凡。秩为零时矩阵群本身平凡。 [Lean 源码 · 将局部同余层代入迹判据](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=338#L324)
