# 第零层的列类数与填充数据的数量条件

将 $X_0$ 的标准格稳定子记为 $K_f$，将同时保持 $Y_0$ 分级格的原像子群记为 $K_N$。真正的列层 $K_{\rm col}$ 还要求在两颗辅助素数的选定位点处满足同余。下面分别计算这两步的指数。 [格稳定子指数及列类数](#l16-datarelindex_latstabilizer "从这组定义或引理的第一条中文小节开始")

Bessel 子群的约化像还含有幺幂部分。它的阶由局部主层的测度计算。 [数学证明 · Bessel 子群约化像的阶](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l275-card_reducedimage_bessels)

实位不等式所需的质量比来自范数一向量的类和，误差由有限 Gauss 和控制。 [数学证明 · 相邻秩质量比](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean#l21-abs_log_mass_ratio_sub_le)

## 由分裂位点的有限群计算指数

### L16 Data.relIndex_latStabilizer

格基的相容条件等价于矩阵的指定末行模 $\pi$ 与单位矩阵的末行相同。$\pi$ 在每个 $w\mid\pi$ 的阶正好为 $1$，所以这可以逐个剩余域检查。若以逆转置作用于列向量，条件等价于固定指定的非零标准向量。由此，$K_N$ 是 $K_f$ 对各 $w\mid\pi$ 的约化中，固定该向量的局部稳定子的原像。 [Lean 源码 · 把末行同余改写为逆转置的局部向量稳定条件](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=28#L23)

这些分裂位点与其共轭不交，而且约化到各处 $\mathrm{GL}_k(\mathbb F_N)$ 的乘积满射。$\mathrm{GL}_k(\mathbb F_N)$ 在非零向量上作用传递，所以一个非零向量的稳定子具有指数 $N^k-1$。所有位点的指数相乘，且 $|\mathcal P_N|=f$，得到 $[K_f:K_N]=(N^k-1)^f$。 [数学证明 · 分裂层位点数](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l35-datacard_piplaces) · [引用引理 · 一般线性群的向量稳定子指数](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l103-index_stabilizer_gl_vector) · [Lean 源码 · 用约化满射和乘积指数计算](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=22#L13)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=28#L16)

### L30 Data.card_classes_filling

因为列层的所有有理稳定子平凡，列双陪集的数目等于以稳定子阶的倒数加权后的类和。标准格稳定子处的加权类和是 $\operatorname{mass}(E,k)$，缩小到 $K_{\rm col}$ 后乘上 $[K_f:K_{\rm col}]$。 [数学证明 · 第零列层的稳定子平凡](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l66-dataclassaut_columnlevel_eq_bot) · [引用引理 · 层变化时类和乘相对指数](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l142-classsum_one_of_le) · [Lean 源码 · 将类数改写为加权类和](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=34#L30)

沿 $K_{\rm col}\subseteq K_N\subseteq K_f$ 分解指数。第一步中，$K_{\rm col}$ 是 $K_N$ 在选定位点处约化的核，故指数为 $K_N$ 的约化像的基数。通过第零层嵌入，这个约化像就是 $Y_0$ 上 Bessel 次数零部分的 $\mathrm{reducedImage}(\mathrm{besselH})$。第二步的指数是 $(N^k-1)^f$。相乘得

$$
|\mathrm{Classes}|
=|\mathrm{reducedImage}(\mathrm{besselH})|\,(N^k-1)^f\,\operatorname{mass}(E,k).
$$

[Lean 源码 · 分解相对指数并以约化像的基数代替核的指数](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=37#L32)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=37#L30)

## 实位填充的前提

### L40 填充数据满足 IsAdmissible

为核对填充数据的可容许性，令 $o=\varrho$、$n=o+1$、$m=2n$、$h=m-1$，于是 $r=k+h$。设 $X=\log x$、$B=\log b$、$G=\log g$、$Z=\log N$，并记 [填充数据可容许性的各项条件](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l301-fillingisadmissible)

$$
d_E=\operatorname{rd}_E,\qquad R=\log d_E,\qquad
W=\sum_v\log w(v),\qquad H=\log\frac{g d_E}{2\pi},\qquad
H_0=\log\frac{\sqrt{d_E}}{2\pi}.
$$

这里 $w(v)$ 是名义权。尺度估计给出 $X\ge100$、$10^{12}X\le B\le e^{X/100}$、$x^{1/2}\le m\le2x^{1/2}$、$k\ge x^5/e^2$、$r\le2k$、$f\le x^{12}$、$19B\le G\le22B$、$10X\le R\le12X$ 和 $0\le W\le2fB$。层素数的选择给出

$$
Z=m W/f+hH-\tfrac{15}{2}B+\xi,\quad 0\le\xi\le\sqrt B,\qquad
mB\le Z\le30mB .
$$

[数学证明 · 秩和尺度的界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l143-k-的界) · [数学证明 · 名义权](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l18-名义权的指数界) · [数学证明 · 层素数的窗口](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l157-datalog_n_mem_window)

**层映射与基本大小。** 列层是主同余子群在嵌入下的原像。有限框架换基将填充数据的约化映射等同于标准有限酉群的约化。给定剩余群中的元素，先用标准约化的提升，再经换基，即得其原像。无穷位处 $x^{10}\le|\varpi_v|\le x^{12}\le b$，并且 $|\kappa_v|=g|\varpi_v|/(2\pi)$，故 $1\le|\kappa_v|\le b^{23}$。由 $Z\le30mB=60nB$ 得 $N\le b^{60n}$。对 $\tau=b^{fk/4}$，余维因子为 $2b^{3fk/2}/g^{fk}\le1$。若 $C_B$ 是 Bessel 坐标数，已有 $1\le C_B((k-1)!)^f\le b^{5fk/4}$，特别地 $C_B\le b^{2fk}$。 [引用引理 · 列层原像](/proof/notes?file=src%2FNew%2FFilling%2FFillingData.lean#l144-datacolumnlevel_zero_eq_comap) · [引用引理 · 换基及剩余群的提升](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l82-reduction_finiteequiv_iff) · [约化提升公式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l196-reducefamily_liftresidue) · [数学证明 · Bessel 坐标数的阶乘界](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l42-datacard_besselcoord_mul_factorial_le)

**相对指数和质量比的误差。** 写 $M_j=\operatorname{mass}(E,j)$，$F=\sum_{i=k}^{r-1}\log(i!)$，且 $T=\sum_{i=k+1}^r i=h(k+o+1)$。设

$$
\eta=kZ-\log(N^k-1)
=\log\!\left(1+\frac{1}{N^k-1}\right),\qquad
\log\frac{M_r}{M_k}
=f\bigl((T-h/2)R+F-T\log(2\pi)\bigr)+\varepsilon.
$$

由 $N^k\ge N\ge2$ 得 $0\le\eta\le2/N\le B$，故相对指数 $(N^k-1)^f$ 至少为 $(N^k/b)^f$。对第二式，将相邻两秩的质量比估计从 $k$ 到 $r-1$ 相加。该估计取参数 $o$ 时要求 $8f\le2^o$、$4o+12\le k$，给出 $|\varepsilon|\le2h/2^o$。后一前提由 $100m\le k$ 得到。前一前提以及所需误差界可由 $o\ge x^{1/2}/3$ 得到

$$
o\log2\ge x^{1/2}/6\ge10B\ge9B+\log(8m),\qquad
Z\ge mB\ge9B+\log(8f).
$$

由于 $9B\ge12X\ge\log f$，这些界给出 $8f\le2^o$。同时 $2h/2^o\le b^{-9}/4$，$2f/N\le b^{-9}/4$。于是令 $\Lambda=\log(1+b^{-9})$，有

$$
|\varepsilon|+f\eta\le b^{-9}/2\le\Lambda .
$$

[引用引理 · 相邻秩的质量比估计](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean#l21-abs_log_mass_ratio_sub_le) · [Lean 源码 · 求和并控制两个误差](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=57#L47)

**形式度与能量比。** 用 $D_{\rm B}$ 表示总形式度。由 Weyl 公式的估计定义剩余量 $S$，使

$$
\log D_{\rm B}+f\bigl(F+\log((k-1)!)\bigr)=m(k-1)W+S,
\qquad 0\le S\le S_{\max}=m(mW+fr/x).
$$

记 $R_H=|\mathrm{reducedImage}(\mathrm{besselH})|$、$U_g=g^{fo(2k+h)}$。Bessel 子群的约化像有 $R_H U_g$ 个元素，列类数为 $C=R_H(N^k-1)^f M_k$。所以列维数是 $C C_B$，而两个能量的比为

$$
\frac{E_{\rm main}}{E_{\rm Bessel}}
=\frac{(C C_B)^2/(D_{\rm B}M_r)}{R_H U_g C C_B}
=\frac{(N^k-1)^f C_B M_k}{U_g D_{\rm B}M_r}.
$$

置 $J=f h(oH+H_0)-mW$、$A_B=\log C_B+f\log((k-1)!)$。将上面质量比、形式度和 $Z$ 的表达式代入，阶乘和 $F$ 消去，得到

$$
\log(E_{\rm main}/E_{\rm Bessel})
=fk(G-\tfrac{15}{2}B)+A_B
  +fk\xi-S-J-(\varepsilon+f\eta).
$$

这里 $A_B\in[0,5fkB/4]$。为界住最后四项，由 $0<H\le23B$、$|H_0|\le2B$、$W\le2fB$ 得 $|J|+S_{\max}\le20fm^2B+fmr/x$。后者除以 $fkB$ 后，两项分别至多 $80e^2/x^4$ 和 $4/(\sqrt{x}B)$。这两项和 $B^{-1/2}$ 各至多 $1/64$，且 $\log2+\Lambda\le2\le fkB/64$。故

$$
|J|+S_{\max}+\log2+\Lambda+fk\sqrt B\le fkB/4 .
$$

将它代回能量比。用 $G\ge19B$，得下界至少 $(19-31/4)fkB+\log2\ge44\log\tau$。上界为 $fk(G-6B)-\log2$，正是 $-\log(\tau^{18}\cdot 2b^{3fk/2}/g^{fk})$。两端取指数，即得 $\tau^{44}E_{\rm Bessel}\le E_{\rm main}$ 和 $\tau^{18}\operatorname{codimFactor} E_{\rm main}\le E_{\rm Bessel}$。 [数学证明 · 总形式度的两端估计](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l61-datalog_filling_besseldegree_mem_icc) · [引用引理 · Bessel 子群约化像的大小](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l275-card_reducedimage_bessels) · [能量定义](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l268-fillingcolumndim "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 对数残差及两端比较](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=81#L58)

**带宽估计。** 无穷位乘积公式给出 $\sum_v\log|\kappa_v|=fH$。因为 $n^7\le x^{7/2}\le k$，可把自然数差 $k-n^7$ 视为实数差。记 $D_0=hH-G-Z=\tfrac{15}{2}B-G-mW/f-\xi$，则带宽乘积乘上 $D_{\rm B}$ 后的对数为

$$
f\log\frac{\operatorname{vol} U(k)}{\operatorname{vol} U(r)}
+fhk\log\pi+7fkB+f(k-n^7)D_0+\log D_{\rm B}.
$$

紧酉群体积之比的对数是 $-h\log2-T\log\pi+F$。用它和形式度的表达式，上式等于

$$
A_*+J+S+fk(\tfrac{29}{2}B-G-\xi)-f\log((k-1)!),
\qquad
A_*=fh\bigl(o\log(2/(d_E g))-\log\sqrt{d_E}\bigr)-f n^7D_0 .
$$

$A_*$ 的第一项非正，且 $-D_0\le(23+2m)B$。由 $n\le x^{1/2}$、$m\le2x^{1/2}$、$k\ge x^5/e^2$，有 $n^7(23+2m)\le23x^{7/2}+4x^4\le k$，故 $A_*\le fkB$。再用 $J+S\le fkB/4$、$G\ge19B$，所求对数至多 $(1+1/4+29/2-19)fkB\le0$。这给出带宽乘积至多 $D_{\rm B}^{-1}$。 [引用引理 · 不同理想生成元的无穷位乘积](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l358-parametersprod_varpi_eq_rootdiscr_pow) · [带宽常数和紧群体积](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l18-shapeopencellconst "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · $A_*$ 对应的尺度不等式](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=63#L62)

**开胞常数与共体积。** 记 $V_{\mathcal O}=\operatorname{vol}(\widehat{\mathcal O}_E)=(d_E/2)^{-f}$、$d=o(k+o)$，令 $F_{\rm fr}$ 为框架尺度乘积、$\nu$ 为幺幂群共体积。定义给出

$$
\nu F_{\rm fr}
=\frac{U_g}{N^{fk}}V_{\mathcal O}^{-d}\,d_E^{fo/2},\qquad
c_*=\left(\frac{\pi^k}{(k-1)!\,N^k}\right)^f d_E^{f/2}V_{\mathcal O}^{k}.
$$

开胞常数为 $c_G=(\operatorname{vol} U(k)/\operatorname{vol} U(r))\,2\pi^k/(k-1)!$。待估计的 $\mathrm{packetConst}$ 是 $R_H U_g^2 C c_*$。把能量和共体积公式代入，去掉误差系数 $1+b^{-9}$ 后，所求上界与 $\mathrm{packetConst}$ 的比为

$$
\frac{(N^k-1)^f M_k}{M_r}\,
\frac{c_G^f}{c_*}\,
\frac{d_E^{fo}}{N^{2fk} V_{\mathcal O}^{2d+n}} .
$$

这里列类数用 $C/R_H=(N^k-1)^f M_k$，$C_B^2$ 与框架因子中的 $C_B^{-2}$ 抵消。取对数后，用 $2d+n+k=T-2o$，紧群体积中的阶乘和 $F$、判别式项、$\log(2\pi)$ 项都与质量比主项相消，余下 $-\varepsilon-f\eta$。乘回 $1+b^{-9}$ 后对数至少为 $\Lambda-|\varepsilon|-f\eta\ge0$，给出最后一个条件。由此，列层、约化映射及各大小条件都成立，得到此填充数据的可容许性。 [共体积和 Siegel 常数的定义](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l148-fillingframescalesq "从这组定义或引理的第一条中文小节开始") · [引用引理 · 有限整阿代尔的体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq) · [Lean 源码 · 展开定义并消去公共因子](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=81#L64)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=81#L40)
