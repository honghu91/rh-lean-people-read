# 函子点、开子函子与平展坐标图

### L18 HodgeTest

一个 Hodge 测试由交换 $k$-代数 $A$ 和带线性序的有限指标类型 $\iota$ 组成，对应自由模 $A^\iota$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=19#L18)

### L24 affineSpace

把 $A$ 送到 $A^d$，并把代数态射 $\phi:A\to B$ 送到逐坐标施用 $\phi$ 的映射。恒等与复合律逐坐标成立。源码用 ULift 调整集合所在的宇宙。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L24)

### L30 unimodular

在 $A$ 上取坐标生成单位理想的向量。沿 $\phi:A\to B$ 延拓理想，与先映各坐标再取生成理想相同（Ideal.map_span）。单位理想延拓仍为单位理想，所以这些子集构成子函子。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=31#L30)

### L34 structureMap

把 $k$ 本身视为 $k$-代数，取由 $A$ 的代数结构给出的态射 $k\to A$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L34)

### L38 fieldLocus

在 $X(A)$ 中取满足如下条件的点 $x$：每个到域 $K$ 的代数态射 $\psi:A\to K$ 都使 $X(\psi)(x)$ 满足 $P(K,-)$。沿 $\phi:A\to B$ 取像后，用任意 $\eta:B\to K$ 测试，相当于原先用 $\eta\circ\phi$ 测试，故该条件沿代数态射保持。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=39#L38)

### L43 ComesFromPoints

条件是存在 $z\in s\subseteq X(k)$，使 $x$ 等于 $z$ 沿结构映射 $k\to K$ 的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L43)

### L47 offPoints

对 $P(K,x)=\neg\mathrm{ComesFromPoints}(s,K,x)$ 使用 fieldLocus。所得子函子由在每个域值测试下都避开 $s$ 的像的点组成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L47)

### L51 IsOpenSub

对每个代数 $A$ 及 $x\in X(A)$，要求有理想 $I\subseteq A$，使任意 $\phi:A\to B$ 下的像属于 $V(B)$ 当且仅当延拓理想 $I B=B$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L51)

### L57 IsSepFunctor

对每个代数 $A$ 及 $x,y\in X(A)$，要求有理想 $J\subseteq A$，使任意 $\phi:A\to B$ 将两点送成同一点当且仅当 $J\subseteq\ker\phi$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L57)

### L61 IsAffinelyCovered

要求 $X$ 分离，并存在 $B$ 和 $y\in X(B)$，使由 $y$ 给出的可表函子到 $X$ 的自然变换，在每个 $\iota(c)$ 上都满射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=62#L61)

### L66 HasCoveringPoints

若 $B$ 至少有一个到某个 $\iota(c)$ 的态射，则要求存在 $y:B\to\iota(c')$，使对每个 $c''$，每个 $B\to\iota(c'')$ 都可写成 $\iota(f)\circ y$，其中 $f:c'\to c''$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=68#L66)

### L72 offDiagonal

在乘积函子 $X\times X$ 上使用 fieldLocus，要求一对点在每个域值测试下的两个分量都不同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L72)

### L76 EtaleChart

一个图由 $k$-代数 $R$、点 $a\in X(R)$ 和 $d$ 个坐标组成。要求坐标给出的多项式代数到 $R$ 的同态平展，要求每个 $A$ 上的映射 $\phi\mapsto X(\phi)(a)$ 单射，并要求它们的像构成开子函子。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=81#L76)

### L86 IsSquareZero

条件由 $\phi$ 满射及 $(\ker\phi)^2=0$ 两部分组成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L86)

### L89 EtaleChart.locus

取点 $a.\mathrm{point}$ 给出的自然变换的像子函子。它在每个 $A$ 上由沿某个 $R\to A$ 得到的图中点组成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L89)

### L91 EtaleChart.mono_pointMap

图的单射公理逐个代数成立。解除 ULift 也是单射，因此自然变换的每个分量单射，再用 mono_of_app_injective 得到单态射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=92#L91)

### L94 EtaleChart.eq_comp_of_map_point_eq

由函子复合律，$\psi$ 后接 $\phi$ 所给的图中点是 $X(\phi)(X(\psi)(a.\mathrm{point}))$，按假设也等于 $\chi$ 所给的点。图在目标代数上的单射性给出 $\chi=\phi\circ\psi$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=95#L94)

### L97 projSpace.span_eq_top_of_isUnit

坐标 $v_i$ 属于坐标生成的理想。若 $v_i$ 为单位，该理想含 $1$，由 eq_top_of_isUnit_mem 得到它是单位理想。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=98#L97)

### L100 map_eq_top_iff_fields

若 $I B=B$，而 $\psi\circ\phi$ 杀掉 $I$，则 $\psi$ 杀掉 $I B$ 进而杀掉 $1$，与目标是域矛盾。反之，若 $I B$ 是真理想，由 ne_top_iff_exists_maximal 将它置于极大理想 $\mathfrak m$ 内。商映射 $\psi:B\to B/\mathfrak m$ 的目标是域，且 $\psi\circ\phi$ 杀掉 $I$，违反右侧条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=102#L100)

### L104 IsOpenSub.fieldLocus_le

取开性在 $x\in X(A)$ 处给出的理想 $I$。若 $x$ 属于 fieldLocus，则每个域值像都属于 $V$。开性与 map_eq_top_iff_fields 于是给出 $I=\top$，再对恒等态射应用开性得 $x\in V(A)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=105#L104)

### L107 IsOpenSub.exists_basicOpen

取开性在 $x$ 处给出的理想 $I$。由 $X(\phi)(x)\in V(B)$ 有 $\phi(I)B=B$。因 $B$ 是域，$I$ 不能包含于 $\ker\phi$，故取 $f\in I$ 且 $\phi(f)\ne0$。若 $f$ 沿另一态射 $\psi$ 的像为单位，则延拓理想含该单位，因而为全环，开性给出 $X(\psi)(x)\in V$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=109#L107)

### L111 isOpenSub_fieldLocus

取题设给出的 $J$。沿 $\phi:A\to B$ 取像后再沿任意 $B\to K$ 测试，函子性将条件改写成对相应复合态射的核不包含 $J$。由 map_eq_top_iff_fields 等价于 $JB=B$，这就是开性的见证。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=113#L111)

### L115 IsOpenSub.mem_of_isSquareZero

取开性见证 $I$。像落在 $V(B)$ 意味着 $IB=B$。因 $\phi$ 满射，拉回该理想得 $I+\ker\phi=A$。写 $1=i+u$，其中 $i\in I$、$u\in\ker\phi$，则 $u^2=0$，从而 $i(1+u)=1$。故 $I=A$，对恒等态射应用开性得 $x\in V(A)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=117#L115)

### L119 IsOpenSub.inf

在点 $x$ 处分别取 $V,W$ 的见证理想 $I,J$，给交取理想 $IJ$。理想延拓保持乘积（Ideal.map_mul），而两个理想的乘积是全环恰当两者都是全环，因为乘积包含于两因子，且全环与自身的乘积仍是全环。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=120#L119)

### L122 IsOpenSub.preimage

对 $y\in Y(A)$，取开性在 $u_A(y)$ 处给出的理想。自然性保证先沿 $\phi$ 映 $y$ 再施 $u_B$，等于先施 $u_A$ 再沿 $\phi$ 映到 $X(B)$，所以该理想给出逆像的开性判据。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L122)

### L124 IsOpenSub.whisker_restrictAlg

对每个 $E$-代数先限制标量到 $k$，在所得 $k$-代数和给定点上取开性见证。限制标量保持底层环和同态，所以同一个理想仍给出所需判据。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=125#L124)

### L127 map_map_structureMap

由函子复合律，左边是点 $z$ 沿 $k\to A\to B$ 的像。因 $\phi$ 保持 $k$-代数结构，该复合就是 $k\to B$ 的结构映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=128#L127)

### L130 isOpenSub_offPoints

对每个 $z\in s$，取分离性比较 $x$ 与 $z$ 在 $A$ 上的像所给的理想 $J_z$。沿域值态射 $\phi:A\to K$，两点相同当且仅当 $J_z\subseteq\ker\phi$（map_map_structureMap）。令 $J=\bigcap_{z\in s}J_z$。$\ker\phi$ 是素理想，有限交 $J$ 含于该核当且仅当至少一个 $J_z$ 含于该核（Ideal.IsPrime.inf_le'），空交为全环也满足该判据。因此域值像避开 $s$ 当且仅当 $J$ 不含于该核。由 isOpenSub_fieldLocus 得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=134#L130)

### L136 isOpenSub_offDiagonal

对一对点取分离性给出的理想 $J$。两点在域值测试后不同当且仅当 $J$ 不含于测试态射的核，故适用 isOpenSub_fieldLocus。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=137#L136)

### L139 mem_offDiagonal_of_ne

分离性给出理想 $J$。用恒等态射比较 $x,y$ 得 $J\not\subseteq 0$。任一由域 $A$ 到域 $K$ 的代数态射都单射，其核为零。故 $J$ 不含于该核，分离性表明两点的像仍不同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=141#L139)

### L146 isLocallyEverything_of_open_cover

对 $y\in X(\Theta c)$ 及极大理想 $\mathfrak m$，取到剩余域的商映射，用覆盖假设给 $y$ 的域值像找开子函子 $O$，且 $O$ 沿 $\Theta$ 限制后包含于 $T$。由 IsOpenSub.exists_basicOpen 取在剩余域非零的 $f$，所以 $f\notin\mathfrak m$。任一 $\Theta$ 给出的代数态射一旦将 $f$ 变成单位，就将 $y$ 映入 $O$，因而也映入 $T$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=149#L146)

### L155 IsChartCovered

要求对任意域 $K$ 以及 $X(K)$ 中任一点，都存在一个带 $d$ 个平展坐标的图，其像包含该点。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source#L155)

### L159 HasAtlas

除分离性外，要求存在有限族带 $d$ 个平展坐标的图，使在任意域 $K$ 上每个 $X(K)$ 中的点都落入至少一张图的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean&view=source&end=161#L159)
