# 构造具有受控峰值的实位 Bessel 函数

记 $G_1$ 为实位酉群，$J_1$ 为其 Hermitian 形式矩阵，$o=\varrho$，$n=o+1$，$r$ 为全空间的阶。$\mathcal U$ 是幺幂群，$H=U(\kappa)$ 作用在正定补空间 $X_0$ 上，并经 $\iota$ 嵌入 $G_1$。先构造一个相位恰好抵消的点，再用离散级数系数的积分构造在该点非零的 Bessel 向量。 [数学证明 · 从峰值归一化并截断 Bessel 函数](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l72-haspeakatexists_cut_iscutpair)

相位构造用到插值多项式的首项系数公式。 [数学证明 · 下降整数节点上的 Lagrange 权](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l106-exists_lagrange_weights)

### L16 Frame

框架 $p$ 是可逆矩阵，满足 $p^*J_1p=\operatorname{diag}(\varepsilon)$。另外要求 $p$ 对普通 Euclidean 内积是酉矩阵。因此共轭 $g\mapsto p^{-1}gp$ 把 $G_1$ 识别为对角形式的等距群，并保持矩阵算子范数。 [Lean 源码 · 对角化框架及其 Euclidean 酉性](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=17#L14)

### L21 Filling.IsBessel

这个条件把 Bessel 系统 $B$ 与参数 $\ell$、紧群权 $k_w$ 联系起来。要求形式次数等于 $\ell$ 的 Weyl 维数多项式。还要求一个有逆的换基矩阵，将完整函数在 $H$ 下的变换律识别为权 $k_w$ 的 Schur 表示。最后要求完整函数的每个坐标都被右侧离散级数核积分固定。 [Lean 源码 · 形式次数、表示换基和核的再生关系](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=26#L19)

### L34 Shape.besselGraph

在 $G_1\times H$ 中取

$$
S=\{(g,h):\iota(h)^{-1}g\in\mathcal U\}
=\{(\iota(h)u,h):u\in\mathcal U,\ h\in H\}.
$$

由于 $\iota(H)$ 正规化 $\mathcal U$，对两个这样的元素，乘积的第一坐标仍可写成先乘紧因子、再乘幺幂因子的形式，紧因子对应第二坐标。逆元也具有同样性质，所以 $S$ 是子群。 [Lean 源码 · 用 $H$ 对幺幂群的正规化证明封闭性](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=37#L32)

### L39 Bessel 子群图是闭集

$\mathcal U$ 由矩阵项的闭等式给出。连续映射 $(g,h)\mapsto\iota(h)^{-1}g$ 的 $\mathcal U$ 原像就是 $S$，因此 $S$ 闭。 [Lean 源码 · 用矩阵等式定义的闭集取逆像](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=40#L39)

### L45 Shape.besselGraphChart

映射 $(u,h)\mapsto(\iota(h)u,h)$ 的逆是 $(g,h)\mapsto(\iota(h)^{-1}g,h)$。两者由连续的群运算组成，因此给出 $\mathcal U\times H$ 到 $S$ 的同胚。 [Lean 源码 · 给出坐标映射、逆映射及连续性](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=47#L44)

### L51 Shape.besselGraphMeasure

在 $\mathcal U$ 上取选定的 Haar 测度，在紧群 $H$ 上取归一化测度。两者的乘积沿上述同胚推前，得到图测度 $\lambda$。 [Lean 源码 · 将乘积测度推到子群图](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=51#L49)

### L53 非空开集的图测度为正

图上的非空开集在坐标同胚下拉回非空开集，包含非空开矩形。两个因子的非空开集均有正 Haar 测度，所以乘积和推前在该开集上均为正。 [Lean 源码 · 将开集正性沿满射同胚推前](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=54#L53)

### L56 Shape.besselGraphMeasure_finiteOnCompacts

图中紧集在坐标同胚下拉回紧集，其两个坐标投影紧。它包含在这两个紧投影的乘积中，而两份 Haar 测度在紧集上有限。因此图测度在紧集上有限。 [Lean 源码 · 推前保持紧集上的有限性](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=57#L56)

### L59 Shape.besselGraphMeasure_isMulRightInvariant

在 $(u,h)$ 坐标中，右乘 $(\iota(h_0)u_0,h_0)$ 变为

$$
(u,h)\longmapsto
\bigl(\iota(h_0)^{-1}u\iota(h_0)u_0,\ hh_0\bigr).
$$

紧因子引起的共轭保持幺幂群的 Haar 测度。幺幂群和紧群各自的右平移也保测度。因此该变换保持乘积测度，推前后就是图测度的右不变性。 [Bessel 子群共轭保持幺幂 Haar 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l54-measurepreserving_conj_bessel) · [Lean 源码 · 在坐标下分解右平移并逐项验证保测性](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=63#L59)

### L67 besselGraph_fst_mem_besselS

$g=\iota(h)u$，且 $\iota(h)$ 正规化 $\mathcal U$，所以也可写成 $u'\iota(h)$，其中 $u'\in\mathcal U$。这正是 $g$ 属于 Bessel 子群 $\mathcal S$ 的分解。 [Lean 源码 · 把紧因子移到幺幂因子右侧](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=68#L67)

### L73 lintegral_unfold_besselGraphMeasure

设 $f\ge0$ 可测，$\nu$ 为沿 $\mathcal U$ 的轨道测度。按图坐标将

$$
\int\!\int_S f(xgy)\,d\lambda(g,h)\,d\nu(y)
$$

展开为对 $u,h,y$ 的三重积分。固定 $h$，按轨道积分公式合并 $u,y$ 的积分，得 $\int_{G_1} f(x\iota(h)z)\,dz$。左 Haar 不变性给出 $\int_{G_1} f(z)\,dz$。因这个值与 $h$ 无关且 $H$ 上的测度总质量为一，外层积分也等于 $\int_{G_1}f(z)\,dz$。 [非负函数的轨道积分公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l91-lintegral_orbitmeasure_lintegral) · [Lean 源码 · 先按图坐标展开，再沿幺幂子群作轨道积分](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=77#L70)

### L83 besselGraph_trace_mul_sub_eq_zero

若 $(g,h)\in S$，则 $g-\iota(h)=\iota(h)(u-1)$。按框架的层级拆成矩阵块，$u-1$ 严格上三角，$\iota(h)$ 保持各层。故 $g-\iota(h)$ 仍严格上三角。对任何按该层级上三角的 $M$，乘积 $M(g-\iota(h))$ 的对角块全为零。因此 $\operatorname{tr}(Mg)=\operatorname{tr}(M\iota(h))$。 [Lean 源码 · 逐项用层级约束证明迹差为零](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=87#L81)

### L91 besselPairHom

令 $\pi(g)=p^{-1}gp$。在点 $x$ 处，图元素的双因子映射取为

$$
(g,h)\longmapsto \bigl(\pi(x^{-1}gx),h\bigr).
$$

两次共轭都是群同态，第二坐标是投影，故此式给出到两个酉群乘积的群同态。 [Lean 源码 · 第一因子取共轭换框，第二因子取紧群坐标](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=93#L89)

### L98 HasPeakAt

写 $\psi=\ell.\mathrm{psiInFrame}$，$d$ 为形式次数，$M=8r^2+1$。称 Bessel 函数 $W$ 在 $x$ 有参数 $P$ 的峰值，若 $W*(d\psi)=W$、$W(x)\ne0$，且对每个 $y$ 满足

$$
\begin{aligned}
\|W(y)\|&\le\int_S|\psi(x^{-1}gy)|\,d\lambda(g,h),\\
\int_S\left(\frac{2}{\|\pi(x^{-1}gy)\|}\right)^M d\lambda(g,h)
&\le P\|W(x)\|.
\end{aligned}
$$

第一式控制点态函数，第二式相对峰值控制同一轨道上的衰减包络。 [Lean 源码 · 峰值条件中的再生、非零和两个上界](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=103#L95)

### L108 IsSteep.exists_isTwoFactor_besselPairHom

设左因子的最低 $K$ 型权在一块 $X$ 上为零且符号全正，余下的 $2o+2$ 项严格下降并落在 $[-3B,-B]$，符号依次为 $(-1)^i$。设 $X\oplus\{*\}$ 与 $\kappa$ 对应，紧因子仅在末项 $*$ 上有权 $a\ge0$。假设 $B\ge1$、$3B+a\le2b^2$、$8n\le b$。须找 $x$ 满足 $\operatorname{besselSize}(x)\le b^{5n}$，使上述双因子映射的线性相位等于简单根相位 $\sigma(g)-\overline{\sigma(g)}$，且满足迹比较和公共紧子群条件。 [陡峭权和双因子条件](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l19-hcparamphase "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 待构造点的大小和相位](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=112#L105)

**用插值矩构造框架。** 令 $t_i=\Lambda_i-a$，其中 $\Lambda_i$ 为下降块上的第 $i$ 个权。$0,t_0,\ldots,t_{2o+1}$ 是严格下降的整数节点。对这些节点取 Lagrange 权 $c_j\ge1$，其平方是相应节点差乘积的绝对值。把多项式 $T^h$ 代入首项系数公式，得到

$$
\sum_{i=0}^{2o+1}(-1)^i\frac{t_i^h}{c_{i+1}^2}
=\frac{0^h}{c_0^2}-{\bf1}_{h=2o+2}
\qquad(0\le h\le2o+2),
$$

其中 $0^0=1$。在下降块中定义第 $j$ 列 $v_j$ 的第 $i$ 项为 $s_j t_i^j/c_{i+1}$，$s_0=c_0$，$s_j=1$ 于 $j\ge1$。另保留零权块 $X$ 的各标准列。由于下降块的 Hermitian 符号是 $(-1)^i$，上述等式给出 $v_j,v_k$ 的配对。对 $j+k\le2o+2$，该配对在 $j=k=0$ 时等于一，在 $j+k=2o+2$ 时等于负一，其余为零。 [引用引理 · Lagrange 插值的首项系数公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l106-exists_lagrange_weights) · [Lean 源码 · 把插值矩识别为各列的 Hermitian 配对](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=127#L113)

取 $X$ 的标准列及 $v_0,v_1,\ldots,v_n$，再乘框架 $p$。这些列线性独立，因为下降块的列是 Vandermonde 列经非零行、列缩放得到。它们的 Gram 矩阵等于目标列组的 Gram 矩阵。目标列组将 $X$ 和 $v_0$ 送到 $X_0$ 的坐标列，将 $v_1,\ldots,v_n$ 送到标准框架 $f_0,\ldots,f_o$。Witt 延拓定理给出 $x\in G_1$ 实现该对应。 [引用引理 · 保持 Gram 的列映射延拓到群元素](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l140-witt) · [Lean 源码 · 建立两个框架的列对应](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=137#L128)

**用剩余插值列控制大小。** 对 $0\le j\le2o$ 取 $V_j=pv_{j+1}$。前 $o+1$ 项是 $x^{-1}f_j$。插值配对告诉我们，$j+k\le2o$ 时 $\langle V_j,J_1V_k\rangle=-{\bf1}_{j+k=2o}$。又 $|t_i|^2\le b^5$，$c_{i+1}\ge1$，而 $p$ 是 Euclidean 酉矩阵。因此

$$
\|V_j\|^2\le 2n\,b^{5(j+1)}\le b^{2(5n-1)} .
$$

将短列的反对角配对代入大小界，得 $\operatorname{besselSize}(x)\le8n b^{5n-1}\le b^{5n}$。 [数学证明 · 由短列的反对角配对控制 Bessel 大小](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l97-besselsize_le_of_dual) · [Lean 源码 · 逐列估计范数并应用大小界](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=144#L138)

**识别两因子的相位。** 写 $Q=xp$，$D=Q\operatorname{diag}(\Lambda)Q^{-1}$，$\Lambda'$ 为紧因子权。由 $t_i=\Lambda_i-a$，在下降块上乘 $\Lambda_i$ 会把 $v_j$ 送成 $av_j+v_{j+1}$（$j\ge1$）。在 $v_0$ 上额外系数是 $c_0$。因此 $D$ 在零权块上为零，在 $X_0$ 的末列 $d_0$ 上取值 $ad_0+c_0f_0$，在 $f_j$（$j<o$）上取值 $af_j+f_{j+1}$。

令 $C$ 为简单根链矩阵。它将各 $f_j$（$j<o$）送到 $f_{j+1}$，并含有由 $J_1$ 伴随给出的对偶项，所以 $C$ 与 $D$ 都关于 $J_1$ 自伴。$D-C$ 将每个低层列 $f_j$ 送到 $af_j$。由自伴性，配对的高层对偶行也只有对角项，剩下的列和行在同一中间层。故 $D-C$ 按层级上三角。对 $(g,h)\in S$，L83 于是允许在 $\operatorname{tr}((D-C)(g-1))$ 中把 $g$ 换为 $\iota(h)$。此时只有 $X_0$ 上的块参与，恰等于 $\operatorname{tr}(\operatorname{diag}(\Lambda')(h-1))$。因此双因子相位之差只余 $\operatorname{tr}(C(g-1))$。链矩阵的迹公式给出

$$
\operatorname{tr}(C(g-1))=\sigma(g)+\overline{\sigma(g^{-1})}
=\sigma(g)-\overline{\sigma(g)}.
$$

该相位纯虚，在 $S$ 上相加。 [引用引理 · 简单根链矩阵的迹](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l88-fillingbesselcharmatrix "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 计算权矩阵在框架上的作用，并消去共同紧块](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=166#L145)

**检查剩余的双因子条件。** 在 L83 中取 $M=1$，得到两因子减去单位阵后的迹相等。紧群的符号全正，权为零或 $a\ge0$，故满足紧因子的权条件。对任意 $u\in U(X)$，取 $h$ 在 $X_0$ 的 $X$ 块上作用为 $u$、在末列上为恒等，令图元素为 $(\iota(h),h)$。由前面 $Q$ 在 $X$ 列上的对应，它在两因子中都作用为同一个 $u$，补空间上为恒等。这给出双因子条件要求的对角 $U(X)$。 [Lean 源码 · 迹的相等与共同 $U(X)$ 的显式嵌入](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=173#L167)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=173#L108)

### L177 isProperMap_fst_besselPairHom

因为 $S$ 在 $G_1\times H$ 中闭而 $H$ 紧，紧集 $K\subset G_1$ 的图投影原像是 $K\times H$ 的闭子集，因而紧。第一因子还要复合共轭和框架同胚，这两步保持全原像的紧性。所以第一因子映射是 proper 映射。 [Lean 源码 · 闭图投影复合两个同胚](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=179#L177)

### L185 exists_isBesselFunction

设 $\rho$ 是 $H$ 在 $\mathbb C^I$ 上的连续酉表示，且 $\langle v,\rho(h)v\rangle=\psi_u(h)$，其中 $\psi_u$ 是紧因子的系数。令 $M=8r^2+1$，假设左因子有足够大的间隙，$b\ge16$。在指定的 $x$，将

$$
D_x=\{(g,h)\in S:\|\pi(x^{-1}gx)-1\|\le1\}
$$

的测度用双因子 Laplace 积分的绝对值乘 $b^a$ 控制。目标是得到一个在 $x$ 有参数 $b^{M+a}$ 的峰值的 Bessel 函数。 [Lean 源码 · 系数、间隙和 Laplace 积分的前提](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=190#L181) · [双系数 Laplace 积分的下界](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l134-istwofactorlaplace_method)

**定义向量积分并验证可积。** 因 $\psi_u(1)=1$，有 $\|v\|=1$。记 $\phi(g)=\sigma(g)-\overline{\sigma(g)}$，取

$$
W(y)=\int_S
\psi(x^{-1}gy)e^{-\phi(g)}\rho(h^{-1})v\,d\lambda(g,h).
$$

被积向量的范数等于 $|\psi(x^{-1}gy)|$。系数衰减将它控制为 $(2/\|\pi(x^{-1}gy)\|)^M$。对 proper 同态 $(g,h)\mapsto\pi(x^{-1}gx)$ 使用积分衰减界，由 $\pi(x^{-1}gy)=\pi(x^{-1}gx)\pi(x^{-1}y)$，对所有 $y$ 均有

$$
\int_S\left(\frac{2}{\|\pi(x^{-1}gy)\|}\right)^M d\lambda
\le16^M\lambda(D_x).
$$

$D_x$ 有限测度，而且含单位元的一个开邻域，故测度为正。积分因此逐点存在且一致有界，联合可测的被积函数给出强可测的 $W$。 [引用引理 · proper 同态上的一致积分衰减界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 控制积分范数和强可测性](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=203#L191)

**验证变换律与卷积再生。** 对 $(g_0,h_0)\in S$，在 $W(g_0y)$ 中用图测度的右不变性，将积分变量替换为 $(g,h)(g_0,h_0)^{-1}$。由相位可加和表示的乘法，$W(g_0y)=e^{\phi(g_0)}\rho(h_0)W(y)$。分别取幺幂元与紧酉元，得到两条 Bessel 变换律。令 $e=d\psi$，展开 $W*e$。上面的统一积分估计与 $e\in L^1$ 允许交换积分。内层为 $\psi*e=\psi$，因为 $e$ 是幂等卷积核且 $d>0$。所以 $W*e=W$。 [离散级数的幂等卷积核](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l142-isidempotentkernel_psiinframe) · [Lean 源码 · 图上的右平移给出向量变换律](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=215#L204) · [Lean 源码 · 交换积分并使用离散级数核的再生关系](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=222#L216)

**从 Laplace 积分读出峰值。** 在 $y=x$ 处取 $\langle v,W(x)\rangle$。酉性给出 $\langle v,\rho(h^{-1})v\rangle=\overline{\psi_u(h)}$，所以这个内积正是双因子 Laplace 积分。由 $\|v\|=1$ 与假设，

$$
0<\lambda(D_x)\le b^a|\langle v,W(x)\rangle|
\le b^a\|W(x)\|.
$$

于是 $W(x)\ne0$。积分三角不等式给出峰值定义中的第一个点态界。将上式代入一致衰减界，并用 $16^M\le b^M$，得到另一个点态界，参数为 $b^{M+a}$。 [Lean 源码 · 把标量 Laplace 积分识别为峰值内积](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=211#L207) · [Lean 源码 · 从正测度推出非零并合并两个点态上界](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=225#L223)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=225#L185)
