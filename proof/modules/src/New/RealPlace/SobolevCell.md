# 从 Schur 导数界到固定截面的均方界

设 $k=\dim X_0$，$n=\varrho+1$，$r=k+2\varrho+1$。实位群写成 $G_1$，框架固定幺幂群为 $\mathcal U^0$，正定酉子群为 $\mathcal H$。记开胞腔为 $\Omega$，其截面为 $Z\mapsto\gamma_Z$，判别量为 $\mathfrak g(Z)$。 [数学证明 · 开胞腔截面的构造](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean)

坐标图的密度可以从框架截面的微分逐块算出。在固定截面点还要用到从区间边界值到立方体角点的 Sobolev 迭代。 [数学证明 · 开胞腔坐标的 Jacobian](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l67-opencellchart_jacobian) · [数学证明 · 区间上的 Sobolev 迹](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l53-sobolev_trace) · [数学证明 · 立方体角点的迭代](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l66-sobolev_chain)

这里使用的各阶 Schur 界来自离散级数核的卷积再生关系。 [数学证明 · 用卷积再生控制导数的加权积分](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l27-isbesselfunctionhasschurbound_of_convolve_eq)

### L19 le_lintegral_of_gramSection

设 $f\ge0$ 可测，且对每个 $k_0\in\mathcal H$，量 $L$ 都不超过

$$
\int_\Omega c_G\mathfrak g(Z)^{k-1}
\int_{\mathcal H}\int_{\mathcal U^0}\int_{\mathcal U^0}
 f\bigl(u k_0\gamma_Z(vh)^{-1}\bigr)\,du\,dv\,dh\,dZ .
$$

要证 $L\le\int_{G_1}f$。开胞腔坐标由 $Z$、两组幺幂坐标、$\mathcal H$ 的一组完整 Cayley 坐标和 $k_0$ 所在的一组 Cayley 列坐标组成。坐标图在开胞腔上单射，Haar 密度为 $\mathfrak g(Z)^{k-1}$ 乘两个 Cayley 密度，再除以 $\operatorname{vol}U(r)$。旋转换元引理给出一个可同时用于所有被积函数的中心相位。把其逆元的左平移并入 $f$，由 Haar 不变性消去旋转，得到未旋转的坐标积分不超过群积分。 [开胞腔坐标图的 Jacobian](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l67-opencellchart_jacobian) · [开胞腔坐标图的单射性](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l117-opencellchart_injon) · [引用引理 · 中心旋转后的坐标换元](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l135-haarlintegral_chart_rotate_le) · [Lean 源码 · 对群积分消去中心旋转](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=28#L19)

右侧完整 Cayley 坐标给出归一化 Haar 测度 $dh$ 及常数 $\operatorname{vol}U(k)$。左侧 Cayley 列的密度积分等于 $\operatorname{sphereDensity}(k,1)$，因为补块取零、其 Cayley 密度为一。将这些常数与 $1/\operatorname{vol}U(r)$ 合在一起，正是 $c_G$。因此坐标积分是上式对左侧 Cayley 列概率测度的平均。对每个 $k_0$ 都有该上式至少为 $L$，取平均后仍至少为 $L$，从而得到所求群积分下界。 [引用引理 · 单个 Cayley 列的密度积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean#l13-lintegral_cayleydensity_skewcolumnequiv) · [引用引理 · 完整 Cayley 坐标中的 Haar 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l105-lintegral_eq_cayleychart) · [Lean 源码 · 分离各坐标的测度并产生 $c_G$](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=33#L29)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=33#L19)

### L38 lintegral_mul_le_of_frameMatrix_le

设 $w,\phi\ge0$ 可测，$w$ 左 $\mathcal S$ 不变，$\int_{\mathcal U^0}\phi(uy)\,du\le K$ 对每个 $y$ 成立，且 $R\ge1$。假设 $s\in\mathcal U$ 且 $y,sy$ 均使 $\phi$ 非零时，$s$ 的框架矩阵各项的模至多为 $R$。沿 $\mathcal U$ 的轨道展开 $\int\phi w$。由于 $w$ 沿轨道不变，只需在每条轨道上证明 $\int_{\mathcal U}\phi(uy)\,du\le K(2R)^{2n^2}$。若被积函数在轨道上恒为零，结论立即成立。否则在幺模群中右平移，取使 $\phi$ 非零的点为基点。将 Haar 测度拆成 $\mathcal U^0$ 的 Haar 测度与上三角框架坐标的 Lebesgue 测度。非零贡献的各框架坐标都在半径 $R$ 的复圆盘内，每个圆盘面积 $\pi R^2\le(2R)^2$。这样的坐标至多有 $n^2$ 个，对每个固定坐标的 $\mathcal U^0$ 纤维，积分至多为 $K$。由 $R\ge1$ 得到所需轨道界，再乘 $w$ 对商空间积分。

$$
\int_{G_1}\phi w\le K(2R)^{2n^2}\int_{\mathcal U\backslash G_1} w .
$$

[$\mathcal U$ 的 Haar 测度分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l239-shapebesselhaar) · [Lean 源码 · 以有界框架的坐标区域限制纤维积分](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=54#L35)

### L62 lintegral_gramSection_integral_le

设 $P\ge8r$。假设 $Z$ 的 $P^{-6}$ 邻域包含在开胞腔内，其中框架判别量至少为 $c>0$，矩阵及其逆的范数和末坐标余量的逆平方根都至多为 $P$。设 Bessel 向量 $F_0$ 属于一族连续的 Bessel 导数向量 $F_w$，沿曲线求导时由导数字加上一个矩阵指标得到各项。假设对长度至多 $2n^2$ 的导数字 $w$，向量 $F_w$ 的 Schur 常数至多为 $P^{2|w|}D$。取可测可积的 $\phi$，要求 $\phi(y)\ne0$ 时 $\|y\|\le P^{20}$。要在固定 $Z$ 证明

$$
c_Gc^{k-1}\int_{\|u\|\le P^{20}}\int_{\mathcal H}
\left\|\int_{G_1}\phi(y)F_0(\gamma_Z(uh)^{-1}y)\,dy\right\|^2 dh\,du
\ \le\ P^{2000n^2} D\int_{G_1}|\phi|^2 .
$$

[Bessel 导数字的导数式与商上的 Schur 界](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l54-schurle "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 截面均方界的前提及结论](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=68#L58)

**将截面点放入实坐标立方体。** 用实部和虚部将框架矩阵写成 $d=2n^2$ 个实坐标，记保测坐标映射为 $e$，令 $X=Z+e(x)$。在立方体 $0\le x_a\le P^{-8}$ 中，$\|X-Z\|\le2n^2 P^{-8}<P^{-6}/2$。记以 $Z$ 为中心、半径 $P^{-6}/2$ 的开球为 $Q$。对每个 $X\in Q$，以 $X$ 为中心、半径 $P^{-6}/2$ 的球仍在原邻域内。截面矩阵的微分界给出 $\|\gamma_X\|\le P^{12}$、$\|d\gamma_X\|\le4P^{18}$。固定 $(h,u)$，其中 $h$ 的嵌入为酉矩阵，且 $\|u\|\le P^{20}$，并设 $g_x=\gamma_X(uh)^{-1}$。一个单位实坐标方向由 $e$ 送到一个矩阵单位或其虚数倍，算子范数为一。沿这个坐标求导，写 $g_x'=g_x A_x$。由群元和逆元的算子范数相等，$\|g_x^{-1}\|\le P^{32}$，且 $\|g_x'\|\le4P^{38}$，故 $P^{40}\|A_x\|\le P^{112}$。 [数学证明 · 截面矩阵及其局部导数的范数界](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l96-norm_sectionmatrix_le) · [Lean 源码 · 选择保测坐标和小立方体](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=80#L69) · [Lean 源码 · 控制移动截面的右对数导数](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=104#L92)

**构造可迭代求导的积分。** 在 $g_x y$ 处，右对数导数为 $y^{-1}A_x y$。每个矩阵元素展开为 $\sum_{a,b}(y^{-1})_{ia}(A_x)_{ab}y_{bj}$，因此可用四个矩阵指标作为一个字母 $\ell$。给定字 $w$，记 $\operatorname{pr}(w)$ 为保留 Bessel 导数指标 $(i,j)$ 的字。令 $\psi_w$ 从 $\phi$ 开始，每附加一个字母就乘 $(y^{-1})_{ia}y_{bj}/P^{40}$。在 $\phi$ 的支撑上这些因子的模至多一，所以 $|\psi_w|\le|\phi|$。定义

$$
f_w(x,h,u)=\int \psi_w(y)\,F_{\operatorname{pr}(w)}(g_x y)\,dy .
$$

Bessel 向量及各导数向量有界，$\phi$ 可积。在 $Q$ 内，各坐标的导数被 $|\phi(y)|$ 乘有限常数所控制，因此支配求导定理允许把导数移入积分。把 $P^{40}(A_x)_{ab}$ 提到积分号外，再用三角不等式，得到

$$
\|\partial_{x_a}f_w(x,h,u)\|\le P^{112}\sum_\ell\|f_{\ell w}(x,h,u)\|.
$$

[Lean 源码 · 定义吸收 $y^{-1}A_xy$ 各项的测试函数](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=90#L81) · [Lean 源码 · 以可积上界允许在积分内求导](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=115#L105)

**对立方体积分应用商空间 Schur 界。** 固定字 $w$，取非负可测函数 $\chi$，使它沿每条 $\mathcal U^0$ 轨道的积分为一。记 $Z(g)$ 为群元的框架 Gram 矩阵，定义

$$
m(g)=\chi(g)\,\mathbf 1_{\{Z(g)\in Q\}},\qquad
V_w(g)=\left\|\int\psi_w(y)F_{\operatorname{pr}(w)}(gy)\,dy\right\|^2.
$$

$V_w$ 左 $\mathcal S$ 不变，因而左乘坐标图中的 $\mathcal U^0$ 和 $\mathcal H$ 分量不改变它。Gram 矩阵也不变，所以沿左侧 $\mathcal U^0$ 对 $mV_w$ 积分只留下 $V_w$ 与 $Q$ 的指示函数。在 $Q$ 内有 $\mathfrak g(X)\ge c$，坐标映射保持测度。对每个左侧紧子群元，开胞腔坐标积分都控制立方体上的 $|f_w|^2$ 积分，其中 $(h,u)$ 的测度为 $c_G c^{k-1}dh\,du$，也可进一步限制到 $\|u\|\le P^{20}$。由开胞腔的积分下界，该立方体积分不超过 $\int_{G_1}mV_w$。若 $m(g)$ 和 $m(sg)$ 均非零且 $s\in\mathcal U$，则 $Z(g)$ 和 $Z(sg)$ 都在 $Q$ 内。由 $Z(g)=\mathrm{frameMatrix}(s)^* Z(sg)$，乘上 $Z(sg)$ 的逆可知框架矩阵的各项至多为 $P^2$。函数 $m$ 沿每条 $\mathcal U^0$ 轨道的积分至多一。将幺幂轨道积分界用于 $K=1,R=P^2$，再把 Schur 界用于 $\psi_w$，用 $|\psi_w|\le|\phi|$，得到该字的立方体均方至多

$$
(2P^2)^{2n^2}P^{2|w|}D\int|\phi|^2.
$$

当 $|w|\le d$，此上界至多 $P^{10n^2}D\int|\phi|^2$。 [数学证明 · 幺幂元框架矩阵与 Gram 矩阵的关系](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l88-realframegram_eq_framematrix_mul) · [Lean 源码 · 先用坐标图转到群上，再由 Schur 界控制商积分](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=131#L116)

**逐坐标取 Sobolev 迹。** 使用长度 $P^{-8}$ 的立方体及导数系数 $P^{112}$。字母数为 $r^4\le P^4$。每个坐标的 Sobolev 系数至多

$$
2P^8\bigl(1+(r^4P^{112})^2\bigr)\le P^{242}.
$$

对 $d=2n^2$ 个坐标迭代，再乘立方体均方上界，得到角点 $x=0$ 的均方至多 $P^{494n^2}D\int|\phi|^2\le P^{2000n^2}D\int|\phi|^2$。空字时 $F_{\operatorname{pr}(\varnothing)}=F_0$，且 $\psi_{\varnothing}=\phi$，这就是所需的固定截面估计。 [引用引理 · 逐坐标应用一维 Sobolev 迹的迭代](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l66-sobolev_chain) · [Lean 源码 · 代入字母数、尺度和 Schur 常数](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=134#L132)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FSobolevCell.lean&view=source&end=134#L62)
