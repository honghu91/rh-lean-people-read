# 酉群的 Cayley 坐标与 Haar 密度

令 $J$ 为 $N$ 阶 Hermitian 对合，$S(y)$ 为实矩阵 $y$ 所表示的斜 Hermitian 矩阵。Cayley 坐标将这 $N^2$ 个实坐标送到酉群。拉回微分形式 $Jg^{-1}dg$ 并取绝对行列式，得到坐标密度。下面还用标量旋转证明这一密度在群乘法下给出保测换元。 [数学证明 · 斜 Hermitian 矩阵的实坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean)

合同变换在斜 Hermitian 空间的行列式，可以从全复矩阵空间上的行列式开平方得到。 [数学证明 · 合同变换的实坐标行列式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence)

### L21 cayleyDenom

令 $T=\tfrac12J^{-1}S(y)$。Cayley 变换的分母是 $D_J(y)=I-T$。由 $S(y)^*=-S(y)$ 可知 $T^*J+JT=0$。 [Lean 源码 · 从实坐标定义 Cayley 分母](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=21#L19)

### L28 cayleyChart

若 $D=I-T$ 可逆，令 $g=(I+T)D^{-1}=2D^{-1}-I$。由 $T^*J+JT=0$，

$$
(I+T)^*J(I+T)=(I-T)^*J(I-T).
$$

两边以 $D^{-1}$ 作合同变换，得 $g^*Jg=J$。分母奇异时，Lean 的全定义矩阵逆取零，故公式的值为 $-I$，仍在群内。 [Lean 源码 · 验证正规区域中的 Gram 等式并处理零逆值](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=31#L26)

### L35 cayleyDensity

坐标密度取为

$$
w_J(y)=\bigl(|\det J|\,|\det D_J(y)|^2\bigr)^{-N}.
$$

在 $\det D_J(y)\ne0$ 的坐标域上，这个密度等于所拉回的群上微分形式的绝对 Jacobian。 [Cayley 对数微分的绝对行列式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l128-abs_det_logderivu_cayleychart) · [Lean 源码 · Cayley 密度的公式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=35#L33)

### L39 sphereDensity

定义 $\sigma_k(u)=2\pi^k u^{k-1}/(k-1)!$。对 $k\ge1$，半径 $\rho$ 的 $\mathbb C^k$ 球面具有实维数 $2k-1$，其面积为 $\rho\,\sigma_k(\rho^2)$。 [Lean 源码 · 球面密度与半径参数](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=39#L37)

### L42 volU

定义紧酉群的体积常数 $V_N=\prod_{k=1}^{N}\sigma_k(1)$，每项是一个单位复球面的面积。这个常数用于将紧酉群的 Cayley 密度归一。 [Lean 源码 · 从一阶到 $N$ 阶的球面面积积](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=42#L41) · [数学证明 · 逐行积分得到该归一化](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean#l18-isprobabilitymeasure_haaru)

### L47 haarU

在开集 $\mathcal D_J=\{y:\det D_J(y)\ne0\}$ 上取 Lebesgue 测度，乘密度 $w_J(y)/V_N$，再沿 Cayley 映射推到 $U(J)$。这就是这里选用的测度 $\mu_J$。 [Lean 源码 · 加权 Lebesgue 测度在坐标图下的推前](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=48#L44)

### L50 measureSpaceU

以 $\mu_J$ 作为 $U(J)$ 的体积测度，因此后续出现的群体积都使用这个归一化。 [Lean 源码 · 为酉群指定 Cayley 测度](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source#L50)

### L52 volU_pos

每个 $\sigma_k(1)=2\pi^k/(k-1)!$ 严格为正，有限积 $V_N$ 也严格为正。零维时空积为一。 [Lean 源码 · 体积常数为正](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source#L52)

### L54 det_cayleyDenom_one_ne_zero

当 $J=I$ 时，分母 $I-S(y)/2$ 的 Hermitian 部分为 $I$。若它消去非零向量 $v$，取内积实部会得到 $0=\|v\|^2$，矛盾。故其行列式非零。 [Lean 源码 · 从 Hermitian 部分正定得到可逆](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=55#L54)

### L64 measurable_cayleyChart

在 $\mathcal D_J$ 上，矩阵逆由伴随矩阵除以行列式给出，Cayley 映射因而连续。可测补集上的取值为常量 $-I$。结合酉群的矩阵诱导可测结构，可知全定义的 Cayley 映射可测。 [Lean 源码 · 用矩阵逆的公式验证 Cayley 映射可测](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=65#L64)

### L68 continuous_cayleyDenom

分母是 $y$ 的仿射线性函数，因为 $S$ 实线性。有限维下该映射连续。 [Lean 源码 · 展开 Cayley 分母的线性部分](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=68#L67)

### L73 logDerivU_cayleyChart

在正规坐标点设 $X=D_J(y)^{-1}$，则 $g=2X-I$。沿方向 $v$ 由矩阵逆的导数公式，

$$
dg(v)=XJ^{-1}S(v)X.
$$

又 $Jg^{-1}=g^*J$。以 $g=(I+T)X$ 及 $(I+T)^*J=J(I-T)$ 计算，得 $g^*JX=X^*J$，所以

$$
Jg^{-1}dg(v)=X^*S(v)X.
$$

这给出 Cayley 映射的可微性及其拉回微分形式。 [Lean 源码 · 对矩阵逆求导并用酉关系化成合同变换](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=81#L70)

### L84 cayleyChartInv

从 $g=2D^{-1}-I$ 解出 $D=2(g+I)^{-1}$，故 $T=I-2(g+I)^{-1}$。取 $2JT$ 的斜 Hermitian 实坐标，得到逆图的公式。 [Lean 源码 · 解出并取 $2J(I-2(g+I)^{-1})$ 的实坐标](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=84#L83)

### L86 cayleyChart_injOn

在 $\mathcal D_J$ 上，$g+I=2D^{-1}$ 可逆。将它代入上一条逆图公式，取出的实坐标是 $S(y)$ 的原坐标 $y$。故逆图是该域上的左逆，Cayley 映射在该域单射。 [Lean 源码 · 将显式逆图与 Cayley 变换复合](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=87#L86)

### L89 cayleyChart_cayleyChartInv

设 $g+I$ 可逆，令 $T=(g-I)(g+I)^{-1}$。把 $T^*J+JT$ 左右分别乘 $(g+I)^*$ 和 $g+I$，得到 $2(g^*Jg-J)=0$。因此 $2JT$ 是斜 Hermitian，取实坐标再还原后仍为它。此时分母 $I-T=2(g+I)^{-1}$ 可逆，代回 Cayley 公式得到 $g$。 [Lean 源码 · 验证逆图在 $g+I$ 可逆时取回原元素](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=93#L89)

### L95 measurableEmbedding_cayleyChart

坐标图在 $\mathcal D_J$ 上连续，其像由 $g+I$ 可逆刻画，且逆图在像上连续。这给出两个开子空间间的同胚，也给出标准 Borel 结构下的可测嵌入。 [Lean 源码 · 由开坐标域上的单射得到可测嵌入](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=97#L95)

### L105 lintegral_eq_cayleyChart

将 $\mu_J$ 的定义代入非负积分。先按可测嵌入的推前公式拉回被积函数，再展开加权测度，得到

$$
\int_{U(J)}^- f(g)\,d\mu_J(g)
=\int_{\mathcal D_J}^-\frac{w_J(y)}{V_N}\,f(\mathcal C_J(y))\,dy.
$$

这里 $\mathcal C_J$ 表示 Cayley 映射。 [Lean 源码 · 展开推前测度、密度和坐标域](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=109#L99)

### L112 cayleyChart_jacobian

设 $J'$ 也是 Hermitian 对合。设在 $p$ 附近，取值于 $U(J')$ 的映射写成 $\Phi(q)=a\mathcal C_J(y(q))b$，其中 $a,b$ 可逆、$b^*(\epsilon J)b=J'$，且 $\epsilon$ 为非零实数。假设 $L=dy_p$ 存在，$D_J(y(p))$ 可逆。记 $e$ 为参数空间到实矩阵空间的线性坐标，并写 $g=\mathcal C_J(y(p))$、$X=D_J(y(p))^{-1}$。左因子在对数微分中消去，故

$$
J'\Phi^{-1}d\Phi(v)
=\epsilon b^*Jg^{-1}dg(v)b
=\epsilon (Xb)^*S(Lv)(Xb).
$$

斜 Hermitian 空间的实维数为 $N^2$。对该空间上的合同变换，其实行列式绝对值为 $|\det(Xb)|^{2N}$。乘 $\epsilon$ 另给出 $|\epsilon|^{N^2}$，而 $L$ 在参数坐标中给出 $|\det(e^{-1}L)|$。取 $b^*(\epsilon J)b=J'$ 的行列式并用 $|\det J'|=1$，得到

$$
|\epsilon|^{N^2}|\det b|^{2N}=|\det J|^{-N}.
$$

再用 $\det X=(\det D_J(y(p)))^{-1}$，得到绝对 Jacobian 恰为 $|\det(e^{-1}L)|w_J(y(p))$。 [引用引理 · 斜 Hermitian 空间上合同变换的实行列式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence) · [Lean 源码 · 复合求导并消去形式缩放与右矩阵的行列式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=123#L112)

### L128 abs_det_logDerivU_cayleyChart

在上一条取 $a=b=I$、$\epsilon=1$、$y(p)=p$ 和恒等坐标。复合的普通 Jacobian 因子为一，所以 $Jg^{-1}dg$ 在实坐标中的绝对行列式正是 $w_J(y)$。 [Lean 源码 · 对未平移的 Cayley 图应用 Jacobian 公式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=130#L125)

### L135 Haar.lintegral_chart_rotate_le

设 $\Phi$ 从有限维实赋范空间映至 $U(J)$，在可测集 $A$ 上单射且可微。设 $Jg^{-1}dg$ 的拉回在给定保测线性坐标中的绝对 Jacobian 为 $w(p)$。对固定 $g\in U(J)$，若 $e^{it}g+I$ 奇异，则 $e^{it}$ 在 $-g^{-1}$ 的有限谱内。对应的 $t$ 至多可数，因而是零测集。利用 Fubini 交换 $t,p$，对几乎每个 $t$，可在 $A$ 的可测全测度子集 $A_t$ 上取

$$
u(p)=\mathcal C_J^{-1}(e^{it}\Phi(p)).
$$

$u$ 在 $A_t$ 上单射，因为 $\Phi$、旋转和逆图都单射。逆图由光滑的矩阵运算组成，所以 $u$ 在这些点可微。 [Lean 源码 · 用有限谱找出几乎处处可用的旋转和逆坐标](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=151#L132)

固定这样的 $t$。左乘常矩阵 $e^{it}I$ 保持 $Jg^{-1}dg$，而旋转后的 $\Phi$ 等于 $\mathcal C_J\circ u$。由 Cayley 复合的 Jacobian 公式，$w(p)$ 是 $w_J(u(p))$ 乘普通坐标变换的绝对 Jacobian。对单射 $u$ 应用面积公式，左侧积分化为 $u(A_t)\subseteq\mathcal D_J$ 上的 Cayley 密度积分。扩大到整个 $\mathcal D_J$，得到对任意 $f\ge0$ 的不等式 [含坐标复合的 Cayley Jacobian 公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l112-cayleychart_jacobian)

$$
\int_A^-\frac{w(p)}{V_N}f(e^{it}\Phi(p))\,dp
\le\int_{U(J)}^-f(g)\,d\mu_J(g).
$$

[Lean 源码 · 用面积公式在逆 Cayley 坐标中换元并扩大积分域](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=159#L152)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=159#L135)

### L163 lintegral_comp_le_haarU

设双射 $\phi:U(J)\to U(J')$ 由 $\phi(g)=agb$ 给出，其中 $a,b$ 可逆、$\epsilon$ 为非零实数，且 $b^*(\epsilon J)b=J'$。复合图 $\phi\circ\mathcal C_J$ 的 Jacobian 仍为 $w_J$。旋转积分界对几乎每个 $t$ 成立。同时要求 $-t$ 对 $J'$ 自己的 Cayley 图也满足该积分界。由于 $t\mapsto-t$ 保持 Lebesgue 测度，两条件可同时成立。给第一条界取测试函数 $g'\mapsto f(e^{-it}g')$，旋转在左侧抵消。再用第二条界，得到 [Cayley 复合图的 Jacobian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l112-cayleychart_jacobian) · [旋转后换元的积分界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l135-haarlintegral_chart_rotate_le)

$$
\int_{U(J)}^- f(\phi(g))\,d\mu_J(g)
\le \int_{U(J')}^- f(e^{-it}g')\,d\mu_{J'}(g')
\le\int_{U(J')}^- f(g')\,d\mu_{J'}(g').
$$

[Lean 源码 · 用两个相反的好旋转合成无旋转的积分界](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=169#L163)

### L173 measurePreserving_haarU

逆映射为 $\phi^{-1}(g')=a^{-1}g'b^{-1}$，且 $(b^{-1})^*(\epsilon^{-1}J')b^{-1}=J$。对逆映射和测试函数 $f\circ\phi$ 应用积分界，得到反向不等式。因此 $\phi$ 保持非负可测测试函数的积分，即 $\phi_*\mu_J=\mu_{J'}$。 [双射的积分上界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l163-lintegral_comp_le_haaru) · [Lean 源码 · 对双射及其逆分别应用积分界](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=177#L171)

### L181 Cayley 测度是 Haar 测度

用同时限制坐标范数和密度大小的可数族覆盖坐标域，各集合的加权 Lebesgue 测度有限。可测嵌入将它们送到可测集，像外测度为零，故推前 $\mu_J$ 是 $\sigma$ 有限的。在 $y=0$ 附近分母可逆且密度严格为正，因此测度非零。对任意左平移，在保测公式中取右矩阵为 $I$，得 $\mu_J$ 左不变。由左不变测度的 Haar 唯一性，$\mu_J$ 是 Haar 测度的正倍数。 [Cayley 测度的保测公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l173-measurepreserving_haaru) · [Lean 源码 · 证明 σ 有限、正性和左不变性，再用 Haar 唯一性](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean&view=source&end=189#L181)
