# 固定框架向量如何压低有限位相位积分

设 $K_T$ 为有限位集合 $T$ 上的整酉群，$C_T=K_T(g)$ 为其主同余子群。对任意 $C_T\le Z\le K_T$，记 $M(Z)$ 为该层所用 Haar 测度下的体积。记

$$
Q(Z)=\int\left|\int_Z\chi_g(yxy^{-1})\,dM(y)\right|^2dM(x).
$$

这里 $\chi_g$ 在 $\mathcal U K_T(g)$ 上由简单根和的加法特征给出，在其余点取零。以下证明每在一个选定位点固定一个指定的非零框架向量，就可在 $Q(Z)/M(Z)$ 的上界中得到一个 $b^{-6k}$ 因子，其中 $k=|\kappa|$。 [相位函数](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l23-integralplacephase) · [中间子群与底层相位积分](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l69-levelintermediategroup "从这组定义或引理的第一条中文小节开始")

有限位格层的 Haar 测度可以用逐层卷积计算，其整酉群体积上下界在后面的相位估计中使用。 [整酉群体积下界](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l240-integralplaceisstdlevelle_stackmeasure_boxset)

### L19 Filling.volume_nonunits_le

假设 $T$ 中每个位点是某个选定位点或其共轭。令 $R_T=\prod_{w\in T}\mathcal O_w$，其体积为一。任一非单位整数至少有一个不为单位的局部分量。因此非单位集合包含于这些集合的并

$$
\bigcup_{w\in T}\left(\varpi_w\mathcal O_w\times\prod_{j\ne w}\mathcal O_j\right),
$$

其中 $\varpi_w$ 是 $w$ 处的均匀元。第 $w$ 个集合体积为 $q_w^{-1}$，因为它是指数 $q_w$ 的整加法子群。 [Lean 源码 · 以各位点的最大理想覆盖非单位](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=27#L19) · [Lean 源码 · 用局部模数计算每个集合的体积](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=34#L32)

两个辅助素数各有 $f$ 个选定位点，所以 $|T|\le4f$。这些位点和其共轭的范数都至少 $b^{10}$。用并的体积上界及 $f\le b/1000$，

$$
M_{\mathrm{add}}(R_T\setminus R_T^\times)\le4f\,b^{-10}\le b^{-9}.
$$

同时 $b\ge1000$ 保证 $b^9\ge2$。 [Lean 源码 · 对所有位点求和并用位点数上界](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=31#L28)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=34#L19)

### L40 Filling.IsFillingLevel.exists_intermediateGroup_one_prime

设 $g^{-1}$ 在 $T_0$ 外整。若未指定需固定向量的位点，取 $Z=K_T$，上界即为等式。若指定了 $w$，记其剩余域阶为 $q_0$，并设 $T=T_0\cap\{w,\bar w\}$。因 $g$ 在 $w$ 处的加法阶为正，$g^{-1}$ 在该处不整，所以 $w\in T_0$，从而 $w\in T$。从全局整格稳定子 $K$ 取 $T$ 分量得到满射 $p:K\to K_T$，因为可将任意局部整酉元在其余位点延为单位矩阵。 [数学证明 · 将局部酉元在其余位点延拓为一](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l78-exists_toplaces_eq) · [Lean 源码 · 确定像与选中位点](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=58#L40)

令 $H\le K$ 为在 $w$ 所指定的约化方向固定非零向量的子群。共轭方向用逆转置并经 Gram 矩阵共轭的自同构换回原方向。因为 $w\in T$，$p^{-1}(C_T)$ 中的矩阵在 $w$ 约化为单位元，所以 $p^{-1}(C_T)\subset H$。取 $Z=p(H)$，得 $C_T\le Z\le K_T$，且它含有满足固定条件的全局矩阵的 $T$ 分量。 [两种约化方向的转换](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l119-idorinvadjoint) · [Lean 源码 · 用稳定子的像构造中间子群](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=61#L52)

因为 $H$ 含 $\ker p$，有 $[K_T:Z]=[K:H]$。约化满射，加上共轭方向的群自同构，说明该指数等于 $\mathrm{GL}_r(\mathbb F_{q_0})$ 中单个非零向量的稳定子指数。框架包含映射单射，给定的框架坐标确实给出非零向量。一般线性群在非零向量上可迁，故指数为 $q_0^r-1$。因此

$$
M(Z)=\frac{M(K_T)}{q_0^r-1}.
$$

[引用引理 · 非零向量的稳定子指数](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l103-index_stabilizer_gl_vector) · [Lean 源码 · 子群指数与 Haar 体积](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=80#L73)

令 $n=o+1$、$D=10^{10}n^4$、$t=k-D$。参数条件给出 $k\ge3D+12$。底层相位积分界和非单位体积界给出

$$
Q(Z)\le M(Z)M(C_T)\bigl(M(Z)+b^{-9(t+1)}2^{-n}\bigr).
$$

对 $K_T$，只保留外层积分中 $x\in C_T$ 的部分。$C_T$ 在 $K_T$ 中正规，此时内层相位恒为一，所以 $Q(K_T)\ge M(K_T)^2M(C_T)$。同时 $M(K_T)\ge2^{-n}$。 [引用引理 · 底层相位积分的上界](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l387-integralplaceisstdlevelfloorzeroform_le_main_term) · [引用引理 · 主层上的精确积分和整体体积下界](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l133-integralplaceisstdlevelfloorzeroform_on_conggroup) · [Lean 源码 · 代入非单位体积与主层积分](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=69#L63)

一般线性群的维数是 $r=k+2o+1$，而 $q_0\ge b^{10}$。由 $q_0^r-1\ge q_0^{r-1}\ge b^{10k}$，得 $b^{6k}M(Z)\le b^{-4k}M(K_T)\le M(K_T)/2$。另一方面，$9(t+1)-6k=3k-9D+9\ge1$，故 $b^{6k-9(t+1)}2^{-n}\le M(K_T)/2$。将两项相加后代入相位积分上下界，得到 $Q(Z)M(K_T)b^{6k}\le Q(K_T)M(Z)$。 [整个空间的基指标](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l51-shapebesselindex) · [Lean 源码 · 用指数与参数链压低两项](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=81#L70)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=81#L40)

### L86 Filling.IsFillingLevel.exists_intermediateGroup_lines

将 $T$ 按要求固定向量的位点分开。每个指定的 $w$ 给出一块 $T\cap\{w,\bar w\}$，另有一块收纳其余位点。所选位点互异且其共轭不在选点中，所以这些块互不相交且分别共轭稳定。对每块应用上一条，在指定块取单点稳定子，在剩余块取整个整群，得到 $Z_i$。 [Lean 源码 · 划分共轭稳定的位点块，逐块选子群](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=100#L86)

取分量给出酉群的同构 $G_T\simeq\prod_iG_{T_i}$。反向把不同块的矩阵项拼回原位点，酉等式按块成立。整性、主同余与幺幂条件也都是逐块条件。全局加法特征是各块字符的乘积，因为零延拓的各块加成原阿代尔。相位函数的支撑条件 $x\in\mathcal U K_T(g)$ 在每个块分别成立才成立，且在支撑内用简单根和及字符的乘积公式。因此 $\chi_{g,T}(x)=\prod_i\chi_{g,T_i}(x_i)$。 [Lean 源码 · 证明酉群和主层分解，并将相位按块分解](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=127#L101)

令 $Z$ 为各 $Z_i$ 直积的原像。整体 Haar 测度在这个同构下是各块 Haar 乘积的正标量 $a$ 倍。体积变为 $M(Z)=a\prod_iM_i(Z_i)$。相位积分的内层积分也各分量相乘并乘以 $a$，取模平方得到 $a^2$，外层再乘 $a$，所以 $Q(Z)=a^3\prod_iQ_i(Z_i)$。同样的公式适用于 $K_T$。 [Lean 源码 · 分解体积和内外两层积分](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=140#L128)

将各块的不等式相乘。两边在还原为整体的 $Q$ 与 $M$ 时都乘以 $a^4$。每个指定块提供一个 $b^{6k}$，其余块提供 $1$，故最终

$$
Q(Z)M(K_T)b^{6k|S_g|}\le Q(K_T)M(Z).
$$

各 $Z_i$ 都含该块主层且包含满足固定要求的全局点的相应分量，所以 $Z$ 具有所需的成员条件。 [Lean 源码 · 乘起所有块的界与成员条件](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=143#L141)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFixedLines.lean&view=source&end=143#L86)
