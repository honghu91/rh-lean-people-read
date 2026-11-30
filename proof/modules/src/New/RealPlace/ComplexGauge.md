# 复数位的 Haar 归一化与尺度

记 $k=|\kappa|$、$n=\varrho+1$，$r$ 为全空间的秩。$G_1$ 是复数位的酉群，群所保持的 Hermitian 矩阵为 $J_1$。

### L18 RealPlaceSizes

所用参数满足 $\rho=b^{6n+2}\ge8r$、$b\ge2$，以及 $k=s+3n+2\ge n^7$、$s>10^9n^3$、$\varrho\ge10^8$。这些条件分别控制截断盒和后续壳层估计中的幂。 [Lean 源码 · 数值假设](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=25#L15)

### L32 RealPlaceSizes.complexLevel

在最后一层剩余空间中取双曲向量 $(1+\mathrm i)(x_{k_0}\pm z)/2$，其余 $x_i$ 组成正交归一部分。顶层紧子群测度 $\mu_H$ 是紧酉群 Haar 概率测度经嵌入的推前，所以右不变，且任一集合的质量至多 $1$。最后一个双曲层的 $\theta_\varrho$ 为对应胞腔坐标的分布与 $\mu_H$ 的卷积。其轨道点推前等于规定的二次曲面测度。 [复双曲基](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l46-complexbasis) · [顶层轨道点测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l131-map_orbitpoint_celllaw_top) · [Lean 源码 · 复数位的测度数据](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=41#L32)

尺度单位元取 $1$，向量球取 Euclidean 半径 $1/4$ 的开球，矩阵盒取算子范数至多 $\rho$ 的酉矩阵，位置集取全群。开球的闭包紧，矩阵盒是酉群中紧集，故满足层的拓扑和可测条件。 [Lean 源码 · 球、盒、位置及其性质](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=39#L33)

### L45 RealPlaceSizes.haarRatio

逐层测度构造给出右平移不变的 $\mathbb M$。由右不变测度的比例定理，选 $\lambda$ 使 $\mathbb M=\lambda\,dy$，其中 $dy$ 是既定的群 Haar 测度。此时 $\lambda$ 取值在非负扩展实数中，下一条给出其范围。 [群测度的右不变性](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l188-levelismulrightinvariant_groupmeasure) · [右 Haar 比例定理](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l205-exists_eq_smul_haar) · [Lean 源码 · 选取比例常数](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=46#L43)

### L50 RealPlaceSizes.haarRatio_spec

逐层展开 $\theta_\varrho*\cdots*\theta_0$。对前 $l$ 个双曲层，单层 Weyl 分布收到左边，Heisenberg 测度收到右边，留下尚未展开的层测度在中间。归纳使用比这些层更高的子群与相应 Weyl 元的交换律，以及 $\operatorname{md}(c)=|c|^2$。当 $l=\varrho$ 时，右边的 Heisenberg 卷积等于 Bessel 幺幂群 $\mathcal U$ 的 Haar 测度。另一方面 $\mathbb M$ 是这份幺幂 Haar 测度与 $\theta_{\rm all}=\theta_{\varrho+1}*\cdots*\theta_0$ 的卷积。因此由商测度的展开公式，对可测的左 $\mathcal U$ 不变函数 $f\ge0$，

$$
\int f\,d\theta_{\rm all}=\lambda\int_{\mathcal U\backslash G_1} f .
$$

[Heisenberg 卷积为幺幂 Haar 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean#l39-ascconv_heisenbergmeasure_eq_besselhaar) · [Lean 源码 · 拆开层测度并识别商测度](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=68#L54)

为控制 $\lambda$，取 $f$ 为算子范数至多 $2$ 的群盒的指示函数。其 Haar 积分严格正且有限，且在紧酉因子左右平移与取逆时保持。对开胞腔的 Gram 截面积分用 Bruhat 坐标

$$
Z=X^*\operatorname{diag}(c_0,\ldots,c_\varrho)Y,
$$

其中 $X,Y$ 为上单位三角阵。Bruhat 的 Jacobian 是 $\prod_{a<\varrho}|c_a|^{4(\varrho-a)}$。由行列式与前 $\varrho$ 阶主子式，

$$
\mathfrak g(Z)=
\prod_{a<\varrho}|c_a|^2\,(|c_\varrho|^2-1).
$$

在几乎处处非零的 $c_a$ 上，开条件恰为 $|c_\varrho|>1$。因此胞腔测度的密度 $c_G\mathfrak g(Z)^{k-1}$ 乘 Jacobian，正是各层胞腔坐标密度的乘积再乘 $V_k/V_r$，其中 $V_j=\operatorname{vol}U(j)$。 [Bruhat 坐标的 Jacobian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l116-lintegral_bruhat_coords) · [开胞腔的积分下界](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l19-le_lintegral_of_gramsection) · [Lean 源码 · 按坐标比较两个密度](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=102#L69)

胞腔坐标给的群元与 Gram 截面具有同一 $Z$。它们只差左右的标架稳定子，可分解为固定标架的幺幂元与紧酉元。在固定标架幺幂积分中，用共轭、平移和取逆换元，吸收这两个稳定子。余下紧酉因子由测试函数的不变性吸收。由 Gram 截面积分的下界即得 $(V_k/V_r)\int f\,d\mathbb M\le\int f\,dy$。代入 $\mathbb M=\lambda\,dy$ 并除以测试函数的正有限积分，得 $\lambda V_k/V_r\le1$。于是 $\lambda$ 有限，又因 $\mathbb M\ne0$ 得 $\lambda>0$。 [同一 Gram 矩阵下的左右稳定子](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean#l66-exists_eq_mul_gramsection_mul) · [Lean 源码 · 换元吸收稳定子](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=111#L103)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=111#L50)

### L113 复数位全层测度的 Haar 实例

上一条给 $\mathbb M=\lambda\,dy$ 且 $0<\lambda<\infty$。以正有限常数乘 Haar 测度仍为 Haar 测度，所以 $\mathbb M$ 可用于要求 Haar 的位置换元。 [Lean 源码 · 正有限重标度保持 Haar 性质](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=114#L113)

### L126 exists_orthonormal_ker_lintegral_le

设 $C$ 有 $D=s+1+3n$ 列、秩至多 $3n$，且 $4\le L$、$D\le L$。取 $C^*C$ 的酉特征基 $Q$。因 $\ker(C^*C)=\ker C$，可在零特征空间选 $s+1$ 个正交归一列，组成 $O$，于是 $CO=0$、$O^*O=I$。 [Lean 源码 · 从零特征空间选择所需的列](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=135#L123)

对每个坐标满足 $|u_i|\le L^j$ 的 $u$，$Q^*u$ 的每个坐标至多 $R=L^{j+1}$，因为酉矩阵的各项绝对值至多 $1$。这个变换保 Lebesgue 测度。分离对应 $O$ 的 $s+1$ 个坐标和其余 $3n$ 个坐标。令 $t=\|O^*u\|^2$，在选中部分的径向测度为 $\pi^{s+1}t^s\,dt/s!$，且 $t\le LR^2$。故被积函数 $(36/t)^s$ 与径向密度的 $t^s$ 抵消，留下常数 $\pi(36\pi)^s/s!\le4\exp(144)<4\cdot3^{144}$。积分区间长度至多 $LR^2$，其余坐标的体积至多 $(\pi R^2)^{3n}$。由 $L\ge4$，乘积至多 $L^{198n(j+1)}$，即 $(L^2)^{99n(j+1)}$。 [平方半径的测度公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l53-measurepreserving_normsq_spheredensity) · [Lean 源码 · 酉换元与径向积分](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=152#L135)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=152#L126)

### L154 RealPlaceSizes.ten_le

全空间的秩 $r$ 至少为 $1$。由 $\rho\ge8r$ 得 $\rho\ge4$。 [Lean 源码 · 从秩的下界推出尺度下界](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=155#L154)

### L158 RealPlaceSizes.gauge

给定 $L\ge\rho$，取 $B_j=\{z\in\mathbb C:|z|\le L^j\}$、$\Lambda=L^2$。标量乘法、取负、取共轭和有限坐标和的大小控制来自绝对值及三角不等式。$J_1$ 和复双曲基的系数满足大小 $1$ 的界，盒中各项的绝对值至多其算子范数 $\rho$，球中坐标至多 $1/4$。又 $\operatorname{md}(z)=|z|^2$，$\operatorname{vol}(B_j)=\pi L^{2j}\le\Lambda^{j+1}$。这些给出尺度的紧性、模数和盒条件。 [Lean 源码 · 复数绝对值给尺度及体积界](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=172#L157)

估计纯双曲零曲面的质量时，用平坦坐标 $(t,w,\mathrm i a)$，其中 $t$ 是一对双曲坐标的第二项、$w$ 是其他双曲坐标、$a$ 为实数。第一项除以 $t$ 后，其虚部是 $a$，因为其余项由实的 Hermitian 二次值除以 $2|t|^2$ 给出。若所有输出坐标绝对值至多 $R=L^j$，则 $|t|\le R$、$|a t|\le R$，从而 $|t|\le 2R/\sqrt{1+a^2}$。因此固定 $a$ 时的 $t$ 质量至多 $4\pi R^2/(1+a^2)$，$w$ 在至多 $2\varrho$ 个半径 $R$ 的复圆盘中。对 $a$ 利用 Cauchy 密度的总积分为 $1$，所得质量至多 $\Lambda^{99n(j+1)}$。 [平坦坐标的公式](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l118-placeflatchart) · [Lean 源码 · 由虚部约束得到 Cauchy 积分](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=184#L173)

最后构造 gauge 所要求的共同体积控制函数。给定盒中 $x$、位置 $y$ 和附加线性约束 $v$，设 $e$ 为正交归一部分的列矩阵。把 $v$ 与 $Nx^{-1}e,N(xy)^{-1}e$ 叠成矩阵 $C$，其中 $N$ 选出 $J_1$ 的负方向。这两组约束各至多 $n$ 行，加上 $\varrho$ 行的 $v$，秩至多 $3n$。对 $C$ 取上条的 $O$。记 $r_u=\|O^*u\|^2$，令 $\phi(u)=36/r_u$，在 $r_u=0$ 时取 $+\infty$。上条已给 $\phi^s$ 的积分界。 [Lean 源码 · 构造同时满足三组线性条件的子空间](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=193#L185)

当 $r_u>0$，给定 $|t|\le\sqrt{r_u}/9$，取 $w=O(t O^*u/r_u)$。于是 $\bar u\cdot w=t$，且 $\|w\|\le1/9$。$x^{-1}ew,(xy)^{-1}ew$ 都没有负方向，且酉变换保持 Hermitian 配对，所以两者的 Euclidean 范数也至多 $1/9$。它们的差范数至多 $2/9<1/4$，故 $w$ 满足 gauge 的容许条件。于是内积像至少包含半径 $\sqrt{r_u}/9$ 的复圆盘，体积倒数至多 $81/(\pi r_u)\le36/r_u$。 [Lean 源码 · 构造达到指定内积的容许向量](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=205#L194)

反过来，对 gauge 的第二个体积条件，只需用一个达到 $\bar u\cdot w=\sqrt{r_u}/9$ 的容许 $w$。若 $c$ 符合条件，$|\bar c\,\bar u\cdot w|$ 由两组近向量对的 Hermitian 配对之差控制。将差拆成两个配对，近向量对的第一项及两项之差范数都小于 $1/4$，第二项范数小于 $1/2$。由 $J_1$ 的配对范数界，差的模至多 $1/16+1/8$，所以 $|c|\le3/\sqrt{r_u}$。该圆盘体积至多 $36/r_u$，与第一个界共用 $\phi$。 [Hermitian 配对的范数界](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l77-norm_inner_j%E2%82%81_le) · [Lean 源码 · 用一个内积值限制所有 $c$](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=214#L206)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=214#L158)
