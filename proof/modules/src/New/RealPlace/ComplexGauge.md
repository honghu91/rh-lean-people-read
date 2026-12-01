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

逐层展开 $\theta_\varrho*\cdots*\theta_0$。移出前 $l$ 个双曲层后，已展开的 Weyl 分布按层递增排列在左，Heisenberg 测度在右，未展开的层留在中间。归纳时用到较高层子群与较早 Weyl 元交换，以及复数位模数 $\operatorname{md}(c)=|c|^2$ 与胞腔密度的关系。达到 $l=\varrho$ 后，右侧的 Heisenberg 卷积是 Bessel 幺幂群 $\mathcal U$ 的 Haar 测度。另一方面，完整的 $\mathbb M$ 是这一幺幂 Haar 测度与 $\theta_{\rm all}=\theta_{\varrho+1}*\cdots*\theta_0$ 的卷积，其中前一个因子在左。由轨道测度的展开公式以及 $\mathbb M=\lambda\,dy$，对可测的左 $\mathcal U$ 不变函数 $f\ge0$ 有 [完整堆叠中 Heisenberg 测度的拆分](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l193-levelstackmeasure_zero_eq) · [由展开识别商积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l21-identdistrib_orbitmeasure_of_unfold)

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

在各 $c_a$ 非零的全测度集合上，开胞腔条件正是 $|c_\varrho|>1$。将 $c_G\mathfrak g(Z)^{k-1}$ 乘上 Jacobian，得到各层胞腔密度的乘积再乘 $V_k/V_r$，其中 $V_j=\operatorname{vol}U(j)$。在较早各层，指数为 $2(k-1)+4(\varrho-a)$。最后一层的密度来自 $c_G$ 中的球面积因子，且在 $|c_\varrho|\le1$ 时为零，因为 $k>1$。 [各层胞腔密度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l90-celldensity) · [Bruhat 坐标的 Jacobian](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l116-lintegral_bruhat_coords) · [开胞腔的积分下界](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l19-le_lintegral_of_gramsection) · [Lean 源码 · 按坐标比较两个密度](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=102#L69)

前述分解将 $\mathbb M$ 写成胞腔分布两侧各带一份紧酉测度和一份幺幂 Haar 测度的卷积。把两份幺幂 Haar 测度都拆成框架固定幺幂坐标与上三角框架坐标，经取逆与共轭换元后，后者给出 Bruhat 参数 $X,Y$。留下的胞腔代表与 $\gamma_Z$ 有同一 $Z$，故只差左右框架稳定子。对固定 $X,Y$，用保持 Haar 测度的共轭、平移与取逆，把稳定子的幺幂部分并入两份框架固定幺幂变量。紧酉部分可移到被积函数外侧并由 $f$ 的不变性去掉。这样对每个左侧紧酉元，开胞腔坐标积分都至少为 $(V_k/V_r)\int f\,d\mathbb M$。由开胞腔的积分下界，这个量不超过 $\int f\,dy$。代入 $\mathbb M=\lambda\,dy$ 并除以测试函数的正有限积分，得 $\lambda V_k/V_r\le1$。体积常数为正，故 $\lambda$ 有限。完整堆叠的测度 $\mathbb M\ne0$，所以 $\lambda>0$。 [幺幂 Haar 测度的坐标分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l239-shapebesselhaar) · [Bessel 子群的共轭保持 Haar 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l54-measurepreserving_conj_bessel) · [整组层测度的卷积非零](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l200-levelstackmeasure_ne_zero) · [同一 Gram 矩阵下的左右稳定子](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean#l66-exists_eq_mul_gramsection_mul) · [Lean 源码 · 换元吸收稳定子](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=111#L103)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=111#L50)

### L113 复数位全层测度的 Haar 实例

上一条给 $\mathbb M=\lambda\,dy$ 且 $0<\lambda<\infty$。以正有限常数乘 Haar 测度仍为 Haar 测度，所以 $\mathbb M$ 可用于要求 Haar 的位置换元。 [Lean 源码 · 正有限重标度保持 Haar 性质](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=114#L113)

### L126 exists_orthonormal_ker_lintegral_le

设 $C$ 有 $D=s+1+3n$ 列、秩至多 $3n$，且 $4\le L$、$D\le L$。取 $C^*C$ 的酉特征基 $Q$。因 $\ker(C^*C)=\ker C$，可在零特征空间选 $s+1$ 个正交归一列，组成 $O$，于是 $CO=0$、$O^*O=I$。 [Lean 源码 · 从零特征空间选择所需的列](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=135#L123)

当 $u$ 的每个坐标满足 $|u_i|\le L^j$，$Q^*u$ 的每个坐标至多 $D L^j\le R=L^{j+1}$，因为酉矩阵各项的模至多一。这个变换保持 Lebesgue 测度。分离对应于 $O$ 的 $s+1$ 个坐标和另外 $3n$ 个坐标。令 $t=\|O^*u\|^2$。选中部分的径向测度为 $\pi^{s+1}t^s\,dt/s!$，且 $t\le LR^2$。忽略零测的 $t=0$ 后，被积函数 $(36/t)^s$ 与径向密度的 $t^s$ 抵消，留下 $\pi(36\pi)^s/s!\le4\exp(144)<4\cdot3^{144}$。积分区间长度至多 $LR^2$，其余坐标的体积至多 $(\pi R^2)^{3n}$。用 $L\ge4$，乘积至多 $L^{145+(3n+1)(2j+3)}\le L^{198n(j+1)}=(L^2)^{99n(j+1)}$。 [平方半径的测度公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l53-measurepreserving_normsq_spheredensity) · [Lean 源码 · 酉换元与径向积分](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=152#L135)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=152#L126)

### L154 RealPlaceSizes.ten_le

全空间的秩 $r$ 至少为 $1$。由 $\rho\ge8r$ 得 $\rho\ge4$。 [Lean 源码 · 从秩的下界推出尺度下界](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=155#L154)

### L158 RealPlaceSizes.gauge

给定 $L\ge\rho$，取 $B_j=\{z\in\mathbb C:|z|\le L^j\}$、$\Lambda=L^2$。标量乘法、取负、取共轭和有限坐标和的大小控制来自绝对值及三角不等式。$J_1$ 和复双曲基的系数满足大小 $1$ 的界，盒中各项的绝对值至多其算子范数 $\rho$，球中坐标至多 $1/4$。又 $\operatorname{md}(z)=|z|^2$，$\operatorname{vol}(B_j)=\pi L^{2j}\le\Lambda^{j+1}$。这些给出尺度的紧性、模数和盒条件。 [Lean 源码 · 复数绝对值给尺度及体积界](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=172#L157)

估计纯双曲零曲面的质量时，取平坦坐标 $(t,w,\mathrm i a)$，其中 $t$ 为双曲对的第二坐标，$w$ 是其余坐标，$a$ 为实数。第一坐标除以 $t$ 后，虚部为 $a$，因为另一项是实的 Hermitian 二次值除以 $2|t|^2$。若所有输出坐标的模至多 $R=L^j$，则 $|t|\le R$ 且 $|a t|\le R$，故 $|t|\le 2R/\sqrt{1+a^2}$。固定 $a$ 时，$t$ 的质量至多 $4\pi R^2/(1+a^2)$。对实数 $a$ 积分，由 Cauchy 密度的总积分为 $1$，得到 $4\pi^2R^2$。$w$ 至多有 $2\varrho$ 个复坐标，各在半径 $R$ 的圆盘内。将体积相乘并用 $L\ge4$，总质量至多 $\Lambda^{99n(j+1)}$。 [平坦坐标的公式](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l118-placeflatchart) · [Lean 源码 · 由虚部约束得到 Cauchy 积分](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=184#L173)

构造两个体积条件共用的控制函数。给定盒中 $x$、位置 $y$ 和附加线性约束 $v$，令 $e$ 为正交归一部分的列矩阵。将 $v$、$Nx^{-1}e$、$N(xy)^{-1}e$ 叠成矩阵 $C$，其中 $\ker N$ 是 $J_1$ 的正一特征空间。这两组约束各至多 $n$ 行，再加上 $v$ 的 $\varrho$ 行，因此 $C$ 的秩至多 $3n$。取上条给出的 $O$，令 $r_u=\|O^*u\|^2$、$\phi(u)=36/r_u$。若 $r_u=0$，取 $\phi(u)=+\infty$，两个体积上界均自动成立。前一条已给出 $\phi^s$ 的积分界。 [核中的正交归一列及其径向积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l126-exists_orthonormal_ker_lintegral_le) · [Lean 源码 · 构造同时满足三组线性条件的子空间](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=193#L185)

当 $r_u>0$，给定 $|t|\le\sqrt{r_u}/9$，取 $w=O(t O^*u/r_u)$。于是 $\bar u\cdot w=t$，且 $\|w\|\le1/9$。$x^{-1}ew,(xy)^{-1}ew$ 都没有负方向，且酉变换保持 Hermitian 配对，所以两者的 Euclidean 范数也至多 $1/9$。它们的差范数至多 $2/9<1/4$，故 $w$ 满足 gauge 的容许条件。于是内积像至少包含半径 $\sqrt{r_u}/9$ 的复圆盘，体积倒数至多 $81/(\pi r_u)\le36/r_u$。 [Lean 源码 · 构造达到指定内积的容许向量](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=205#L194)

反过来，对 gauge 的第二个体积条件，只需用一个达到 $\bar u\cdot w=\sqrt{r_u}/9$ 的容许 $w$。若 $c$ 符合条件，$|\bar c\,\bar u\cdot w|$ 由两组近向量对的 Hermitian 配对之差控制。将差拆成两个配对，近向量对的第一项及两项之差范数都小于 $1/4$，第二项范数小于 $1/2$。由 $J_1$ 的配对范数界，差的模至多 $1/16+1/8$，所以 $|c|\le3/\sqrt{r_u}$。该圆盘体积至多 $36/r_u$，与第一个界共用 $\phi$。 [Hermitian 配对的范数界](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l77-norm_inner_j%E2%82%81_le) · [Lean 源码 · 用一个内积值限制所有 $c$](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=214#L206)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexGauge.lean&view=source&end=214#L158)
