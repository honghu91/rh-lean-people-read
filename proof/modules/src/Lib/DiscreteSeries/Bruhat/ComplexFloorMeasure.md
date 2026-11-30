# 复数位的 Heisenberg 卷积与幺幂 Haar 测度

### L17 freeGaussian

对每个 $b<l$，读出矩阵第 $e_b^*$ 列中层数大于 $b$ 的各项和第 $e_b$ 项的虚部。将各复坐标的模平方与虚部的平方相加，再对 $b$ 求和，记为 $Q_l(g)$。定义 $G_l(g)=\exp(-\pi Q_l(g))$。 [Lean 源码 · 从对偶列取自由坐标](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=19#L15)

### L21 lintegral_freeGaussian_ascConv

对 $l\le\varrho$ 归纳，证明 $G_l$ 对 $\eta_{<l}=\eta_0*\cdots*\eta_{l-1}$ 的积分为 $1$。$l=0$ 时函数为 $1$，测度为单位点质量。递推中写群元为 $\nu h$，其中 $\nu$ 几乎处处在 $\mathcal N_{<a}$，$h=\nu_a(v,\mathrm i r)$ 由第 $a$ 层 Heisenberg 测度参数化。$h$ 固定较早的对偶列，所以旧高斯因子保持。第 $a$ 列的自由向量部分为 $v$，新虚部为 $r$，因为 Hermitian 二次项为实数，且较早幺幂元不改变这些坐标。于是

$$
G_{a+1}(\nu h)=G_a(\nu)\exp\bigl(-\pi(\|v\|^2+r^2)\bigr).
$$

后一个高斯对标准复、实 Lebesgue 积测度的积分为 $1$，前一个积分由归纳为 $1$。 [标准 Gaussian 的积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l74-lintegral_gaussian_eq_one) · [Lean 源码 · 读出新增的高斯因子并对卷积积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=32#L21)

### L39 ascConv_heisenbergMeasure_eq_besselHaar

设 $\alpha=\eta_{<\varrho}$，$\mu$ 是已经用自由坐标归一化的 Bessel 幺幂 Haar 测度。$\alpha$ 支撑在 $\mathcal U$ 并在其左右移下不变，且上条给 $\int G_\varrho\,d\alpha=1$。另一方面，$\mu$ 在自由坐标下是 Lebesgue 测度。对酉矩阵用 $g^{-1}=J_1^{-1}g^*J_1$，可在自由坐标中计算 $G_\varrho(g^{-1})$ 的平方和为标准平方和，因此也有 $\int G_\varrho(g^{-1})\,d\mu(g)=1$。 [卷积在幺幂群左右平移下不变](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l455-ascconv_heisenbergmeasure_invariant) · [自由坐标保持 Haar 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l197-measurepreserving_freeentries_besselhaar) · [Lean 源码 · 比较逆矩阵的自由坐标平方和](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=52#L45)

对非负可测测试函数 $f$，考虑 $\iint G_\varrho(y^{-1}x)f(y)\,d\alpha(x)d\mu(y)$。先对 $x$ 积分，由 $\alpha$ 的左不变性和归一化得 $\int f\,d\mu$。换序后对 $\mu$ 作 $y=xz$ 的左平移，再用 $\alpha$ 的右不变性，得 $\int f\,d\alpha$ 乘 $\int G_\varrho(z^{-1})\,d\mu(z)=1$。因此两测度相等。 [Lean 源码 · 两个积分次序给出同一归一化](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=49#L34)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=52#L39)

### L54 exists_chart_ascConv_cellLaw

以 $g_0=1$ 开始。给定 $j+1$ 个坐标，用新坐标的单层胞腔元左乘前 $j$ 个坐标的群元，定义 $g_{j+1}(c)=\operatorname{cellChart}_j(c_j)g_j(c_0,\ldots,c_{j-1})$。相乘和各胞腔映射可测。由卷积的顺序和取逆，$\operatorname{cellLaw}_0*\cdots*\operatorname{cellLaw}_{j-1}$ 正是积密度 $\prod_{a<j}\operatorname{cellDensity}_a(c_a)$ 沿 $c\mapsto g_j(c)^{-1}$ 的推前。这一等式逐步以 Fubini 和最后坐标的分离得到。 [胞腔坐标测度的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l97-celllaw) · [Lean 源码 · 递推构造并展开积测度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=62#L54)

设各 $c_a$ 都是单位且 $j\le\varrho+1$。若 $j\le\varrho$，每个胞腔元就是单层 Weyl 元，乘积给长度 $j$ 的 $w_p$。若 $j=\varrho+1$，最后胞腔元与前面的 Weyl 元交换，故可将它写在 $w_{p,\varrho}$ 的右边。 [Lean 源码 · 在单位坐标上识别 Weyl 元与最后层代表](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexFloorMeasure.lean&view=source&end=62#L57)
