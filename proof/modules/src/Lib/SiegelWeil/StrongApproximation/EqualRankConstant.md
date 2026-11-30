# 直线分裂下的自守函数常值判据

### L21 IsAutFunction.apply_eq_apply_one

设 $W$ 沿一条各向同性直线分裂到 $W_0$，$D$ 是连续自守函数。设 $S$ 为非空分裂位点族，$D$ 在 $S$ 及其共轭支撑的右平移下不变，并被其余位点的整紧群右平移固定。还假设一旦 $D$ 在幺幂根基下不变，它在 Levi 上就与秩一 torus 的参数无关。要证 $D(g)=D(1)$。

**先取得左幺幂不变性。** 在支撑内可随意调整右分量，因此只须比较幺幂参数在支撑外的作用。以非空的分裂支撑使用加性阿代尔逼近，有理矩阵参数和有理中心参数在支撑外稠密。对有理参数，左幺幂不变性就是自守性。由 $D$ 与幺幂坐标的连续性，推广到所有参数。[Lean 源码 · 用有理参数逼近幺幂根基](/?file=src%2FLib%2FSiegelWeil%2FStrongApproximation%2FEqualRankConstant.lean&view=source&end=34#L26)

**再约化到 Levi 的余空间。** 酉群的弱逼近使“有理点乘有限点”在全群中稠密，所以可在这些点检查。左有理因子被自守性消去。对有限点使用直线分裂的 Iwasawa 分解，支撑内的因子和其他位点的整紧因子可由右不变性消去。去掉幺幂因子后只剩支撑截取后的 Levi。按假设，Levi 的 torus 分量可任取，因此还需比较 $W_0$ 上的分量。[Lean 源码 · 弱逼近、Iwasawa 分解及支撑截取](/?file=src%2FLib%2FSiegelWeil%2FStrongApproximation%2FEqualRankConstant.lean&view=source&end=46#L35)

**用拟反射移动余空间分量。** 对 $W_0$ 再用弱逼近，将问题化到余空间的有理酉元和可由整层消去的有限因子。有理酉群由拟反射生成。设一个拟反射来自向量 $v$ 与参数 $\sigma$，且 $v$ 的 Hermitian 自配对为 $\sigma+\bar\sigma$。将 $v$ 写入原分裂的余空间坐标 $c$。源码构造对向幺幂元 $M(x)$，其向量参数是 $xc$，中心参数是 $-\jmath x(\jmath\sigma+1)$。矩阵相乘显示 $M(\sigma^{-1})n(0,1)M(\jmath)$ 可写为幺幂因子乘 Levi 元，且该 Levi 的余空间分量就是相应拟反射，另有一个 torus 分量。 [作用于标架的元素的幺幂与 Levi 分解](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l240-spacesplittingexists_eq_radicalelt_mul_levi)

对该乘积使用已经得到的幺幂不变性和 Levi 的 torus 独立性，故这一拟反射不改变 $D$。逐个消去生成元，余空间分量也可归到单位。由稠密性和连续性得全群上的常值结论。[Lean 源码 · 构造拟反射并消去各分量](/?file=src%2FLib%2FSiegelWeil%2FStrongApproximation%2FEqualRankConstant.lean&view=source&end=63#L42)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FStrongApproximation%2FEqualRankConstant.lean&view=source&end=63#L21)
