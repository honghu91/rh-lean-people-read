# 提升链的平方体积与 Hecke 行列式

可先读首箭头的 Hecke 比较，再看整条链的 Gram 分解和末层的权重归一化。[两空间上的共同 Hecke 算子](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l27-dataexists_common_hecke_rallis) · [带权链的 Gram 分解](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq) · [末层指数的计算](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l19-datastdlevelindex_lastreslevel_eq)

## 平方体积的分解

### L15 normDet_sq_eq_pow_mul_det

设有限维复内积空间上的线性映射 $u:U\to V$ 和算子 $S:U\to U$ 满足 $\langle ux,uy\rangle=a\langle x,Sy\rangle$。由伴随及内积的非退化性，有 $u^*u=aS$。在 $U$ 的一组基中取行列式，得到 $\operatorname{normDet}(u)^2=a^{\dim U}\det S$。 [Lean 源码 · 识别伴随乘积后取行列式](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=19#L12)

### L23 Data.liftVolume

在第 $j$ 个辅助对使用扭转 $\vartheta^j$，并把辅助提升的定义域限制到 $W_j$ 上的好形式。这个限制映射的 Gram 行列式就是单步平方体积 $\lambda_j(\vartheta^j)$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=23#L21)

### L27 Data.Θ

先将行向量包含到 $Y_0$ 的主层空间，再应用完整的代数形式提升 $\iota_\vartheta$。所得 $\Theta_\vartheta$ 是整条提升链在行空间上的限制。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=27#L25)

### L30 Data.𝔷

对 $\Theta_\vartheta$ 取 Gram 行列式，定义 $\mathfrak z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)$。它等于对行空间正交单位基的提升取平方共体积。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=30#L29)

### L37 Data.volume_iota_eq_prod_liftVolume

**命题。** 对每个 $m$ 重扭转 $\vartheta$，提升链的平方体积 $\mathfrak z(\vartheta)$ 非零，且

$$
\mathfrak z(\vartheta)=|c(\vartheta)|^{D_0}
\prod_{j=1}^m\lambda_j(\vartheta^j).
$$

对合适扭转族，$|c(\vartheta_\iota)/c(1)|^{-2}$ 的高度至多为 $2m^2t_D x^{999}$。

**两个空间上的共同 Hecke 算子。** 将每一步的内积写成 Rallis 和，在行空间的起始模型与第 $j$ 步的良形式空间上取同一 Hecke 元素。记其限制为 $S_{j,Y},S_{j,W}$，两边的归一化因子分别写成 $C_j,A_j\delta_\vartheta$，其中 $\delta_\vartheta$ 是首个辅助对的 Gram 因子。对单步提升取行列式，得

$$
\lambda_j(\vartheta^j)=|A_j\delta_\vartheta|^{D_0}|\det S_{j,W}|.
$$

两边良形式维数均为 $D_0$，Hecke 行列式相同。 [Lean 源码 · Rallis 和给出共同 Hecke 元素](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=43#L39) · [引用引理 · Hecke 行列式的转移](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l94-datadet_heckeongood_eq)

**归一化因子的相消。** 设 $w_i$ 是三角模型第 $i$ 层的权常数。三角形的内积恒等式给出链的 Gram 算子，其行列式由 $m$ 步行列式相乘，此外每个方向乘有 $\kappa_\vartheta w_0 w_1^m/w_m$，其中 $\kappa_\vartheta$ 的高度代价为 $m^2$ 个平方。把链从三角模型换回 $\Theta_\vartheta$ 时，内积乘终层指数与终层权空间维数。终层指数等于与扭转无关的常数乘

$$
|\mathcal O_E/\mathfrak m_{\vartheta,0}|^a
\delta_\vartheta^m\frac{w_m}{w_0 w_1^m}
$$

其中 $a$ 是固定整数。因此 $w$ 的因子相消，$\delta_\vartheta^m$ 正好抵消单步归一化的同一乘积。再用 $\det S_{j,Y}=\det S_{j,W}$，得到所求体积式，其中 $c(\vartheta)$ 是 $\kappa_\vartheta$ 乘固定常数、$\prod_j C_j/A_j$ 以及剩余环基数的整数次幂。 [引用引理 · 三角链的内积](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq) · [引用引理 · 终层指数及内积换算](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l19-datastdlevelindex_lastreslevel_eq "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 相消与取行列式](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=58#L44)

提升链单射，故 $\mathfrak z(\vartheta)\ne0$。在所选的有限位点，扭转的层范数为单位，所以剩余环基数之比的整数次幂不增加高度。固定因子也在相对比中消去，只剩 $\kappa_\vartheta$ 的代价。按平方代价定义，高度上界为 $m^2\cdot2t_D x^{999}$。 [Lean 源码 · 单射性、平方代价与整数次幂](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=51#L47) · [剩余环基数的平方代价证明](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l33-datacostssquaresof_norm_sq_eq_mul_card_zpow)

[Lean 源码](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=58#L37)

## 幂等元与局部测试

### L62 Data.range_tupleIdem_le

设 $p_c$ 是一个良标签元组的幂等元，$e_0$ 是所有良标签幂等元的和。各 $p_c$ 互相正交，故 $p_c=e_0 p_c$。应用群代数表示 $f$，得到 $f(p_c)=f(e_0)f(p_c)$，于是 $\operatorname{im}f(p_c)\subseteq\operatorname{im}f(e_0)$。 [Lean 源码 · 幂等元的正交性与复合映射的像](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=65#L60)

### L67 Data.groupAlgAction_auxLift

辅助提升与有限群中的每个元素的作用交换。群代数元素是这些群元素的有限线性组合，表示的线性延拓作用于组合。对逐群元素的等变性按同样的系数求和，得到辅助提升与整个群代数作用交换。 [Lean 源码 · 展开群代数元素并应用等变性](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=70#L67)

### L75 Data.range_goodLift_le

设 $N$ 是目标空间的子空间。假设对任意良 Hecke 特征形式 $y$，若其辅助提升落在某个良标签幂等元的像内，则这个提升属于 $N$。要证全部良形式的提升都属于 $N$。

由 Hecke 特征空间分解，先只考察具有固定 Hecke 特征系统的 $y$。它是良形式，故 $y=e_0 y=\sum_c p_c y$，求和遍及良标签。每项仍为良形式，且因这些群作用保持 Hecke 特征系统，仍对应同一个系统。由等变性，它的提升为 $p_c$ 作用于 $y$ 的提升，故属于 $p_c$ 的像。假设推出每项的提升在 $N$ 内，对 $c$ 求和即得原提升属于 $N$。最后按 Hecke 特征空间把任意良形式写成线性和，结论仍成立。 [Lean 源码 · 特征空间分解和逐良标签求和](/?file=src%2FNew%2FRows%2FRowVolume.lean&view=source&end=82#L72)
