# Weil 数据的直积、Taylor 系数与分块作用

### L22 Space.IsStd

标准空间的所有无穷符号为正，且阿代尔标架等于单位矩阵。 [Lean 源码 · 标准性的两个条件](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=24#L21)

### L26 标准酉空间的标准性

标准酉空间按定义使用全正符号和单位标架，直接满足标准性的两个条件。 [Lean 源码 · 从定义取得标准性实例](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source#L26)

### L28 标准空间之间的 Hom 空间

两个标准空间之间的 Hom 符号由两侧正号配对得到，因此全正。Hom 的阿代尔标架是两边单位标架的相应 Kronecker 积，仍为单位矩阵。 [Lean 源码 · 展开 Hom 的符号与标架](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source#L28)

### L32 Space.jetSeries

对数据 $f$ 和复尺度 $a$，定义形式 Taylor 级数 $T_a f$。多重指标 $\alpha$ 对应系数为

$$
[z^\alpha]T_a f=\frac{a^{|\alpha|}}{\alpha!}\theta(v_\alpha\otimes f),
$$

其中 $v_\alpha$ 是单项式的 Fock 向量。各系数对 $f$ 线性，因此级数也线性依赖 $f$。 [Lean 源码 · 按多重指标定义缩放后的 Taylor 系数](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=34#L30)

### L36 Space.jet_jetSeries_eq_theta

先取单项式 $P=z^\alpha$。沿该单项式的 jet 取 Taylor 系数后乘 $\alpha!$，所以余下 $a^{|\alpha|}\theta(v_\alpha\otimes f)$。另一方面，把 $P$ 的各变量替换为 $az_i$，也恰乘 $a^{|\alpha|}$。因此 jet 等于以缩放后多项式的 Fock 向量作实积分，再取 theta。对一般 $P$，两侧对 $P$ 线性，从单项式相加即得。 [Lean 源码 · 用单项式归纳计算 jet 与变量缩放](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=39#L36)

### L43 boxes

对每个无穷位 $\tau$，若高度 $h$ 的列有 $\kappa_\tau(h)$ 个，则这些列共含 $h\kappa_\tau(h)$ 个格。对 $h<N$ 和所有 $\tau$ 求和，得到指定范围内的总格数。 [Lean 源码 · 按位点及列高计数](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=43#L41)

### L47 schurJet

先把 Schur 矩阵构造用于形式变量矩阵。矩阵的每一项是一个多项式，给出一个方向的 jet。对任意输入级数逐项应用这些 jet，形成新的矩阵。因为取 jet 对级数线性，这个矩阵值操作也线性。 [Lean 源码 · 对 Schur 多项式的各矩阵项构造线性 jet](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=48#L45)

### L57 G.blockEmb

对两个酉元作块对角直和，再按兼容符号的坐标双射把两块排进目标空间。块对角乘法逐因子进行，重排保持乘法及标准型，所以得到酉群同态。 [Lean 源码 · 复合块直和与保符号重排](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=60#L55)

### L62 blockEmb_mem_Gamma_iff

在标准空间中，属于有理子群等价于底层矩阵来自有理酉矩阵。若两个块都来自有理矩阵，块嵌入后仍有理。反向对整个有理矩阵用指标双射还原块次序，再取两个对角块，二者分别有理且保各自标准型。因此块嵌入属于有理子群当且仅当两个因子属于各自的有理子群。 [有理子群的逐项有理判据](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l51-spacemem_%CE%B3_iff_range) · [Lean 源码 · 沿块坐标拆开有理矩阵的像](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=64#L62)

### L66 G.isClosedEmbedding_blockEmb

块对角直和是闭嵌入，因为它的像由两个非对角块为零的条件给出，并可连续取回两个对角块。符号兼容的坐标重排及其逆均连续，故重排是同胚。将上述闭嵌入与这一步复合，仍为闭嵌入。 [直和群映射的闭嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l32-gisclosedembedding_sum) · [Lean 源码 · 将块嵌入的闭性与坐标同胚复合](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=68#L66)

### L71 realSigns_comp_split

一个实坐标由无穷位与向量指标组成，它的符号只看向量指标。按原空间的符号兼容分块重排后，在每个无穷位仍分别得到两个因子的符号函数。 [Lean 源码 · 在每个指标对上使用原符号等式](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=73#L70)

### L77 Space.boxProd

用符号兼容的坐标双射把两个向量块拼接。阿代尔 Heisenberg 字符的配对和真空函数都在不交坐标块上分解成乘积，因此这给出带真空的正交和。应用正交和的张量积构造，得到有界双线性数据积 $f_1\boxtimes f_2$。 [数学证明 · 正交和上的有界张量积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l73-heisenbergorthogonalsumtmul) · [Lean 源码 · 核对坐标重排下的字符和真空](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=80#L75)

### L85 Space.rho_boxProd

将位移 $x$ 按两个坐标块拆开。由正交和的 Heisenberg 等变性，作用于数据积等价于在两因子各施加相应的位移后再取积。 [数学证明 · Heisenberg 作用在正交和上分解](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l120-heisenbergorthogonalsumheisop_tmul) · [Lean 源码 · 将正交和的位移公式用于拼接坐标](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=86#L85)

### L90 Space.boxProd_rho

反向将两个参数 $y_1,y_2$ 按分块双射拼成 $y$。上一条把 $\varrho(y)$ 在数据积上的作用拆回两因子，得到两个平移数据的直积。 [Lean 源码 · 将分块位移拼成原空间的一个参数](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=91#L88)

### L95 Space.boxProd_vacElem

两个真空函数在拼接坐标上相乘就是原空间真空函数。因此正交和的张量积真空公式给出 $v_1\boxtimes v_2=v$。 [Lean 源码 · 对直积应用真空的乘积性质](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=96#L93)

### L98 Space.boxProd_integrated

由有界双线性，对已积分数据的直积可写成逐项直积的二重积分。两个积分变量在各自坐标块上的实 Heisenberg 位移，按 L85 正好拼成原空间上的一次位移。乘积积分的系数是两个 Fock 点值的乘积，即实 Fock 直积的点值。因此合并后的积分以实 Fock 直积为系数，以原始数据直积为输入。 [正交和上积分的张量积公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l109-heisenbergrepintegrated_tmul) · [Lean 源码 · 用有界双线性相容性及乘积积分合并两个实积分](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=102#L98)

### L109 weilMultiplier_fromBlocks

设 $g$ 分块为 $g_1,g_2$，且分块重排保持符号。无穷位的乘子为负坐标主块的共轭行列式。该主块仍由两个负坐标块组成，所以行列式为两乘子的积。有限部分的乘子也由其直接和公式分解。将各无穷位与有限部分相乘，得 $\Delta(g)=\Delta(g_1)\Delta(g_2)$。 [Lean 源码 · 在有限乘子及无穷主子式中分别分块](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=113#L106)

### L117 Space.omega_boxProd

分块矩阵作用于拼接向量时，逐块对应于 $g_1,g_2$ 的作用。上一条保证 Weil 乘子同样逐块相乘。由正交和的 Weil 张量积公式，

$$
\omega(g)(f_1\boxtimes f_2)
=\omega(g_1)f_1\boxtimes\omega(g_2)f_2.
$$

[数学证明 · 正交和的 Weil 作用](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l101-heisenbergorthogonalsumweilrep_tmul) · [Lean 源码 · 用分块矩阵与乘子验证张量积公式的前提](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=120#L115)
