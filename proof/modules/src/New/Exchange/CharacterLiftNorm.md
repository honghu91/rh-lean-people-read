# 辅助 theta 提升的内积、单射性与范数

记 $O$ 为辅助对，$\theta$ 为它在反方向上的映射，$u$ 为目标中的辅助提升。选定位点集记为 $S_0$，扭转位点集记为 $Q$。有限局部初始数据、Petersson 内积和代数形式的类和内积采用源码的归一化。

层指标的矩阵系数先由 sharp 条件确定支集，各未选位点的真空系数再求和得到秩一 Euler 因子。 [数学证明 · 层指标的 sharp 条件](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l451-issharp_moddatum) · [数学证明 · 秩一局部 Euler 因子](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l485-exists_hassum_vacuumcoeff_at_place)

## 从伴随到显式提升

### L36 AuxPair.adjoint_theta_eq_formLift

设参数 $l$ 适配辅助对。给定 $y$，假设代数形式 $z$ 对每个 $\Xi$ 满足 $\langle z,\Xi\rangle=\langle y,\theta\Xi\rangle_{\rm Pet}$。取适配参数给出的 Weil 箭头，并取目标最高权向量的 Fock datum。候选提升先在 Petersson 形式空间中定义，再沿标准模型的等价取代数形式。配对时先用代数形式和 Petersson 内积的换算，再用箭头的伴随恒等式。伴随 datum 由 $\theta$ 的交换核公式识别，得到的正是 $\langle y,\theta\Xi\rangle_{\rm Pet}$。候选满足层条件，因为箭头的等变性和最高权向量的变换律给出相应的右作用。它与 $z$ 在每个 $\Xi$ 上配对相同，由内积非退化性，两者相等。 [Lean 源码 · 参数箭头、伴随恒等式及最高权向量](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=44#L33)

### L49 AuxPair.lift_auxDatum_eq_lift_modDatum

设 $y$ 自守、快速衰减，且在所选位点的主层下不变。辅助 datum 是按 $A\in\prod_{w\in Q}\mathrm{GL}_r(k_w)$ 对基本指标 datum 的平移求和。每个 $A$ 的有限提升在所选位点具有平凡剩余类，因而固定 $y$。由提升的等变性，移动 datum 的这项平移可等价移到 $y$ 一侧，所以所有 $A$ 给出相同的提升。利用提升关于 datum 的线性性，总和给基本指标 datum 的提升乘 $\prod_{w\in Q}|\mathrm{GL}_r(k_w)|$，也可直接将这个数乘进指标 datum。 [Lean 源码 · 展开辅助 datum 并用源形式的层不变性](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=56#L46)

### L62 AuxPair.levelIndicator_support_and_normSq

令 $\gamma=\prod_{w\in Q}|\mathrm{GL}_r(k_w)|$、$F=\gamma\,\mathbf1_{\rm level}$。余环的中国剩余定理将矩阵拆成各有限位点的矩阵。在所选位点，指标矩阵完全固定为标准列嵌入。在扭转位点，嵌入的 $r$ 行固定为单位块，其余 $n-r$ 行的 $r$ 个系数可任取。因此在支集上指定的 $r$ 行组成单位矩阵，且支集的基数为 $\prod_{w\in Q}q_w^{(n-r)r}$。在支集上 $|F|^2=\gamma^2$，在其余矩阵上为零，故得

$$
\sum_y|F(y)|^2=\gamma^2\prod_{w\in Q}q_w^{(n-r)r}.
$$

[Lean 源码 · 剩余环的逐位点分解与矩阵计数](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=75#L58)

## 良形式上的辅助提升

### L79 AuxPair.gramFactor

令 $K'$ 为辅助对的层群，$\gamma$ 为扭转位点有限一般线性群的阶之积，$R=\mathcal O_E/MQ$。Gram 公式的公共因子取

$$
\frac{[K_0:K'\cap K_0]\,\gamma^2\,(\prod_{w\in Q}Nw)^{t r}}{|\mathrm{GL}_r(R)|},
$$

其中 $r$ 为来源秩，$t$ 为辅助对的秩差。 [Lean 源码 · Gram 公式中的层和群阶因子](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=80#L77)

### L84 Data.rallisTerm

给定两条主层形式 $y',y$，用辅助对角色计算陪集项 $\rho(\gamma)\langle y',R(\gamma)y\rangle$，其层外整性取在模数 $\mathfrak m=MQ$ 的支撑及共轭之外。再除以剩余环上的矩阵数 $|\mathcal O_E/\mathfrak m|^{(\#Y_1)(\#\mathrm{RowIndex})}$。这就是 Rallis 展开的单项。 [Lean 源码 · 陪集配对及归一化](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=86#L82)

### L91 Data.exists_isSphericalWith_iota

固定起始空间的 Hecke 特征系统 $p$，采用平凡扭转。第零步的球面 Hecke 多项式由 $p$ 决定。对每个避开所选层的分裂位点 $w$，后续 datum 在 $w$ 处是真空，两个提升字符在相关位点不分歧。逐步应用球面 Hecke 转移定理。它把下一步的 Hecke 多项式写成已知局部因子乘上一步多项式在缩放变量下的值，只用上一步的特征系统而无需更换特征形式。归纳到第 $m$ 步，得到一族 $F_w$，同一族适用于起始特征空间中的每个 $y$。 [Lean 源码 · 从第零步逐步应用球面转移](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=101#L88) · [引用引理 · Hecke 多项式的转移](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l115-issphericalwith_formlift)

### L105 Data.inner_auxLift

存在性引理给出线性映射 $T$，它在所需层上实现 $\Xi\mapsto\theta\Xi$。`auxLift` 定义为该映射的伴随。因此对 $y,\Xi$ 有 $\langle \mathrm{auxLift}\,y,\Xi\rangle=\langle y,T\Xi\rangle$。把 $T\Xi$ 写回 $\theta\Xi$，得到右边的 Petersson 内积。 [Lean 源码 · 使用伴随定义和 theta 映射的取值](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=106#L103)

### L113 Data.auxLift_injective_and_hasSum_inner

**命题。** 对固定提升步 $j$，有与扭转无关的 $A\ne0$，使对每个 tame 扭转 $\vartheta$，辅助提升 $\theta_j^*$ 单射，并且

$$
\langle\theta_j^*x,\theta_j^*y\rangle
= A\,\delta_\vartheta\sum_\gamma R_j(x,y;\gamma).
$$

这里 $\delta_\vartheta$ 是 `gramFactor`，$R_j$ 是 `rallisTerm`，和式收敛。

**核数据满足 Rallis 公式的前提。** 由伴随识别，将 $\theta_j^*$ 写成最高权 Fock datum 的显式提升。因 $y$ 在所选主层不变，把辅助 datum 换成乘 $\gamma$ 的层指标。其支集的指定行是单位块，且平方范数已可计数，故这是 Rallis 公式所需的 sharp datum。层约化核包含在源形式的稳定层中，所以源形式满足公式的层不变前提。 [Lean 源码 · 两次识别提升并检查 sharp 与层条件](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=129#L119)

收敛范围的 Rallis 定理先给该显式提升的核为零，再给其 Petersson 内积等于有限位点归一化常数乘收敛的 Hecke 和。转回代数形式的类和内积时，权空间维数乘到与扭转无关的常数 $C$ 上，所以取 $A=C\cdot\dim(\text{Weyl 权空间})\ne0$。其余层指数、指标平方和及剩余矩阵的群阶恰合为 $\delta_\vartheta$，逐项归一化为 $R_j$。这样同一个 $A$ 对所有扭转成立。 [收敛范围的 Rallis 定理证明](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l250-rallis_inner_product_euler) · [Lean 源码 · Rallis 定理](/?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean&view=source&end=266#L250) · [Lean 源码 · 单射性、换算内积及整理逐项系数](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=132#L113)

### L137 Data.lifts_auxLift

设 $y$ 为 $W_j$ 上 Hecke 特征形式，$w$ 分裂且两处共轭位点都避开所选层与扭转支集。由伴随识别，$\theta_j^*y$ 是适配箭头的显式提升。在 $w$ 处 datum 是真空且提升字符不分歧，故球面 Hecke 转移适用。令 $r,n$ 为源、目标秩，$\alpha,\beta$ 为相应字符的 Frobenius 值，$P_w$ 为源多项式。目标多项式为

$$
\left(\prod_{a=0}^{n-r-1}(1-q_w^a\alpha X)\right)
P_w(q_w^{\,n-r}\alpha\beta^{-1}X).
$$

球面性质与该等式在代数形式等价下保持，于是满足 `AuxPair.Lifts`。 [Lean 源码 · 显式提升及不分歧条件](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=143#L134) · [引用引理 · 球面提升的多项式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l115-issphericalwith_formlift)

### L147 Data.auxLift_injective

本条只取 `auxLift_injective_and_hasSum_inner` 的单射结论。其公用常数的存在性与扭转选择均已在该引理中处理，所以可直接代入指定的 $\vartheta$。 [引用引理 · 辅助提升的单射性与内积公式](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l113-dataauxlift_injective_and_hassum_inner) · [Lean 源码 · 提取单射结论](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=148#L145)

### L152 Data.auxLift_principalRep

记所选位点有限群在源和目标的作用分别为 $\rho_s,\tau_s$。两边的作用保持内积，下降映射满足 $\theta(\tau_s\Xi)=\rho_s\theta(\Xi)$。所以由辅助提升的伴随公式，

$$
\langle u(\rho_s y),\tau_s\Xi\rangle
=\langle \rho_s y,\rho_s\theta(\Xi)\rangle
=\langle u(y),\Xi\rangle
=\langle\tau_s u(y),\tau_s\Xi\rangle .
$$

$\tau_s$ 满射，故被配对的向量遍历目标空间。非退化性给出 $u(\rho_s y)=\tau_s u(y)$。 [Lean 源码 · 伴随、下降的等变性及两个不变内积](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=158#L150)

## 从 U(1) 提升的范数

### L174 LValueData.auxPair_lifts_trivialLift

把秩一源的常量形式写成在其选择层对核取类和。右移秩一变量不改变该类和，这给出球面转移所需的等变性。对避开 $S_0\cup Q$ 及其共轭的分裂位点，辅助 datum 在有限位点是真空，两个字符不分歧。应用转移公式，代入秩一常量系统的 Hecke 多项式 $1-X$。若目标秩为 $n$，得到

$$
\prod_{a=0}^{n-2}(1-q_w^a\alpha X)
\bigl(1-q_w^{n-1}\alpha\beta^{-1}X\bigr).
$$

因此秩一提升是陈述中的球面提升。 [Lean 源码 · 类和的等变性和常量系统](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=184#L169)

### L191 LValueData.inner_trivialLift_self_eq_L

设 $n=2k\ge4$，$u=X.\mathrm{trivialLift}$。令 $S=S_0\cup Q$，$Z_{\rm real}(k)$ 为使用 `realZetaCoeff` 的 Euler 乘积。要证

$$
\|u\|^2=C\left(\prod_{w\in S_0}(q_w-1)\right)
(\text{hook 常数})\,(\text{权空间维数})\,
L^S(k,\mu^{-1})\left(\prod_{w\in Q}q_w\right)^{n-1},
$$

其中 $C=\mathrm{vol}(I_n)\mathrm{vol}(I_1)/Z_{\rm real}(k)$，两个体积为源码的自守商体积。 [Lean 源码 · 范数式及共同常数](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=195#L186)

**在收敛范围识别各有限位点。** 对秩一常量形式施加 Rallis 内积公式。源形式是自守快速衰减函数，层指标满足上文的 sharp 条件。因 $k>1$ 且两类 Euler 系数的绝对值至多为 $1$，由 $\mu^{-1}$ 得到的部分 Euler 乘积和 $Z_{\rm real}$ 都在此绝对收敛。令 $R$ 遍历有限位点集，用 $S\cup\bar S\cup R\cup\bar R$ 截断。用部分 $L$ 函数的截断积除以 $Z_{\rm real}$ 的截断积，对 Rallis 部分积分作归一化。逐个加入截断之外的 $w,\bar w$ 时，真空局部积分恰由新增的 Euler 因子比抵消；若共轭位点相同，集合只包含一次。归一化后的表达式因而等于最初在 $S\cup\bar S$ 的固定项。令截断扩大到所有位点，就把全局内积归结为 $L^S(k,\mu^{-1})/Z_{\rm real}(k)$ 与所选、扭转位点处的有限归一化。 [Lean 源码 · 选 sharp datum、Euler 收敛及对截断归纳](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=230#L196)

**核对所选位点、扭转位点和复端的归一化。** 在所选位点，稳定一条线的指数为 $(q_w^n-1)/(q_w-1)$，稳定其给定非零向量的指数为 $q_w^n-1$。展开层指标及类和时，二者的比给出 $q_w-1$。在扭转位点，已指定一行的指标还有 $n-1$ 个自由坐标，给出 $q_w^{n-1}$；单位群的计数因子与辅助 datum 转为指标 datum 的归一化相消。复端的最高权 Fock 配对给 hook 常数，从 Petersson 内积转回类和内积时乘权空间维数。核的自守积分本身换成选择层的类和，正好是 $u$ 的定义。最后两个商体积为正。$Z_{\rm real}(k)$ 可写成收敛对数级数的指数，因而非零，所以 $C\ne0$。合并即得所列公式。 [Lean 源码 · 线与向量稳定子的指数](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=201#L196) · [Lean 源码 · Fock 配对、类和和层归一化](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=252#L231)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean&view=source&end=252#L191)
