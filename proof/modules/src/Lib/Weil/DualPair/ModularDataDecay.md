# 模层满秩数据与 theta 核的快速衰减

模 $\mathfrak m$ 的剩余矩阵若有左逆，其阿代尔提升在每个整除 $\mathfrak m$ 的位置都有局部整左逆。这个局部条件用于验证源空间高度变大时的 theta 核衰减。 [数学证明 · 模层数据如何从剩余矩阵提升](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l66-moddatum)

一般衰减估计把任意阿代尔位移差缩到无穷端的小邻域，再用 Fock 的加权矩控制。 [数学证明 · 由短向量和有限数据推得一般衰减界](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le)

### L12 norm_fromBlocks

块对角算子 $\operatorname{diag}(x,b)$ 在欧氏直和上分别作用于两个分量。像的平方范数至多为 $\max(\|x\|,\|b\|)^2$ 乘原向量平方范数。反向把向量限到任一分量，得到算子范数至少为该块的范数。因此范数恰为两块范数的最大值。 [Lean 源码 · 用块对角矩阵嵌入保持算子范数](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=14#L12)

### L16 isProperMap_inl

将酉元 $g$ 送到 $\operatorname{diag}(g,I)$，取回第一块的映射连续。对目标中的紧集 $C$，第一块投影是紧集。源酉群在矩阵空间中闭，故与该投影的交紧。原紧集的逆像是此交中的闭子集，因为块嵌入连续且目标 Hausdorff，因而也紧。这证明嵌入是适当映射。 [Lean 源码 · 通过取回矩阵块及酉群的闭嵌入验证适当性](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=18#L16)

### L25 modulusResidue

若 $w$ 整除 $\mathfrak m$，则 $\mathfrak m\subseteq w$。整数环到 $w$ 的剩余域的映射因此消去 $\mathfrak m$，可通过商环 $\mathcal O_E/\mathfrak m$ 唯一分解。这个商后的映射就是 $\operatorname{modulusResidue}$。 [Lean 源码 · 经理想包含关系定义到局部剩余域的商映射](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=26#L24)

### L28 modulusResidue_reduction

在全局整数上，先模 $\mathfrak m$、再到 $w$ 的剩余域等于直接模 $w$。整阿代尔上两个约化的相等由全局整数上的相等确定，因此也在任意整有限阿代尔上成立。 [数学证明 · 从全局整数上的相等扩展到整阿代尔](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l127-modulusapply_reduction_eq_of_algebramap) · [Lean 源码 · 模层约化与局部约化的复合](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=29#L28)

### L39 isPrimitiveMatrix_of_liftFn_ne_zero

设提升后的有限函数在 $x$ 非零。则模支撑处的所有有关矩阵项整，而且剩余矩阵有左逆。固定 $w\mid\mathfrak m$，沿 L28 送入局部剩余域，得到局部整矩阵 $X_w$ 的约化 $\bar X_w$ 以及满足 $\bar L\bar X_w=I$ 的矩阵。逐项选择 $\bar L$ 的整提升 $L$。

于是 $LX_w$ 的行列式模 $w$ 为 $1$，在局部整数环中为单位，所以 $LX_w$ 有整数逆。矩阵 $(LX_w)^{-1}L$ 是 $X_w$ 的整左逆。连同矩阵各项整，这就是局部本原性。 [Lean 源码 · 提升剩余左逆，再用可逆乘积修正为整左逆](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=47#L36)

### L49 Space.height_sum_le

直和中任一非零格向量至少有一个非零分量，其欧氏范数至少为该分量的范数。因此截断的首极小值满足 $\lambda_1(S\oplus T)\ge\min(\lambda_1(S),\lambda_1(T))$。取正倒数得直和高度至多为两侧高度的最大值。两侧高度都至少为 $1$，所以最大值至多为乘积。 [引用引理 · 直和格的首极小值](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l13-inf_le_firstminimum_sum) · [Lean 源码 · 用首极小值比较得到高度乘积界](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=50#L49)

### L52 modDatum_eq_sum

有限剩余矩阵空间上的函数满足 $\Psi=\sum_r\Psi(r)1_r$。提升、有限 Schrödinger 替换与实积分对于 $\Psi$ 均线性，因此

$$
\operatorname{modDatum}(\Psi,v)=\sum_r\Psi(r)\operatorname{modDatum}(1_r,v).
$$

[Lean 源码 · 将单点指标展开传过模层数据构造](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=54#L52)

### L59 pairTheta_modDatum_decay

设模的支撑非空，$\Psi$ 的非零点都是模层上有左逆的矩阵。给定要求的衰减阶 $M$，取目标高度 $\rho=\operatorname{ht}_T(h)$、源高度 $H=\operatorname{ht}_S(g)$。theta 核的适度增长给出某 $A$，使（对任意数据）在 $(g,h)$ 求值的线性泛函范数至多为固定常数乘 $(\rho H)^A$。有限真空属于有限部分，提升后的 $\Psi$ 在共轭不交的支撑上为 Schwartz–Bruhat。 [引用引理 · theta 核适度增长](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l49-thetakernelisautomorphic "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 选取增长指数和有限数据条件](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=64#L56)

当 $H>2$，在源格中选非零有理各向同性向量 $c$，其无穷坐标范数至多 $2/H$。目标格可取有理基 $d$，各列范数至多为固定常数乘 $\rho$。这给出衰减引理所需的短向量乘积界。theta 泛函对有理 Heisenberg 位置不变，故也对这两个矩阵给出的有理方向不变。

为验证有限非消失条件，在模支撑任选一个 $w$。每个提升后仍非零的矩阵在 $w$ 有整左逆，由 L39。在 $w$ 对坐标乘积求值，左右的基矩阵和标架保持可逆，左逆可消去该有限矩阵。若乘积为零，将推出有理向量 $c$ 为零，矛盾。因此衰减引理可用，得到某 $B,N,C$ 使

$$
|\theta_{a,b}(\operatorname{modDatum}(\Psi,v))(g,h)|\,\operatorname{ht}_S(g)^M
\le C\,M_N(v)\operatorname{ht}_T(h)^B
$$

只要所需的 $N$ 阶矩有限。 [引用引理 · 高度大时存在短各向同性向量](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l41-spaceexists_short_isotropic) · [引用引理 · 由短向量与有限非消失推出衰减](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le) · [Lean 源码 · 用局部整左逆满足一般衰减引理的条件](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=67#L59)
