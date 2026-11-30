# 秩一提升的分母界

固定一个秩一提升 datum $Y$，记 $u=Y.\mathrm{trivialLift}$、$K$ 为 $U(1)$ 的选择主层。写 $T_z$ 为中心右平移乘以行列式特征标后的算子，$K_g$ 为在有限点 $g$ 处的核形式。 [中心作用与特征标权](#l13-lvaluedatacentralrep "从这组定义或引理的第一条中文小节开始")

## 中心平移

### L13 LValueData.centralRep

先以行列式把有限阿代尔群 $U(1)(\mathbb A_f)$ 识别为一维酉标量，再把这个标量嵌入目标群的中心。$\operatorname{centralRep}(z)$ 就是所得中心元对目标形式的右平移。 [Lean 源码 · 一维行列式和中心表示的复合](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=14#L11)

### L18 LValueData.twistedCentralOp

在中心平移上乘以辅助角色权重，定义 $T_z=b(\det(1,z))\operatorname{centralRep}(z)$。这个权重使中心算子作用于 theta 核时与来源的一维平移相容。 [Lean 源码 · 带权中心算子](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=18#L16)

### L20 LValueData.inner_twistedCentralOp

中心右平移保持形式空间内积，其伴随是逆元的右平移。乘上的特征标值在单位圆上，因此其复共轭等于逆元上的特征标值。二者合成得到 $T_z^*=T_{z^{-1}}$，从而 $\langle x,T_z y\rangle=\langle T_{z^{-1}}x,y\rangle$。 [Lean 源码 · 共轭标量和逆平移](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=24#L20)

### L28 LValueData.twistedCentralOp_kernelForm

对核两侧作用同一个模一标量的 Weil 变换公式，将作用在目标上的中心平移移到核的 $U(1)$ 变量上。目标一侧出现的行列式特征标因子恰由 $T$ 定义中的权重补偿。于是 $T_{z^{-1}}K_g=K_{gz}$。 [Lean 源码 · 标量下的有限 Weil 作用与核的取值](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=32#L26)

### L34 LValueData.twistedCentralOp_trivialLift

$u$ 是核形式的类和。将 $T_z$ 移入类和，并用 $T_z K_g=K_{gz^{-1}}$，得到右平移后核的类和。该类和仍为 $u$，即 $T_z u=u$。 [Lean 源码 · 在类和中移入中心作用](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=36#L34)

## 用类和适配测试条件

### L43 DenominatorLe.rank_one_bound

设 $\iota$ 是 $\ell$ 进嵌入，$L=\mathbb C u$ 满足分母界 $\beta$，且 $K$ 的双陪集稳定子平凡。令 $h_K$ 为 $U(1)$ 在此层的类数。对任意两个测试形式 $\Xi,\Xi'$，要证

$$
|\iota(h_K\langle\Xi,\operatorname{pr}_L\Xi'\rangle)|_\ell\le e^\beta.
$$

若 $u=0$，投影为零。下设 $u\ne0$，所以 $\dim L=1$。选取在 $\ell$ 处为整的一组类代表 $s_i$，令 $v=\sum_i T_{s_i^{-1}}\Xi'$。各平移保持 $\ell$ 处整性，因为所选代表在此处属于局部积分群，中心平移保持测试格，额外的行列式特征标因子也是单位。由 $T_z u=u$ 与伴随恒等式，$\operatorname{pr}_L v=h_K\operatorname{pr}_L\Xi'$。 [选取局部整类代表](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l95-exists_reps_integralabove) · [行列式特征标的局部范数](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean#l34-autcharhasweightnorm_padic_det) · [Lean 源码 · 选择整代表、取和及计算投影](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=55#L48)

需要验证 $v$ 在 $L^\perp$ 上满足分母条件的测试要求。固定一个允许的 Hecke 位点，取 $y$ 同时在标签幂等元的像、测试 Hecke 算子的核及 $L^\perp$ 中。把 $\langle v,y\rangle$ 中每项的中心作用移到右边，得到 $\langle \Xi',\sum_i T_{s_i}y\rangle$。中心平移与标签投影和 Hecke 算子交换，故此和仍在前两个子空间。再与任意核 $K_g$ 配对，中心变换把它变成与一整组平移核的配对。整组核在类和中给出平移后的 $u$，而 $u$ 在中心作用下不变，所以这个配对因 $y\perp L$ 为零。于是 $\sum_i T_{s_i}y$ 属于 theta 映射的核。用 $\Xi'$ 原有的测试条件，得 $\langle v,y\rangle=0$。 [Lean 源码 · 交换性与用平移核检测 theta 核](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=66#L56)

因此在一维分母条件中可取左族为 $\Xi$、右族为 $v$。左族逐嵌入整，右族在指定嵌入整且已验证测试条件。一阶行列式就是 $\langle\Xi,\operatorname{pr}_L v\rangle=h_K\langle\Xi,\operatorname{pr}_L\Xi'\rangle$。源空间 $U(1)$ 的秩为 $1$，指数界为 $e^\beta$，结论成立。 [测试形式的定义](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l44-auxpairistestform) · [Lean 源码 · 将两个见证代入一维分母界](/?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean&view=source&end=66#L43)
