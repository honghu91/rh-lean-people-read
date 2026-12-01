# 阿代尔的帐篷函数与 theta 和估计

### L15 principalIdeles

把 $K^\times$ 中每个元素同时沿无穷处嵌入和有限主伊代尔映射送入两个单位群的乘积。取这一乘法同态的像子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=16#L15)

### L22 ideleModule

无穷分量取其在实阿代尔代数上的乘法行列式的绝对值，有限分量取有限伊代尔的绝对模。两者相乘就是 $\operatorname{mod}(a)$，并且各因子均保乘法。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=23#L22)

### L27 adelicTent

记函数为 $T_r$。若 $d(x_f-1)$ 属于有限整数阿代尔 $\widehat O_K$，取 $T_r(x)=\max(r-\operatorname{dist}(x_\infty,1),0)$，其他情形取 $0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=28#L27)

### L30 派生实例 L30

$\operatorname{mixedSpace}(K)$ 的坐标按实位和复位分别取 $\mathbb R$ 和 $\mathbb C$，两类指标都有限。这些坐标空间的标准度量完备可分，有限积也有相容的完备可分度量。展开 `mixedSpace` 后继承 `PolishSpace`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source#L30)

### L32 ideleModule_pos

无穷处的单位乘法算子可逆，故其行列式的绝对值为正。有限伊代尔的绝对模也为正，乘积为正。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=33#L32)

### L35 continuous_ideleModule

取无穷分量并形成其线性乘法算子是连续的，行列式与取绝对值均连续。有限分量的绝对模由 `continuous_ideleAbs` 连续。乘积遂连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=37#L35)

### L39 continuous_adelicTent

$\widehat O_K$ 开且紧，因此闭。有限分量条件为此开闭集在连续映射 $x\mapsto d(x_f-1)$ 下的逆像。帐篷函数在该集上是连续的距离函数经取最大值得到的函数，在补集上恒为零。两部分都是开集，故整体连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=40#L39)

### L42 measurePreserving_idele_mul

在无穷处，用 `map_linearMap_addHaar_eq_smul_addHaar`，乘法的推前 Haar 测度系数为乘法行列式绝对值的倒数。在有限处，用 `map_smul_eq_inv_distribHaarChar_smul` 与 `genIndex_eq_inv_finIdeleAbs`，系数为有限伊代尔模的倒数。对乘积测度作推前，两个系数相乘，得到 $\operatorname{mod}(a)^{-1}$ 倍的原测度。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=48#L42)

### L50 ideleModule_principal_eq_one

若主伊代尔来自 $x\in K^\times$，有限分量的模为 $|N_{K/\mathbb Q}(x)|^{-1}$。在由整基延拓所得的实基下，嵌入后的 $x$ 的乘法矩阵是 $K$ 上乘法矩阵的逐项实数像，故无穷分量的模为 $|N_{K/\mathbb Q}(x)|$。两者相乘为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=53#L50)

### L55 hasCompactSupport_adelicTent_mul

若 $T_r(a x)\ne0$，则 $(a x)_\infty$ 在以 $1$ 为中心、半径 $r$ 的闭球中，且 $(a x)_f\in1+d^{-1}\widehat O_K$。两集合紧，分别沿单位乘法同胚取逆像，仍紧。非零集包含于两个逆像的乘积，这个紧集闭，因此也包含函数的支撑。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=57#L55)

### L62 exists_abs_sub_thetaSum_le

设 $0<r<1$。令 $j$ 为 $K$ 在全阿代尔中的加法对角嵌入，$D=[K:\mathbb Q]>0$。取体积为 $1$ 的基本域 $F$，包含在无穷部分的闭球 $\overline B(0,R)$ 与 $\widehat O_K$ 的乘积中，其中 $R>0$。该格子 $j(K)$ 离散。忘却单位结构给主伊代尔到 $j(K)$ 的连续单射，故主伊代尔也离散。记 [阿代尔的基本域](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l92-exists_hasfunddomain)
$$
B_\rho=\{x:\|x_\infty\|<\rho,\ d x_f\in\widehat O_K\}.
$$
$B_{r/6}$ 是含零的开集，其 Haar 测度正。因此可选整数 $n>0$ 使 $n\operatorname{vol}(B_{r/6})>1$。令 $\delta=1/D$，$C=R n^\delta$。给定模 $l>0$，取 $t=(nl)^\delta$ 和
$$
i=\int T_{(r-Rtr)/3}(x)\,d(l^{-1}\operatorname{vol})(x).
$$

对任一模为 $l$ 的 $b$，由于无穷球的体积按 $t^D$ 缩放，L42 表明 $B_{t r/6}$ 在乘 $b$ 下的逆像的体积为 $n\operatorname{vol}(B_{r/6})>1$。Blichfeldt 引理 `exists_ne_zero_vadd_eq` 给逆像中的两点，其差为 $j(K)$ 的非零元素。把该元素写成主伊代尔 $\gamma$。两点的像相减，给 $c=b\gamma$ 满足 $\|c_\infty\|<tr/3$ 和 $d c_f\in\widehat O_K$。L50 给 $\operatorname{mod}(c)=l$，故由 L42，$i$ 也等于 $x\mapsto T_{(r-Rtr)/3}(cx)$ 的 Haar 积分。

把此积分分成各 $y+F$（$y\in j(K)$）上的积分。对 $z\in F$，令 $x=cy$、$w=cz$、$\varepsilon=Rt$。有 $\|w_\infty\|\le\varepsilon r/3$，且 $d w_f$ 积分，所以 $x$ 与 $x+w$ 的帐篷函数具有相同的有限分量条件。若条件不成立，两个函数值都为零。若成立，记 $s=\operatorname{dist}(x_\infty,1)$，$s'=\operatorname{dist}(x_\infty+w_\infty,1)$，则 $|s-s'|\le\varepsilon r/3$。将半径从 $r/3$ 降低 $\varepsilon r/3$ 后，$T_{(r-Rtr)/3}(x+w)\le T_{r/3}(x)$，且差至多 $2\varepsilon r/3$。当 $s\ge r/3$ 两值都为零，当 $s<r/3$ 则 $r-s\ge 2r/3$。故逐点的差绝对值至多 $\varepsilon T_r(cy)$。因每个平移基本域体积为 $1$，同样的界适用于它上面的积分与常数 $T_{r/3}(cy)$ 的差。

L55 与格子离散性保证格点和只有有限个非零项。对半径 $\rho=r/3$ 和 $\rho=r$，$T_\rho(0)=0$，因为 $\rho<1$，所以对 $j(K)$ 的和可改在主伊代尔上求和。乘以主伊代尔 $\gamma$ 又只重排下标，所得正是 $\Theta_\rho(b)$。分割积分与逐胞误差求和给 $|i-\Theta_{r/3}(b)|\le Rt\,\Theta_r(b)$。帐篷函数非负，故右边等于 $C l^\delta|\Theta_r(b)|$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=103#L62)
