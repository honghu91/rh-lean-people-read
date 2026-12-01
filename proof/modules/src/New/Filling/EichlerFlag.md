# Eichler 格、链接与分层筛系统

写 $V=A\oplus(X_0\oplus Ez)\oplus A^*$，其中 $A,A^*$ 由双曲对 $e_a,e_a^*$ 给出，$z$ 的范数为 $-N$。这里先处理一个格基的变化，再构造筛论证所用的分层核及保持框架的 Eichler 变换。 [格形式及后续定义](#l17-latmiddlegram)

## 特殊格基与链接

### L17 latMiddleGram

中间块保留 $X_0$ 的普通单位方向，将指定方向与 $z$ 的 Gram 块取为 $\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}$。因此指定方向各向同性，与 $z$ 的配对为 $-1$，而 $z$ 的自配对为 $-N$。 [Lean 源码 · 定义中间 Gram 矩阵](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=19#L15)

### L29 middleBaseChange

记 $x_{k_0}$ 为 $X_0$ 中选定的标准基向量。取单位 $p$ 并令 $v=x_{k_0}/\bar p+z/(p\bar p)$，则 $x_{k_0}=\bar p\,v-p^{-1}z$。普通 $X_0$ 向量保持原样。因此从原基改写到新基时，普通列为单位列，指定列在 $v$ 上的系数为 $\bar p$，在 $z$ 上为 $-p^{-1}$。 [Lean 源码 · 编写从 $X_0$ 到中间格基的矩阵](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=29#L27)

### L33 besselLatticeBasis

把普通 $X_0$ 向量、$z$ 及双曲基向量保持不变，只用 $v=x_{k_0}/\bar p+z/(p\bar p)$ 替换 $x_{k_0}$。由于 $\bar p$ 可逆，上一条的 $x_{k_0}=\bar p\,v-p^{-1}z$ 给出逆换基的特殊列，其余列仍是原来的单位列。因此换基矩阵可逆。 [Lean 源码 · 同时给出格基矩阵与逆矩阵](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=37#L31)

### L43 frameDisc

令 $D_o$ 为删去末行末列得到的前导子式，$D_{o+1}=\det Z$。定义 $\mathrm{frameDisc}(Z)=D_{o+1}\overline{D_{o+1}}-N^2D_o\overline{D_o}$。在大胞腔中可用末坐标 $p_o=D_{o+1}/D_o$ 将它写成 $(p_o\bar p_o-N^2)D_o\overline{D_o}$。 [Lean 源码 · 两个前导子式定义判别量](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=43#L41)

### L45 gram_besselLatticeBasis

若 $p\bar p=N$，则新格向量 $v=x_{k_0}/\bar p+z/N$ 满足

$$
h(v,v)=1/N-N/N^2=0,\qquad h(v,z)=-1 .
$$

它与其余 $X_0$ 坐标及所有双曲向量正交。未替换的向量之间的配对保持原值。因此换基后的 Gram 矩阵恰好由 $v,z$ 的特殊块与其余原块组成，即 $\mathrm{latMiddleGram}$ 对应的全格 Gram 矩阵。 [Lean 源码 · 计算特殊列的 Gram 配对](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=48#L45)

### L52 framePair

记 $F$ 为列 $(e_0,\ldots,e_{o-1},z)$ 构成的框架矩阵。对给定 $\gamma$，把两组列 $F,\gamma F$ 并排，即得框架对矩阵。 [Lean 源码 · 并排原框架及其像](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source#L52)

### L55 isotropicFramePair

在两组框架中各去掉最后一列，留下 $e_a$ 与 $\gamma e_a$ 的列。这两组分别由各向同性向量构成。 [Lean 源码 · 选出两个各向同性框架](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source#L55)

### L59 linkMatrix

对 $v$，链接矩阵分别取原向量和 $\gamma^{-1}v$ 的中间块，输出 $(v_{X_0\oplus Ez},(\gamma^{-1}v)_{X_0\oplus Ez})$。矩阵上半取恒等的中间行，下半取 $\gamma^{-1}$ 的中间行。 [Lean 源码 · 用两个中间块投影构造链接矩阵](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=59#L57)

### L63 link

先取同时正交于各 $e_a$ 和 $\gamma e_a$ 的子模，即各向同性框架对的共轭转置乘 Gram 矩阵所得的核。对这个核施加链接矩阵，得到由中间坐标对组成的像子模。 [Lean 源码 · 取正交核再取链接矩阵的像](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=63#L61) · [数学证明 · 链接的等价坐标描写](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l28-mem_link)

## 按层积分的筛核

### L68 dampedPower

定义 $\ell_K(r)=r^K(\min(1,r))^6$。对正数 $r$，当 $r\ge1$ 时它为 $r^K$，当 $0<r\le1$ 时它为 $r^{K+6}$。 [Lean 源码 · 阻尼幂函数的定义](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=68#L67)

### L72 headWeight

对 $p$ 的前 $i$ 个部分乘积 $D_l=p_0\cdots p_l$，取每个 $|D_l|^{-1}$ 的阻尼幂并相乘，即得无穷位头部权。所有 $p_j$ 都可逆，所以各 $D_l\ne0$。 [Lean 源码 · 对部分乘积的倒数取阻尼幂](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=72#L70)

### L81 SieveSystem

在带测度的环 $C$ 上，给定坐标映射 $u$、逆向坐标映射 $\iota$、函数 $\psi$ 且 $\psi(0)=1$、层权 $\Lambda_i$、频率权 $\beta$ 和底层界 $E$。当 $i\le n$ 时，同时把 $p,q$ 的第 $i$ 个坐标换成 $u(c)$，将对应的 $J_{i+1}$ 乘以 $\psi(\xi c)$ 后按 $c$ 积分。要求被积函数可积。若 $\xi=0$，积分等于 $J_i(p,q)$。若 $\xi$ 为单位，积分的模至多 $\beta(\xi)\Lambda_i(p)\Lambda_i(q)$。顶层 $J_{n+1}$ 连续，并在共享第 $n$ 个坐标的每个有限族上组成半正定矩阵。还要求 $|J_0(p,q)|\le E$，且当 $i<n$ 与 $\xi=\iota(p_i)-\iota(q_i)$ 为单位时，$|J_{i+1}(p,q)|\le\beta(\xi)\Lambda_{i+1}(p)\Lambda_{i+1}(q)$。 [Lean 源码 · 筛系统的递推、正性及大小条件](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=91#L78)

### L96 SieveSystem.pi

取有限多个复数位上的筛系统和一个带 $\sigma$ 有限测度的环 $C$ 上的筛系统。它们层数相同，复数位共用坐标逆向映射和头部权。把各层 $J_i$、字符、底层常数和权逐因子相乘，坐标更新也逐因子进行。每层被积函数分解成各因子被积函数的乘积，由各自的可积性与 Fubini 定理可拆成各因子积分之积。频率为零时即得所需递推式。频率为单位时，每个分量都是单位，将各因子的模界相乘便得总界。非对角条件同样逐个应用单位差条件。 [Lean 源码 · 对角更新下拆开积分和估计](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=107#L93)

顶层在共享第 $n$ 个坐标的有限族上给出各因子半正定矩阵的逐项积。把每个半正定矩阵写成一族向量的 Gram 矩阵，逐项积就是对应张量积向量的 Gram 矩阵，因此仍半正定。连续性及底层界分别来自有限乘积的连续性和绝对值的乘法性。 [Lean 源码 · 用逐项积保留半正定性](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=112#L108)

[Lean 源码](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=112#L96)

### L116 SieveSystem.step_sum

设 $i\le n$，取有限族 $a_p$。把所有 $a_p$ 的第 $i$ 个坐标都换成 $u(c)$，并将所得的 $J_{i+1}$ 按 $(p,q)$ 求和，记为 $F(c)$。对零频率，利用 $\psi(0)=1$ 和有限和的线性性，得到 $F$ 可积且积分为相应的 $J_i$ 之和。对单位频率 $\xi$，交换求和与积分，再用三角不等式将总和的模界为

$$
\sum_{p,q}\beta(\xi)\Lambda_i(a_p)\Lambda_i(a_q)
=\beta(\xi)\left(\sum_p\Lambda_i(a_p)\right)^2.
$$

[Lean 源码 · 对可积项使用有限求和并分解双和](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=120#L114)

### L125 SieveSystem.nonneg_and_lowerSemicontinuous

设 $C$ 具有第一可数拓扑，且对每个 $x$，有限族 $b_p(x)$ 共享第 $i\le n$ 个坐标。要证 $J_{i+1}$ 在该族上的双和为非负实数，且在所有 $b_p$ 同时连续处下半连续。从 $i=n$ 向下归纳。顶层的矩阵 $(J_{n+1}(b_p(x),b_q(x)))_{p,q}$ 半正定。取全一向量的二次型，得到作为非负实数的双和。若各 $b_p$ 在该点连续，由顶层的联合连续性和有限求和得双和连续，故它下半连续。 [Lean 源码 · 用顶层半正定矩阵对全一向量取二次型](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=139#L137)

若 $i<n$，由零频率的一层积分公式，将 $J_{i+1}$ 的和写成共用更新坐标 $u(c)$ 的 $J_{i+2}$ 的和的积分。对每个 $c$，更新后的族共有第 $i+1$ 个坐标，归纳给出被积函数非负。若各 $b_p$ 在所考察的点连续，固定 $c$ 的坐标更新保持连续，所以归纳给出这些被积函数各自下半连续。应用 Fatou 引理，积分的下极限不小于该点的积分，故下半连续性也向下一层传递。 [Lean 源码 · 在层数上反向归纳并对积分应用 Fatou](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=136#L125)

[Lean 源码](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=139#L125)

### L145 finHeadWeight

对每个部分乘积 $D_l=p_0\cdots p_l$，若 $D_l$ 属于整数子环 $R$，因子是广义指数 $[R:D_lR]$ 的 $K/2$ 次幂。有限端的头部权是前 $i$ 个这样的因子之积。若其中某个 $D_l$ 不整，规定对应因子为零。 [Lean 源码 · 限制在整部分乘积上的有限头部权](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=146#L143)

## 幺幂变换的简单根

### L148 isUnimodular_latMiddleGram

若 $N\in R$ 且自共轭，特殊 Gram 块 $\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}$ 的逆是 $\begin{pmatrix}N&-1\\-1&0\end{pmatrix}$，两者整且原块 Hermitian。其余单位方向保持幺模，故中间 Gram 矩阵在 $R$ 上幺模。 [Lean 源码 · 显式构造整逆及核对 Hermitian 条件](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=150#L148)

### L152 frameImage_one_mulVec

用标准框架 $F=(e_a,z)$ 乘一个系数向量，得到以其前 $o$ 个项为 $A$ 坐标、最后一项为 $z$ 坐标的向量。$X_0$ 与 $A^*$ 上的分量均为零。 [Lean 源码 · 把框架系数展开到全空间](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=153#L152)

### L155 frameImage_mulVec

$\mathrm{frameImage}(\gamma)$ 的列是 $\gamma$ 作用于标准框架的各列，故其矩阵为 $\gamma F$。对系数向量乘此矩阵，等价于先在框架上线性组合，再施加 $\gamma$。 [Lean 源码 · 矩阵乘法与框架包含相容](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=156#L155)

### L158 exists_star_vecMul_eq

给定任意行向量 $l$，取 $v$ 为 $lJ^{-1}$ 的共轭转置。因为 $J$ 可逆，$v^*J=(lJ^{-1})J=l$。所以每个行线性泛函都可写成与一个向量的 Hermitian 配对。 [Lean 源码 · 通过 $J^{-1}$ 构造配对向量](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=159#L158)

### L165 exists_mem_besselU_eq_eichlerMap

设 $m=h(v,\cdot)$，$x=r\sum_b j_b f_b$，其中 $j_b=0$ 对 $b\ge a$，而 $m(f_b)=0$ 对 $b<a$。因此 $x$ 只在前 $a$ 个各向同性方向，$h(x,x)=0$ 且 $h(v,x)=0$。令 $\varsigma=\tau h(v,v)$，其中 $\tau+\bar\tau=1$，则 $\varsigma+\bar\varsigma=h(v,v)$。Eichler 等距引理给出酉矩阵

$$
u=I+x\,m-(v+\varsigma x)\,h(x,\cdot).
$$

[引用引理 · Eichler 等距变换的成立条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l29-exists_unitary_eq_eichlermap) · [Lean 源码 · 验证各向同性、正交和迹关系](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=170#L165)

在 $x\,m$ 中，非零项的行层号小于 $a$，而列层号至少为 $a$。在 $(v+\varsigma x)h(x,\cdot)$ 中，非零列为 $e_b^*$ 且 $b<a$。由 $m(e_b)=0$，$v$ 在这些对偶方向的坐标为零，故其余非零行的层号都严格小于对应的非零列。两项都严格沿分级上三角，故 $u\in\mathcal U$。求简单根和时，后一项在框架列上消失，前一项在 $(f_b,f_{b+1})$ 的矩阵项为 $rj_b m(f_{b+1})$。因此简单根和是 $r\sum_{b<o}j_b m(f_{b+1})$。 [Lean 源码 · 检查幺幂性并逐项求简单根和](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=175#L169)

[Lean 源码](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=175#L165)
