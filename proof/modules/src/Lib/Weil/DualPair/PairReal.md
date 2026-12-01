# 实双对偶作用、紧群多项式代入与阿代尔分解

源、目标签名分别记为 $s,s'$，维数分别为 $n,n'$。在无穷位 $w$，源酉元 $x_w$ 与目标酉元 $y_w$ 作用于矩阵 $Z$ 的方式是 $Z\mapsto y_wZx_w^{-1}$。 [数学证明 · 矩阵空间上的实双对偶作用](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l67-pairhom)

### L24 PairFock

Hom 矩阵位置 $(i,j)$ 的签名为 $s'_i s_j$。对每个无穷位重复这一签名，在指标 $(w,i,j)$ 上取 Fock 空间。 [Lean 源码 · 取各无穷位的 Hom 签名空间](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=24#L23)

### L30 pairHomInf

在每个无穷位先取 $(x_w,y_w)$ 的实双对偶作用，再把各位算子排列为块对角矩阵。每个局部作用为群同态，块对角嵌入也保持乘法，故它们的复合为群同态。 [数学证明 · 块对角嵌入保持符号酉群](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l185-blocku) · [Lean 源码 · 逐无穷位取双对偶作用再合成](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=31#L28)

### L35 realPairWeil

对整数权重族 $\gamma_w,\gamma'_w$，定义

$$
\Omega_{\gamma,\gamma'}(x,y)
=\left(\prod_w(\det y_w)^{\gamma_w}(\det x_w)^{-\gamma'_w}\right)
\omega_0\big(\operatorname{pairHomInf}(x,y)\big).
$$

各行列式整数幂为标量角色，与 Weil 算子交换，故扭转后仍为群表示。 [Lean 源码 · 用无穷行列式角色扭转双对偶表示](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=37#L33)

### L39 continuous_realPairWeil

各无穷位的取值、矩阵逆、Kronecker 积及有限块拼接都连续，所以 $\operatorname{pairHomInf}$ 连续。对它应用 Weil 算子的联合连续性，再乘上非零行列式的连续整数幂，得到 $(x,y,v)\mapsto\Omega_{\gamma,\gamma'}(x,y)v$ 连续。 [Lean 源码 · 组合矩阵同态、实 Weil 作用与标量角色的连续性](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=43#L39)

### L47 det_eq_prod_principalMinor

$u$ 与签名矩阵交换，故异号坐标之间的矩阵项为零。按两个符号排列为块对角矩阵，其行列式为正、负两个主子式之积，空块的行列式取 $1$。 [Lean 源码 · 对签名分块应用块三角行列式公式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=49#L47)

### L54 realPairWeil_polyVector

假设每个 $x_w,y_w$ 都按自身签名分块。这些块是普通酉矩阵，故诱导的矩阵 $M=\operatorname{pairHomInf}(x,y)$ 保持欧氏范数及符号。Gaussian 因此在 $M$ 下不变。在 Weil 积分中换元后用真空再生，可将 $\omega_0(M)v_P$ 写为 $\Delta_0(M)v_P(M^{-1}\cdot)$。

对变量 $X_{w,a,b}$，若 $s'_a=s_b$，全纯坐标取共轭。用酉矩阵恒等式 $\overline{(M^{-1})_{(a,b),(i,j)}}=M_{(i,j),(a,b)}$，代入变为 $\sum_{i,j}(y_w)_{ia}(x_w^{-1})_{bj}X_{w,i,j}$。若 $s'_a\ne s_b$，全纯坐标使用原值，代入变为 $\sum_{i,j}(y_w^{-1})_{ai}(x_w)_{jb}X_{w,i,j}$。将这些线性形式代入全部变量得到多项式 $Q$，Gaussian 因子保持不变。 [依符号取全纯坐标](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l40-holcoord_eq) · [Lean 源码 · 在保持真空的紧群上用逆矩阵换元，按符号识别变量代入](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=75#L54)

记 $n_\sigma=\#\{j:s_j=\sigma\}$、$n'_\sigma=\#\{i:s'_i=\sigma\}$，$D_\sigma$ 为符号块行列式。Hom 负坐标由目标符号 $\sigma$ 与源符号 $-\sigma$ 的配对组成，矩阵块为 $y_{w,\sigma}\otimes(x_{w,-\sigma}^{-1})^{\mathsf T}$。其行列式是 $D_\sigma(y_w)^{n_{-\sigma}}D_{-\sigma}(x_w)^{-n'_\sigma}$。每个行列式取单位模，故 $\Delta_0$ 的共轭把指数取负。再乘 L35 的角色，得到

$$
\Omega_{\gamma,\gamma'}(x,y)v_P
=\left(\prod_{w,\sigma}D_\sigma(y_w)^{\gamma_w-n_{-\sigma}}\,
D_\sigma(x_w)^{n'_{-\sigma}-\gamma'_w}\right)v_Q.
$$

[数学证明 · Kronecker 积的主子式分解](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l151-principalminor_kronecker_one) · [Lean 源码 · 将负坐标乘子分解为两侧的符号块行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=75#L63)

### L88 pairThetaKer

取带角色的阿代尔双对偶表示 $\omega_{a,b}$ 和 Hom 空间的 theta 泛函 $\theta$。双群作用连续，且对有理群的作用，theta 泛函不变。由此可把这两项连同其性质作为一个 theta 核数据。 [数学证明 · 双群的有理点不变性](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l173-pairweil_of_mem_gamma) · [Lean 源码 · 用阿代尔 Weil 算子和 theta 泛函构造核数据](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=89#L86)

### L97 pairWeil_integrated

设 $a,b$ 的无穷权重为 $\gamma,\gamma'$，$I(v,f)$ 是实 Fock 向量 $v$ 在阿代尔数据 $f$ 上的积分作用。阿代尔 Weil 作用的实有限分解说明，纯无穷群元把实因子送到 $\omega_0(\operatorname{pairHomInf}(x,y))v$，有限因子保持。两个角色在纯无穷群元上的值就是 L35 的行列式幂，故

$$
\omega_{a,b}((x,1),(y,1)) I(v,f)= I(\Omega_{\gamma,\gamma'}(x,y)v,f).
$$

[数学证明 · Weil 作用与无穷积分的分解](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l91-spaceomega_integrated) · [Lean 源码 · 在无穷积分因子上读取角色和 Weil 算子](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=99#L94)

### L101 pairWeil_integrated_fin

对纯有限群元 $(k,k')$，实因子的 Weil 算子为恒等，有限 Weil 算子与标量角色一同作用在 $f$。于是 $\omega_{a,b}(k,k')I(v,f)=I(v,\omega_{a,b}(k,k')f)$。 [Lean 源码 · 把有限作用移到无穷积分的第二变量](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=102#L101)

### L106 pairWeil_integrated_right

当源无穷群元为 $1$ 时，源的因子 $b(\det1)^{-1}=1$。只需用目标角色 $a$ 的无穷权重 $\gamma$，便有 $\omega_{a,b}(1,(h,1))I(v,f)=I(\Omega_{\gamma,0}(1,h)v,f)$。 [Lean 源码 · 专用于第二群的无穷作用](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=107#L106)

### L109 pairWeil_integrated_all

将任意阿代尔对拆成纯无穷与纯有限两对。表示的乘法性给出算子复合，由 L97、L101 分别将两部分移到两个积分参数，得到

$$
\omega_{a,b}((x,k),(y,k'))I(v,f)
=I(\Omega_{\gamma,\gamma'}(x,y)v,\omega_{a,b}(k,k')f).
$$

[Lean 源码 · 复合纯无穷与纯有限的两个公式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=112#L109)
