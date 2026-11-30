# 各向同性线项的有限 Gauss 和

### L20 exists_lineTerm_localDatum

设源和目标的直线分裂 $A,X$ 都适配。有限读数 $\pi$ 取一组与其共轭不交的分裂位置 $S$ 上的分量，$\chi$ 是这些位置上的温和特征标。大空间数据为实向量 $v$ 与标准有限行函数 $\Phi_{sI'_A}$ 的组合。记 $b=\operatorname{scaleIdele}$，对线项参数 $x$ 写 $a=x/b$。要证明取线项后的实向量是 $a_\infty$ 处的切片，有限函数是小空间的 $\Phi_s$，并计算这一变换的标量。 [Lean 源码 · 线项局部公式及标量的精确条件](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=27#L16)

**把线项写成适配混合切片。** 双线 Poisson 定理同时构造了两个适配分裂。对所选 $\beta$，混合参数只有最后的秩一分量等于 $x$，其余为零。适配混合切片公式将无穷分量化成实切片 $\operatorname{lineTermReal}_\beta(a_\infty)v$，有限分量化成在对偶坐标上取 Fourier 积分。真空因子 $\ell_\beta$ 是该适配分裂的非零常数，且切片在 $S\cup\bar S$ 外保留 $a_f$ 的整性条件。 [数学证明 · 两种线项的适配标架](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l194-tsum_lineterm) · [数学证明 · 适配数据的局部切片公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l86-mixedterm_localdatum) · [Lean 源码 · 代入只有最后一个分量非零的切片参数](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=52#L46)

**在有限整标架中分解行列式。** 把目标适配标架插入两份标准行数据的索引双射，得到整可逆矩阵 $G$，其整逆由目标对偶标架的转置块给出。记 $R$ 为源适配标架的逆。将有限切片中堆叠的方阵写成 $G D_\beta R$。在 $D_\beta$ 中，两个秩一对角块分别是 $\pi(a_f)$ 与最后一个积分变量 $z_0$，次序由 $\beta$ 决定。中间对角块是由 $s$ 和小空间变量 $y$ 堆叠得到的矩阵 $Y$。其余允许非零的积分坐标进入严格上三角块，因此

$$
\det D_\beta=\pi(a_f)\det(Y)z_0 .
$$

乘 $G,R$ 保持整可逆性，只在标准行函数上增加行列式的逆角色 $\chi(\det(RG))^{-1}$，其模为 $1$。在积分坐标都整时，三角矩阵为整可逆恰在两个标量块为单位且 $Y$ 整可逆时成立。此时中间块给 $\Phi_s(y)$。其余变量只给整数环的指标；唯一保留非平凡乘法角色的积分变量是 $z_0$。 [Lean 源码 · 由目标对偶标架构造整逆并分离基变换的单位模](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=45#L29) · [Lean 源码 · 两种极化的三角分块与行列式乘积](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=59#L46)

**计算最后一个 Fourier 积分。** 在有限混合公式中，其余坐标的线参数为零，对整数环的积分各为 $1$。最后一个坐标给

$$
\int_{\mathcal O}\chi_{\rm inv}(z_0)\,
 \psi\bigl(\pi(\bar a_f)z_0\bigr)\,dz_0 ,
$$

其中 $\chi_{\rm inv}$ 是在整数单位上取 $\chi^{-1}$、其余处取零的函数。局部 Gauss 和公式给出该积分在 $\varpi\pi(\bar a_f)$ 为单位时等于 $\gamma_1\chi(\varpi\pi(\bar a_f))$，其余情形为零。这里 $|\gamma_1|^2$ 等于剩余环大小的倒数。把单位模的基变换角色吸入 $\gamma_1$，记结果为 $\gamma$，其平方模保持。于是当 $a_f$ 在 $S\cup\bar S$ 外整且 $\pi(a_f),\varpi\pi(\bar a_f)$ 均为单位时，线项等于

$$
\ell_\beta\gamma\,\chi(\pi(a_f))^{-1}\chi(\varpi\pi(\bar a_f))\,
\operatorname{localDatum}\bigl(\operatorname{lineTermReal}_\beta(a_\infty)v,\Phi_s\bigr).
$$

其余参数处线项为零。两种分块仅交换两个标量对角块，行列式积保持，因此同一个 $\gamma$ 适用于两种极化。 [数学证明 · 温和角色的秩一 Gauss 和](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean#l123-exists_local_gauss_sum) · [Lean 源码 · 代入 Gauss 积分并合成完整的局部数据](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=59#L46)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=59#L20)
