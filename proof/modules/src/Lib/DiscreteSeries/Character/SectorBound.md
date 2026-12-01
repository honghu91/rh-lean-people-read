# 三角开轨道的 Haar 换元与 Weyl 维数

记 $G_\varepsilon=U(\operatorname{diag}\varepsilon)$，$B_o$ 为按互异的整数顺序 $o$ 上三角的可逆矩阵群。

### L16 openOrbit

取所有可分解成 $gb$ 的矩阵，$g\in G_\varepsilon$，$b\in B_o$。这是在右侧三角分解下可取符号酉代表的矩阵集合。 [Lean 源码 · 以分解定义开轨道](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=16#L14)

### L20 IsBorelMatrix.unitary_eq_of_mul_eq

若 $gb=g'c$，则 $(g')^{-1}g=cb^{-1}$ 既为符号酉元，又为上三角。其逆仍上三角，但酉逆由共轭转置及两份对角符号矩阵得到，因而也下三角，所以该元是对角矩阵。其对角项为 $c_{ii}/b_{ii}$，均为单位模。题设这些项严格正，故只能等于 $1$，于是 $g=g'$。 [Lean 源码 · 用三角酉元的对角形式消去比值](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=24#L20)

### L30 abs_det_lowerLiePart

设 $b\in B_o$ 且所有对角项 $d_i=b_{ii}>0$。要计算先以 $b$ 共轭、再投影到下三角 Lie 坐标的实 Jacobian。按 $|o_i-o_j|$ 及指标顺序排列实斜坐标，其中每对不同指标给两个实坐标。展开

$$
(bYb^{-1})_{ij}=\sum_{k,l}b_{ik}Y_{kl}(b^{-1})_{lj}.
$$

若 $Y$ 没有级差大于 $o_i-o_j$ 的项，则上三角条件使只有 $k=i,l=j$ 能贡献，所得为 $(d_i/d_j)Y_{ij}$。据此，在上述排列的实基上，共轭后投影的算子矩阵为三角；对 $o_j<o_i$ 的每对实坐标，其两个对角比例的绝对值都是 $d_i/d_j$。对角的实斜坐标只有符号因子，绝对值为一。 [Lean 源码 · 用三角矩阵控制逐坐标的贡献](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=42#L26)

所以行列式模为 $\prod_{o_j<o_i}(d_i/d_j)^2$。将同一 $d_i$ 的分子和分母指数合并，其指数为 $2(\#\{j:o_j<o_i\}-\#\{j:o_i<o_j\})$，即 $2(2\rho(o))_i$。这正是 $\left|\operatorname{diagChar}_{2\rho(o)}(b)\right|^2$。 [Lean 源码 · 三角行列式以及对角指数的合并](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=45#L43)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=45#L30)

### L50 isOpen_openOrbit_and_lintegral_le

每个 $y\in G_\varepsilon B_o$ 的分解可通过单位模对角矩阵重新选取，使三角因子 $B(y)$ 的对角项为正。按上述唯一性，酉代表 $\Phi(y)$ 因而唯一。固定 $y_0=\Phi(y_0)B(y_0)$，将附近矩阵乘成 $\Phi(y_0)^{-1}y B(y_0)^{-1}$，在 $y_0$ 处等于 $I$。单位元的三角局部坐标以 $\exp$ 作用在下三角 Lie 投影上给出酉代表，并给近单位元的三角因子。正对角归一化在这个邻域仍成立。所以附近矩阵都仍可分解，轨道是开集。 [单位元的三角局部坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l33-exists_borel_chart) · [Lean 源码 · 归一化对角并构造附近的分解](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=74#L47)

现在限制到 $y\in G_{\varepsilon'}\cap G_\varepsilon B_o$。此时 $\Phi(y)=y B(y)^{-1}$ 落在 $G_\varepsilon\cap G_{\varepsilon'} B_o$。若两点有相同的 $\Phi$，它们可用两个正对角三角因子写成 $G_{\varepsilon'}$ 的分解，由唯一性知两点相同。对源切向 $\dot y=yY$，将局部坐标的导数移到单位元，酉代表的对数导数是 $B(y)YB(y)^{-1}$ 的下三角 Lie 投影。由上一条，实 Jacobian 模为 $\left|\operatorname{diagChar}_{2\rho(o)}(B(y))\right|^2$。 [Lean 源码 · 用正对角唯一性证明单射并识别切映射](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=88#L75)

若 $f(yb)=|\operatorname{diagChar}_{2\rho(o)}(b)|^2 f(y)$，则正部也有同样的变换律。对 $y=\Phi(y)B(y)$，乘出的比例恰是刚算出的 Jacobian。用 Cayley 坐标的 Haar 换元不等式，源开轨道上的 $f^+$ 积分至多目标开轨道上的积分。 [Cayley 坐标的 Haar 换元](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l135-haarlintegral_chart_rotate_le) · [Lean 源码 · 将 Jacobian 与权的变换律合并](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=84#L75)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=88#L50)

### L93 integral_haar_eq_integral_openOrbit

对标准紧酉群 $G_1$ 与 $G_\varepsilon$，交换两种符号各用一次上条，得到满足权变换律的非负积分相等。由 QR 分解，每个 $G_\varepsilon$ 元素都在 $G_1B_o$ 中，因此 $G_\varepsilon$ 一侧的开轨道为全群。对 $|F|$ 使用这个相等式，紧群一侧因连续性可积，故 $F$ 在 $G_\varepsilon$ 可积。对 $F$ 的任意实线性分量的正负部再用这个相等式，得到复积分本身相等。紧群一侧的开轨道积分即全紧群积分减去补集积分。 [Lean 源码 · 对两个方向比较，再由绝对值和正负部处理复积分](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=107#L90)

### L115 weyl_dimension_formula

在全正符号下，设 $l=2\lambda$ 为满足间距条件的参数，$N$ 为指标数。令 $\delta_i=\#\{j:l_j<l_i\}$，则 $\rho_i=\delta_i-(N-1)/2$，最低权为 $\Lambda=\lambda-\rho$。在 Weyl 公式中沿 $x_i(t)=e^{2\pi\mathrm i t\delta_i}$ 取值。分子指数是 $\eta_i=\Lambda_i+\delta_i=\lambda_i+(N-1)/2$。将分子行列式转置，再按 $\delta_i=0,1,\ldots,N-1$ 排序，得到 $e^{2\pi\mathrm i t\eta_i}$ 的 Vandermonde 行列式。分母则是 $e^{2\pi\mathrm i t\delta_i}$ 的 Vandermonde 行列式。 [紧群的 Weyl 特征标公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean#l43-orbitalweyl_character_ktypechar) · [Lean 源码 · 用环面曲线交换两个指数序列](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=123#L113)

让 $t\to0$。每对坐标的差除以 $2\pi\mathrm i t$，分别趋于 $\eta_i-\eta_j$ 与 $\delta_i-\delta_j$。两边同时除以同阶的 $t$，再用 $\chi_\Lambda(1)=c_\Lambda^{-1}$，得到

$$
c_\Lambda^{-1}
=\frac{\prod_{\lambda_j<\lambda_i}(\lambda_i-\lambda_j)}
{\prod_{\delta_j<\delta_i}(\delta_i-\delta_j)}
=\frac{\prod_{\lambda_j<\lambda_i}(\lambda_i-\lambda_j)}
{\prod_{r=0}^{N-1}r!}.
$$

最后一式将每个固定的秩 $r$ 下的正差 $r,r-1,\ldots,1$ 相乘。 [Lean 源码 · 一阶差值极限和阶乘积](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=132#L124)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=132#L115)

### L137 twoPowDiagConj

对整数向量 $f$，取 $D_f=\operatorname{diag}(2^{f_i})$，再作 $u^*D_fu$。正对角阵经可逆矩阵的这一合同变换仍正定。 [Lean 源码 · 以整数幂形成对角阵并作合同变换](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=137#L136)

### L144 le_norm_weightMinors_twoPowDiagConj

设 $u$ 标准酉，且 $l_c<l_a$ 时 $f_a+|m|\le f_c$，另有 $h\le|l_i-l_j|$。先取 $l_j\le l_i$ 的情形。另一情形同时取 $(l,f)$ 的负值，由反权在逆矩阵上的等式还原。把权主子式展开成有限个阈值子式乘一个全行列式的幂。$D_f$ 与 $u^*D_fu$ 的全行列式相同，故只需对每个阈值比较。 [有限的阈值乘积公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l35-weightminors_eq_det_zpow_mul_prod) · [Lean 源码 · 通过取逆选定参数方向并分出 $h$ 个阈值](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=158#L141)

固定阈值 $t$，令 $P=\{a:l_a\ge t\}$、$Q=P^c$，并取 $F=\min_{a\in Q}f_a$。所用阈值都大于 $l$ 的最小值，故 $Q$ 非空。将各 $f_a$ 截为 $f'_a=\min(f_a,F)$。在 $P$ 上不变，在 $Q$ 上统一为 $F$。记 $Z=u^*D_{f'}u$，则 $Z\le u^*D_fu$ 且 $Z\le 2^F I$，正定主子式随矩阵单调。若 $t\in(l_i-h,l_i]$，则 $i\in P,j\in Q$，令 $q=\{j\}$。其他阈值取 $q=\varnothing$。由 Fischer 与 Jacobi，

$$
\Delta_P(Z)\,2^{F|Q\setminus q|}
\ \ge\ \Delta_{q^c}(Z)
=\det Z\,\Delta_q(Z^{-1}).
$$

而 $\det Z=2^{F|Q|}\Delta_P(D_f)$。因此 $\Delta_P(u^*D_fu)\ge\Delta_P(D_f)2^{F|q|}\Delta_q(Z^{-1})$。 [Fischer 不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l116-fischer_inequality) · [Jacobi 互补主子式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l140-jacobi_complementary_minor) · [Lean 源码 · 截断对角权并比较互补块](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=166#L159)

若 $q$ 为空，额外因子为 $1$。否则 $(Z^{-1})_{jj}=\sum_a 2^{-f'_a}|u_{aj}|^2\ge 2^{-f_i}|u_{ij}|^2$。又 $F-f_i\ge|m|\ge m$，所以额外因子至少 $2^m|u_{ij}|^2$。共有 $h$ 个整数阈值得到该因子，逐项相乘便得所求的 $h$ 次幂。 [Lean 源码 · 用逆矩阵对角项的一个正项提取 $|u_{ij}|^2$](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=170#L167)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean&view=source&end=170#L144)
