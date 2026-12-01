# 逐层核的递推、支撑和平方积分

记 $H_l,Q_l$ 为第 $l$ 层的两个子群，$\theta_l$ 为层测度，$k_l$ 为沿第 $l$ 层及其以上平均后的核。固定位置 $x$，写 $\mathcal P_l(g)=\mathcal P_l(g,gx)$，$A_l(g)=\mathcal P_l(g)|k_{l+1}(g,gx)|^2$。逐层平方和 $B_l$ 先将 $A_l$ 与 $B_{l+1}$ 相加，再对第 $l$ 层取平均。 [逐层平均、平方和与自范数的定义](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l243-levelupperpairing)

## 卷积与核的变换

### L18 Level.exists_ne_zero_of_pivotModulus

若 $\int |k_{l+1}(\sigma g,\sigma y)|\,d\theta_l(\sigma)\ne0$，由于 $\theta_l$ 几乎处处落在 $H_l$，可取 $\sigma\in H_l$ 使 $k_{l+1}(\sigma g,\sigma y)\ne0$。该核是对以上各层卷积测度取的积分，这些层的子群都包含在 $H_{l+1}$ 内。由积分的模至多是模的积分，可在 $H_{l+1}$ 中取 $\tau$ 使 $k(\tau\sigma g,\tau\sigma y)\ne0$。由 $H_{l+1}\subseteq H_l$，乘积 $\tau\sigma$ 就是所需见证。 [Lean 源码 · 连续两次从非零积分取见证](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=21#L18)

### L23 Level.lintegral_upperPairing_sq_le

当 $l\le\varrho$ 时，$B_l(g)$ 的积分中既有 $A_l(\sigma g)$，也有非负的 $B_{l+1}(\sigma g)$。舍去后项，且 $\sigma\in H_l\subseteq Q_l$ 几乎处处成立。由权的左不变性，可将 $\mathcal P_l(\sigma g)=\mathcal P_l(g)$ 移出积分。除以这个严格正且有限的权即得

$$
\int |k_{l+1}(\sigma g,\sigma gx)|^2\,d\theta_l(\sigma)
\le \frac{B_l(g)}{\mathcal P_l(g)}.
$$

[权严格正且有限](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l72-levelfloorweight_ne_zero_and_ne_top) · [权的左不变性](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l76-levelfloorweight_mul_left) · [Lean 源码 · 舍去后续层的非负项](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=26#L23)

### L32 Level.IsPairingKernel.stronglyMeasurable_upperPairing

核假设给联合可测的 $k$，而群乘法可测。因此 $(g,y,\sigma)\mapsto k(\sigma g,\sigma y)$ 联合强可测。以固定的上段测度对 $\sigma$ 作参数积分，得 $(g,y)\mapsto k_l(g,y)$ 强可测。 [Lean 源码 · 强可测函数的参数积分](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=33#L30)

### L35 Level.IsPairingKernel.mono

从第 $j$ 层的核条件过渡至第 $l\ge j$ 层，唯一需改用的条件是扭转元与 $H_l$ 交换。由于 $H_l\subseteq H_j$，原交换律可直接限制到 $H_l$。 [Lean 源码 · 限制交换律的作用范围](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=36#L35)

### L38 Level.IsPairingKernel.integrable_upperMeasure

对固定的 $l,g,y$，被积函数 $\sigma\mapsto k(\sigma g,\sigma y)$ 强可测。核假设还把其绝对值的非负积分统一限在某个有限的 $c_l$ 内，故它对第 $l$ 层的上段测度可积。 [Lean 源码 · 将核的统一积分界用于给定参数](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=40#L38)

### L42 Level.IsPairingKernel.upperPairing_eq_integral_succ

将上段测度分解为 $\theta_{[l+1,\varrho+1]}*\theta_l$。上条给出卷积上的可积性，拉回乘法映射后可用 Fubini。在积测度下先对 $\tau$ 用 $\theta_{[l+1,\varrho+1]}$ 积分，再对 $\sigma$ 用 $\theta_l$ 积分。内层作用是 $(\tau\sigma)g=\tau(\sigma g)$，因此

$$
k_l(g,y)=\int k_{l+1}(\sigma g,\sigma y)\,d\theta_l(\sigma),
$$

且右边的复值被积函数可积。 [上段测度的卷积分解](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l133-leveluppermeasure_eq_succ_mconv) · [Lean 源码 · 换成积测度并交换积分](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=48#L42)

### L50 Level.IsPairingKernel.enorm_upperPairing_le

对刚得到的复值积分用三角不等式，$|k_l(g,y)|$ 至多是较细层核的模的积分。这正是第 $l$ 层的 $\operatorname{pivotModulus}$。 [Lean 源码 · 取模后移入积分](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=51#L50)

### L53 Level.IsPairingKernel.upperPairing_invariant

要证 $j\le l$、$s\in Q_l\cap H_j$ 时，$k_l(sg,sy)=k_l(g,y)$。从上段卷积为空的层向下归纳。起点处平均核等于 $k$，而 $s$ 在整个 Bessel 幺幂群中。扭转元与 $s$ 交换，核的变换律中两个简单根和抵消，留下 $\psi(0)=1$。 [Lean 源码 · 在顶层利用相位抵消](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=57#L53)

递推时展开 $k_l$。其右边的被积函数 $f(\sigma)=k_{l+1}(\sigma g,\sigma y)$ 按归纳在 $Q_{l+1}\cap H_j$ 左不变。又 $H_l\subseteq H_j$，所以对任意可测的非负测试函数，层测度的右移引理说明 $f(\sigma s)$ 与 $f(\sigma)$ 的推前测度相同。故两者的复值积分也相同。 [层测度的右移引理](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l159-levellintegral_floormeasure_mul_right) · [Lean 源码 · 比较右移后的分布](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=61#L58)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=61#L53)

## 加权平方和

### L63 Level.IsPairingKernel.measurable_weightedSquareSum

对平方和 $B_l$ 作下降递推。顶端为零函数。递推项由可测的权、平均核的模的平方与已可测的 $B_{l+1}$ 构成，复合群乘法后作参数非负积分，因而可测。 [Lean 源码 · 递推展开后合成各可测函数](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=64#L63)

### L66 Level.IsPairingKernel.weightedSquare_invariant_support

对 $s\in Q_{j+1}\subseteq Q_j$，分解 $s=t\nu$，$t\in H_j$、$\nu\in\mathcal N_{<j}$。$\nu$ 也在 $Q_{j+1}$，故 $t\in Q_{j+1}\cap H_j$。由平均核的不变性可先去掉 $t$，再用核的变换律去掉 $\nu$，后者只改变一个模为 $1$ 的字符因子。权在同一左移下保持，所以 $A_j(sg)=A_j(g)$。若 $g$ 在第 $j+1$ 层不近，支撑条件给 $k_{j+1}(g,gx)=0$，于是 $A_j(g)=0$。 [Lean 源码 · 分解左移并应用核的支撑](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=71#L66)

### L73 Level.IsPairingKernel.weightedSquareSum_invariant_support

从 $B_l=0$ 的高层开始向下递推。$A_l+B_{l+1}$ 在 $Q_{l+1}$ 左不变，分别用上一条和归纳假设。第 $l$ 层测度的右移引理随即给 $B_l$ 在 $Q_l$ 左不变。若 $B_l(g)\ne0$，选取某个 $\sigma\in H_l$ 使 $A_l(\sigma g)$ 或 $B_{l+1}(\sigma g)$ 非零。两种情况均给 $\sigma g$ 在第 $l+1$ 层近，从而 $g$ 在第 $l$ 层近。 [近点沿层向下传递](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l31-levelisnearof_floorgroup_mul) · [Lean 源码 · 同步递推左不变性与支撑](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=79#L73)

### L84 Level.IsPairingKernel.pivotModulus_sq_le

设 $u,v$ 非负可测，且在 $H_l$ 上有 $|k_{l+1}(\sigma g,\sigma y)|^2\le u(\sigma g)v(\sigma)$。平均核的模只在 $\sigma g$ 满足第 $l+1$ 层近点条件时可能非零。因此可将 $\theta_l$ 限制在这个集合，记为 $\theta_l'$，积分值不变。在 $H_l$ 的全测度集合上应用平方根后的点态界，再用非负积分的 Cauchy–Schwarz 不等式，得到

$$
\left(\int |k_{l+1}(\sigma g,\sigma y)|\,d\theta_l'(\sigma)\right)^2
\le \left(\int u(\sigma g)\,d\theta_l'(\sigma)\right)
    \left(\int v(\sigma)\,d\theta_l'(\sigma)\right).
$$

第一因子至多为层质量界 $K$。第二因子将限制测度放宽为原层测度，得 $\operatorname{pivotModulus}^2\le K\int v\,d\theta_l$。 [近点上的层质量界](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l238-levelfloormassle) · [Lean 源码 · 限制积分域后用 Cauchy–Schwarz](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=91#L81)

### L93 Level.IsPairingKernel.selfNorm_eq_add_succ

当 $l\le\varrho$ 时，记 $Z_l=\int B_l\,d(\theta_{l-1}*\cdots*\theta_0)$。展开 $B_l$，把对 $\theta_l$ 的平均并入卷积，得到 $Z_l=\int (A_l+B_{l+1})\,d(\theta_l*\cdots*\theta_0)$。用非负积分的可加性，右侧等于第 $l$ 层的加权平方项在新卷积下的积分加上 $Z_{l+1}$。 [Lean 源码 · 将平均并入卷积后拆成两项](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=95#L93)

### L97 Level.IsPairingKernel.selfNorm_le_selfNorm_zero

对 $l\le n$ 归纳。$l=0$ 为等号。每当 $l+1\le n$，上条中的非负加项给 $Z_{l+1}\le Z_l$，再用归纳假设即得 $Z_{l+1}\le Z_0$。 [Lean 源码 · 对相邻两层的不等式递推](/?file=src%2FNew%2FRealPlace%2FFloorKernels.lean&view=source&end=98#L97)
