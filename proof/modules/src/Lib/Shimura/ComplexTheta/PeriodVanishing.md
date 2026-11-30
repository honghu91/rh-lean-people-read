# 从 theta 下降的消失得到稳定子周期为零

### L26 period_eq_zero

令 $i$ 嵌入第二酉块，令 $h_0=\operatorname{diag}(h_1,1)$ 及 $t(g)=g^{-1}h_0$。把第一块的标准标架写为列矩阵 $y$，记 $\eta(a)=a y$。分块矩阵乘法与 U.mem_range_sum 表明，$i$ 的像恰是固定 $y$ 的子群，并且其有理点群是大群有理点群的逆像。记 $B(a)=\int Y(i(v)h_0a^{-1})\,dv$，在第二块的有理商上积分，所求是 $B(1)$。因 $Y$ 左不变且大群的有理商紧，$Y$ 有界且快速衰减。由支配收敛 $B$ 连续。若 $\eta(a)=\eta(b)$，则 $a^{-1}b$ 来自 $i$，商测度的右不变性给出 $B(a)=B(b)$。

令 $e(a)(u)$ 为对 $\eta(a)$ 逐项作配对的标准加法角色，配对中先截去 $T\cup\bar T$ 的分量，再乘逆不同理想的生成伊代尔。记 $\Phi(a)=\lVert\mathrm{vac}(\mathrm{scale}\cdot\eta(a))\rVert^2$。对每个 $u$，函数 $g\mapsto e(t(g))(u)\Phi(t(g))Y(g)$ 在第二块有理点群作用所得的商上可积，且积分为零。其依据是对题设消失的 theta 下降取中心 Fourier 系数。用 isAdapted_homSource 的适配基和真空函数，配上平移向量 $(1-\mathrm{idem}(T\cup\bar T))u$ 所给的 Heisenberg 作用。逐项公式 mixedTerm_omega_vacElem 给出上述角色和真空范数平方，且平移在指定处为零，仍可用 DescentsVanish。centreCoeff_eq_integral_stabilizer 把非退化中心系数展开为标架稳定子上的积分。其互换积分和求和的有限性由 exists_tsum_thetaTerm_le 与 $Y$ 的快速衰减给出。标准标架的稳定子恰为 $i$，展开的非零归一化常数可约去。

在紧 Hausdorff 空间 $\prod_u S^1$ 上，取沿 $e$ 拉回后等于某个坐标角色的连续函数。它们的线性张成含常数、在乘法及复共轭下封闭并分离点。封闭性来自像上坐标角色的乘法与共轭分别对应参数相加与取负。由 Stone–Weierstrass 及可积权 $\Phi(t(g))Y(g)$ 所定义的连续积分泛函，任意连续函数 $\varphi(e(t(g)))$ 都可代替单个坐标，积分仍为零。

反设 $B(1)\ne0$。取紧集 $G_\infty\times K_f$ 中满足 $\operatorname{Re}(B(a)/B(1))\le0$ 的闭子集，其在 $e$ 下的像为闭集。它不含 $e(1)$。若有 $e(a)=e(1)$，用标准加法角色的不退化性逐项检验，得 $\eta(a)=\eta(\mathrm{closurePart}_T(a))$。该截取在 $T\cup\bar T$ 外及无穷处为一，在其余处是积分分量，故 $Y$ 的右不变性和周期只依赖标架给出 $B(a)=B(1)$。选连续有界非负 $\varphi$ 在该闭像上为零而在 $e(1)$ 处为正。

若 $\Phi(a)\ne0$，真空的有限支撑条件使 $\eta(a)$ 在有限处积分。由 witt_Ohat_of_orthonormal，存在积分酉矩阵给出同一有限标架，保留无穷分量后得 $a'$ 在 $G_\infty\times K_f$ 中，且 $\eta(a')=\eta(a)$。因此 $e$ 和 $B$ 的值相同。由 $\varphi$ 的选法，$\rho(g)=\varphi(e(t(g)))\Phi(t(g))B(t(g))/B(1)$ 的实部非负。在 $g=h_0$ 时 $t(g)=1$，标准标架的真空值非零，故实部为正，也由连续性在邻域内非零。沿第二块先积分时，$t(i(v)g)=t(g)i(v)^{-1}$，其标架不变，故被积函数 $\varphi(e(t(g)))\Phi(t(g))Y(g)$ 的内积分恰为 $\rho(g)B(1)$。用 exists_integral_stages_eq_mul，整个积分是某个非零常数乘 $B(1)$。这与前段的积分为零矛盾，故 $B(1)=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FPeriodVanishing.lean&view=source&end=106#L26)
