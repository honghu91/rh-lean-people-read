# 紧支撑光滑权的卷积求导

令 $G=U(\operatorname{diag}\varepsilon)$，$F$ 是到复赋范向量空间的连续函数。在右卷积中先作 Haar 换元，把曲线参数移到光滑权上，就可以在 $F$ 只连续的条件下求导。 [数学证明 · 将求导用于各阶 Bessel 向量](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l27-isbesselfunctionhasschurbound_of_convolve_eq)

完备值域中的证明使用 Bochner 积分。若值域不完备，Mathlib 的积分按定义取零，下面的卷积导数公式也成立。 [Mathlib 源码 · Bochner 积分的定义](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L138-L141)

### L19 Bumps

光滑复函数中取具有紧支撑的那些函数。零函数的支撑为空，加法的支撑包含于两个支撑的并，乘常数也保持紧支撑，因此它们构成复线性子空间。 [Lean 源码 · 紧支撑光滑函数的线性子空间](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=20#L18)

### L26 bumpDeriv

对光滑紧支撑函数施加右导数。若一点在函数的闭支撑之外，则函数在该点附近恒为零，右导数在该点也为零。故右导数的闭支撑包含于原函数的闭支撑。于是右导数作用可限制到这一子空间。 [右导数只取决于局部函数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l104-rightderiv_comp_clm) · [Lean 源码 · 用支撑外局部为零验证右导数保持紧支撑](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=27#L24)

### L31 integrable_bump_inv_smul

若 $\alpha$ 光滑且紧支撑，$y\mapsto\alpha(y^{-1})$ 的支撑仍紧，因为反演是同胚。它与连续 $F(y)$ 相乘后仍连续且紧支撑，因而对 Haar 测度可积。 [Lean 源码 · 反演保持紧支撑，连续紧支撑函数可积](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=32#L31)

### L36 smear

固定 $g$，对左平移后的连续函数 $y\mapsto F(gy)$ 使用上一条可积性结论，定义

$$
\operatorname{smear}(F,\alpha)(g)=\int_G \alpha(y^{-1})F(gy)\,dy .
$$

被积函数对 $\alpha$ 线性，而且各项均可积，所以逐点积分给出从光滑紧支撑权到向量值函数的复线性映射。 [反演权的可积性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l31-integrable_bump_inv_smul) · [Lean 源码 · 定义积分并逐点验证线性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=38#L34)

### L43 hasDerivAt_smear

设曲线 $\gamma$ 在 $t_0$ 的导数为 $\gamma(t_0)X$。先将卷积中变量换成 $y=\gamma(t)u$。左 Haar 不变性给出

$$
\operatorname{smear}(F,\alpha)(\gamma(t))
=\int_G \alpha(y^{-1}\gamma(t))F(y)\,dy .
$$

取 $\gamma(t_0)$ 的紧邻域 $Q$，记 $\operatorname{supp}\alpha$ 为闭支撑。对 $t_0$ 附近的 $t$，若 $\alpha(y^{-1}\gamma(t))$ 或 $\alpha(y^{-1}\gamma(t_0))$ 非零，则 $y$ 属于紧集 $K=Q(\operatorname{supp}\alpha)^{-1}$。当 $y$ 属于 $K$ 时，$y^{-1}\gamma(t)$ 与 $y^{-1}\gamma(t_0)$ 都落在固定紧集内。用光滑权在该紧集上的统一 Lipschitz 界，再用 $\gamma$ 在 $t_0$ 可微所给的差商界 $\|\gamma(t)-\gamma(t_0)\|/|t-t_0|$，得到卷积被积函数的差商模由下式的某个常数倍控制。

$$
\mathbf 1_K(y)\|y^{-1}\|\|F(y)\|
$$

控制。它在紧集上可积。故可以通过支配收敛把导数移入积分。对固定 $y$，曲线 $y^{-1}\gamma(t)$ 仍有右导数因子 $X$，所以得到

$$
\frac{d}{dt}\Big|_{t=t_0}\operatorname{smear}(F,\alpha)(\gamma(t))
=\int_G (D_X\alpha)(y^{-1}\gamma(t_0))F(y)\,dy
=\operatorname{smear}(F,D_X\alpha)(\gamma(t_0)).
$$

最后一个等号是同一 Haar 换元的逆向应用。 [沿曲线计算右导数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l88-hasderivat_curve) · [Lean 源码 · 在紧集上取得统一差商界](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=56#L45) · [Lean 源码 · 用支配求导并换回卷积](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=61#L57)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=61#L43)

### L63 rightDeriv_smear

设光滑函数 $f$ 的底层函数等于 $\operatorname{smear}(F,\alpha)$。对实酉 Lie 代数中的 $Y$，沿曲线 $t\mapsto g\exp(tY)$ 在 $t=0$ 使用卷积求导公式。由导数唯一性，$D_Yf(g)=\operatorname{smear}(F,D_Y\alpha)(g)$。任意复矩阵 $X$ 可写成 $Y+iZ$，其中 $Y,Z$ 属于该实 Lie 代数。两边对 $X$ 都复线性，故所求等式对每个 $X$ 成立。 [卷积求导公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [指数曲线给出的右导数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l95-hasderivat_rightderiv_expu) · [酉 Lie 代数的复化](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l61-eq_unitaryliepart_add_i_smul) · [Lean 源码 · 先用指数曲线识别实 Lie 导数，再按复线性延伸](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean&view=source&end=66#L63)
