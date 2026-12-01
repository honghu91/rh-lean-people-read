# 尖点形式的一致衰减、有限维性与 Poincaré 级数

记 $h(g)=\operatorname{ht}_V(g)=1/\lambda_1(V.\mathrm{move}(g))$，写 $R(\alpha)F(g)=\int_{G_\infty}\alpha(x)F(g(x,1))\,dx$。

### L23 Space.exists_norm_mul_height_pow_le

由尖点核的假设，取连续紧支撑函数 $\alpha$，使 $\alpha*e=e$。形式满足 $R(e)F=F$，故卷积复合公式给出 $R(\alpha)F=R(\alpha)R(e)F=R(\alpha*e)F=F$。由 $K$ 开，选非零自然数层 $M$ 使 $K(M)\subseteq K$。另取 $N$ 为不同理想中的一个非零正整数，例如该理想的绝对范数。 [卷积复合公式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l124-realconv_realconv)

取紧集 $((\overline B(1,1)\operatorname{supp}\alpha)^{-1})\times K_f$，由紧集上的高度比较取常数 $D\ge1$。对固定衰减阶 $A$，令 $\varepsilon=D^{-A}/2$。卷积平移估计给出 $0<\delta\le1$，使对 $\operatorname{dist}(u,1)\le\delta$，若在 $\alpha(u^{-1}x)\ne\alpha(x)$ 的所有 $x$ 上有 $\|F(g(x,1))\|\le B_0$，则
$$
\|F(g(u,1))-F(g)\|\le \varepsilon B_0.
$$
在这些 $x$ 上，$x$ 落在 $\operatorname{supp}\alpha$ 或 $u\operatorname{supp}\alpha$，因而 $(x^{-1},1)$ 在上面的紧集中。对 $g(x,1)$ 与 $g$ 应用高度比较，得到 $h(g)\le D h(g(x,1))$。  [紧集上的高度比较](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l32-spaceexists_height_le_mul) ·  [有界函数的统一卷积平移估计](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l103-eventually_norm_realconv_sub_le)

置 $\kappa=\mathrm{cuspConst}(E,n,N)$、$L=(M\kappa^2/\delta)^n$。给定任意 $t$，令 $H_t(g)=\min(h(g),h(t))$、$Q_t(g)=\|F(g)\|H_t(g)^A$。它有全局上界 $c h(t)^A$。若 $B\ge0$ 是 $Q_t$ 的任一上界，则对于发生上段支撑差异的 $x$，
$$
H_t(g)\le D H_t(g(x,1)),\qquad
\|F(g(x,1))\|\le \frac{B D^A}{H_t(g)^A}.
$$
所以卷积平移估计将振荡控制在 $B/(2H_t(g)^A)$ 内。若 $h(g)>L$，首极小值严格小于尖点估计的阈值，故可把此振荡界代入尖点估计，再乘回截断高度的幂，得到 $Q_t(g)\le B/2$。若 $h(g)\le L$，原始界给出 $Q_t(g)\le cL^A$。由上界折半引理，$Q_t(g)\le cL^A$ 处处成立。取 $g=t$ 时截断高度等于原高度。由于 $t$ 任意，所求常数可取 $R=L^A$。 [深尖点内由振荡控制取值](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean#l78-spaceisformnorm_le_of_firstminimum_lt) · [上界折半引理](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l169-le_of_halving) · [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=39#L23)

### L48 Space.IsForm.mem_rapidFunctions

形式已满足自守性，并有某个开右层 $K$ 与全局范数界 $c$。对每个自然数 $A$ 应用 L23 得 $\|F(g)\|h(g)^A\le cR_A$，即所需快速衰减条件。因此 $F$ 属于快速衰减的自守函数空间。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=50#L48)

### L54 Space.finite_levelSpace

在 L23 取 $A=1$，得到只依赖于核和层的常数 $R$。Mahler 判据给出紧集 $C$，使 $h(g)\le 2R$ 的点可经有理左乘移到 $C$。对 $e$ 本身应用卷积平移估计并取 $\varepsilon=1/2$，选单位元邻域 $U$，使任一该层形式 $F$ 在有全局范数上界 $B\ge0$ 时满足 $\|F(pu)-F(p)\|\le B/2$，其中 $u\in U$，因为 $R(e)F=F$。由紧性，用有限多个 $p_iU$ 覆盖 $C$。  [Mahler 紧性判据](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l147-spacemahler_criterion) ·  [卷积平移估计](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l103-eventually_norm_realconv_sub_le)

在有限个 $p_i$ 处取值是到有限维复向量空间的线性映射。若这些值全为零，任何高度至多 $2R$ 的 $g$ 都可经有理左乘移到 $C$，然后写成 $p_i u$。左不变性及上述振荡界给出 $\|F(g)\|\le B/2$。若高度大于 $2R$，由 L23 的 $\|F(g)\|h(g)\le BR$ 也得到 $\|F(g)\|\le B/2$。于是任一个非负的全局上界都可以折半，从有限初始界反复折半可知 $F=0$。故有限点取值映射单射，形式空间有限维。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=64#L54)

### L68 Space.isForm_realConv

取 $F$ 的一个开右层 $K$，置 $F_m=1_{\{\|F\|\le m\}}F$，其中 $m$ 遍历自然数。$F_m$ 可测且有界，并保留原函数的左有理不变性和右 $K$ 不变性。已有的有界函数卷积引理给出 $R(e)F_m$ 处于 $K$-固定的 $e$ 型形式空间。对每个 $g$，积分函数 $e(x)F_m(g(x,1))$ 逐点趋于 $e(x)F(g(x,1))$，且绝对值由后者的绝对值支配。用题设可积性及支配收敛，得 $R(e)F_m(g)\to R(e)F(g)$。由 L54，此形式空间在所有函数的逐点收敛拓扑下是有限维线性子空间，因而闭。逐点极限仍属于该空间，特别是一个 $e$ 型形式。  [有界函数的卷积投影](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l148-spaceexists_form_eq_realconv) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=76#L68)

### L83 Space.exists_form_eq_tsum

令 $H(g)=\sum_i W_i(g)$。因为绝对值和一致由有限的 $M$ 控制，$H$ 有界可测。由题设 $H(g)=\sum_{\gamma\in\Gamma}c(\gamma g)$。有理左乘时重新编号 $\gamma$，得到左不变性；右乘层中元素时，每个 $c(\gamma g)$ 保持不变，得到右 $K$ 不变性。故有界函数卷积引理给出 $R(e)H$ 是 $K$-固定的 $e$ 型形式。  [有界函数的卷积投影](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l148-spaceexists_form_eq_realconv)

对每个 $g$，各函数 $x\mapsto e(x)W_i(g(x,1))$ 可测，且绝对值和至多为 $M|e(x)|$。由于 $e$ 可积，这个上界可积。于是可以把求和移到积分外，取得
$$
R(e)H(g)=\sum_i R(e)W_i(g).
$$
这就是所要求的形式及其逐点公式。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=93#L83)

### L98 Space.exists_kernel_form

取满足 $\alpha*e=e$ 的连续紧支撑函数 $\alpha$。给定 $x$，定义
$$
c(y)=\overline{\alpha(x_\infty y_\infty)}\,1_K(x_fy_f),\qquad
W_\gamma(g)=c(\gamma g).
$$
$c$ 可测且右 $K$ 不变，支撑包含于紧集 $C=x^{-1}(\operatorname{supp}\alpha\times K)$。若某个 $\gamma_0 g\in C$，则所有满足 $\gamma g\in C$ 的 $\gamma$ 都满足 $\gamma\gamma_0^{-1}\in CC^{-1}\cap\Gamma$。这个交有限，因为有理群闭而离散，等价地可用其左作用的适当性。因此 $\sum_\gamma |W_\gamma(g)|$ 统一由 $\|\alpha\|_\infty$ 乘该交的基数控制。若没有 $\gamma_0$，和为零。$\Gamma$ 可数，故 L83 产生底层函数为 $\sum_\gamma R(e)W_\gamma$ 的形式 $k$。

固定 $\gamma,g$，写 $z=x\gamma g$。核的对称性给 $\overline{e(y)}=e(y^{-1})$。在 $\overline{R(e)W_\gamma(g)}$ 的积分中作左 Haar 换元 $v=z_\infty y$，有限处指标函数保持不变，从而
$$
\overline{R(e)W_\gamma(g)}
=1_K(z_f)\int \alpha(v)e(v^{-1}z_\infty)\,dv
=1_K(z_f)e(z_\infty).
$$
逐项取共轭并求和，即得到 $\overline{k(g)}=\sum_{\gamma\in\Gamma}e((x\gamma g)_\infty)1_K((x\gamma g)_f)$。  [尖点核的紧支撑卷积条件](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l74-iscuspkernel) ·  [幂等核的性质](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l84-isidempotentkernel) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean&view=source&end=114#L98)
