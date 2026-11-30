# Bessel 函数的导数界与截断

记 $G_1$ 为实位酉群，$\mathcal U$ 为 Bessel 幺幂群，$\mathcal S$ 为它与紧酉子群生成的 Bessel 子群。令 $\nu$ 为 $\mathcal U\backslash G_1$ 的轨道测度，$r$ 为矩阵的阶，$n=\varrho+1$，$\ell$ 为离散级数参数，$d>0$ 为形式次数。用 $\psi$ 表示单位框架中的矩阵系数，用 $e=d\psi$ 表示再生核。 [单位框架中的矩阵系数和再生核](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l126-hcparampsiinframe "从这组定义或引理的第一条中文小节开始")

截断所需的峰值来自子群图上的向量积分，其非零性由一个双因子 Laplace 积分给出。 [数学证明 · 构造在指定点非零的 Bessel 函数](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l185-exists_isbesselfunction)

控制导数时，先沿曲线对紧支撑权求导，再用换框后的再生核。 [数学证明 · 紧支撑卷积求导](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [数学证明 · 换框保持再生核](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l142-isidempotentkernel_psiinframe)

截断的尾积分上界来自范数球的覆盖和系数在单位元附近的下界。 [数学证明 · 离散级数系数与 Haar 尾积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l59-integral_tail_le)

### L27 IsBesselFunction.hasSchurBound_of_convolve_eq

设 $\ell$ 满足大的间隙条件且 $|\ell_a|\le L$。取有界强可测 Bessel 函数 $F:G_1\to\mathbb C^I$，假设 $F\in L^1(\nu)$ 且 $F*e=F$。给定

$$
B\ \ge\ (r+1)^4(L+r+1+2n^2),
$$

须构造连续 Bessel 向量 $V_w$，其中空字的向量为 $F$，添加一个矩阵坐标给出相应的右导数。对 $|w|\le2n^2$，须证明带权积分的平方范数常数至多 $B^{2|w|}d^{-1}\|F\|_{L^2(\nu)}^2$。 [迭代导数和 Schur 界的定义](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l54-schurle "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 频率参数、卷积固定与所求常数](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=31#L23)

**把导数放到紧支撑权函数上。** 在对角形式的酉群上，选光滑紧支撑函数 $\beta$，使系数生成元可写成 $\psi_{\rm diag}*\beta$。设 $\pi$ 是由单位框架给出的保测群同构。对一个矩阵指标字 $w$，令 $\gamma_w$ 是从 $\beta$ 出发依次施加由 $\pi$ 搬过去的右导数得到的权函数。它仍光滑且紧支撑。令

$$
X_w=d(\psi_{\rm diag}*\gamma_w)\circ\pi
=e*(\gamma_w\circ\pi),\qquad V_w=F*X_w .
$$

权函数可积，且由 $e*e=e$ 得 $e*X_w=X_w$。由 $F*e=F$，
$V_w=F*(\gamma_w\circ\pi)$，也就是对 $F$ 做由 $\gamma_w$ 给出的光滑平均。空字时 $X_\varnothing=e$，所以 $V_\varnothing=F$。它们连续有界，且卷积与固定的左乘变换交换，因此都满足原来的两个 Bessel 变换律。 [引用引理 · 生成元写成紧支撑平滑卷积](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l66-exists_smear_dscoeffsmooth_eq) · [Lean 源码 · 构造导数权函数并验证再生关系](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=46#L32)

对于曲线 $g(t)$，若 $g'(t)=g(t)X$，则框架中的曲线导数右因子为 $p^{-1}Xp$。平滑卷积的求导公式把导数移到 $\gamma_w$。将 $X$ 展成矩阵单位 $E_{ab}$ 的线性组合，即得

$$
\frac{d}{dt}V_w(g(t))=\sum_{a,b}X_{ab}V_{(a,b)w}(g(t)).
$$

这里矩阵指标字按左添一个指标的顺序记。 [引用引理 · 沿曲线求卷积导数时微分作用于权](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [Lean 源码 · 将框架中的导数展开为矩阵坐标](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=59#L55)

**控制导数权的平方积分。** 长度为 $s$ 的字对应离散级数滤过的第 $s$ 层向量 $v_w$，其系数函数为 $\psi_{\rm diag}*\gamma_w$。空字的向量范数为一。最低 $K$ 型权的各项绝对值至多 $L+r$，而单位框架共轭后的矩阵单位仍有算子范数一。对第 $j$ 层的向量施加一个矩阵单位，滤过增长一层，范数至多乘 $(r+1)^4(L+r+1+j)$。归纳得

$$
\|v_w\|\le\big((r+1)^4(L+r+1+s)\big)^s.
$$

离散级数的 $L^2$ 实现把系数函数乘 $\sqrt d$，且 $\pi$ 保测，因此 $\|X_w\|_{L^2(G_1)}^2/d=\|v_w\|^2$。在 $s\le2n^2$ 时，该比值至多 $B^{2s}$。把 $X_w$ 当作左再生的标量权，对任意可积 $\phi$ 应用两次卷积的 Schur 不等式，得到

$$
\int^-\left\|\int_{G_1}\phi(y)V_w(gy)\,dy\right\|^2d\nu(g)
\le B^{2s}\frac{\|F\|_{L^2(\nu)}^2}{d}\int_{G_1}^-|\phi|^2 .
$$

这就是所需的逐阶 Schur 常数。 [引用引理 · 滤过每增长一层的算子范数界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l68-hcparamiskhighestnorm_apply_le_of_mem_filtration) · [引用引理 · 形式次数与离散级数的 $L^2$ 范数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l126-hcparamhaslargegaptol2 "从这组定义或引理的第一条中文小节开始") · [数学证明 · 两次卷积的 Schur 不等式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean#l119-isboundedmeasurablelintegral_sq_convolve_convolve_le) · [Lean 源码 · 按字长归纳并代入平方范数](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=64#L47)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=64#L27)

### L72 HasPeakAt.exists_cut_isCutPair

设 $Y$ 是在 $x$ 有峰值的 Bessel 函数，峰值参数为 $b^a$，大小函数 $s(y)=\operatorname{besselSize}(y)$ 满足 $s(x)\le b^{5n}$。峰值条件包含 $Y*e=Y$、$Y(x)\ne0$，以及沿 Bessel 子群图积分的两个点态界。假设 $b\ge2000$、$a+99r^2\le r^3$、$r+L+1\le b^4$，并设 $f\ge1$、$3r^3 f\le A$，其中 $A$ 是参数的额外间隙。目标是构造连续的完整函数 $F$ 与截断函数 $V$，使 $F*e=F$，且两者满足平方范数、支撑、误差和共同上界的所有条件。 [峰值条件的四项内容](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l98-haspeakat) · [截断对的条件](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair) · [Lean 源码 · 截断引理的尺度假设](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=76#L66)

**选择衰减包络。** 写 $\lambda$ 为 Bessel 子群图上的右不变测度，下式以 $u$ 记图元素的 $G_1$ 分量。取

$$
M=8r^2+1,\quad C=16^M,\quad R=b^{6n+2},\quad
\omega_j(g)=\left(\frac{2}{\|g\|}\right)^j,\quad
\phi=\omega_{2M},\qquad
\Phi(y)=\int_{\mathcal S}\phi(x^{-1}uy)\,d\lambda(u).
$$

由间隙给出的系数衰减，$|\psi(g)|\le\omega_{2M+j}(g)$ 对 $0\le j\le A$ 成立。框架变换保持算子范数。令 $P=\int_{G_1}\phi(g)\,dg$。应用 Haar 尾积分界，得到

$$
d P C^2\ \le\ 8\bigl(2000(r+L+1)^6\bigr)^{2r^2}2^{2M}16^{2M}
\ \le\ b^{99r^2}.
$$

最后一步用 $8,32,2000\le b$ 和 $r+L+1\le b^4$。第一项中的常数 $8$ 换成 $b$，括号至多 $b^{25}$，末两项的乘积是 $32^{2M}\le b^{2M}$，所以总指数至多 $1+50r^2+2M=66r^2+3\le99r^2$。 [引用引理 · 从参数间隙得到系数衰减](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l52-norm_dscoeff_le_pow) · [引用引理 · Haar 尾积分上界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l59-integral_tail_le) · [Lean 源码 · 选择包络并合并常数](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=93#L77)

**用靠近单位元的平移控制包络。** 若 $\|x^{-1}uy\|\le2b$，则由 $s(uy)=s(y)$ 和 $s(uy)\le\|x^{-1}uy\|s(x)$，

$$
s(y)+1\le 2b^{5n+1}+1\le R.
$$

取 $B_0=\{g:\|g-1\|\le1\}$。它有有限正体积 $\beta_0$，且 $\|g\|\le16$ 于 $B_0$。定义有限测度

$$
d\mu(g)=\frac{C}{\beta_0}\,b^a\|Y(x)\|\,\omega_M(g)\,dg.
$$

积分衰减界给出 $\int\omega_M\le C\beta_0$，所以 $\mu(G_1)\le C^2 b^a\|Y(x)\|$。令 $O_y=\{g:s(yg)\le R\}$。对固定 $u$ 及 $t=x^{-1}uy$，若 $g\in t^{-1}B_0$，则 $\|tg\|\le16\le2b$，故 $g\in O_y$。又有 $\|g\|\le16\|t^{-1}\|=16\|t\|$，所以 $\omega_M(g)\ge C^{-1}\omega_M(t)$。Haar 左不变性使 $t^{-1}B_0$ 仍有体积 $\beta_0$，于是

$$
\omega_M(t)\le\frac{C}{\beta_0}\int_{O_y}\omega_M(g)\,dg.
$$

乘上 $\omega_M(t)$ 后对 $u$ 积分。用峰值条件 $\int_{\mathcal S}\omega_M(x^{-1}uy)\,d\lambda(u)\le b^a\|Y(x)\|$，得 $\Phi(y)\le\mu(O_y)$。 [数学证明 · Bessel 大小随右因子范数变化的界](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l47-besselsize_le_norm_mul) · [引用引理 · 衰减函数的积分由单位元邻域体积控制](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 邻域平移包含关系和包络的测度控制](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=113#L94)

**由峰值控制归一化。** 峰值假设用 $\int_{\mathcal S}|\psi(x^{-1}uy)|d\lambda(u)$ 控制 $\|Y(y)\|$。按子群图展开 Haar 积分可见，这个上界在 $\nu$ 下的积分等于 $\int_{G_1}|\psi|$，故 $Y\in L^1(\nu)$。$Y$ 有界，所以 $Q=\int\|Y\|^2d\nu<\infty$。在 $x$ 处使用卷积再生，并用 $\|g^{-1}\|=\|g\|$，得到

$$
\|Y(x)\|
\le d\int_{G_1}\phi(g)\|Y(xg)\|\,dg.
$$

对测度 $\phi(g)\,dg$ 用 Cauchy–Schwarz。将余下的混合积分以 $g=x^{-1}uy$ 展开，因为 $\|Y(uy)\|=\|Y(y)\|$，得

$$
\|Y(x)\|^2
\le d^2 P\int \Phi(y)\|Y(y)\|^2d\nu(y)
\le d^2 P\,\mu(G_1)Q .
$$

峰值非零且右端常数有限，所以 $Q>0$。取 $c=\sqrt{|I|/Q}$，令 $F=cY$。于是 $F*e=F$ 且 $\int\|F\|^2d\nu=|I|$。卷积连续性使 $Y$ 连续，所以 $F$ 也连续。 [引用引理 · 沿 Bessel 图展开 Haar 积分](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l73-lintegral_unfold_besselgraphmeasure) · [数学证明 · Bessel 范数在子群左移下不变](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean#l22-isbesselfunctionenorm_bessels_mul) · [Lean 源码 · 在峰值处使用 Cauchy–Schwarz 并求归一化常数](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=128#L114)

**截断并估计误差。** 令 $\chi(t)=\max(0,\min(1,R-t))$，取 $V(y)=\chi(s(y))F(y)$。$s$ 连续且左 $\mathcal S$ 不变，因此 $V$ 连续，并保留 Bessel 变换律。由 $0\le\chi\le1$，点态有 $\|V\|\le\|F\|$ 和 $\|V-F\|\le\|F\|$。若 $V(y)\ne0$，则 $s(y)<R$，从而满足截断支撑条件。 [Lean 源码 · 定义截断函数并验证支撑和 Bessel 变换律](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=150#L129)

设 $\gamma=3r^3 f$，令 $\mathcal A(y)=|c|\Phi(y)$、$m=|c|\mu$。图测度右不变，故 $\mathcal A(uy)=\mathcal A(y)$ 对 $u\in\mathcal U$ 成立。$\mathcal A$ 可测且 $\mathcal A(y)\le m(O_y)$。当 $V(y)=F(y)$ 时，直接用 $|\psi|\le\phi$ 得 $\|F(y)\|\le\mathcal A(y)$。当两者不等时，必有 $s(y)+1>R$。上面的大小不等式迫使每个 $x^{-1}uy$ 的范数都大于 $2b$，这时参数间隙允许使用 $\omega_{2M+\gamma}$，比 $\phi$ 多出至少 $b^{-\gamma}$ 的衰减。因此

$$
b^\gamma\|V(y)\|\le b^\gamma\|F(y)\|\le\mathcal A(y)
\qquad\text{若 }V(y)\ne F(y).
$$

这就验证共同上界的点态部分。 [Lean 源码 · 截断发生处使用额外间隙衰减](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=138#L133) · [Lean 源码 · 证明上界在幺幂轨道上不变并受有限测度控制](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=146#L142)

按图展开有 $\int\Phi\,d\nu=P$。将 $\mu(G_1)\le C^2b^a\|Y(x)\|$ 代入峰值平方界并约去 $\|Y(x)\|>0$，可得

$$
m(G_1)\int\mathcal A\,d\nu
\le |c|^2 Q\,(dPC^2 b^a)^2
\le |I|b^{2r^3}.
$$

由于 $\mathcal A(y)\le m(G_1)$ 且误差只在截断发生处非零，

$$
\int\|V-F\|^2d\nu
\le b^{-2\gamma}m(G_1)\int\mathcal A\,d\nu
\le |I|b^{2r^3-6r^3 f}
\le |I|b^{-10r^2}.
$$

最后一步用 $f\ge1$ 和 $r\ge3$，后者由 $a+99r^2\le r^3$ 与 $r>0$ 得到。连同完整函数的平方积分等于 $|I|$、截断函数至多 $|I|$，即得到所需的截断对。 [Lean 源码 · 由峰值正规化共同上界的积分](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=141#L139) · [Lean 源码 · 积分平方误差并比较幂指数](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=157#L151)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FBesselCut.lean&view=source&end=157#L72)
