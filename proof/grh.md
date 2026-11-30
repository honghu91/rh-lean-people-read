# 广义黎曼猜想的证明笔记

## 序言

本文按数学论证的顺序整理 Lean 4 项目 `grh-compact` 中的 `New.grh` 及其推论。该精简版由 Claude 根据 Levent Alpöge 的 Lean 证明改写，沿用原证明的方法。各节给出所用引理和推导过程，算术几何与解析部分的底层构造可沿相应的引理链接查阅。文中链接对应 Lean 源码版本 `72fead102f663d5c7a407964a13dc0cf9d977207`。

### 关于作者

本笔记的整理者 Bin.Wang 毕业于数学与应用数学专业，曾获 CMC 竞赛二等奖。

整理这份笔记，希望能为数学发展尽一份绵薄之力。笔记中的证明尚未经人工审核，仅供参考。

## 定理与证明思路

**定理（右半平面无零点）。** 设 $q\ge1$，$\chi$ 为模 $q$ 的狄利克雷特征标。若 $\operatorname{Re}s>\tfrac12$，则 $L(s,\chi)\ne0$。对主特征标须排除极点 $s=1$。 [命题定义](/proof/notes?file=src%2FStatements.lean#l6-dirichletlnonvanishingrightofhalf) · [右半平面无零点定理的证明](#%E8%AF%81%E6%98%8E%E5%8F%B3%E5%8D%8A%E5%B9%B3%E9%9D%A2%E6%97%A0%E9%9B%B6%E7%82%B9)

**推论。** 狄利克雷 $L$ 函数在临界带 $0<\operatorname{Re}s<1$ 中的零点都在 $\operatorname{Re}s=\tfrac12$ 上。黎曼 $\zeta$ 函数的非平凡零点也都在这条直线上。 [五个入口定理的陈述和证明](/proof/notes?file=src%2FMain.lean#l4-riemannhypothesis "从这组定义或引理的第一条中文小节开始")

证明从平滑的素数计数余项 $R_{d,M}(x)$ 出发。算术几何的主不等式和一个长窗口引理共同给出余项上界。二次扭转与 Landau 引理把该上界转为无零点结论。两部分通过指数 $8\varepsilon-\tfrac12=\beta-1$ 衔接。

## 加权素数计数余项

设 $M\ge1$，$d$ 为满足 $d\equiv7\pmod 8$ 且 $(d,M)=1$ 的素数。记 $\varphi$ 为 Euler 函数，$\Lambda$ 为 von Mangoldt 函数，$\chi_d(n)=(n/d)$ 为 Legendre 符号。对模 $M$ 的特征标 $\xi$，记 $\xi_d=\xi\chi_d$ 为模 $Md$ 的二次扭转。它是非主特征标，因为中国剩余定理允许同时取 $n\equiv1\pmod M$ 和 $\chi_d(n)=-1$。 [二次扭转的取值公式](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l20-quadtwist_apply) · [二次扭转非主性的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l26-quadtwist_ne_one)

记 $\widetilde L(s,\xi)$ 为普通 $L$ 函数在非主特征标情形下的取值，以及 $(s-1)L(s,\xi)$ 在主特征标情形下的整函数延拓。这个定义消去主特征标的简单极点，且 $\widetilde L$ 在 $\operatorname{Re}s\ge1$ 上非零。令

$$
G_{d,M}(s)=\frac{1}{\varphi(M)}
\left(\sum_{\xi\bmod M}
\left[\frac{\widetilde L'(s,\xi_d)}{\widetilde L(s,\xi_d)}
      -\frac{\widetilde L'(s,\xi)}{\widetilde L(s,\xi)}\right]-1\right),
\qquad \kappa_{d,M}=\operatorname{Re}G_{d,M}(1).
$$

[整化 $L$ 函数的定义](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l31-entirel) · [实部至少为 1 时的非零性证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l55-entirel_ne_zero) · [对数导数平均 $G_{d,M}$ 的定义](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l33-logderivmean)

**定义。** 令 $\lambda_{d,M}(n)=\mathbf 1_{n\equiv1\ (M)}\Lambda(n)(1-\chi_d(n))$。对 $x>0$，定义

$$
R_{d,M}(x)=\sum_{n\le x}\lambda_{d,M}(n)
\left(\frac1n-\frac1x\right)
-\frac{\log x}{\varphi(M)}-\kappa_{d,M}.
$$

只有素数幂有非零的 $\Lambda$ 权重。核 $1/n-1/x$ 在截断点 $n=x$ 处为零。对任意整数 $A\ge z>0$，写 $u_+=\max(u,0)$，则

$$
R_{d,M}(z)+\frac{\log z}{\varphi(M)}+\kappa_{d,M}
=\frac1A\sum_{n=1}^{A}\lambda_{d,M}(n)(A/n-A/z)_+ .
$$

这是因为 $n\le z$ 时两边的求和项相同，而 $n>z$ 时正部为零。 [素数计数余项的定义](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l38-primeerror) · [余项的有限求和公式及证明](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l60-primeerror_eq_sum)

## 积分变换与零点重数

**引理（余项的积分变换）。** 设 $M\ge1$，$d$ 为与 $M$ 互素且满足 $d\equiv7\pmod 8$ 的素数。记 $E(v)=R_{d,M}(e^v)$，并在 $\operatorname{Re}s>2$ 定义

$$
\Phi_{d,M}(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv .
$$

它有亚纯延拓，在 $\operatorname{Re}s\ge1$ 解析。若 $\operatorname{Re}\rho>0$ 且 $\rho\ne1$，记 $m_\xi(\rho)$ 为 $\widetilde L(s,\xi)$ 在 $\rho$ 的零点重数，非零点处取 $0$。则

$$
\operatorname{Res}_{s=\rho}\Phi_{d,M}(s)
=\frac{\sum_{\xi\bmod M}\bigl(m_\xi(\rho)-m_{\xi_d}(\rho)\bigr)}
{\varphi(M)\rho(1-\rho)} .
$$

**证明。** 用特征标的正交关系展开 $\mathbf 1_{n\equiv1\ (M)}$。每个 $\xi$ 配对的 Dirichlet 级数系数是 $\Lambda(n)(\xi(n)-\xi_d(n))$。由 von Mangoldt 恒等式，其和是 $-L'/L(s,\xi)+L'/L(s,\xi_d)$。扭转 $\xi_d$ 非主，因此整化主特征标只在 $\xi$ 一侧贡献额外项 $1/(\varphi(M)(s-1))$。连同 $G_{d,M}$ 定义里的常数项，对 $\operatorname{Re}s>2$ 有

$$
\sum_{n\ge1}\frac{\lambda_{d,M}(n)}{n^s}
=G_{d,M}(s)+\frac{s}{\varphi(M)(s-1)}.
$$

[Lean 源码 · 特征标正交与加权级数](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=102#L99) · [对数导数与整化公式的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l58-lserieshassum_mul_vonmangoldt)

在变换中逐项对 $v\ge\log n$ 积分。平滑核给出的积分是

$$
\int_{\log n}^{\infty}\left(\frac1n-e^{-v}\right)e^{(1-s)v}\,dv
=n^{-s}\left(\frac1{s-1}-\frac1s\right)=\frac{n^{-s}}{s(s-1)}.
$$

绝对收敛由 $\lambda_{d,M}(n)\le2n$ 与 $\operatorname{Re}s>2$ 保证。再减去 $\log x/\varphi(M)$ 和常数的变换，分别是 $1/(\varphi(M)(s-1)^2)$ 和 $\kappa_{d,M}/(s-1)$，就有

$$
\Phi_{d,M}(s)=\frac{G_{d,M}(s)/s-\kappa_{d,M}}{s-1}.
$$

[Lean 源码 · 变换的求和与积分](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=111#L90) · [指数矩公式的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l47-laplace_pow)

$G_{d,M}$ 在 $\operatorname{Re}s\ge1$ 的每点附近解析。实数 $s>2$ 上变换为实数，故 $G_{d,M}$ 在此为实数。其虚部限制到实轴是实解析函数，因而在整个实区间 $[1,\infty)$ 为零。因此 $G_{d,M}(1)=\kappa_{d,M}$，$\Phi_{d,M}$ 在 $1$ 的奇点可去。 [Lean 源码 · 实轴解析延拓与可去性](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=83#L72)

若 $F(s)=(s-\rho)^m g(s)$ 且 $g(\rho)\ne0$，则 $F'/F=m/(s-\rho)+g'/g$。所以 $G_{d,M}$ 中每个对数导数至多有简单极点，留数是相应零点的重数。乘上 $1/(\rho(\rho-1))$ 后，将重数差和分母同时换号，即得引理中的公式。 [Lean 源码 · `isPolar_primeError`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=111#L66) · [对数导数的留数公式及证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l64-tendsto_sub_mul_logderiv_entirel)

以下用到的解析条件在 Lean 中记为 `IsPolar`。它要求 $E$ 可测、$|E(v)|\le C e^v$，积分变换有亚纯延拓 $\Phi$，且 $\operatorname{Re}\rho>0$ 时至多有一阶极点。它还要求 $(s-1)\Phi(s)$ 在 $\operatorname{Re}s\ge1$ 的每一点解析。这个乘积在 $s=1$ 的值为零，因此 $\Phi$ 在 $1$ 的奇点可去，在上述闭半平面的每一点都有全纯代表。对上面的 $E$，有限截断和关于 $v$ 可测，且 $\lambda_{d,M}(n)\le2n$ 给出 $|S_0(e^v)|,|S_1(e^v)|\le2e^v$，其中 $S_r(x)=x^{-r}\sum_{1\le n\le x}\lambda_{d,M}(n)n^{r-1}$。对 $v\ge0$，另外两项由 $v/\varphi(M)\le e^v$ 与 $|\kappa_{d,M}|\le|\kappa_{d,M}|e^v$ 控制，故可取 $C=|\kappa_{d,M}|+5$。解析条件和留数由刚才的公式给出，$1$ 处留数为零。 [极性条件的定义](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l34-ispolar) · [Lean 源码 · 可测性和增长常数](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=89#L72) · [分量的增长界](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l45-abs_lambdasum_exp_le)

## 长窗口内的第二尺度

[Lean 源码 · IsPolar.eventually_moment_le](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=67#L41) · [Lean 源码 · IsPolar.exists_window_sub_mul_le](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=99#L73)

先给出适用于两种误差的解析引理。在这里 $E'$ 表示另一个函数。

**矩估计。** 若 $E$ 满足前节的解析条件，则对所有充分接近 $3$ 的 $R>3$，存在一个只依赖 $E,R$ 的阈值。对大于这一阈值的 $t$，下式对所有整数 $k\ge0$ 成立，且各积分绝对收敛。

$$
|E(v)|\le t e^v\quad(v\ge0),\qquad
\left|\int_0^\infty v^k e^{-3v}E(v)\,dv\right|\le\frac{k!\,t}{R^k}.
$$

**证明。** 在 $\operatorname{Re}s>2$ 的每个紧邻域，各阶被积导数由 $Cv^k e^{-cv}$ 控制，其中 $c>0$ 可取为邻域内 $\operatorname{Re}s-2$ 的下界。因此可逐次在积分号下求导。取 $s=4$，带权矩为 $(-1)^k\Phi^{(k)}(4)$。中心为 $4$、半径为 $3$ 的闭圆盘落在变换的解析区域内。用紧性将圆盘稍微扩大，再取半径 $R$ 严格位于扩大后的圆盘内。泰勒级数在该半径绝对收敛。取 $t$ 同时界住增长常数与 $\sum_k|\Phi^{(k)}(4)|R^k/k!$，便得上界。 [Lean 源码 · 扩大圆盘与积分求导](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=60#L41) · [Lean 源码 · 由泰勒系数得到统一矩界](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=67#L61)

**长窗口引理。** 设 $E,E'$ 都满足前节的解析条件。对充分大的 $t$ 和每个 $0\le c\le e^t$，存在 $u\in[t,t^2]$，使 $E(u)-cE'(u)\le e^{-t}$。

**证明。** 取共用的 $3<R<4$，令 $k=\lceil t^2/9\rceil$。若结论不成立，则 $E(v)-cE'(v)-e^{-t}$ 在 $[t,t^2]$ 上为正。定义

$$
F(v)=e^{7t-Rv}+e^{2t-t^2-v}
+e^{-3v}\bigl(E(v)-cE'(v)-e^{-t}\bigr).
$$

在窗口外，最后一项的负部至多为 $(t+tc+1)e^{-2v}\le e^{2t-2v}$，其中 $c\le e^t$，且 $t+te^t+1\le e^{2t}$ 对充分大的 $t$ 成立。当 $0<v<t$ 时，$7t-Rv\ge2t-2v$。当 $v>t^2$ 时，$2t-t^2-v\ge2t-2v$。在窗口内三项均非负，故 $\int_0^\infty v^k F(v)\,dv\ge0$。各项可积分别来自指数衰减和矩估计。 [Lean 源码 · 构造非负函数并处理窗口外](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=99#L80)

另一方面，由 $\int_0^\infty v^k e^{-av}\,dv=k!/a^{k+1}$ 与矩估计，积分有上界

$$
k!\left(\frac{e^{7t}}{R^{k+1}}+e^{2t-t^2}
+\frac{t+tc}{R^k}-\frac{e^{-t}}{3^{k+1}}\right).
$$

将括号内前三项除以 $e^{-t}/3^{k+1}$。第一项的比为 $e^{8t}(3/R)^{k+1}$，第三项的比至多为 $3e^{3t}(3/R)^k$，两者因 $R>3$、$k\sim t^2/9$ 而趋于零。第二项的比是 $e^{3t-t^2}3^{k+1}$，也因 $(\log3)/9<1$ 而趋于零。三个界都独立于 $c$，故对所有充分大的 $t$，积分为负，矛盾。 [Lean 源码 · 积分化为三项与同一个负项比较](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=96#L89)

## 算术几何的主不等式

### 参数与余项恒等式

这一部分固定 $18480\mid M$、$M>0$，以及素数 $d\equiv M/2-1\pmod M$。取 $0<\varepsilon<1/100$。对充分大的 $x$，可构造一组满足尺度及整性条件的数据 $D$。其中 $x$ 为主尺度，$x_1$ 为第二尺度，$m$ 为逐次提升的次数，$A>0$ 为整数截断点。记 $T$ 为顶位数，$W$ 为厚位数，$f$ 为相关数域的无穷位数。构造给出

$$
\log x_1=x^{\varepsilon/6}\ge(10^6\log x)^2,\qquad
\log b=x^\varepsilon,\qquad
W\ge\frac{T}{\log b},\qquad
m\ge\sqrt{x},\qquad f=T\varphi(M).
$$

这是初始数据的选取。对任意可用数据，定义中涉及第二尺度的条件为

$$
10^6\log x\le\log x_1,\qquad
10^6\log x_1\le\log b,\qquad
6\log\log x_1\le\log\log b.
$$

下面的余项恒等式和主不等式对任意可用数据成立。 [可用数据的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

数据的存在性用素数窗口引理找出多于虚二次域 $K=\mathbb Q(\sqrt{-d})$ 类数的分裂素数。对每个素数记录一对乘积为主理想的素理想，再按第一因子的理想类用抽屉原理，从不同对里取出乘积仍为主理想的两个因子。厚位集合则用 Behrend 型构造选出，使基数足够大并满足所需的位点排除关系。 [数学证明 · 在长窗口中选择辅助素数](/proof/notes?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean#l69-exists_prime_modeq_one_log_mem) · [固定参数的定义](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l23-parameters) · [数学证明 · 主不等式所需数据的构造](/proof/notes?file=src%2FNew%2FData%2FDataExist.lean#l49-exists_data) · [Lean 源码 · 数据存在性](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=108#L47) · [无穷位计数](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l168-parameterscard_infiniteplace_e "从这组定义或引理的第一条中文小节开始")

**余项恒等式。** 对任意可用数据，缩写 $R_M=R_{d,M}$ 和 $R_1=R_{d,1}$。记 $A_\tau=\operatorname{Ask}(A,\tau)$ 为顶位 $\tau$ 的局部素数和，$A_{\rm main}$ 为各顶位共用的主项，$r=\sum_{\tau\ {\rm 顶位}}(A_\tau-A_{\rm main})$。则

$$
r=A\left[W\bigl(R_M(x)-R_M(x_1)\bigr)+T R_1(x_1)\right].
$$

**证明。** 把无穷位群的元素降到模 $M$ 的单位类。顶位全在类 $1$ 中，厚位全在类 $-1$ 中。固定 $n$ 并令 $\eta_n=\operatorname{placeOfInt}(-n)$。若 $n$ 与 $N_1$ 互素，乘以 $\eta_n$ 把顶位集合双射到类 $-n$ 的全体位点，所以恰在 $n\equiv1\pmod M$ 时遇到全部 $W$ 个厚位，其余情形遇到零个。若 $n$ 与 $N_1$ 不互素，$\eta_n$ 按定义为单位位点，故没有顶位被送到类 $-1$。又因 $N_1/M$ 只含已整除 $M$ 的素因子 $2,3$，此时 $n$ 也不可能余 $1$ 模 $M$。 [顶位的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l127-datatops) · [厚位的同余类](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l34-dataplaceclass_of_thick) · [整数对应位点的降模性质及证明](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l217-parametersplaceclass_placeofint_eq_neg_one)

令 $K_z(n)=(A/n-A/z)_+$。名义权在厚位取 $A/x$，在其余无穷位取 $A/x_1$，所以 $A_\tau$ 的第 $n$ 项是 $\lambda_{d,1}(n)K_x(n)$ 或 $\lambda_{d,1}(n)K_{x_1}(n)$，取决于 $\eta_n\tau$ 是否为厚位。对顶位求和并用上面的计数，得到

$$
\sum_{\tau\ {\rm 顶位}} A_\tau
=T\sum_{n=1}^A\lambda_{d,1}(n)K_{x_1}(n)
+W\sum_{n=1}^A\lambda_{d,M}(n)\bigl(K_x(n)-K_{x_1}(n)\bigr).
$$

尺度条件给出 $0<x\le x_1\le b\le A$，所以可在 $x,x_1$ 两处使用余项的有限和公式。模 $M$ 的常数在差中相消，得到

$$
\sum_\tau A_\tau
=A\left[W(R_M(x)-R_M(x_1))+T R_1(x_1)
+W\frac{\log x-\log x_1}{\varphi(M)}
+T(\log x_1+\kappa_{d,1})\right].
$$

[名义权的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l134-datanominalweight) · [局部素数和的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l138-dataprimesum) · [余项的有限求和公式及证明](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l60-primeerror_eq_sum)

令 $\overline{\log w}$ 为名义权在全部 $f$ 个无穷位上的平均对数。按 $W$ 个厚位和 $f-W$ 个其余位点求平均，有

$$
\overline{\log w}=\log A-\log x_1-\frac Wf(\log x-\log x_1).
$$

将此式代入 $A_{\rm main}=A(\log A-1-\ell_d-\overline{\log w})$，其中 $\ell_d=\mathrm{chowlaSelbergConst}(d)$。再用 $f=T\varphi(M)$ 和 $\kappa_{d,1}=-1-\ell_d$，得

$$
T A_{\rm main}
=A\left[W\frac{\log x-\log x_1}{\varphi(M)}
+T(\log x_1+\kappa_{d,1})\right].
$$

从 $\sum_{\tau\ {\rm 顶位}} A_\tau$ 中减去此式，便得到余项恒等式。 [共同主项的定义](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l36-datamainask) · [无穷位计数及证明](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l168-parameterscard_infiniteplace_e) · [模 1 常数的计算](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l52-re_logderivmean_one) · [Lean 源码 · `Data.remainder_eq`](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=112#L86)

### 短向量的构造

[Lean 源码 · Data.short_forms](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=168#L138)

固定前述数据 $D$。记 $\mathcal C$ 为定号酉群上的代数形式空间（列空间），$d_{\mathcal C}=\dim_{\mathbb C}\mathcal C$，$\mathcal R$ 为不定号酉群上的目标尖点形式空间（行空间），$D_0=\dim_{\mathbb C}\mathcal R>0$。对扭转 $\vartheta$，$\Theta_\vartheta$ 是在行空间上取的 $m$ 次 theta 提升的复合，$\Theta_1$ 表示平凡扭转。记 $\mathscr U$ 为单个方向的代价，$k=D.k$ 为源秩，令

$$
H=mk\mathscr U,\qquad
\mathcal B=fA(\log b)^3,\qquad
\ell=(\log b)\mathcal B,\qquad h=H-mr+\ell .
$$

[Lean 源码 · 行列空间与提升](/?file=src%2FNew%2FMain.lean&view=source&end=39#L27) · [提升链 $\Theta$ 的定义](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l27-data%CE%B8) · [主高度](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l32-datamainheight) · [预算与方向代价](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l143-databudget "从这组定义或引理的第一条中文小节开始")

**短形式引理。** 存在同一个正有理数 $q_*$，使缩放后的投影 Poincaré 映射 $B_s$ 同时满足两条结论。分歧列空间有一个处处整的张成集 $S$，且对每个 $\phi\in S$、平移 $s$ 和复自同构 $\sigma$，都有 $\|\Theta_1 B_s\phi\|_\sigma^2\le e^h$。若行向量来自有限平移集 $J$ 下的整分歧列，恢复其扭转后整性所需的对数指数至多为 $|J|d_{\mathcal C}\mathcal B$。这里 $\|\cdot\|_\sigma^2$ 是对形式的取值施加 $\sigma$ 后计算的平方范数。 [Lean 源码 · `Data.short_forms`](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=145#L123)

#### 分歧列的整短生成元

整短列的张成和分歧算子的维数界都有各自的推导。 [整短列的证明](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l105-span_isshort_eq_top) · [短形式的辅助引理](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean)

先在整个列空间选取处处整且复范数可控的生成元。各双陪集的稳定子平凡，所以可分别构造支撑在单个双陪集上的形式。对代表元 $g$，用短基引理取 $Y_g\in \mathrm{GL}_k(E)$，其列属于 $g$ 对应的格，且各嵌入下矩阵元一致有界。把根单位上的 Weyl 求值向量通过这个基和权表示送入格，再延拓为只支撑在该双陪集上的形式。求值向量张成权表示空间，$Y_g$ 可逆，因此这些形式张成 $\mathcal C$。格条件给出有限位点的整性，矩阵元、行列式与权的次数给出所有复自同构下的范数界。 [格中短基的构造](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l101-spaceexists_short_basis_stdspace) · [双陪集上构造短形式的证明](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l105-span_isshort_eq_top)

令 $z_w$ 是层素数上指定的中心平移，分歧列空间 $\mathcal C_{\rm ram}$ 是 $\prod_{w\mid\pi}(1-z_w)$ 的像。$z_w$ 保持局部整性和各点范数的统一上界。若平方范数原先至多为 $U$，每施加一个 $1-z_w$，由三角不等式可将上界改为 $4U$。在整个列空间先用阈值 $e^{\mathcal B}/4^f$ 选取生成元，经过这 $f$ 个算子后便得到张成 $\mathcal C_{\rm ram}$ 的整短向量集 $S$，其各共轭取值的 Weyl 平方范数至多 $e^{\mathcal B}$。源码用数据的尺度条件核对初始阈值足以应用短基估计。 [短性和相减估计](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l91-isshort "从这组定义或引理的第一条中文小节开始") · [分歧列的定义](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l202-dataramifiedcolumns) · [整短向量张成分歧列空间的证明](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l251-dataspan_short_ramifiedcolumns)

#### 行高与层素数的选取

[Lean 源码 · Data.heightPerRow_le](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=70#L48)

目标 $\lambda$ 先由名义权和根判别式确定。尺度估计给出 $100\log b\le\lambda\le2^s$，因此可选到层素数 $N\equiv1\bmod M_\omega^2$，使 $\log N\in[\lambda,\lambda+\sqrt{\log b}]$。 [数学证明 · 为什么目标落在可选区间](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l137-datalogleveltarget_mem_icc) · [数学证明 · 在短窗口中选取 $N$](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l145-datan)

记 $J_A=\log(A!)-A\log(\Omega/g)$ 为截断阶数 $A$ 的 jet 大小，$g=D.gProd$，$\Omega$ 为源码的周期常数，$\Delta$ 为 $E$ 的根判别式。写 $\bar w=f^{-1}\sum_\tau\log w(\tau)$ 为名义权的平均对数，$G_0=\log(g\Delta/(2\pi))$。由 $\log(\Omega/g)=\mathrm{chowlaSelbergConst}(d)-G_0$ 和 $A_{\rm main}$ 的定义，Stirling 界给出

$$
\begin{aligned}
J_A-A_{\rm main}
&=\log(A!)-A\log A+A+A(\bar w+G_0)\\
&\le A(\bar w+G_0)+1+\tfrac12\log A .
\end{aligned}
$$

[jet 大小](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l147-datajetsize) · [周期常数](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l87-parametersbigomega) · [主项与余项的定义](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l36-datamainask "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 主项与 Stirling 界](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=58#L34)

行高 $h_0$ 是 $m$ 次的 jet 大小减去实际素数和，再减顶位上的层贡献 $TA\log N$。利用余项 $r$ 的定义，恰可写成

$$
h_0=H-mr+T\bigl[m(J_A-A_{\rm main})-A\log N\bigr].
$$

层素数 $N$ 选在使 $\log N\ge m(\bar w+G_0)-G_0-\tfrac{15}{2}\log b$ 的窗口内。因此上式里的 $mA(\bar w+G_0)$ 消去，括号至多为 $m(1+\tfrac12\log A)+A(G_0+\tfrac{15}{2}\log b)$。乘上 $T$ 后由尺度条件控制在 $\mathcal B$ 内，故 $h_0\le H-mr+\mathcal B$。 [行高的定义](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l20-dataheightperrow) · [层素数的窗口界及证明](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l157-datalog_n_mem_window) · [Lean 源码 · 行高估计与相消](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=70#L59)

#### 有理缩放与复范数界

列侧的复范数估计从逐行阶乘出发，逐个计入类和、datum 系数与末端限制。有限端的局部要求通过素数幂展开进入同一条高度公式。 [复范数的推导](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l201-dataweylnormsq_bmu_le) · [将全局素数和按素数幂分组](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask)

对素数 $p$，记 $g_p$ 为源码的局部增益，在 $p<x_1$ 且 $p$ 不分裂时取

$$
g_p=m\left(\sum_{\tau\in\mathrm{tops}}\operatorname{ask}_p(A,\tau)+kF_p\right),
$$

其余取零。$F_p$ 是按名义权逐无穷位相加的强制整除贡献。记 $a_p=\mathrm{allowedLoss}(p)$ 为允许损失。它只在上述不分裂素数和层素数 $N$ 处可能非零，满足 $\sum_p a_p\log p\le\mathcal B$。这条预算把普通素数按 $1/p$ 求和，把 $p\equiv\pm1\pmod m$ 的较大损失按 $p=mc\pm1$ 改写为调和和，再用 $(\log x_1)^6\le\log b$ 和层素数的大小控制总量。 [局部增益与损失](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l19-datalocalask "从这组定义或引理的第一条中文小节开始") · [允许损失的求和界及证明](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l88-datasum_allowedloss_mul_log_le)

取 $\beta_p=\lceil g_p-a_p\rceil$，并令 $q_*=\prod_p p^{-\beta_p}$。这是一项有限的正有理数乘积。于是 $v_p(q_*)=-\beta_p$，同时由 $-\beta_p=\lfloor a_p-g_p\rfloor$ 得

$$
2\log q_*+2\sum_p g_p\log p
\le 2\sum_p a_p\log p\le 2\mathcal B .
$$

[同时控制实对数和局部赋值的证明](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l21-exists_rat_log_eq_and_padic_norm_eq) · [Lean 源码 · 缩放的取法](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=153#L142)

令 $\mathcal P$ 为 Poincaré 映射，$c_N$ 为 seesaw 恒等式中与扭转无关的非零标量，$e_0$ 为到行空间的投影，$\mathcal G$ 为有限层群。对 $s\in\mathcal G$ 定义 $P_s\phi=|\mathcal G|e_0s\,\mathcal P(c_N\phi)$，再取 $B_s=q_*P_s$。seesaw 恒等式把投影前的提升 $\iota_\vartheta\mathcal P(c_N\phi)$ 写成列侧提升链 $B^\Psi_\vartheta\phi$，其中 $\Psi$ 为该扭转的合适数据。这样，同一行向量的大小与整性都能从列侧估计。 [数学证明 · seesaw 恒等式的有限截断与递推](/proof/notes?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean#l135-dataseesaw) · [Lean 源码 · seesaw 恒等式](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=154#L128) · [投影 Poincaré 映射](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l120-dataprojectedpoincare)

对 $\phi\in S$，缩放后各共轭取值的平方范数至多为 $\exp(2\log q_*+\mathcal B)$，因为每个 $\sigma$ 固定 $q_*$。列侧提升大小的估计在对数中加上 $h_0+2\sum_p g_p\log p+\mathcal B$。再作平移、投影及类和范数估计，至多增加 $x^{99}$。合并得到

$$
\begin{aligned}
\log\|\Theta_1 B_s\phi\|_\sigma^2
&\le x^{99}+2\log q_*+h_0+2\sum_p g_p\log p+2\mathcal B\\
&\le H-mr+x^{99}+5\mathcal B\\
&\le H-mr+\ell=h
\end{aligned}
$$

对非零提升取上面的对数，零提升直接满足平方范数界。末步是 $x^{99}+5\mathcal B\le(\log b)\mathcal B$。这说明实范数估计里的局部增益被同一个 $q_*$ 抵消。 [列侧提升的复范数估计](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l201-dataweylnormsq_bmu_le) · [投影平移的范数估计](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l58-datanormsqat_goodprojtranslate_le) · [Lean 源码 · 合并各项](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=153#L146)

#### 局部整性与指数

逐素数的子模构造可从这里继续展开。惰性素数的标记 Hecke 算子在整除和指数两端的作用，以及层素数的 Fourier 估计，都有对应的步骤。 [逐素数构造](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l285-dataexists_indexdvd_bmu_divisible) · [标记素数的 jet 下界](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l168-datale_jetexponent) · [层素数的 Fourier 变换](/proof/notes?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean#l82-datachain₂_pairtranslates_eq_smul_chain)

固定素数 $p$、其上的嵌入 $j$，以及层范数与 $p$ 互素的扭转 $\vartheta$。局部整除引理给出整列模 $\mathcal C_{\mathrm{int},j}$ 的一个子模 $M_{p,j}$ 及整数 $u_{p,j}\le a_p d_{\mathcal C}$。任意有限族整列可用整系数矩阵重组到 $M_{p,j}$ 内，矩阵的行列式整除 $p^{u_{p,j}}$。对 $M_{p,j}$ 内的分歧列 $\phi$，该引理保证 $p^{-\beta_p}B^\Psi_\vartheta\phi$ 为整，所需的指数条件正是 $\beta_p<g_p-a_p+1$。 [指数整除的定义](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l20-indexdvd) · [逐素数的局部整除证明](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l285-dataexists_indexdvd_bmu_divisible)

在采用全标记集合 $\Lambda$ 的不分裂素数处，令 $Y_\Lambda$ 为相应标记算子的乘积，$j_p=\lceil 2mfA/p\rceil$。子模取 $Y_\Lambda^m\mathcal C_{\mathrm{int},j}+p^{j_p}\mathcal C_{\mathrm{int},j}$。两项在列侧分别保证至少 $g_p-2\,\mathrm{loss}(p)$ 和 $g_p-\mathrm{loss}(p)$ 的整除量，取和后仍达到所需的整数阈值，因为这里 $a_p=3\,\mathrm{loss}(p)$ 且 $\mathrm{loss}(p)\ge1$。在层素数 $N$，改用 Fourier 算子幂的原像控制整性和指数。其他素数可取整个局部整列模，此时无需付出子模指数。 [全标记集合的存在性证明](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l57-dataexists_ismarked) · [标记算子幂的指数控制](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l233-dataismarkedhastype_prod_markoperator_pow) · [两项的局部整除量](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l255-dataisgooddatumgaugele_bmu_of_ismarked "从这组定义或引理的第一条中文小节开始") · [Fourier 算子幂的指数控制](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l128-dataexists_indexdvd_fourierop_pow) · [各情形的组合](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l285-dataexists_indexdvd_bmu_divisible)

由于 $q_*/p^{-\beta_p}$ 在 $p$ 处是单位，上述整性对缩放 $q_*$ 仍成立。把重组拉回整分歧列，使用 seesaw 恒等式，再施加 $|\mathcal G|e_0s$。这个投影平移由整系数的右平移和给出，保持提升的整性。因此，对每个 $s$ 的像，都可用行列式整除 $p^{u_{p,j}}$ 的矩阵重组出整提升。 [投影平移保持整性的证明](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l47-datagoodprojtranslate_mem_integralforms) · [Lean 源码 · 将局部子模送入行空间](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=163#L154)

对有限平移集 $J$，把这些像相加时逐个合成重组矩阵，行列式的整除界相乘。因此任意取自这些像的有限行向量族，有整系数重组矩阵 $U_{p,j}$，把它们的提升变为整的，并且

$$
|j(\det U_{p,j})|_p\ge p^{-|J|u_{p,j}}\ge e^{-e_p},
\qquad e_p=|J|d_{\mathcal C}\,a_p\log p .
$$

对有限素数集求和，$\sum_p e_p\le |J|d_{\mathcal C}\mathcal B$。这正是短形式引理的指数结论 `Data.IndexLe`。 [重组矩阵的合成证明](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l46-indexdvdsup) · [合成重组与指数相乘](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l31-indexdvdtrans "从这组定义或引理的第一条中文小节开始") · [`Data.IndexLe`](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l130-dataindexle) · [Lean 源码 · 从整除到行列式下界](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=168#L154)

### 独立行向量的共体积上界

[Lean 源码 · Data.exists_family_covolumeSq_le](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=92#L78)

**引理。** 存在 $n$ 个独立行向量 $y_1,\dots,y_n$，其未扭转提升的平方共体积在每个 $\sigma$ 下至多为 $e^{nh}$，且 $n\ge(1-4/b^2)D_0$，整性指数上界 $\delta$ 满足 $\delta\le5D_0\log(1+b^2)\mathcal B$。 [Lean 源码 · `Data.exists_family_covolumeSq_le`](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=81#L75)

**证明。** 填充定理应用于从整个列空间出发、先取分歧像再作投影的映射。其像等于 $P_s(\mathcal C_{\rm ram})$。若已张成空间 $F$ 的余维比例为 $\theta=\dim(\mathcal R/F)/D_0$，则令 $\eta=b^{-2}$，可找到一个平移，使其像在 $\mathcal R/F$ 内有维数至少 $(\theta/2-\eta)d_{\mathcal C}$。这是对填充定理的原像维数界应用秩与零化度公式所得。 [填充定理及其维数界的证明](/proof/notes?file=src%2FNew%2FFilling%2FFillingTheorem.lean#l22-dataramifiedcolumns_fill_rows) · [`IsSpread`](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l90-isspread)

令 $P(F)=5D_0\log(1+\theta/\eta)$。在满足 $|J|d_{\mathcal C}+P(F)\le5D_0\log(1+\eta^{-1})$ 的有限平移集之中，取像之和 $F$ 极大的一个。空集满足预算。若 $\theta>4\eta$，加入上面的平移得到 $F'$，令 $\theta'$ 为新余维比例。利用 $\log u\le u-1$，

$$
\begin{aligned}
P(F')-P(F)
&\le -\frac{5D_0(\theta-\theta')}{\eta+\theta}\\
&\le -\frac{5(\theta/2-\eta)}{\eta+\theta}\,d_{\mathcal C}
\le -d_{\mathcal C}.
\end{aligned}
$$

所以加入一个平移的费用被势函数下降抵消，同时 $F'$ 严格大于 $F$，矛盾。故 $\theta\le4/b^2$，而平移费用至多为 $5D_0\log(1+b^2)$。 [少量平移的一般引理](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l97-exists_few_translates) · [Lean 源码 · 极大选择与势函数估计](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=111#L94) · [少量平移取得所需维数的证明](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l173-dataenough_forms)

由于 $S$ 张成分歧列空间，且 $q_*\ne0$，$\{B_s\phi:s\in J,\ \phi\in S\}$ 张成这个 $F$。从中选出一族基，$n=\dim F\ge(1-4/b^2)D_0$。短形式引理给出 $\delta\le|J|d_{\mathcal C}\mathcal B$ 和每个提升向量的平方范数界 $e^h$。将平移费用代入前一条，对 Gram 行列式用 Hadamard 不等式于后一条，分别得到所需的 $\delta$ 界与 $e^{nh}$。 [Lean 源码 · 从平移像中选独立族](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=92#L82) · [平方共体积的 Hadamard 界及证明](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l229-levelplaceslevelformcovolumesq_le)

### 体积比与共体积下界

**引理（整形式的共体积下界）。** 设 $y_1,\dots,y_n$ 是独立行向量，$n\ge(1-4/b^2)D_0$，整性指数至多为 $\delta$。假定未扭转提升的平方共体积在每个复自同构 $\sigma$ 下至多为 $e^V$。则

$$
D_0(H-3\ell)\le V+2\delta.
$$

[Lean 源码 · `Data.integral_forms_long`](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=71#L63)

#### 扭转的选择与高度

**证明。** 用 $\iota=(p,\jmath)$ 标记素数 $p$ 和 $\mathbb C$ 到 $\overline{\mathbb Q}_p$ 的域同构 $\jmath$。由扭转族存在引理，取定一个整体满足 `IsFitFamily` 的族 $(\vartheta_\iota)_\iota$。对每个 $\iota$，$\vartheta_\iota$ 的层范数与 $p$ 互素，所以前一节的局部指数界可用于这个扭转。 [选择扭转族的证明](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean#l24-exists_isfitfamily)

对固定的提升步 $j$，有一组由素数 $p$ 编号的局部预算 $(\eta_p)_p$，满足 $\sum_{p\in U}\eta_p\le B_0=\mathcal B/(mk)$，其中 $U$ 为任意有限素数集。对同一素数 $p$ 上的所有嵌入 $\jmath$，统一用 $\eta_p$ 控制良形式提升像及各秩一比较形式的分母。分歧 $L$ 值逆比的高度界也对同一个扭转族成立。 [`Data.IsFitFamily`](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l256-dataisfitfamily)

对一个复数族 $Y=(Y_\iota)_\iota$，高度上界 $\operatorname{HeightLe}(C,Y)$ 的含义是存在共同的辅助数 $a_0\ne0$、复端上界 $\alpha$ 和局部上界 $u_p$，使

$$
|\sigma(a_0)|\le e^\alpha,\qquad
|\jmath(a_0Y_\iota)|_p\le e^{u_p},\qquad
\alpha+\sum_{\substack{p<L\\p\ \mathrm{prime}}}u_p\le C
\quad(L\text{ 充分大}) .
$$

两个族相乘时，辅助数相乘、各对数上界相加，因此高度上界相加。令 $\mathfrak z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)$，它是提升链的平方体积。由提升链的单射性，$\mathfrak z(\vartheta)\ne0$。定义

$$
Q_\iota=\frac{\mathfrak z(\vartheta_\iota)}{\mathfrak z(1)}.
$$

以下分别估计 $Q$ 和 $Q^{-2}$ 的高度。 [高度的定义](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l21-heightle) · [高度上界相加的证明](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l47-heightlemul) · [平方体积的定义](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l30-data%F0%9D%94%B7) · [平方体积非零的证明](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l37-datavolume_iota_eq_prod_liftvolume)

#### 正向体积比的 Gram 行列式

在本节开头对行族的假设下，对任一合适扭转族，$Q$ 的高度上界为 $V+2\delta+D_0b$。

令 $k_0=D_0-n$。粗行引理给出一组张成形式和非零修正因子 $c_{\rm row}(\vartheta)$。在 $\iota$ 所在素数与扭转层范数互素时，乘以 $\gamma_\iota=c_{\rm row}(\vartheta_\iota)/c_{\rm row}(1)$ 可使这些形式的扭转提升为整。取到行空间的良形式投影，整性保留，且未扭转提升的平方范数在各 $\sigma$ 下至多为 $e^\omega$，其中 $\omega=x^{99}+x_1^2b^2$。前一项来自投影，后一项来自粗行引理本身。由于投影满射到行空间，投影后的形式张成行空间。由补基引理从中补足 $k_0$ 个向量 $z_a$，使 $\mathbf x=(y_1,\dots,y_n,z_1,\dots,z_{k_0})$ 成为行空间的一组基。 [粗行如何构造](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l191-datacrude_rows) · [投影为何保持整性](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l47-datagoodprojtranslate_mem_integralforms) · [投影带来的范数界](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l58-datanormsqat_goodprojtranslate_le) · [从张成集补成基的证明](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l115-exists_extend_basis_of_span_eq_top)

记 $G_\vartheta$ 为提升族 $\Theta_\vartheta\mathbf x$ 的 Gram 矩阵。在行空间给定的内积下，$\det G_\vartheta$ 等于 $\mathfrak z(\vartheta)$ 乘以 $\mathbf x$ 本身的 Gram 行列式。后者非零，故 $\det G_1\ne0$，且 $Q_\iota=\det G_{\vartheta_\iota}/\det G_1$。对每个 $\sigma$，补足部分的平方共体积由 Hadamard 不等式控制在 $e^{k_0\omega}$ 以内。再用 Fischer 不等式合并它与原行族的 Gram 块，得到 $\Theta_1\mathbf x$ 在 $\sigma$ 下的平方共体积至多为 $e^{V+k_0\omega}$。共轭 Gram 行列式引理将 $|\sigma(\det G_1)|$ 界为两组平方共体积的几何平均，两组分别对应 $\mathrm{conj}\circ\sigma\circ\mathrm{conj}$ 和 $\sigma$，所以同一个 $e^{V+k_0\omega}$ 也是 $|\sigma(\det G_1)|$ 的上界。 [整组 Gram 行列式与换基](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l129-one_determinant) · [添加向量后的共体积界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l237-levelplaceslevelformcovolumesq_elim_le) · [共轭 Gram 行列式界的证明](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l219-levelplaceslevelformnorm_map_det_gram_le)

固定 $\iota=(p,\jmath)$ 和扭转 $\vartheta_\iota$。指数界给出一组按素数编号的 $e_p$，其在任意有限素数集上的和至多为 $\delta$。因两处嵌入 $\jmath$ 和 $\jmath\circ\mathrm{conj}$ 位于同一个素数 $p$，且 $p$ 与该扭转的层范数互素，在两处都可重组 $y$，使扭转提升整且重组行列式的局部绝对值至少为 $e^{-e_p}$。再给两个重组矩阵各添一个对角块 $\gamma_\iota I_{k_0}$，得到 $M_+$ 与 $M_-$。它们对整组基重组后，提升分别在 $\jmath$ 与 $\jmath\circ\mathrm{conj}$ 处为整。 [局部指数的定义](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l130-dataindexle)

末层在两颗辅助素数的选定位点约化为单位阵，因此包含于选定的主同余层。末层酉空间的秩至多为第 $m$ 步的列侧秩 $n_m$，满足无稳定子引理的 $2n_m$ 上界。因此该层的双陪集稳定子都平凡，局部配对引理适用时可取清分母的整数为 $1$。把 $M_-$ 重组的族放在内积的共轭线性一侧，把 $M_+$ 重组的族放在另一侧，得到混合 Gram 矩阵 $\overline{M_-}\,G_{\vartheta_\iota} M_+^{\mathsf T}$。其各项在 $\jmath$ 处为整，所以行列式的局部绝对值至多为 $1$。 [无稳定子引理的证明](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l67-dataclassaut_eq_bot_of_le_chosenlevel) · [局部整性配对的证明](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l192-levelplaceslevelformnorm_inner_le_one)

用行列式的乘法性得

$$
|\jmath(\det G_{\vartheta_\iota})|_p\,
|(\jmath\circ\mathrm{conj})(\det M_-)|_p\,
|\jmath(\det M_+)|_p\le1 .
$$

两个重组行列式的乘积至少为 $e^{-2e_p}|\jmath(|\gamma_\iota|^2)|_p^{k_0}$。这里 $\overline{\gamma_\iota}\gamma_\iota=|\gamma_\iota|^2$，正是分别取两个嵌入的用处。于是

$$
\bigl|\jmath\bigl(\det G_1\cdot Q_\iota\,(|\gamma_\iota|^2)^{k_0}\bigr)\bigr|_p
\le e^{2e_p}.
$$

以 $\det G_1$ 为共同的辅助数，结合复端估计和任意有限素数集上的 $\sum_p e_p\le\delta$，得到 $Q_\iota(|\gamma_\iota|^2)^{k_0}$ 的高度上界 $V+k_0\omega+2\delta$。 [混合 Gram 行列式怎样给出高度界](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l129-one_determinant)

粗行引理还给出 $|\gamma_\iota|^{-2}$ 的高度上界 $g_{\rm row}=4m^2t_D x^{999}$，其中 $t_D=D.t$。乘回 $(|\gamma_\iota|^{-2})^{k_0}$，得到 $Q$ 的高度上界 $V+2\delta+k_0(\omega+g_{\rm row})$。数据的尺度条件给出 $\omega+g_{\rm row}\le b^3/4$，而 $k_0\le 4D_0/b^2$，故补基的总贡献至多为 $D_0 b$，即

$$
\operatorname{HeightLe}\bigl(V+2\delta+D_0b,\ Q\bigr).
$$

[粗行修正因子的高度定义](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l17-datacostssquares) · [数据的对数尺度比较](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l121-datale_of_haslogbound) · [Lean 源码 · `Data.heightLe_volume_rows`](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=58#L39)

#### 单次提升的逆体积比

有限位点的行列式界使用 Auerbach 基。复端则先估计压缩 Gram 算子的每个特征值，再相乘。 [单步提升的局部界与复端界](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean)

固定一步 $j$，记 $U_\nu$ 为扭转 $\nu$ 下这一步在良形式空间上的提升，$\lambda_j(\nu)=\det(U_\nu^*U_\nu)$，并令 $\nu_\iota=\vartheta_\iota^j$。比较形式引理给出从表空间到提升目标中的映射 $\Xi_\nu$、与 $\nu$ 无关的满射 $A_j$，以及非零标量 $\gamma_\nu$，满足

$$
U_\nu^*\Xi_\nu=\gamma_\nu A_j,\qquad
|\gamma_\nu/\gamma_1|^2=\frac{\Gamma_j(\nu)}{\Gamma_j(1)} ,
$$

其中 $\Gamma_j$ 是这一步的 Hecke 值乘积。令 $L_\nu=\operatorname{im}U_\nu$，以 $a_j$ 表示源码的归一化因子 `smallHookNumber`，记 $d_\nu=\det(a_j\operatorname{pr}_{L_\nu}\Xi_\nu\Xi_\nu^*|_{L_\nu})$。把 $U_\nu$ 看作到 $L_\nu$ 的同构，在其两侧取伴随并取行列式，有

$$
\lambda_j(\nu)d_\nu
=a_j^{D_0}|\gamma_\nu|^{2D_0}\det(A_jA_j^*).
$$

$A_j$ 满射，右端非零。将平凡扭转和 $\nu_\iota$ 的等式相除，给出

$$
\frac{\lambda_j(1)}{\lambda_j(\nu_\iota)}
=\frac{d_{\nu_\iota}}{d_1}
\left(\frac{\Gamma_j(\nu_\iota)}{\Gamma_j(1)}\right)^{-D_0}.
$$

[比较形式的构造与伴随恒等式](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l200-exists_comparison_forms) · [压缩 Gram 算子的行列式](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l35-datadet_compressedgramop) · [相除得到单步比例](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l103-dataheightle_liftvolume_ratio)

令 $r_{\rm rk}=D.r$ 为目标秩。比较形式的复端范数界逐个控制压缩算子的特征值，所以 $|\sigma(d_1)|\le\exp(2D_0 r_{\rm rk}B_0)$。在有限位点，比较形式的整性与扭转的分母界给出 $|\jmath(d_{\nu_\iota})|_p\le\exp(D_0 r_{\rm rk}\eta_p)$。以 $d_1$ 为辅助数，再用任意有限素数集上的 $\sum_p\eta_p\le B_0$，得到 $d_{\nu_\iota}/d_1$ 的高度上界 $3D_0 r_{\rm rk}B_0$。 [有限位点的行列式界及证明](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l47-datanorm_det_compressedgramop_padic_le) · [复端的行列式界及证明](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l76-datanorm_det_compressedgramop_arch_le) · [合并两端为高度](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l103-dataheightle_liftvolume_ratio)

**方向代价从何而来。** 记 $S_0=\sum_\tau\operatorname{jetSize}(w_0(\tau))$，其中 $w_0$ 是初始阶的整数权。单个方向的代价为 $\mathscr U=S_0-2\sum_p F_p\log p$，因为名义权处的素数和等于局部整除贡献之和。对秩一的 $L$ 值逆比，平凡提升的平方范数给出高度项 $B_0-S_0$，一个辅助分歧比给出 $2x^{999}$，其余比较的复端与有限位点给出 $3B_0+2\sum_p F_p\log p$。其中 $3B_0$ 来自复端的 $2B_0$ 与分母预算 $B_0$。相加并用 $x^{999}\le B_0$，得到 $6B_0-\mathscr U$。 [单个方向的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l151-datadircost) · [全局素数和按局部贡献分解的证明](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask) · [平凡秩一提升的高度估计](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l83-dataheightle_norm_triviallift_sq) · [秩一逆比的高度估计](/proof/notes?file=src%2FNew%2FRows%2FHeckeValueHeight.lean#l154-dataheightle_inv_ratio)

Hecke 比的乘积有 $k/2$ 个上述秩一比，平方后贡献 $k(6B_0-\mathscr U)$。其余 $5m$ 个分歧因子各有高度上界 $x^{999}$，平方后总上界为 $10m x^{999}$。将该高度乘以 $D_0$，再加上行列式比的高度，便得到单步逆体积比的高度上界

$$
\begin{aligned}
C_j&=D_0\!\left[3r_{\rm rk}B_0+10m x^{999}+k(6B_0-\mathscr U)\right]\\
&\le D_0 k\bigl((\log b)B_0-\mathscr U\bigr).
\end{aligned}
$$

末步由尺度条件吸收正的误差项，保留每一步的主项 $-D_0 k\mathscr U$。 [Hecke 乘积的因子数](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l47-dataheckecount) · [Hecke 值乘积的高度估计](/proof/notes?file=src%2FNew%2FRows%2FHeckeValueHeight.lean#l223-dataheightle_inv_heckevalueprod_div) · [单步逆体积比的高度估计](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l103-dataheightle_liftvolume_ratio)

#### 提升链的逆平方体积比

逐步相乘还要比较终层指数和三个权常数，并将同一个 Hecke 算子在两个良形式空间上的行列式对应起来。 [提升链体积公式的证明](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l37-datavolume_iota_eq_prod_liftvolume)

链的体积满足

$$
\mathfrak z(\vartheta)
=|c(\vartheta)|^{D_0}\prod_{j=1}^m\lambda_j(\vartheta^j).
$$

这个乘积公式来自内积比较。每一步的内积写成标量乘 Hecke 算子的配对。提升链的 Gram 算子的行列式分解为这些单步算子行列式的乘积。不同酉群上的良形式空间给出相同的相应 Hecke 行列式，因而可与各单步提升的体积比较，剩余归一化合入 $c(\vartheta)$。 [共用 Hecke 算子的构造](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l27-dataexists_common_hecke_rallis) · [提升链的内积分解](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq) · [Hecke 行列式转移的证明](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l94-datadet_heckeongood_eq) · [提升链体积公式的证明](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l37-datavolume_iota_eq_prod_liftvolume)

因此 $Q_\iota^{-2}$ 是 $|c(\vartheta_\iota)/c(1)|^{-2D_0}$ 与各单步逆比平方的乘积。将各单步上界相加，用 $mkB_0=\mathcal B$、$mk\mathscr U=H$，得单步逆比的乘积高度至多为 $D_0(\ell-H)$。归一化因子 $|c(\vartheta_\iota)/c(1)|^{-2}$ 的高度至多为 $2m^2t_D x^{999}\le 2\ell$。分别取平方与 $D_0$ 次幂后，得到

$$
\operatorname{HeightLe}\bigl(2D_0(2\ell-H),\ Q^{-2}\bigr).
$$

[Lean 源码 · 单步高度相加与归一化](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=32#L16)

#### 用乘积公式取得下界

若常量族 $1$ 有高度上界 $C$，就有 $C\ge0$。固定一个素数，定义中的共同辅助数 $a_0$ 在该素数的所有域同构下有统一的局部绝对值上界，故由代数性引理知 $a_0$ 为代数数。取 $a_0$ 在 $\mathbb Q(a_0)/\mathbb Q$ 上的范数。各嵌入都计入高度界，故这个有理数在无穷位及各有限位的对数绝对值，除以扩张度后，分别至多为 $\alpha$ 与 $u_p$。对充分大的有限截断求和，乘积公式给出 $0\le\alpha+\sum_{p<L}u_p\le C$。 [由局部有界推出代数性的证明](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l17-isalgebraic_of_padic) · [有理数乘积公式的证明](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l28-log_product_formula) · [高度非负性的证明](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l65-heightlenonneg)

对前面选出的同一个扭转族，把 $Q$ 的高度上界加倍，再加上 $Q^{-2}$ 的高度上界。两个体积都非零，故逐点有 $Q^2Q^{-2}=1$。由常量族 $1$ 的高度非负性，得到

$$
0\le 2(V+2\delta+D_0 b)+2D_0(2\ell-H).
$$

整理得 $D_0(H-2\ell-b)\le V+2\delta$。由于 $D_0\ge0$ 且尺度条件给出 $b\le\ell$，所以 $D_0(H-3\ell)\le V+2\delta$。 $\square$ [正向体积比的高度界](#正向体积比的-gram-行列式) · [逆平方体积比的高度界](#提升链的逆平方体积比) · [取幂时的高度界](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l59-heightlepow)

### 合并两端估计

[Lean 源码 · star_inequality](/?file=src%2FNew%2FMain.lean&view=source&end=145#L121)

**主不等式。** 对上述可用数据有 $mr\le(\log b)^2\mathcal B$。

**证明。** 对构造出的独立族取 $V=nh$，则 $D_0(H-3\ell)\le nh+2\delta$。由 $h=H-mr+\ell$ 及 $\ell>0$，有 $-h\le |H|+m|r|\le b^2x^{99}$。用恒等式 $nh=D_0h+(D_0-n)(-h)$ 与 $0\le D_0-n\le4D_0/b^2$，得到

$$
D_0(H-3\ell)\le D_0h+4D_0 x^{99}+2\delta.
$$

[主高度与余项的粗界及证明](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l74-dataabs_mainheight_add_remainder_le) · [Lean 源码 · 选 $V=nh$ 并估计维数损失](/?file=src%2FNew%2FMain.lean&view=source&end=140#L121)

除以 $D_0$ 并代入 $h=H-mr+\ell$，两侧的主高度 $H$ 消去。用 $\delta$ 的上界和数据的尺度比较，得到

$$
mr\le4\ell+4x^{99}+10\log(1+b^2)\mathcal B
\le(\log b)^2\mathcal B.
$$

[Lean 源码 · `star_inequality` 消去主高度](/?file=src%2FNew%2FMain.lean&view=source&end=145#L141)

## 素数计数误差上界

**引理。** 对上节的固定参数 $M,d$ 及 $0<\varepsilon<1/100$，充分大的 $x$ 满足

$$
R_{d,M}(x)\le x^{8\varepsilon-1/2}.
$$

**证明。** 由数据存在性引理，对一切充分大的 $x$ 取初始数据 $D$。令 $t=10^6\log x$。因 $t\to\infty$，可同时要求 $t$ 超过长窗口引理的阈值。这里 $T>0$、$\log b=x^\varepsilon>0$，而 $W\ge T/\log b$，故 $W>0$，且 $c=T/W$ 满足 $0<c\le x^\varepsilon\le e^t$。固定参数保证 $d\equiv7\pmod8$ 且 $(d,M)=1$，所以 $E(v)=R_M(e^v)$ 与 $E'(v)=R_1(e^v)$ 都满足长窗口引理的解析条件。应用该引理，取 $u\in[t,t^2]$ 并记 $x_1'=e^u$。于是

$$
R_M(x_1')-\frac{T}{W}R_1(x_1')\le e^{-t}=x^{-10^6}.
$$

[可用数据的存在性证明](/proof/notes?file=src%2FNew%2FData%2FDataExist.lean#l49-exists_data) · [两种余项满足解析条件的证明](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l69-ispolar_primeerror) · [长窗口引理及证明](#长窗口内的第二尺度)

由 $t\le u\le t^2\le\log x_1$，得出新尺度满足可用数据的三条条件

$$
10^6\log x=t\le u,\qquad
10^6u\le 10^6\log x_1\le\log b,\qquad
6\log u\le6\log\log x_1\le\log\log b.
$$

将 $D$ 中的第二尺度对数替换为 $u$，得到可用数据 $D'$。其余可用性条件与第二尺度无关。$A,T,W,m,f,\mathcal B$ 由 $x,b$ 和原来的离散参数确定，以下沿用同样的记号。记 $r'$ 为在 $D'$ 上计算的余项。 [可用数据的各项条件](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [Lean 源码 · 验证新数据的尺度条件](/?file=src%2FNew%2FMain.lean&view=source&end=163#L155)

对 $D'$ 用余项恒等式解出 $R_M(x)$。因为 $m\ge\sqrt{x}>0$、$A\ge xb>0$ 且 $W>0$，可用主不等式 $mr'\le(\log b)^2\mathcal B$ 和窗口估计得到

$$
\begin{aligned}
R_M(x)
 &=\frac{r'}{AW}+R_M(x_1')-\frac{T}{W}R_1(x_1')\\
 &\le\frac{(\log b)^2\mathcal B}{mAW}+x^{-10^6}
 =\frac{f(\log b)^5}{mW}+x^{-10^6}.
\end{aligned}
$$

由 $f=T\varphi(M)$、$W\ge T/\log b$、$m\ge\sqrt x$ 和 $\log b=x^\varepsilon$，右端至多为 $\varphi(M)x^{6\varepsilon-1/2}+x^{-10^6}$。当 $x\ge1$ 时，$x^{-10^6}\le x^{6\varepsilon-1/2}$。又因 $\varepsilon>0$ 且 $M$ 固定，充分大的 $x$ 满足 $\varphi(M)+1\le x^{2\varepsilon}$，所以 $R_M(x)\le x^{8\varepsilon-1/2}$。 [余项恒等式及证明](#参数与余项恒等式) · [主不等式及证明](#合并两端估计) · [Lean 源码 · `eventually_primeError_le_rpow`](/?file=src%2FNew%2FMain.lean&view=source&end=167#L149)

## 二次扭转的无零点选择

### 零点密度估计

[Lean 源码 · zero_density_quadTwist](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=187#L147)

**引理。** 固定 $M\ge1$、模 $M$ 的特征标 $\xi$、$\eta>0$ 和实数 $y$。对素数 $d\equiv7\pmod8$、$(d,M)=1$，若 $\widetilde L(s,\xi_d)$ 在 $\operatorname{Re}s\ge\tfrac12+9\eta$、$|\operatorname{Im}s|\le y$ 有零点，就称 $d$ 对 $\xi$ 是坏的。记 $B_\xi(X)$ 为不超过 $X$ 的这类素数的个数，则 $B_\xi(X)=O(X^{1-\eta/2})$。常数可依赖固定的 $\xi,\eta,y$。当 $y<0$ 时坏集合为空。 [Lean 源码 · `zero_density_quadTwist`](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=149#L142)

#### 化为本原扭转

**证明。** 设 $\psi$ 是诱导 $\xi$ 的本原特征标，导子为 $q_0\mid M$。记 $\psi_d=\psi\chi_d$，其中 $\chi_d(n)=(n/d)$。$\chi_d$ 在素数模 $d$ 下非主，故导子为 $d$。两因子的导子互素。若 $q'$ 为 $\psi_d$ 的导子，则 $q'\mid q_0d$。从 $\psi=\psi_d\chi_d^{-1}$ 和 $\chi_d=\psi_d\psi^{-1}$（各特征标均提升到模 $q_0d$）以及乘积导子整除两导子的最小公倍数，分别得到 $q_0\mid q'd$、$d\mid q'q_0$。由互素性得 $q'=q_0d$，所以 $\psi_d$ 本原且非主。又因 $\chi_d(-1)=-1$，$\psi_d(-1)=-\psi(-1)=(-1)^j$，这里 $j\in\{0,1\}$ 只依赖 $\psi$。 [本原部分的存在性证明](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l21-exists_isprimitive_changelevel_eq) · [二次扭转非主性的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l26-quadtwist_ne_one) · [Lean 源码 · 固定奇偶性](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=154#L150) · [Lean 源码 · 本原扭转的导子](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=187#L181)

$\xi_d$ 由 $\psi_d$ 提升模数得到。附加的欧拉因子是 $1-\psi_d(p)p^{-s}$，当 $\operatorname{Re}s>0$ 时有 $|\psi_d(p)p^{-s}|\le p^{-\operatorname{Re}s}<1$。两个扭转都非主，因此 $\widetilde L(s,\xi_d)$ 在右半平面的零点也是 $L(s,\psi_d)$ 的零点。由已知的 $\operatorname{Re}s\ge1$ 无零点性，所考察的零点都落在紧矩形 $\tfrac12\le\operatorname{Re}s\le1$、$|\operatorname{Im}s|\le y$。对 $X\ge1$ 取 $T^2=q_0X$，则每个 $d\le X$ 的本原扭转导子 $q=q_0d$ 至多为 $T^2$。 [欧拉因子非零性的证明](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l14-prod_euler_factor_ne_zero) · [整化函数在实部至少为 1 时的非零性证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l55-entirel_ne_zero) · [Lean 源码 · 换模数和导子界](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=173#L155)

#### 零点迫使尾积分变大

[Lean 源码 · three_lines_bound_of_LFunction_eq_zero](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=69#L25)

用上面的 $j$ 定义高斯函数、theta 级数和尾积分。记 $\mu_{\rm Mob}$ 为 Möbius 函数，$\mathcal M f(z)=\int_0^\infty f(t)t^{z-1}\,dt$。

$$
\begin{aligned}
g_j(t)&=t^j e^{-\pi t^2},
&\Theta_c(t)&=\sum_{n\ge1}c(n)g_j(nt),\\
I_T(c)&=\int_{1/T}^{\infty}|\Theta_c(t)|\,\frac{dt}{\sqrt t},
&\Gamma_j(z)&=\mathcal M g_j(z).
\end{aligned}
$$

逐项作 Mellin 变换时，换元 $u=nt$ 给出 $\mathcal M\Theta_c(z)=\Gamma_j(z)\sum_{n\ge1}c(n)n^{-z}$，先在 $\operatorname{Re}z>1$ 成立。对非主特征标 $\psi_d$，解析延拓给出 $\mathcal M\Theta_{\psi_d}(z)=\Gamma_j(z)L(z,\psi_d)$，在 $\operatorname{Re}z>0$ 成立。令 $f(t)=\mathbf1_{t>1/T}\Theta_{\mu_{\rm Mob}\psi_d}(t)$，考虑

$$
F(z)=\Gamma_j(z)^2-\Gamma_j(z)L(z,\psi_d)\mathcal M f(z).
$$

$F$ 在 $\tfrac12\le\operatorname{Re}z\le2$ 的带上有界，在内部全纯。这由两个 theta 变换的指数衰减估计得到，截断后的 $f$ 满足 $|f(t)|\le3T e^{-t}$。当 $L(s,\psi_d)=0$ 时，恰有 $F(s)=\Gamma_j(s)^2$。 [theta 级数和尾积分定义](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l19-gaussiantheta "从这组定义或引理的第一条中文小节开始") · [特征标 theta 级数的 Mellin 公式及证明](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l158-mellin_gaussiantheta_char) · [Lean 源码 · 构造三线定理使用的函数](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=47#L34)

上述 Mellin 公式和 theta 衰减估计可继续从辅助引理进入，包括高斯 Poisson 求和、奇偶性、Gauss 和及小尺度换元。 [theta 级数的完整推导](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean)

**左边界。** 在 $\operatorname{Re}z=\tfrac12$ 上，Mellin 核的绝对值是 $t^{-1/2}$，故 $|\mathcal M f(z)|\le I_T(\mu_{\rm Mob}\psi_d)$。对本原非主特征标 $\psi_d$，同奇偶性的 theta 变换将 $\psi_d$ 换为共轭特征标。由于 $g_j$ 为实值，换为共轭特征标不改变 theta 级数的绝对值。于是 $|\Theta_{\psi_d}(t)|=(\sqrt q\,t)^{-1}|\Theta_{\psi_d}(1/(qt))|$。对 $0<t<1/T$ 作换元 $u=1/(qt)$，有 $(\sqrt q\, t)^{-1}t^{-1/2}|dt|=u^{-1/2}\,du$。由 $q\le T^2$ 得 $T/q\ge1/T$，所以全积分至多为 $2I_T(\psi_d)$，也就有 $|\Gamma_j(z)L(z,\psi_d)|\le2I_T(\psi_d)$。若两项尾积分之和至多为 $T^{2\eta}$，则由 $2I_T(\psi_d)I_T(\mu_{\rm Mob}\psi_d)\le T^{4\eta}$ 及 $\Gamma_j$ 在带上的有界性，得 $|F(z)|\ll T^{4\eta}$。 [theta 变换公式的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l139-norm_gaussiantheta_functional_equation) · [小尺度尾积分的换元估计](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l168-thetatailintegral_zero_le_two_mul) · [Lean 源码 · 左边界估计](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=55#L48)

**右边界。** 在 $\operatorname{Re}z=2$ 上，Dirichlet 级数绝对收敛，且 $L(z,\psi_d)\sum_{n\ge1}\mu_{\rm Mob}(n)\psi_d(n)n^{-z}=1$。用两条完整的 Mellin 变换表达 $\Gamma_j(z)^2$，再减去截断项，就得到

$$
F(z)=\mathcal M\Theta_{\psi_d}(z)\int_0^{1/T}
              \Theta_{\mu_{\rm Mob}\psi_d}(t)t^{z-1}\,dt.
$$

因 $|\Theta_c(t)|\le 3 e^{-t}/t$ 对 $|c(n)|\le1$ 成立，两个因子的绝对值分别至多为 $3$ 和 $3/T$，故右边界有 $|F(z)|\le9/T\ll T^{4\eta-1}$。 [高斯级数上界及证明](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l52-summable_and_norm_gaussiantheta_le) · [Lean 源码 · 右边界的相消与积分估计](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=67#L56)

在零点 $s$ 处，水平插值权重 $\theta=(\operatorname{Re}s-\tfrac12)/(2-\tfrac12)\ge6\eta$。由三线定理和 $T\ge1$，

$$
|\Gamma_j(s)|^2=|F(s)|
\ll T^{4\eta(1-\theta)+(4\eta-1)\theta}
=T^{4\eta-\theta}\le T^{-2\eta}.
$$

$\Gamma_j(z)=\tfrac12\pi^{-(z+j)/2}\Gamma((z+j)/2)$ 在 $\operatorname{Re}z>0$ 非零，故其绝对值在前述紧矩形上有一个与 $d$ 无关的正下界。对充分大的 $X$，上式与该下界矛盾。因此每个坏素数都满足 $I_T(\psi_d)+I_T(\mu_{\rm Mob}\psi_d)>T^{2\eta}$。 [Lean 源码 · 三线插值与指数](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=69#L41) · [Gamma 因子正下界的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l105-exists_pos_le_norm_gaussianmellin) · [Lean 源码 · 把零点转成尾积分下界](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=173#L150)

#### Jacobi 符号的平方平均

[Lean 源码 · sum_sq_gaussianTheta_jacobiSym_le](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=127#L91)

记 $J(u\mid n)$ 为源码使用的 Jacobi 符号，在因子 $2$ 上采用模 $2$ 的主特征标。对 $d\equiv7\pmod8$，二次互反律与 $(2/d)=1$ 给出 $\chi_d(n)=J(-d\mid n)$。因此可以用下面对所有整数 $v\le X$ 的平均估计，控制素数 $d\le X$ 的扭转。令 $c_v(n)=c(n)J(-v\mid n)$，并设 $|c(n)|\le1$。 [Lean 源码 · 扭转系数的二次互反](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=180#L174)

设 $K_X(r)=\sum_{1\le v\le X}J(-v\mid r)$。高斯衰减允许逐项展开平方，并用 Jacobi 符号关于分母的乘法性，得到

$$
\sum_{v\le X}|\Theta_{c_v}(t)|^2
=\sum_{n,m\ge1}c(n)\overline{c(m)}\,g_j(nt)g_j(mt)K_X(nm).
$$

对使 $k nm$ 为平方数的项，其中 $k\in\{1,2\}$，写 $kn=a b_1^2$、$m=a b_2^2$，$a$ 为共同的无平方因子部分。此时 $|K_X(nm)|\le X\le T^2$，用 $|g_j(u)|\ll_\eta u^{-1/2-\eta}$ 后，系数的和由

$$
\sum_{a,b_1,b_2\ge1} k^{1/2+\eta}(a b_1 b_2)^{-1-2\eta}
$$

控制。这个和收敛，所以此类项总计 $O(T^2t^{-1-2\eta})$。 [Lean 源码 · 展开平方并用乘法性](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=114#L108) · [Lean 源码 · 平方数项的参数化与上界](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=123#L94)

在其余项中，$nm$ 的平方自由部分含有奇素因子 $p$。取一个模 $nm$ 的单位，使其在 $p$ 处为二次非剩余、在其他素因子处为 $1$，则 $J(\,\cdot\mid nm)$ 在该单位处取 $-1$，因而是非主特征标。引用 Pólya–Vinogradov 不等式，得 $|K_X(nm)|\le2\sqrt{nm}(1+\log(nm))$。改用 $|g_j(u)|\ll_\eta u^{-3/2-\eta}$，这里的绝对和至多为常数倍的

$$
t^{-3-2\eta}
\sum_{n,m\ge1}(nm)^{-1-\eta}\bigl(1+\log(nm)\bigr)
\ll_\eta t^{-3-2\eta}.
$$

最后一和收敛，因为 $1+\log(nm)\ll_\eta(nm)^{\eta/2}$。在 $t\ge1/T$ 时，$t^{-3-2\eta}\le T^2t^{-1-2\eta}$。两类项相加便得到

$$
\sum_{v\le X}|\Theta_{c_v}(t)|^2\ll_\eta T^2t^{-1-2\eta}
\qquad(t\ge1/T,\ X\le T^2).
$$

[Pólya–Vinogradov 的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean#l30-polya_vinogradov) · [Lean 源码 · Pólya–Vinogradov](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=43#L26) · [Lean 源码 · Jacobi 字符部分和](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=87#L71) · [Lean 源码 · 非平方数项的求和](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=127#L123)

#### 用总尾积分给坏素数计数

先对固定 $t$ 使用 Cauchy–Schwarz，再取有限求和与积分的交换，可得

$$
\begin{aligned}
\sum_{v\le X} I_T(c_v)
&\le \int_{1/T}^{\infty}
\sqrt X\,\Bigl(\sum_{v\le X}|\Theta_{c_v}(t)|^2\Bigr)^{1/2}
\frac{dt}{\sqrt t}\\
&\ll_\eta T^2\int_{1/T}^{\infty}t^{-1-\eta}\,dt
\ll_\eta T^{2+\eta}.
\end{aligned}
$$

将它分别用于 $c(n)=\psi(n)$ 和 $c(n)=\mu_{\rm Mob}(n)\psi(n)$。第二组系数满足 $|c(n)|\le1$，因为 $\mu_{\rm Mob}(n)\in\{-1,0,1\}$ 且特征标的模至多为 $1$。由于尾积分非负，限制到坏素数只会减小总和。每个坏素数贡献至少 $T^{2\eta}$，所以 $B_\xi(X)T^{2\eta}\ll T^{2+\eta}$。用 $T^2=q_0X$ 和固定的 $q_0$，得到 $B_\xi(X)\ll X^{1-\eta/2}$。 $\square$ [Lean 源码 · 从平方平均到尾积分](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=140#L129) · [Lean 源码 · Möbius 加权后的系数界](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source#L19) · [Lean 源码 · 对坏素数求和并换回 $X$](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=165#L155)

### 选出共同的扭转素数

**引理。** 设 $\beta>\tfrac12$、$y\in\mathbb R$，$a$ 是模 $M$ 的单位类。假定该类内每个素数 $d$ 都满足 $d\equiv7\pmod8$ 与 $(d,M)=1$。则存在同一个素数 $d\equiv a\pmod M$，对每个模 $M$ 的 $\xi$ 都有

$$
\widetilde L(s,\xi_d)\ne0
\qquad(\operatorname{Re}s\ge\beta,\ |\operatorname{Im}s|\le y).
$$

[Lean 源码 · `exists_entireL_quadTwist_ne_zero`](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=196#L189)

**取所有坏集合的并。** 选 $\eta>0$ 使 $9\eta<\min(1,\beta-\tfrac12)$。在目标区域有零点的素数，也在零点密度估计的较大区域内有零点。对模 $M$ 的有限多个特征标 $\xi$ 取坏集合的并 $\mathcal B$，其计数满足

$$
\#\{d\in\mathcal B:d\le X\}
\le\sum_{\xi\bmod M}B_\xi(X)\ll X^{1-\eta/2}.
$$

因而只需找一个指定剩余类内、避开整个并集的素数。 [Lean 源码 · 选择 $\eta$ 并对特征标求和](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=206#L193)

**坏素数的加权和收敛。** 在 $2^k\le d<2^{k+1}$ 内，每个权重 $(\log d)/d$ 至多为 $(k+1)\log 2/2^k$。乘上该区间的坏素数计数界，得到区间贡献 $O((k+1)2^{-k\eta/2})$，故 $\sum_{d\in\mathcal B}(\log d)/d<\infty$。Lean 以反证组织这一步。若类内每个素数都坏，该类素数的计数同样为 $O(X^{1-\eta/2})$，其指示函数的 Dirichlet 级数就在 $s=1-\eta/4$ 绝对收敛。由于 $1-\eta/4<1$，加上因子 $\log d$ 后在 $s=1$ 仍可求和。 [Lean 源码 · 用计数界控制绝对收敛横坐标](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=206#L197)

**指定类的加权和发散。** 令 $\Lambda$ 为 von Mangoldt 函数。用特征标正交性把 $\sum_{n\equiv a\ (M)}\Lambda(n)n^{-s}$ 写成 Dirichlet $L$ 函数负对数导数的加权和。因 $a$ 是单位，主特征标的权重是 $1/\varphi(M)$，它在 $s=1$ 贡献正极点 $1/(\varphi(M)(s-1))$。其余部分在 $1$ 附近有界，所以这个级数沿实轴趋近 $1$ 时无界。另一方面，次数至少为二的素数幂贡献满足

$$
\sum_p\sum_{j\ge2}\frac{\log p}{p^j}
=\sum_p\frac{\log p}{p(p-1)}<\infty .
$$

若类内素数的权重和也有限，那么对所有实数 $s>1$，由 $n^{-s}\le n^{-1}$，整个 von Mangoldt 级数都被 $s=1$ 的有限和控制，产生矛盾。因此 $\sum_{d\equiv a\ (M),\ d\ {\rm prime}}(\log d)/d$ 发散。项目直接引用 Mathlib 的 `not_summable_residueClass_prime_div`。 [Lean 源码 · 引用位置](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=203#L198) · [Mathlib 源码 · 对数导数展开](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L235-L249) · [Mathlib 源码 · 正极点与下界](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L301-L375) · [Mathlib 源码 · 加权素数和发散](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L377-L410)

**选定 $d$。** 整个剩余类的权重和发散，坏集合的权重和收敛。因此类内至少有一个素数 $d\notin\mathcal B$。由于 $\mathcal B$ 已对所有 $\xi$ 取并，这同一个 $d$ 对每个 $\xi$ 都满足所需的无零点结论。 $\square$ [Lean 源码 · 由发散和并集上界得到存在性](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=206#L193)

## Landau 引理与单侧无零点判据

### Landau 引理的证明

[Lean 源码 · IsPolar.landau](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L88)

**引理。** 设 $E$ 满足 `IsPolar` 的条件。具体地，$E$ 可测、$|E(v)|\le Ce^v$，而 $\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv$ 从 $\operatorname{Re}s>2$ 亚纯延拓，在 $\operatorname{Re}\rho>0$ 处的极点至多一阶，留数记为 $\mathfrak r(\rho)$。设 $\beta>0$，且

$$
E(v)\le e^{(\beta-1)v}\quad(v\text{ 充分大}),\qquad
\operatorname{Re}\mathfrak r(u)\ge0\quad(u>\beta,\ u\in\mathbb R).
$$

则 $\mathfrak r(\rho)=0$ 对所有 $\operatorname{Re}\rho>\beta$ 成立。 [极性条件的定义](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l34-ispolar) · [Lean 源码 · `IsPolar.landau` 的陈述](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=89#L84) · [本模块的辅助引理证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean)

#### 从单侧界构造非负测度

**证明。** 取 $Y\ge0$，使单侧界在 $v\ge Y$ 时成立。令 $K=\max(1,|C|e^{2Y})$。对 $v\ge Y$，$E(v)e^v\le e^{\beta v}$。对 $0<v<Y$，$E(v)e^v\le |C|e^{2v}\le K\le K e^{\beta v}$。因此

$$
d\mu(v)=\bigl(K e^{\beta v}-E(v)e^v\bigr)\,dv
\qquad(v>0)
$$

定义了非负测度。对 $\operatorname{Re}s>\max(2,\beta)$，两个密度项乘以 $e^{-sv}$ 后都绝对可积，可以分别积分，得到

$$
F(s):=\int_0^\infty e^{-sv}\,d\mu(v)
=\frac{K}{s-\beta}-\Phi(s)=:\Psi(s).
$$

同一个 $\Psi$ 由右式亚纯延拓。在 $\operatorname{Re}\rho>\beta$，有理项在 $\rho$ 解析，所以 $\Psi$ 的留数是 $-\mathfrak r(\rho)$。 [由增长界推出绝对可积的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l40-integrableon_laplace_of_abs_le) · [Lean 源码 · 非负密度、Laplace 变换和留数](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=106#L90)

#### 确定收敛边界

令 $S=\{u\in\mathbb R:\int_0^\infty e^{-uv}\,d\mu(v)<\infty\}$。由于 $v>0$ 且 $\mu\ge0$，如果 $u$ 属于 $S$，所有更大的实数也属于 $S$。定义

$$
a_*=\sup\bigl(\{\beta\}\cup(\mathbb R\setminus S)\bigr).
$$

集合中的元素有上界，因为充分靠右时积分存在。故 $a_*\ge\beta$ 有限，而且 $(a_*,\infty)\subseteq S$。若 $a_*>\beta$，上确界定义和 $S$ 的向上封闭性给出所有实数 $u<a_*$ 都不属于 $S$。 [Lean 源码 · 用上确界定义边界](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=109#L107)

在 $\operatorname{Re}s>a_*$，$F$ 全纯。给定该半平面内的点，取一个比邻域的实部更小、但仍大于 $a_*$ 的实数 $u_0$。积分 $\int e^{-u_0v}\,d\mu(v)$ 有限，而 $v^k e^{-\operatorname{Re}s\,v}$ 在该邻域由常数倍的 $e^{-u_0v}$ 支配。因此可逐次在积分号下求导，得到 $F^{(k)}(s)=\int_0^\infty(-v)^ke^{-sv}\,d\mu(v)$。$F=\Psi$ 已在更靠右的开半平面成立。亚纯恒等定理给出 $\Psi$ 在整个 $\operatorname{Re}s>a_*$ 的全纯代表 $F$，以下在该半平面用此代表取值和求导。 [Lean 源码 · Laplace 变换的全纯性与亚纯恒等定理](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=114#L107) · [Lean 源码 · 导数的积分表达](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L125)

#### 留数符号使边界极点可去

反设 $a_*>\beta$。从右侧沿实轴趋近 $a_*$ 时，$F(u)\ge0$，从而

$$
-\mathfrak r(a_*)=\lim_{u\downarrow a_*}(u-a_*)\Psi(u)
              =\lim_{u\downarrow a_*}(u-a_*)F(u)\in[0,\infty).
$$

由实轴留数的符号假设，这个实数又至多为零，故 $\mathfrak r(a_*)=0$。$\Psi$ 在此至多有一阶极点，所以 $(s-a_*)\Psi(s)$ 全纯延拓到 $a_*$，且其值为零。再除去因子 $s-a_*$，就得到 $\Psi$ 在 $a_*$ 邻域的全纯延拓。 [Lean 源码 · 右极限、符号与可去性](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=123#L118)

#### 泰勒展开把收敛范围向左推

取 $r_0>0$，使 $\Psi$ 在 $|s-a_*|<r_0$ 全纯，且 $r_0<a_*-\beta$。在 $a_*$ 两侧选实数 $z$ 和 $\sigma$，满足 $0<z-a_*<r_0/4$、$0<a_*-\sigma<r_0/4$。于是 $\beta<\sigma<a_*$，按边界定义 $\sigma\notin S$。但以 $z$ 为中心、半径 $r_0/2$ 的圆盘包含 $\sigma$ 并位于全纯区域，故 $\Psi$ 的泰勒级数在 $\sigma$ 收敛。 [可去奇点附近泰勒展开的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l78-summable_taylor_of_removable) · [Lean 源码 · 选取收敛点与边界左侧的点](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=129#L124)

展开 $e^{-\sigma v}=e^{-zv}\sum_{k\ge0}(z-\sigma)^kv^k/k!$。因 $z-\sigma>0$ 且 $\mu$ 非负，逐项积分可用单调收敛定理。再用 $F^{(k)}(z)=\Psi^{(k)}(z)$ 的积分表达，得到

$$
\begin{aligned}
\int_0^\infty e^{-\sigma v}\,d\mu(v)
&=\sum_{k\ge0}\frac{(z-\sigma)^k}{k!}\int_0^\infty v^ke^{-zv}\,d\mu(v)\\
&=\sum_{k\ge0}\frac{(\sigma-z)^k}{k!}\Psi^{(k)}(z)
<\infty .
\end{aligned}
$$

两个负号的 $k$ 次幂相消，所以右边的泰勒项正是非负的积分项。这推出 $\sigma\in S$，矛盾。因此 $a_*=\beta$。此时 $F$ 在 $\operatorname{Re}s>\beta$ 全纯，$\Psi$ 与它相同，所以 $\Phi=K/(s-\beta)-\Psi$ 在该半平面的留数均为零。 $\square$ [Lean 源码 · 非负积分的逐项求和](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L126) · [Lean 源码 · 收敛边界等于 $\beta$ 时的留数结论](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=117#L105)

### 由单侧误差推出无零点

[Lean 源码 · entireL_ne_zero_of_primeError_le](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=36#L28)

**单侧无零点判据。** 设 $\beta>\tfrac12$，$a$ 是模 $M$ 的单位类。假定类内每个素数 $d$ 都满足 $d\equiv7\pmod8$、$(d,M)=1$，且对该 $d$ 而言，充分大的 $x$ 满足 $R_{d,M}(x)\le x^{\beta-1}$。那么对任意模 $M$ 的 $\chi$，$\widetilde L(s,\chi)$ 在 $\operatorname{Re}s>\beta$ 无零点。 [Lean 源码 · `entireL_ne_zero_of_primeError_le`](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=30#L23)

**对假设零点选定 $d$。** 反设 $\widetilde L(\rho,\chi)=0$ 且 $\operatorname{Re}\rho>\beta$。由整化函数在 $\operatorname{Re}s\ge1$ 的非零性，有 $\beta<\operatorname{Re}\rho<1$。以 $y=|\operatorname{Im}\rho|$ 应用[共同扭转素数引理](#选出共同的扭转素数)，固定所得的 $d$。于是对每个 $\xi$，$\widetilde L(s,\xi_d)$ 在 $\rho$ 和整个实区间 $(\beta,1)$ 上都非零，因为这些点均位于同一个半带内。假设对类内每个素数给出误差界，因此现在也能使用所选 $d$ 的误差界。 [Lean 源码 · 选定 $d$ 并代入假设](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=34#L31) · [整化函数在实部至少为 1 时的非零性证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l55-entirel_ne_zero)

**验证留数的实轴符号。** 令 $E(v)=R_{d,M}(e^v)$，以 $m_\xi(s)$ 和 $m_{\xi_d}(s)$ 表示整化函数的零点重数。由[留数公式](#积分变换与零点重数)，在实数 $\beta<\sigma<1$ 处，所有扭转重数为零，且 $\varphi(M)\sigma(1-\sigma)>0$，所以

$$
\mathfrak r(\sigma)=\frac{\sum_{\xi\bmod M}m_\xi(\sigma)}
{\varphi(M)\sigma(1-\sigma)}\ge0 .
$$

$\sigma>1$ 时变换全纯，留数为零。在 $\sigma=1$，积分变换的分子消去因子 $s-1$，奇点可去，留数也为零。这就覆盖了 Landau 引理要求的所有实数 $\sigma>\beta$。 [留数公式与 $1$ 处可去性](#%E7%A7%AF%E5%88%86%E5%8F%98%E6%8D%A2%E4%B8%8E%E9%9B%B6%E7%82%B9%E9%87%8D%E6%95%B0) · [Lean 源码 · 实轴按 $1$ 分段验证](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=36#L32)

**对同一个留数得到矛盾。** 取 $x=e^v$，误差假设变为充分大的 $v$ 满足 $E(v)\le e^{(\beta-1)v}$。应用 [Landau 引理](#landau-引理的证明)，得到 $\mathfrak r(\rho)=0$。另一方面，所选的 $d$ 使每个 $m_{\xi_d}(\rho)=0$，而假设零点给出 $m_\chi(\rho)\ge1$。故

$$
\mathfrak r(\rho)
=\frac{\sum_{\xi\bmod M}m_\xi(\rho)}{\varphi(M)\rho(1-\rho)}
\ne0 .
$$

分子为正整数，分母因 $\beta<\operatorname{Re}\rho<1$ 而非零。矛盾说明这样的零点 $\rho$ 不存在。 $\square$ [Lean 源码 · 换元后调用 Landau](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=34#L32) · [对数导数的留数公式及证明](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l64-tendsto_sub_mul_logderiv_entirel) · [Lean 源码 · 非零留数得到矛盾](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=36#L34)

## 从右半平面到临界线

### 证明右半平面无零点

[Lean 源码 · New.grh](/?file=src%2FNew%2FMain.lean&view=source&end=190#L174)

在定理允许的取值中，反设 $L(\rho,\chi)=0$ 且 $\operatorname{Re}\rho>\tfrac12$。取

$$
\varepsilon=\frac{\min(\operatorname{Re}\rho,1)-1/2}{51},
\qquad
\beta=\tfrac12+8\varepsilon.
$$

于是 $0<\varepsilon<1/100$，并且 $\tfrac12<\beta<\operatorname{Re}\rho$。令 $M=18480q$，把 $\chi$ 提升为模 $M$ 的特征标 $\chi_M$。提升模数只在 $L$ 函数上多乘有限个欧拉因子，故 $L(\rho,\chi_M)=0$。若 $\chi_M$ 为主特征标，则 $\chi$ 也是主特征标，而原假设排除了 $\rho=1$。因此整化后仍有 $\widetilde L(\rho,\chi_M)=0$。 [Lean 源码 · 选择指数和提升模数](/?file=src%2FNew%2FMain.lean&view=source&end=180#L174)

取 $a=M/2-1\pmod M$。因 $M$ 是 $16$ 的倍数，$(M/2-1)^2=M(M/4-1)+1\equiv1\pmod M$，故 $a$ 是单位，且该类中每个素数 $d$ 都余 $7$ 模 $8$ 并与 $M$ 互素。此时 $d+1\equiv M/2\pmod M$，给出 $M\mid 2(d+1)$ 且 $M\nmid d+1$。这正是取 $M,d$ 为参数所需的奇倍数条件。应用[素数计数误差上界](#素数计数误差上界)，得到

$$
R_{d,M}(x)\le x^{8\varepsilon-1/2}=x^{\beta-1}
\qquad(x\text{ 充分大}).
$$

因此[单侧无零点判据](#由单侧误差推出无零点)给出 $\widetilde L(\rho,\chi_M)\ne0$，与假设矛盾。 $\square$ [Lean 源码 · 单位类、参数与误差上界](/?file=src%2FNew%2FMain.lean&view=source&end=190#L181)

### 临界带和黎曼 ζ 函数的推论

以下两条推论都假设右半平面无零点性，即对任意模数和特征标，$L(s,\chi)$ 在 $\operatorname{Re}s>\tfrac12$ 时非零，对主特征标排除 $s=1$。 [右半平面无零点的证明](#证明右半平面无零点)

#### 狄利克雷 L 函数的临界带零点

设 $L(s,\chi)=0$ 且 $0<\operatorname{Re}s<1$。因为 $s\ne1$，右半平面无零点性给出 $\operatorname{Re}s\le\tfrac12$。

零点反射引理适用于 $\operatorname{Re}s\ne0$ 且 $s\ne1$ 的零点，结论为 $\gamma_\chi(s)=0$ 或 $L(1-s,\chi^{-1})=0$。这里 $\gamma_\chi(s)=\Gamma_{\mathbb R}(s+a)$，$a=0$ 或 $1$ 由 $\chi$ 的奇偶性决定，$\Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2)$。由于 $\operatorname{Re}(s+a)>0$，Gamma 因子有限且非零，因此 $L(1-s,\chi^{-1})=0$。又因 $0<\operatorname{Re}(1-s)<1$，反射点也避开 $1$。再用右半平面无零点性，得到 $1-\operatorname{Re}s\le\tfrac12$。两边合起来给出 $\operatorname{Re}s=\tfrac12$。 [零点反射引理及证明](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l27-lfunction_one_sub_eq_zero) · [临界带零点命题的定义](/proof/notes?file=src%2FStatements.lean#l10-dirichletlzerosonline) · [Lean 源码 · `New.zeros_on_line`](/?file=src%2FNew%2FMain.lean&view=source&end=196#L194)

#### 黎曼 ζ 函数的非平凡零点

设 $\zeta(s)=0$，且 $s$ 异于 $1$ 和所有负偶数 $-2,-4,\ldots$。模 $1$ 的主特征标的 $L$ 函数就是 $\zeta$，所以右半平面无零点性给出 $\operatorname{Re}s\le\tfrac12$。又因 $\zeta(0)=-\tfrac12$，有 $s\ne0$。因此 $\Gamma_{\mathbb R}(s)$ 有限且非零，完备函数满足 $\Lambda_\zeta(s)=\Gamma_{\mathbb R}(s)\zeta(s)=0$。

若 $\operatorname{Re}s<\tfrac12$，令 $w=1-s$。完备函数方程 $\Lambda_\zeta(1-s)=\Lambda_\zeta(s)$ 给出 $\Lambda_\zeta(w)=0$。因 $\operatorname{Re}w>\tfrac12$、$w\ne1$，Gamma 因子在 $w$ 处有限且非零，此处可用 $\zeta(w)=\Lambda_\zeta(w)/\Gamma_{\mathbb R}(w)$ 得到 $\zeta(w)=0$，与模 $1$ 的右半平面无零点性矛盾。故 $\operatorname{Re}s=\tfrac12$。所用的完备化公式和函数方程分别是 Mathlib 的 `riemannZeta_def_of_ne_zero` 和 `completedRiemannZeta_one_sub`。 [非平凡零点命题的定义](/proof/notes?file=src%2FStatements.lean#l3-riemannzetazerosonline) · [Lean 源码 · `New.zeta_zeros_on_line`](/?file=src%2FNew%2FMain.lean&view=source&end=204#L200)
