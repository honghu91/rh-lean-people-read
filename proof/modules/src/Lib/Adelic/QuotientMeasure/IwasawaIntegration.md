# Iwasawa 坐标与商积分

设 $G,M$ 是局部紧幺模 Polish 群，使用各自的 Borel 可测结构。设 $G=N\,i(M)\,K$，其中 $N$ 是闭子群，$K$ 是紧子群，$i:M\to G$ 是连续群同态。记 $\mu,\nu,\lambda,\kappa$ 为 $G,M,N,K$ 的 Haar 测度。假设由 $i(m)$ 共轭将 $\lambda$ 的推前乘以有限且严格正的 $w(m)>0$。因为 $\lambda$ 在闭子群 $N$ 上有全支撑，取推前等式两侧的支撑即知 $i(m)$ 归一化 $N$。

### L24 lintegral_iwasawa

先假设 $G,M,N$ 均幺模。要证存在与 $f$ 无关的 $d\in[0,\infty]$，使任何非负可测 $f$ 满足

$$
\int_K\int_M\int_N f(i(m)n k)\,d\lambda(n)\,d\nu(m)\,d\kappa(k)
=d\int_G f(x)\,d\mu(x).
$$

定义

$$
J_f(y)=\int_{K\times M\times N}
 f(i(m)n y k^{-1})\,d(\kappa\times\nu\times\lambda).
$$

写 $y=n_y i(m_y)k_y$。在 $J_f(y)$ 中先分别对 $N,K$ 作右 Haar 平移，吸收 $n_y,k_y$。再在剩下的积分中用 $i(m_y)$ 共轭 $N$ 的变量。推前等式把原积分乘以 $w(m_y)$，而被积函数中 $i(m_y)$ 移到 $i(m)$ 右边。最后对 $M$ 作右 Haar 平移，吸收 $m_y$，得到 $w(m_y)J_f(y)=J_f(1)$。这是非负积分的等式，也允许无穷值。 [Lean 源码 · 按 Iwasawa 分解移去 $y$ 并读取共轭权重](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=32#L24)

取非负可测 $\beta$，归一为 $\int_G\beta\,d\mu=1$。构造可测权 $g$ 使 $g(y)J_f(y)=\beta(y)J_f(1)$ 对所有 $y,f$ 成立。若所有 $J_f$ 都与 $y$ 无关，取 $g=\beta$。否则选一份 $f_0$ 和一点使两值相异。由共轭权重严格正且有限，$J_{f_0}(1)$ 和每个 $J_{f_0}(y)$ 都严格正且有限。因此令 $g(y)=\beta(y)J_{f_0}(1)/J_{f_0}(y)$。比值恰给所需的权重，又因 $J_{f_0}$ 可测，避免要求所选 Iwasawa 分量的可测性。 [Lean 源码 · 用一个积分比值构造可测乘子](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=36#L33)

把 $g(y)J_f(y)$ 对 $y$ 积分，再用 Tonelli 及平移换元 $x=i(m)n y k^{-1}$，得到

$$
J_f(1)=\int_G f(x)D(x)\,d\mu(x),\qquad
D(x)=\int g(n^{-1}i(m)^{-1}x k)\,d(\kappa\times\nu\times\lambda).
$$

若 $x=n_xi(m_x)k_x$，先在 $K$ 中左平移吸收 $k_x$。对固定 $m$，$i(m)^{-1}n_xi(m)$ 属于 $N$，可通过 $n$ 的左平移吸收。余下的中间参数为 $m^{-1}m_x$，用 $m\mapsto m_x^{-1}m$ 的 Haar 平移得到 $D(x)=D(1)$。因此右侧成为某固定倍数乘 $\int_G f$。紧群 Haar 反演不变，$J_f(1)$ 正是所需顺序的非负积分。 [Lean 源码 · 交换非负积分并证明所得密度为常数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=48#L37)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=48#L24)

### L53 integral_orbitMeasure_iwasawa

设离散子群 $\Gamma\subseteq G$ 满足 $S=\Gamma\cap N$ 在 $N$ 中余紧，且 $w$ 连续。取可数族 $\delta_d\in M$，其中 $\delta$ 单射且 $i(\delta_d)\in\Gamma$。假设每个 $\gamma\in\Gamma$ 右乘某个 $i(\delta_d)$ 后落入 $N$，且 $i(m)\in N$ 蕴涵 $m=1$。设 $\alpha$ 是沿该族 $\delta_d$ 展开 $M$ 上 Haar 测度的 s-有限测度，即

$$
\int_M u\,d\nu=\int_M\sum_d u(\delta_dm)\,d\alpha(m)
$$

对非负可测 $u$ 成立。对左 $N$ 和左 $\Gamma$ 不变的可测 $F$，假设 $\Theta(m,k)=w(m)F(i(m)k)$ 在 $\alpha\times\kappa$ 下可积。结论是 $F$ 在 $\Gamma\backslash G$ 上可积，且积分等于 $\int\Theta$ 乘某个非零实常数。 [Lean 源码 · 商积分的假设与结论](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=58#L50)

**构造用于展开的测度。** $S\backslash N$ 的 Haar 商测度 $\bar\lambda$ 有限且非零。有限共体积推出 $N$ 幺模，所以可以应用 L24。令 $d$ 为其中的测度比例常数。要对 $d\mu$ 应用轨道展开，取坐标 $n i(m)k$，给其坐标测度 $\bar\lambda(dn)\,\alpha(dm)\,\kappa(dk)$ 加密度 $w(m)$。

对 $d\mu$ 上的非负测试函数 $f$，由 L24 写成 $f(i(m)n k)$ 的乘积积分。先按 $\delta$ 展开 $\nu$，再把每项 $i(m)n$ 改写为 $n'i(m)$，$n'$ 的推前测度带来 $w(m)$。对 $N$ 用 $S$ 的计数测度展开 $\lambda$，于是积分中出现

$$
w(m)\sum_{d\in D}\sum_{s\in S}f\bigl(i(\delta_d)s\,n i(m)k\bigr),
$$

其中求和同时遍历 $d$ 和 $s$。映射 $(d,s)\mapsto i(\delta_d)s$ 是到 $\Gamma$ 的双射。满射性由将陪集条件用于 $\gamma^{-1}$ 得到。若两对映到同一元素，则两份 Levi 因子之差在 $N$ 中，由 $i^{-1}(N)=\{1\}$ 及 $\delta$ 单射得到两份索引相同，再消去 Levi 因子得到两份 $s$ 相同。 [数学证明 · 有限共体积推出幺模](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l179-ismulrightinvariant_of_finite_covolume) · [Lean 源码 · 展开两份测度并识别 $\Gamma$ 的计数和](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=82#L74)

**传递可积性和积分。** 对左 $\Gamma$ 不变的 $F$，轨道展开引理将 $F$ 在 $d\mu$ 的商测度下的分布，识别为它在上述坐标测度下的分布。$F$ 又左 $N$ 不变，故 $F(n i(m)k)=F(i(m)k)$。积分消去 $n$ 后，只留下有限非零因子 $\bar\lambda(S\backslash N)$ 和 $\int\Theta$。对绝对值使用同一等式，得到加权商上的可积性。

$d$ 非零，因为 L24 在常数 $1$ 上的坐标非负积分非零。若 $d$ 有限，除以 $d$ 得原商上的可积性和比例 $\bar\lambda(S\backslash N)/d$。若 $d=\infty$，加权商上的绝对值积分有限迫使 $F$ 在原商上几乎处处为零，且坐标绝对值积分也为零。此时两边积分都为零，可取比例常数 $1$。这两种情形都给所述非零比例。 [数学证明 · 用轨道展开识别推前分布](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l21-identdistrib_orbitmeasure_of_unfold) · [Lean 源码 · 传递可积性并处理测度比例](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=73#L59)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean&view=source&end=82#L53)
