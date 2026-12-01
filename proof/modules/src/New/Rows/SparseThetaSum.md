# 稀疏 theta 求和与近极大点的隔离

先用有限 Fourier 平均将 theta 核排成一个实矩阵系数加衰减尾项。然后用圆平均及全纯再生式，在函数接近最大模的点检测这个近似。[稀疏近似在载体中的应用](/proof/notes?file=src%2FNew%2FRows%2FNaturalFormNear.lean#l65-dataexists_fnatural_approx)

### L21 one_le_maxOpNorm

每处酉矩阵的逆是符号矩阵共轭下的共轭转置，因此其逆与自身的算子范数相同。$\|u\|\|u^{-1}\|\ge1$ 给 $\|u\|\ge1$。取无穷位的最大值得所求。[Lean 源码 · 单个位点和最大范数](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=22#L21)

### L30 integral_mul_holMinorsPi_le

设 $f$ 是无穷位数，$n$ 是局部秩，$2fn^3\le m\le B$，$B\ge10^{13}$。设 $w,k$ 均为优势权且间隙至少 $300m$，$k$ 各分量绝对值至多 $B$。记全纯子式系数为 $M_w,M_k$。它们可写成由双倍参数平移得到的离散系列矩阵系数。尤其

$$
I_k=\int |M_k|^2
=\prod_\tau (\operatorname{formalDegree}(k_\tau))^{-1}>0 .
$$

令 $c=10n^3$。若连续函数 $A$ 满足 $|A(u)|\le C\max_\tau\|u_\tau\|^N$，$N\le6m$，取使该最大值达到的位点 $\tau_0$。在该位点用 $c+N$ 次幂衰减，在其他位点用 $c$ 次幂衰减。额外衰减吸收 $A$ 的增长，故

$$
|A(u)M_w(u)|
\le C\,2^N I_k\prod_\tau\operatorname{formalDegree}(k_\tau)
\left(2/\|u_\tau\|\right)^c.
$$

每个单因素的积分由形式次数尾界控制，所用双倍参数界为 $2\lfloor B\rfloor+n$。对乘积使用 Fubini，再用 $2fn^3\le m$ 和 $B\ge10^{13}$ 合并因子，积分界为 $C B^{7m}I_k$。这也证明 $AM_w$ 可积。[Lean 源码 · 跨位点使用衰减和形式次数](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=56#L26)

### L62 isolation

设 $F$ 全纯、权 $k$，$F(z)\ne0$，且 $|F(x)|\le2|F(z)|$。取无穷位对角圆群 $t_\theta$，令 $x_\theta=z(t_\theta,1)$。由紧群权变换，$|F(x_\theta)|=|F(z)|$，故假设给每个 $\theta$ 一个权 $k-w$ 的函数 $K_\theta$，与同一参考函数 $K_{\rm ref}$ 相差至多 $\epsilon\max\|u\|^{6m}$，并且

$$
\int \overline{F(x_\theta(u,1))}\,K_\theta(u)M_w(u)\,du=0 .
$$

取 $\theta=0$ 对应的固定测试函数 $K_{0}$。它与任意 $K_\theta$ 之差至多 $2\epsilon\max\|u\|^{6m}$。换用 $K_{0}$ 后，L30 给出积分的误差界 $4\epsilon |F(z)| B^{7m} I_k$。乘上补偿紧群权的单位模相位，再作圆平均。圆积分只使用固定的 $K_0$，其与有界参考函数之差已受控制，故 L30 保证 Fubini 所需的可积性。全纯圆平均将 $F$ 的因子变为 $\overline{F(z)M_k(u)}$。 [全纯子式的积分估计](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l30-integral_mul_holminorspi_le) · [Lean 源码 · 权旋转、误差与 Fubini](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=80#L58) · [全纯圆平均](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l46-isholofweightcircle_mean_holminorspi)

$K_{0}M_w$ 是权 $k$ 的全纯函数。用再生式得其与 $\overline{M_k}$ 的积分为 $I_k K_{0}(1)$。除以 $|F(z)|I_k>0$，得到 $|K_{0}(1)|\le4\epsilon B^{7m}$。最后 $|K_{\rm ref}(1)-K_{0}(1)|\le\epsilon$，即得 $|K_{\rm ref}(1)|\le(4B^{7m}+1)\epsilon$。[全纯再生式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l58-isholofweightintegral_mul_conj_holminorspi) · [Lean 源码 · 求出单位点的值](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=84#L81)

[Lean 源码](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=84#L62)

### L99 firstMinimum_mul_le_hom

设 $N\ne0$ 在微分理想中。由短基引理，$S$ 的格可取一组 $E$ 基，长度至多 $R/\lambda_S$，其中 $R=6N(fn)^2$。设 $Z$ 是 Hom 格中的非零矩阵。因为基张成，至少有一个基向量 $e$ 满足 $Ze\ne0$。Hom 格整性保证 $Ze$ 属于 $T$ 的格。各无穷位矩阵算子范数以 $\#n\#n'$ 乘 Hom 向量范数控制，故

$$
\lambda_T\le \|Ze\|\le nn'\,\|Z\|_{\mathrm{Hom}}\,R/\lambda_S.
$$

对所有非零 Hom 格向量均成立。右式反解的下界至多一，因此同一结论适用于截于一的第一极小值。[格的短基](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l83-spaceexists_short_basis) · [Lean 源码 · 取非零的基向量像](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=112#L96)

### L118 dataInner_traceChar

把剩余矩阵 $t$ 提升到整阿代尔。迹加法角色的有限 datum 等同于适当方向的 Heisenberg 平移作用于有限真空的投影。将这平移与 $z$ 的 Heisenberg 作用交换，交换因子是有限端的标准加法角色，按迹计算为 $\Psi_t(\alpha^{-1}z_f)$。剩下的有限内积是真空在 $z_f$ 的值，实端是 $\langle v,\rho(z_\infty)w\rangle$。张量内积将这三个因子相乘，即得公式。[Lean 源码 · 提升、交换 Heisenberg 平移及迹计算](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=128#L114)

### L133 norm_modKernel_sub_realInner_le

固定 $(g,h)$、次数 $d$ 的齐次多项式 $Q$ 和它的 Fock 向量 $v$。对每个模数迹角色 $\Psi_t$，在 $(g,h)$ 取对应 theta 值 $\theta_t(g,h)$。选择有限数据

$$
\Psi=\mathop{\mathbb E}_{t}\overline{\theta_t(g,h)}\,\Psi_t.
$$

这是把两个 theta 值的乘积作有限 Fourier 平均。用 theta 内积的格点展开和 L118，迹角色正交性使格点只留下满足模数零条件的项。在零格点，有限真空为一，主项就是 $\langle v,\Omega(u,u')v\rangle$。在非零格点，真空支撑与假设 $c\,\alpha\mathfrak m\widehat{\mathcal O}\subseteq\widehat{\mathcal O}$ 使格点乘 $c$ 后落在移到 $(g,h)$ 的 Hom 格上。[Lean 源码 · 选 Fourier 平均及分离零格点](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=161#L130)

由所给第一极小值条件，非零项的实向量长度至少为 $m$，任意两个不同向量的距离也至少为 $m$。实维数是 $2fnn'$，假设 $q>fnn'$ 允许用 $2q$ 次幂的分离点求和界，得到 $\sum_{y\ne0}\|y\|^{-2q}\le(5/m)^{2q}$。另一方面，齐次 Fock 矩阵系数有 $2q$ 次衰减，因子为 $(4(d+2q))^q$，算子范数的幂至多 $3q$。Hom 表示的算子范数至多 $\|u\|\|u'\|$，有限真空的模至多一。将这些界相乘，误差至多

$$
\left(\frac{100(d+2q)}{m^2}\right)^q
(\|u\|\|u'\|)^{3q}\,\|v\|^2 .
$$

[分离点求和](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l141-tsum_inv_pow_le_of_separated) · [Fock 系数的高斯衰减证明](/proof/notes?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean#l13-norm_realinner_realheisop_le) · [Lean 源码 · 合并两种估计](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=171#L155)

[Lean 源码](/?file=src%2FNew%2FRows%2FSparseThetaSum.lean&view=source&end=171#L133)
