# 复数位的测度、胞腔坐标与极坐标

记 $k=|\kappa|$，$X_0$ 是正定部分，$z$ 是最后一个负方向的单位向量。最后双曲层的剩余空间为 $X_0\oplus\mathbb C z$。

### L19 exists_unitary_mulVec_eq

设 $\omega,v$ 在标准 Hermitian 形式下有相同的平方范数。若 $\omega=0$，正定性给 $v=0$，可取单位矩阵。否则从 $\omega$ 到 $v$ 的一维线性映射保内积，由 Witt 扩张可延拓成全空间的酉变换。 [Lean 源码 · 退化情形和一维等距延拓](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=21#L19)

### L28 complexPlace

取复数共轭为对合，$\tau=1/2$，斜单位 $\delta=\mathrm i/2$，斜元的测度由实直线 $a\mapsto \mathrm i a$ 推前。因为 $\tau\delta^{-1}(\mathrm i a)+\mathrm i b=a+\mathrm i b$，两个实 Lebesgue 测度的积被送到复平面的 Lebesgue 测度。复线性矩阵的实 Jacobian 的绝对值为 $|\det M|^2$，故乘向量的推前比例是 $|\det M|^{-2}$，相应模数 $\operatorname{md}(z)=|z|^2$。零点集 $\{0\}$ 测度为零，函数 $|z|^{-1}$ 在复平面局部可积，可对单位给出逆模数的平方界。 [局部位所要求的数据](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l21-place) · [Lean 源码 · 实虚坐标、模数与局部可积性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=42#L27)

加性特征取 $\psi(z)=\exp(z-\bar z)$，指数相加给群同态，纯虚指数给单位模。为验证 Plancherel 条件，取 $G(v)=\exp(-|v|^2)$。高斯积分在 $\psi(\bar v z)$ 的频率归一化下给 Fourier 变换 $\pi e^{-|z|^2}$。其模的积分为 $\pi^2$，所以可取 $c=\pi^2$。 [Lean 源码 · 高斯核的 Fourier 积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=42#L29)

### L46 complexBasis

选正定基向量 $x_{k_0}$，以 $(1+\mathrm i)(x_{k_0}+z)/2$ 和 $(1+\mathrm i)(x_{k_0}-z)/2$ 作双曲对。两向量各自的平方为零，交叉配对为 $1$。其余 $x_i$ 与这对向量正交，且保持归一。坐标数因而为 $2+(k-1)=k+1$，原 Hermitian 矩阵的行列式模数为 $1$，满足层基的全部条件。 [Lean 源码 · 构造基并计算 Gram 矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=49#L44)

### L53 measurePreserving_normSq_sphereDensity

设 $k=|\kappa|>0$。映射 $\omega\mapsto \|\omega\|^2$ 可测。对每个 $a>0$，其在 $(-\infty,a)$ 的原像是半径 $\sqrt a$ 的 Euclidean 球，体积为 $\pi^k a^k/k!$。另一方面在 $(0,\infty)$ 上的测度 $\pi^k r^{k-1}\,dr/(k-1)!$ 在同一半直线上的质量相同。若 $a\le0$，两者质量都为零。这些半直线生成 Borel σ 代数，且含有递增的有限质量穷尽列，所以两测度相等。 [Lean 源码 · 比较生成族上的球体积与径向积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=67#L51)

### L69 lintegral_eq_polar

对非负可测函数 $g$，Lebesgue 测度在酉作用下保持，故可先把 $g(\omega)$ 换成 $\int_{U(k)}g(h\omega)\,dh$，其中 $dh$ 为 Haar 概率。酉群可把 $\omega$ 送到同范数的 $\sqrt r\,e_{k_0}$。由 Haar 右不变性，上式只依赖 $r=\|\omega\|^2$，并等于 $\int g(h\sqrt r\,e_{k_0})\,dh$。用平方半径的推前公式，得到

$$
\int_{\mathbb C^k}g(\omega)\,d\omega
=\int_0^\infty \frac{\pi^k r^{k-1}}{(k-1)!}
\int_{U(k)}g(h\sqrt r\,e_{k_0})\,dh\,dr .
$$

[Lean 源码 · 先平均酉作用，再用平方半径换元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=77#L69)

### L81 cellChart

在最后层 $l=\varrho$、$c\ne0$，令 $a=c/\min(1,|c|)$，故 $|a|\ge1$。在 $(x_{k_0},z)$ 平面取矩阵

$$
\begin{pmatrix}\bar a & \sqrt{|a|^2-1}\\
-\sqrt{|a|^2-1} & -a\end{pmatrix},
$$

其他方向取恒等。两列在 $\operatorname{diag}(1,-1)$ 下的平方范数分别为 $1,-1$，交叉配对为零，因此该矩阵保形式。其余情形使用第 $l$ 层的单层 Weyl 元。 [Lean 源码 · 最后层的二维矩阵及其他层的 Weyl 元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=86#L79)

### L90 cellDensity

对 $l<\varrho$ 的坐标 $c$，密度是 $|c|^{2(k-1)+4(\varrho-l)}$。在最后一层，密度是 $2\pi^k\max(|c|^2-1,0)^{k-1}/(k-1)!$，来自正定部分的球面密度。 [Lean 源码 · 两种层的坐标密度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=91#L88)

### L97 cellLaw

把复平面的 Lebesgue 测度乘上第 $l$ 层的坐标密度，再沿 $c\mapsto\operatorname{cellChart}_l(c)^{-1}$ 推前到群中。这就是该层胞腔坐标的分布。 [Lean 源码 · 加密度后取逆并推前](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=97#L95)

### L99 cellChart_mem

最后层的二维矩阵只作用于 $X_0\oplus\mathbb C z$，所以固定较早层，属于 $H_\varrho$。其他分支是单层 Weyl 元，其矩阵只作用在对应层的局部空间中，属于 $H_l$。 [Lean 源码 · 两个分支各满足层子群条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=100#L99)

### L102 embedH_mem_floorGroup

紧酉群嵌入只在 $X_0$ 上作用，余下各向量固定，故其像在 $H_\varrho$ 中。 [Lean 源码 · 检查紧酉群嵌入的矩阵作用](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source#L102)

### L104 measurable_cellChart

胞腔坐标映射的两个分支由可测的标量运算构成矩阵，分支条件本身也可测。由酉群的 Borel 结构来自矩阵空间，得到群值映射可测。 [Lean 源码 · 检查两分支的矩阵可测性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=105#L104)

### L107 measurable_cellDensity

两个密度是绝对值、正部和幂的复合，均可测。固定 $l$ 后按是否在最后一层选取相应函数，故该密度可测。 [Lean 源码 · 展开两种密度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=108#L107)

### L112 realFrameGram_cellChart

若 $|c|>1$，定义中的 $a=c$。二维矩阵的末对角项是 $-c$，与负向量 $z$ 配对再取一个负号，故标架 Gram 矩阵的末对角项为 $c$。 [Lean 源码 · 读出最后标架的配对](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=113#L112)

### L117 cartan_decomposition

设 $\sigma\in H_\varrho$ 且最后标架对角项为 $c$，$|c|>1$。$\sigma z$ 的 $z$ 坐标为 $-c$，因为 $\sigma$ 保形式，其在 $X_0$ 中的分量有平方范数 $|c|^2-1$。胞腔代表 $v(c)$ 的 $v(c)z$ 有相同的 $z$ 坐标和正定分量长度，所以可取 $k\in U(X_0)$ 把后一个正定分量送到前一个。现在 $(kv(c))^{-1}\sigma$ 固定 $z$，且仍在 $H_\varrho$；该稳定子正是嵌入的 $U(X_0)$，故写成 $k'$，得到 $\sigma=kv(c)k'$。 [Lean 源码 · 先匹配一个向量，再识别稳定子](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=126#L115)

### L131 map_orbitPoint_cellLaw_top

设 $k>1$。将 $X_0\oplus\mathbb C z$ 中的向量写成 $(u,c)$，其 Hermitian 平方为 $\|u\|^2-|c|^2$。对固定 $c$ 用正定部分的极坐标，再以 $\Gamma=\|u\|^2-|c|^2$ 代替平方半径。在每个 $\Gamma$ 纤维上，候选测度由

$$
(c,h)\longmapsto\bigl(\sqrt{\Gamma+|c|^2}\,h e_{k_0},\,c\bigr)
$$

推前，密度为 $\operatorname{sphereDensity}_k(\max(\Gamma+|c|^2,0))$，$h$ 用 Haar 概率。极坐标里的半因子由 $\Gamma=2\operatorname{Im}(\beta)$ 的斜坐标变换补偿。因 $k>1$，密度在球半径归零时连续归零。对紧支撑测试函数，$c$ 在紧集内且 $h$ 在紧群内，故纤维积分有限并随 $\Gamma$ 连续。由二次曲面测度的连续分解唯一性，这就是规定的纤维测度。 [二次曲面测度的唯一性](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l189-placeisdisintegrationunique) · [Lean 源码 · 极坐标给连续的纤维测度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=155#L131)

顶层的纤维是 $\Gamma=-1$。当 $|c|>1$，取 $\sigma=v(c)^{-1}h$ 后，$\sigma^{-1}z=h^{-1}v(c)z$ 的正定分量长为 $\sqrt{|c|^2-1}$，$z$ 坐标为 $-c$。对 $h$ 取逆、对 $c$ 取负保持各自测度，遂得到刚才纤维的参数式与密度。$|c|\le1$ 的部分密度为零。因此胞腔分布和紧酉因子卷积后，轨道点推前恰是顶层二次曲面测度。 [Lean 源码 · 在 $\Gamma=-1$ 比较两种参数化](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=145#L140)

### L157 紧酉群嵌入测度的概率实例

紧酉群原测度是 Haar 概率，嵌入可测，推前保全空间的质量 $1$。 [Lean 源码 · 将概率测度推前](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=158#L157)
