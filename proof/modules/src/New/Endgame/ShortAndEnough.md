# 短形式与足够多的行向量

固定源码中的可用数据 $D$。沿用正文的记号，$A$ 是截断阶，$T$ 和 $W$ 分别是顶位数和厚位数，$H$ 是主高度，$r$ 是余项，$\mathcal B=fA(\log b)^3$，$\ell=\mathcal B\log b$。列、分歧列、行空间依次记为 $\mathcal C,\mathcal C_{\rm ram},\mathcal R$，$d_{\mathcal C}=\dim\mathcal C$、$D_0=\dim\mathcal R$。 [可用数据与余项](/proof/grh#参数与余项恒等式)

## 局部指数与有理缩放

### L21 exists_rat_log_eq_and_padic_norm_eq

**命题。** 若整数指数 $g_p$ 在有限素数集 $T$ 之外为零，则存在正有理数 $q$，使 $\log q=\sum_{p\in T}g_p\log p$，且对每个素数 $\ell$ 有 $|q|_\ell=|\ell|_\ell^{g_\ell}$。

**证明。** 取 $q=\prod_{p\in T} p^{g_p}$。各因子为正，故实对数可逐项相加。对固定的 $\ell$，所有 $p\ne\ell$ 的因子在 $\ell$ 进域中为单位，绝对值为 $1$。取 $\ell$ 进绝对值只留下 $\ell^{g_\ell}$ 的贡献。若 $\ell\notin T$，等式两边均为 $1$。 [Lean 源码 · 有限乘积与局部单位](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=26#L19)

## 行高与素数和

### L32 Data.mainHeight

方向代价记为 $\mathsf U=D.\mathrm{dirCost}$。$m$ 个提升步骤各计 $k$ 个方向，定义总的主高度 $H=mk\mathsf U$。 [Lean 源码 · 主高度](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=32#L30)

### L36 Data.mainAsk

写 $\bar w=f^{-1}\sum_\tau \log w(\tau)$，其中 $w$ 是名义权。各顶位共用的素数和主项为 $A_{\rm main}=A(\log A-1-\ell_d-\bar w)$，$\ell_d=\mathrm{chowlaSelbergConst}(d)$。 [Lean 源码 · 素数和的共同主项](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=37#L34)

### L42 Data.remainder

在每个顶位 $\tau$ 计算 $\operatorname{Ask}(A,\tau)-A_{\rm main}$，再对所有顶位求和。这个差之和是进入高度界的余项。 [Lean 源码 · 定义余项](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=42#L39)

### L48 Data.heightPerRow_le

设 $h_0$ 是缩放前使用的行高，则 $h_0\le H-mr+\mathcal B$。正文从 jet 大小的 Stirling 界出发，展开层素数窗口的下端点，消去两边的 $mA(\bar w+G_0)$，再逐项使用尺度界。 [行高证明](/proof/grh#行高与层素数的选取) · [Lean 源码 · 完整推导](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=70#L44)

### L74 Data.abs_mainHeight_add_remainder_le

**命题。** $|H|+m|r|\le b^2x^{99}$。

**证明。** 令 $w$ 为名义权，$A_\tau(y)=\sum_{1\le\nu\le A}\lambda_{d,1}(\nu)(y/\nu-w(-\nu\tau))_+$。因 $w\ge0$ 且 $0\le\lambda_{d,1}(\nu)\le2\nu$，每项绝对值至多为 $2|y|$，故 $|A_\tau(y)|\le2A|y|$。用这条界分别控制 $A_\tau(A)$ 和方向代价中 $A_\tau(w(\tau))$。若 $w_0(\tau)$ 是初阶整数权、$J_j$ 是 $j$ 阶 jet 大小，则三角不等式给出

$$
\begin{aligned}
|H|&\le mk\sum_{\tau}
 \bigl(|J_{w_0(\tau)}|+2A|w(\tau)|\bigr),\\
m|r|&\le mT\bigl(2A^2+|A_{\rm main}|\bigr).
\end{aligned}
$$

把 $J_j=\log(j!)-j\log(\Omega/g)$ 和 $A_{\rm main}=A(\log A-1-\ell_d-\bar w)$ 展开，其中 $\ell_d=\mathrm{chowlaSelbergConst}(d)$。$|\ell_d|\le P.c$ 由 $P.c$ 的定义给出。对上式各项应用数据的对数尺度比较，得到总和 $\le b^2x^{99}$。最后一步直接调用项目的 `HasLogBound` 比较引理。 [名义权与素数和定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l134-datanominalweight "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 逐项估计及尺度比较](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=82#L72)

### L86 Data.remainder_eq

将 $r$ 写成 $A\{W[R_{d,M}(x)-R_{d,M}(x_1)]+TR_{d,1}(x_1)\}$。正文给出剩余类计数、两种截断尺度、以及用 $f=T\varphi(M)$ 消去共同主项的三个步骤。 [余项恒等式证明](/proof/grh#参数与余项恒等式) · [Lean 源码 · 位点计数、加权和、消去主项](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=112#L84)

## 从列得到行

### L116 Data.scaledInclusion

令 $c_N$ 是 seesaw 等式给出的非零标量。$i_N$ 把一条分歧列先包含进列空间，再乘以 $c_N$。 [Lean 源码 · 线性包含的缩放](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=116#L114)

### L120 Data.projectedPoincare

给定平移 $s\in\mathcal G$，先把分歧列经 $i_N$ 和 Poincaré 映射送到主层形式空间，再作 $s$ 平移、投影到行空间并乘 $|\mathcal G|$。整个映射为 $|\mathcal G|e_0s\mathcal P i_N$。 [Lean 源码 · 从分歧列到行](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=121#L118) · [Poincaré 映射的定义](/proof/notes?file=src%2FNew%2FFilling%2FFillingTheorem.lean#l13-datapoincare)

### L125 Data.integralRamified

分歧列属于这个集合，当且仅当对每个有理素数 $\ell$ 和每个其上的嵌入位点，它在缩放参数为 $1$ 的局部列格中整。 [Lean 源码 · 逐位点的列整性](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=126#L123)

### L130 Data.IndexLe

有限行族 $(y_i)$ 的指数至多 $\delta$，指存在一组局部损失 $e_\ell$，其在任意有限指标集上的和至多 $\delta$。对每个素数 $\ell$、每个其上的嵌入 $\iota$ 及层范数与 $\ell$ 互素的扭转 $\vartheta$，需有一个当地整矩阵 $U$，使 $|\iota(\det U)|_\ell\ge e^{-e_\ell}$，并使各重组行 $\sum_kU_{ik}y_k$ 的提升 $\Theta_\vartheta$ 在 $\iota$ 处整。 [Lean 源码 · 局部重组与总指数条件](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=132#L128)

### L138 Data.short_forms

**命题。** 存在 $q>0$ 为有理数和 $B_s=q\,|\mathcal G|e_0s\,\mathcal P(c_N\cdot)$。有处处整的集合 $S$ 张成 $\mathcal C_{\rm ram}$，对 $\phi\in S$ 的每个 $B_s\phi$，未扭转提升在全部复自同构下的平方范数至多为 $\exp(H-mr+\ell)$。对每个有限平移集 $J$，从 $B_s(\mathcal C_{\rm ram,int})$ 中选取的任意有限行族具有整性指数至多 $|J|d_{\mathcal C}\mathcal B$，其中 $s\in J$。

**证明。** 先取处处整的分歧列张成集。用 $q=\prod_p p^{\lfloor a_p-g_p\rfloor}$ 同时控制复端范数与有限位点整性。在复端，$2\log q$ 抵消提升中的局部增益，余下各项由行高估计和预算控制。在有限位点，用局部整除子模提供重组矩阵，先通过 seesaw 等式把重组推到行空间，再合成各平移的矩阵。其行列式的对数损失对素数求和至多为 $|J|d_{\mathcal C}\mathcal B$。正文逐项推导两个界。 [分歧列、缩放和重组的完整证明](/proof/grh#短向量的构造) · [Lean 源码 · 组装复端和局部两部分](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=168#L134)

### L173 Data.enough_forms

**命题。** 列空间和行空间维数为正，并存在平移集 $J$，满足 $|J|d_{\mathcal C}\le5D_0\log(1+b^2)$，且投影 Poincaré 像之和的维数至少为 $(1-4/b^2)D_0$。

**证明。** 列坐标给出 $\mathcal C$ 的非平凡性。行维数正由填充定理推论给出。将填充定理用于先作分歧算子、后作投影的全列映射，以 $\eta=b^{-2}$ 应用少量平移引理。所得到的子空间由这些映射的像张成。分歧算子的像属于 $\mathcal C_{\rm ram}$，所以每个全列映射的像都包含在相应的 `projectedPoincare` 的像内，换成后者只会提高张成维数。 [Lean 源码 · 列坐标、行维数及像的包含](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=178#L170) · [行维数正](/proof/notes?file=src%2FNew%2FFilling%2FFillingTheorem.lean#l45-datafinrank_rows_ne_zero) · [少量平移的推导](/proof/grh#独立行向量的共体积上界)
