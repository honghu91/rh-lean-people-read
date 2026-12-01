# 有理平移的范数界、尖点平均与 Petersson 配对

记 $U(J)$ 为符号酉群，$J$ 是 Hermitian 对合。本文先构造接近单位元的各向同性伸缩，再用于格高度的范数估计和尖点平均。后半部分说明 Petersson 配对在实卷积下的计算。 [数学证明 · 伸缩群及其条件](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l58-dilationgroup)

### L29 exists_conj_mem_dilationGroup

设 $A$ 的列空间全各向同性，$x\in U(J)$，$c>0$。令 $L=x^{-1}\operatorname{im}A$，仍全各向同性。以 $P$ 表示通常欧氏内积下到 $L$ 的正交投影，则 $Q=JPJ$ 投影到 $JL$。因 $L$ 全各向同性，$L$ 与 $JL$ 欧氏正交，故 $PQ=QP=0$。定义

$$
y=I+cP-\frac{c}{1+c}Q.
$$

它在 $L$、$JL$ 和两者的欧氏正交补上分别乘 $1+c$、$(1+c)^{-1}$ 和 $1$。$J$ 交换前两空间并保持其余部分，因此 $y^*Jy=J$。同时 $\|y-I\|_{\rm op}\le c$。共轭元 $xyx^{-1}$ 在 $\operatorname{im}A$ 乘 $1+c$。若 $v$ 与 $A$ 关于 $J$ 正交，则 $Qx^{-1}v=0$，所以 $xyx^{-1}v-v$ 落在 $\operatorname{im}A$。与另一个 $J$ 正交向量 $w$ 配对不变，得到伸缩群的第二个条件。 [Lean 源码 · 用各向同性子空间与其 $J$ 像的正交投影构造伸缩](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=46#L26)

### L55 ThetaKernel.exists_norm_le_of_isCompact

在紧集 $K$ 上，对任意固定数据 $\phi$，$k\mapsto\omega(k)\phi$ 连续，故其范数有界。得到一族算子的逐向量有界性。数据空间为 Banach 空间，由 Banach–Steinhaus 定理，算子范数在所有 $k\in K$ 上有统一上界。 [Lean 源码 · 从紧集上的强连续性得到一致算子界](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=57#L53)

### L61 ThetaKernel.exists_rat_norm_le_height

固定源群元 $g_0$。由 Mahler 紧性判据，目标高度至多 $2$ 的群元都可左乘有理元后落入同一个紧集。目标纯无穷酉元中，若各位算子范数至多 $2$，也形成紧集。对这两个紧集与源点 $g_0,1$ 的适当乘积，用 L55 取得统一算子界 $C$。取指数 $A$ 足够大，使 $C\le2^A$。 [数学证明 · 首极小值下界给出紧的有理代表集](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l147-spacemahler_criterion) · [Lean 源码 · 固定两类紧集的算子界](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=70#L59)

对整数 $k\ge0$，证明高度 $\le2^{k+1}$ 时可有理平移到算子范数 $\le 2^{(k+1)A}$。$k=0$ 由上面的 Mahler 紧集。若 $k\ge1$，考虑原格中无穷长度小于 $1$ 的向量。任意两个这样的格向量的有理 Hermitian 配对为零，因为有限坐标整且无穷范数乘积小于 $1$。因此它们在每个无穷位张成全各向同性空间。用 L29 取 $c=1$，选纯无穷酉元 $y$ 将这些向量的坐标加倍，且 $\|y_w\|_{\rm op},\|y_w^{-1}\|_{\rm op}\le2$。

把目标点 $g$ 改为 $g'=g(y^{-1},1)$。格的有限整性条件保持，新无穷坐标等于 $y$ 作用于旧坐标。旧长度小于 $1$ 的非零向量，新长度加倍，因原高度至多 $2^{k+1}$，新长度至少 $2^{-k}$。旧长度至少 $1$ 的向量，由 $\|y^{-1}\|\le2$，新长度至少 $1/2\ge2^{-k}$。故 $g'$ 高度至多 $2^k$，可应用归纳。再右乘 $(y,1)$ 以恢复 $g$，算子范数只乘至多 $2^A$，得到该二进区间的界。 [数学证明 · 短整格向量的 Hermitian 配对消失](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one) · [Lean 源码 · 放大短向量并使高度降到前一二进区间](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=87#L72)

对一般 $H=\operatorname{ht}(g)$，取 $2^k\le H\le2^{k+1}$，上述界为 $2^{(k+1)A}\le2^A H^A$。因此某个有理 $\gamma$ 满足 $\|\omega(g_0,\gamma g)\|\le2^A\operatorname{ht}(g)^A$。 [Lean 源码 · 选二进区间后换回高度幂](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=71#L66)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=87#L61)

### L99 Space.IsForm.norm_le_of_dist_le

设 $F$ 为尖点核 $e$ 固定的有界自守形式，$a$ 是阿代尔全各向同性矩阵，其各无穷分量非零。令 $N$ 为固定 $a$ 且在 $a^\perp/a$ 上作用平凡的伸缩群单位倍率子群，$\Gamma_N$ 是移动后的有理群与 $N$ 的交。假设每个 $u\in N$ 都能左乘 $\Gamma_N$ 元落入给定紧集 $K$，在那里 $|F(gu)-F(g)|\le D$。由 $F$ 的有理不变性，该差界传到整个 $N$。$\Gamma_N\backslash N$ 有有限商测度，可归一化为概率，且商测度右平移不变。 [Lean 源码 · 用紧代表和有理不变性建立有限共体积及差值界](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=115#L93)

对实群变量 $x$，定义 $f(x)=\int_{\Gamma_N\backslash N}F(gu(x,1))\,du$。由于 $F$ 连续有界及商测度有限，$f$ 连续有界。对无穷端同样固定 $a$ 且在相应正交商上作用平凡的 $r$，纯无穷元 $(r,1)$ 属于 $N$，故右换元 $u\mapsto u(r,1)$ 得 $f(rx)=f(x)$。

在某个无穷位置 $w_0$ 取 $\mathcal H(x)=\log\|x_{w_0}^{-1}a_{w_0}\|_{\rm op}$。非零性保证对数有定义。对所有无穷位同时以同一标量 $\tau$ 伸缩 $a$ 的元，左乘后 $\mathcal H$ 减 $\log|\tau|$。右乘 $q$ 引起的高度差绝对值至多 $\log\|q_{w_0}\|_{\rm op}$，因为符号酉元与其逆的范数相等。这个量由 $\prod_w\|q_w\|_{\rm op}$ 控制，所以与 $|e|$ 相乘可积。由 L29，在每个单位元邻域和每个共轭位置可选共同的倍率 $1+c\ne1$，满足幂等核消失引理的伸缩条件。该引理给出 $R(e)f=0$。 [数学证明 · 带对数高度的幂等核消失引理](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l104-integral_idem_mul_eq_zero) · [Lean 源码 · 构造对数高度并逐项核对尖点核消失条件](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=132#L116)

又由 $R(e)F=F$ 及 Fubini，$R(e)f(1)=f(1)$，因此 $F(gu)$ 的商平均为零。所有这些值都在以 $F(g)$ 为中心、半径 $D$ 的闭圆盘内。该盘凸且闭，平均值也在盘内，故 $|F(g)|\le D$。 [数学证明 · 有界函数与实核卷积的积分交换](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l119-integral_mul_realconv) · [Lean 源码 · 用零商平均与凸性推出点值界](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=125#L113)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=132#L99)

### L141 Space.integral_comp_mul_right

若连续 $F$ 左有理不变，它可在有理商上积分。右平移保持商测度，所以 $F(\cdot x)$ 与 $F$ 在该测度下同分布。由此得到两函数积分相等，且一者可积当且仅当另一者可积。 [Lean 源码 · 对左不变函数使用商测度的右平移不变性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=144#L141)

### L146 inner_eq_petersson

形式空间的内积按定义就是 Petersson 配对 $\int_{[S]}\bar y\,y'$，所以两种记号给出同一个值。 [Lean 源码 · 展开形式空间的内积定义](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=146#L146)

### L148 Space.IsAutomorphic.petersson_comp_mul_right

在 $\int\overline{F(gx)}F'(g)\,dg$ 中用 L141 作 $g\mapsto gx$ 换元。第二因子变成 $F'(gx^{-1})$，所以左向量右移 $x$ 等价于右向量右移 $x^{-1}$。 [Lean 源码 · 对两因子的乘积使用右平移换元](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=151#L148)

### L153 Space.inner_formRep

有限阿代尔群在两个形式上都通过同一个右平移作用。由 L148，把第一向量的平移移到第二向量时取逆，正好消去第二向量原有的平移，故内积保持。 [Lean 源码 · 同时右平移两形式时消去两个逆因子](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=154#L153)

### L156 Space.conj_petersson

将复共轭移入 Petersson 积分，$\overline{\bar F F'}=F\overline{F'}$。交换标量乘法顺序得到 $\overline{\langle F,F'\rangle}=\langle F',F\rangle$。 [Lean 源码 · 共轭积分并交换两个函数因子](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=157#L156)

### L161 Space.IsForm.conj

自守性和有界性在逐点共轭下保持。若 $R(e)F=F$，对右卷积积分取复共轭，得到 $R(\bar e)\bar F=\bar F$。于是 $\bar F$ 是共轭核类型的形式。 [Lean 源码 · 将自守条件和卷积固定条件传给共轭](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=162#L161)

### L168 Space.IsForm.realConv_translate

设 $R(e)F=F$。对 $F(\cdot x)$ 卷积 $e$，先以 $R(e)F$ 代替 $F$，再将两个实积分合并。合并后的核在 $y$ 处为 $\int e(z)e((zx)^{-1}y)\,dz$。幂等尖点核的秩一公式将它化成 $\overline{e(x)}e(y)/e(1)$。再用 $R(e)F=F$，得到 $R(e)(F(\cdot x))=\overline{e(x)}F/e(1)$。 [数学证明 · 组合卷积与中间右平移](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l124-realconv_realconv) · [Lean 源码 · 用移位幂等公式留下一个矩阵系数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=170#L166)

### L176 Space.IsForm.petersson_real_translate

对实卷积 $R(e)$ 使用 L148 和积分交换。右平移 $x$ 的伴随为右平移 $x^{-1}$，配上 $e(x^{-1})=\overline{e(x)}$ 和实群逆换元，得到 $R(e)$ 对 Petersson 配对自伴。因 $F=R(e)F$，有 $\langle F,F'(\cdot x)\rangle=\langle F,R(e)(F'(\cdot x))\rangle$。L168 又将第二变量化为 $\overline{e(x)}F'/e(1)$，故

$$
\langle F,F'(\cdot x)\rangle
=\frac{\overline{e(x)}}{e(1)}\langle F,F'\rangle .
$$

[数学证明 · 将实卷积移入右侧 Petersson 配对](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l128-spacepetersson_realconv_right) · [Lean 源码 · 用自伴性与平移秩一公式计算配对](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=182#L174)

### L186 Space.IsForm.petersson_realConv_realConv

设 $\alpha,\beta$ 可积。两形式有界且商测度有限，所以可对卷积积分用 Fubini。在 Petersson 配对第一变量出现 $\overline{\alpha(x)}$，第二变量出现 $\beta(y)$。L148 把 $\langle F(\cdot x),F'(\cdot y)\rangle$ 化为 $\langle F,F'(\cdot x^{-1}y)\rangle$。再用 L176 读取系数，得到

$$
\langle R(\alpha)F,R(\beta)F'\rangle
=\left(\int\!\!\int\overline{\alpha(x)}\beta(y)
\frac{\overline{e(x^{-1}y)}}{e(1)}\,dy\,dx\right)
\langle F,F'\rangle .
$$

[Lean 源码 · 对两个卷积交换积分，再用已知右平移配对](/?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean&view=source&end=191#L184)
