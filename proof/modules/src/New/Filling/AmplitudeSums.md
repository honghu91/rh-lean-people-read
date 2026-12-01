# 振幅和的绝对收敛、换权与幺幂相位

记 $A_T(c,s,c')$ 为有理项 $\gamma\in T$ 且约化类为 $(c,s,c')$ 的振幅和，$\beta_c$ 为类截断函数，$K_\gamma(y)=W(y)\otimes\overline{W(\gamma_\infty^{-1}y)}$ 为 Bessel 核。本节证明绝对收敛和截断误差，然后在更方便的轨道权重下计算和。 [振幅及振幅和](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l361-fillingamplitude "从这组定义或引理的第一条中文小节开始")

轨道积分中的共体积来自有理幺幂群在各无穷位的逐层基本盒。 [数学证明 · 逐层求幺幂群的共体积](/proof/notes?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean#l24-fillinglintegral_classcutoff_eq_unipcovolume)

## 轨道积分与 Bessel 相位

### L16 isStable_besselS

$\mathcal U$ 包含于 Bessel 子群 $\mathcal S$。因此若 $\gamma\in\mathcal S$，则 $u^{-1}\gamma u'\in\mathcal S$ 对 $u,u'\in\mathcal U$ 成立。反向用 $u$ 和 $(u')^{-1}$ 移回 $\gamma$。 [Lean 源码 · 用子群乘法与取逆检查稳定性](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=17#L16)

### L22 实位轨道测度是 σ 有限的

轨道测度用截断函数作 Haar 测度的密度。在沿每条轨道归一的条件下，截断函数对 Haar 测度几乎处处有限。对 Haar 测度的可数个有限测度集，再与密度不超过整数 $m$ 的集合相交，所得集合在轨道测度下有限并覆盖几乎所有点，因此轨道测度是 $\sigma$ 有限的。 [引用引理 · 截断密度几乎处处有限](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l59-iscutoffae_lt_top) · [Lean 源码 · 由有限密度取得 σ 有限性](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=23#L22)

### L25 measurePreserving_pi_orbitMeasure

在一个无穷位，轨道展开把商变量与子群变量的乘积测度经 $(y,u)\mapsto uy$ 送到群的 Haar 测度。对有限个位点应用同一等式并取测度的乘积。把“先列出各位点的一对变量”换序成“先列出所有商变量，再列出所有子群变量”保持乘积测度，因此得到所述全体位点的保测性。 [Lean 源码 · 逐位应用轨道展开再重排乘积测度](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=28#L25)

### L30 tsum_integral_apply

假设 $\sum_j\int\|g_j(x)\|\,d\mu(x)<\infty$。每个 $g_j$ 都可积，向量积分的范数之和有限，所以取第 $i$ 个坐标可以与求和交换。坐标投影是有界线性映射，可移入每个积分。又 $|(g_j)_i|\le\|g_j\|$，标量绝对积分之和有限，因此其求和与积分可交换。连起来得到 $(\sum_j\int g_j)_i=\int\sum_j(g_j)_i$。 [Lean 源码 · 先取坐标，再用绝对可积性换序](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=35#L30)

### L39 约化群的有限型结构

约化群是有限多个剩余域上的一般线性群的乘积，每个因子包含于有限矩阵集，故有限。从该有限性选择一个可供有限求和使用的指标类型。 [Lean 源码 · 从已知有限性取得有限类型实例](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source#L39)

### L41 besselFn_mul_of_mem_classUnip

若 $u\in\mathcal U_c(g)$，则 $h_c^{-1}u_f h_c$ 属于主同余层。主层上的有限幺幂字符平凡，且 $\mathcal H$ 中的类代表共轭不改变该字符。故 $\chi_\mathcal U(u_f)=1$。代入有理幺幂的 Bessel 函数等变式，即得 $W(u_\infty y)=W(y)$。 [数学证明 · 有理幺幂的相位等变性](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l98-besselfn_rattoinf_mul) · [Lean 源码 · 主层条件使等变因子为一](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=44#L41)

### L46 besselKernel_besselU_mul

设 $\gamma'=u\gamma(u')^{-1}$、$y'=u_\infty y$，则 $(\gamma')_\infty^{-1}y'=u'_\infty\gamma_\infty^{-1}y$。第一个 Bessel 因子乘 $\chi_\mathcal U(u_f)^{-1}$。第二个因子经复共轭后乘 $\chi_\mathcal U(u'_f)$，因为字符值在单位圆上。故新核等于原核乘这两个相位的乘积。 [Lean 源码 · 对两个 Bessel 因子分别使用幺幂等变性](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=49#L46)

### L54 lintegral_classCutoff_mul_prod

设各 $w_v$ 左 $\mathcal U$ 不变。逐位展开 Haar 测度，将 $y_v$ 写成 $u_v$ 作用于商变量。在被积函数中，$w_v$ 不随 $u_v$ 改变，而 $\beta_c$ 沿全体 $u_v$ 的积分等于共体积 $\nu$。余下的积分是各位点商空间上的乘积，等于各 $w_v$ 的商积分之积。因此

$$
\int\beta_c(y)\prod_v w_v(y_v)\,dy
=\nu\prod_v\int_{\mathcal U_v\backslash G_v}w_v .
$$

[引用引理 · 类截断沿幺幂群的积分](/proof/notes?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean#l24-fillinglintegral_classcutoff_eq_unipcovolume) · [Lean 源码 · 展开 Haar 测度并提出共体积](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=58#L53)

## 绝对收敛及截断误差

### L64 amplitudeAbs_lt_top_and_cut_le

写 $n=\varrho+1$、$r=k+2n-1$、$f$ 为无穷位数，$\nu$ 为幺幂群共体积。对每个无穷位取截断对所提供的左幺幂不变上界 $A_v$ 和有限测度 $\mu_v$，置 $A(y)=\prod_v A_v(y_v)$，$\mu=\prod_v\mu_v$。上界控制完整和截断的 Bessel 向量，且

$$
A(z)\le\mu\{h:\text{每个 }z_vh_v\text{ 都在截断区域}\},\qquad
\mu_v(G_v)\int_{\mathcal U_v\backslash G_v} A_v\le b^{2r^3}|I_v|.
$$

[单个位点的非负上界及积分条件](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair)

固定 $y$ 并写 $z_\gamma=\gamma_\infty^{-1}y$。若给定 $h$ 满足每个 $(z_\gamma)_vh_v$ 在截断区域，则可选 $u\in\mathcal U_d(g)$，使 $u_\infty z_\gamma h$ 在框架盒中。用有理元 $\gamma u^{-1}$ 作为 $\gamma$ 在同一右幺幂陪集中的代表，它保留原来的有限约化。对所有 $(d,\gamma)$，把原权 $\beta_d(z_\gamma)$ 限制到截断指示集后使用框架计数引理。可取全体框架坐标的实空间，维数 $2fnr$，故对每个 $h$，权的总和至多 $b^{6 n^2(2fnr)}$。再对 $h$ 积分，把指示集的测度用来控制 $A(z_\gamma)$，得到

$$
\sum_{d,\gamma}\beta_d(z_\gamma)A(z_\gamma)
\le b^{12fn^3r}\prod_v\mu_v(G_v).
$$

[引用引理 · 截断点可移入框架盒](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l558-fillingexists_classunip_mul_mem_boxedpoints) · [引用引理 · 框架权计数](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l513-fillingtsum_classcutoff_box_le) · [Lean 源码 · 对移动点计数再积分](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=83#L70)

因为 $\|W(z)\|\le A(z)$，上一式直接给出一致点界。再将上一式乘以 $\beta_c(y)A(y)$ 并积分，用 $\beta_c$ 的轨道积分为 $\nu$，得到

$$
\sum_{d,\gamma}\int \beta_c(y)\beta_d(z_\gamma)A(y)A(z_\gamma)\,dy
\le \nu b^{12fn^3r+2fr^3}\,C_B,\qquad C_B=\prod_v|I_v|.
$$

Bessel 核的范数由 $A(y)A(z_\gamma)$ 控制，故右端有限给出绝对振幅和有限。 [Lean 源码 · 用轨道积分及位点上的积性上界](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=90#L83)

若完整核与截断核有差，则至少一个端点的某个位点上完整向量与截断向量不同。在该位点，上界的定义额外给出 $b^{-3r^3 f}$，对两种向量都成立。因此两个核之差的范数至多 $2 b^{-3r^3 f}A(y)A(z_\gamma)$。配上累计积分界及 $C_B\le b^{2kf}$，误差总和至多

$$
2\nu b^{f(12n^3r-r^3+2k)}
\le \tfrac12\nu b^{-k^3f}.
$$

最后用 $r^3-k^3\ge nr^2\ge12n^3r+2k+2$。其中第一步由 $r-k\ge n$，第二步由 $r\ge16n^2$、$k\le r$ 和 $n\ge1$。再用 $b\ge2$、$f\ge1$ 吸收系数 $2$。 [Lean 源码 · 核差非零时提取额外衰减并核对指数](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=106#L91)

[Lean 源码](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=106#L64)

### L110 summable_amplitude

每项振幅的范数不超过该项的绝对振幅。上一条说明绝对振幅的总和有限，所以向量振幅绝对可和，进而可和。 [Lean 源码 · 用非负范数和推出可和性](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=111#L108)

## 轨道换权与变换公式

### L119 hasSum_amplitudeSum_change_of_weight

设 $T$ 对两侧有理幺幂作用稳定，$\Delta=\mathcal U_c(g)\times\mathcal U_{c'}(g)$。它作用于有理项及无穷点的配对，公式为

$$
(u,u')\cdot(\gamma,y)=(u\gamma(u')^{-1},u_\infty y).
$$

类幺幂子群的定义保证有限约化类仍为 $(c,s,c')$，而稳定性保证仍在 $T$ 内。有理项的作用为置换，无穷点的作用为保 Haar 测度的左平移，所以乘积测度保留。核在这个作用下不变，因为两侧的字符在各自类幺幂子群上等于 $1$。原权 $\beta_c(y)\beta_{c'}(\gamma_\infty^{-1}y)$ 的轨道和为 $1$，因为两个截断和分别为 $1$。 [Lean 源码 · 构造保测作用、验证核不变和原权归一](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=141#L125)

设新权 $\varphi(\gamma,y)$ 非负可测，且轨道和也为 $1$。对任意轨道不变的非负函数，乘原权或新权后在乘积测度下的积分，都等于轨道测度下的积分。先用于核的范数。原权下的积分有限，所以新权下也可积。计数测度下每一点的质量为 $1$，因而每个 $\gamma$ 对应的积分都可积。再对核本身应用换权公式，并用 Fubini 将乘积积分展开，得到振幅和不变。最后将同一公式用于两个核之差的范数，保留原有误差界。 [Lean 源码 · 以商测度比较两个截断，再展开计数积分](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=158#L142)

[Lean 源码](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=158#L119)

### L163 amplitudeSum_move

设 $\sigma$ 是 $(c,t,c_1)$ 项，$\sigma'$ 是 $(c',t',c_1')$ 项，且两者在 Bessel 子群中。由项的乘法及取逆规则，

$$
\gamma\longmapsto\sigma\gamma(\sigma')^{-1}
$$

把 $(c_1,s,c_1')$ 项双射到 $(c,t s(t')^{-1},c')$ 项。前提保证这一步也保持 $T$。同时 $\sigma$ 的共轭将 $\mathcal U_{c_1}(g)$ 送到 $\mathcal U_c(g)$，因为 Bessel 子群正规化幺幂部分，且经过 $\sigma$ 的位置矩阵共轭后，主同余层仍是它自己。$\sigma'$ 给出右侧的同样对应。 [Lean 源码 · 用两次乘法和取逆建立项的双射及幺幂共轭](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=173#L160)

在源项上改用权 $\beta_c(\sigma_\infty y)\beta_{c'}(\sigma'_\infty\gamma_\infty^{-1}y)$。由刚才的两个共轭对应，其轨道和为 $1$。于是可在源和中换成这个权。再以 $y\mapsto\sigma_\infty y$ 换元，并按照有理项双射重编指标。题设的连续线性算子 $L$ 恰好将源核送到目标核，因此能通过积分和可和级数，得到目标振幅和等于 $L$ 作用于源振幅和。 [Lean 源码 · 先换权再对核施加线性映射](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=179#L174)

[Lean 源码](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=179#L163)

### L181 amplitudeSum_besselU_mul

给定有限整格中的幺幂点 $u,u'$，用有理幺幂逼近分别取得 $x,x'$。它们的类位置矩阵具有与 $u,u'$ 相同的约化，而且其有限幺幂字符也分别相同。对 $x,x'$ 使用上一条的振幅移动公式。稳定性保证 $T$ 配合这个移动，而 Bessel 核等变式给出算子 $L$ 只是乘相位 $\chi_\mathcal U(u)^{-1}\chi_\mathcal U(u')$。代入即得有限约化上的相应公式。 [引用引理 · 同时保持约化与相位的有理幺幂逼近](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l152-fillingexists_rat_approx_unipotentchar_eq) · [Lean 源码 · 用逼近点应用振幅移动](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=187#L181)

### L192 amplitudeSum_eq_zero_of_not_agrees

若 $\mathrm{Agrees}(s)$ 不成立，可取两个有限幺幂元 $u,u'$，满足 $\bar u s=s\bar u'$，但字符值不同。上一条作用后的有限类仍是 $s$，却把振幅和乘上 $\chi_\mathcal U(u)^{-1}\chi_\mathcal U(u')\ne1$。所以该振幅和等于自身乘一个异于 $1$ 的标量，只能为零。 [Lean 源码 · 用两种相位作用于同一有限类](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=194#L189)

### L201 amplitudeSum_besselS_one

取 $T$ 为有理 Bessel 子群，剩余类为 $1$。若有允许项 $\gamma$，主层与类代表的条件迫使 $c=c'$，并且 $\gamma\in\mathcal U_c(g)$。于是 $c\ne c'$ 时项集为空，和为零。若 $c=c'$，对换权公式取 $\varphi(\gamma,y)=1_{\gamma=1}\beta_c(y)$。在轨道和中，对每个 $u$，条件 $u\gamma(u')^{-1}=1$ 唯一确定 $u'=u\gamma$，仍在 $\mathcal U_c(g)$。因此轨道和只剩 $\beta_c$ 的归一化和，等于 $1$。 [引用引理 · 单位剩余类的 Bessel 项属于同一类幺幂子群](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l145-fillingeq_and_mem_classunip_of_bessels) · [Lean 源码 · 选择只保留单位项的轨道权](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=212#L198)

故只需计算单位项的 $(i,j)$ 振幅，即 $\int\beta_c(y)W_i(y)\overline{W_j(y)}\,dy$。两个函数的局部幺幂相位相消，故乘积在各无穷位的幺幂作用下不变。展开到商上，$\beta_c$ 贡献 $\nu$，各位点商积分由完整 Bessel 系统的正交归一性给出 $\delta_{i_v,j_v}$。于是结果为 $\nu$ 当且仅当 $i=j$，其余为零。 [完整 Bessel 向量的商积分正交性](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean#l10-besselsystemorthonormal) · [Lean 源码 · 提出共体积并逐位计算坐标内积](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=220#L212)

[Lean 源码](/?file=src%2FNew%2FFilling%2FAmplitudeSums.lean&view=source&end=220#L201)
