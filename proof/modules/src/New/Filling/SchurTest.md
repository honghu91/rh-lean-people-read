# 截断振幅的能量与 Schur 不等式

记 $o=\varrho$、$n=o+1$、$r=k+2o+1$，其中 $k$ 是正定部分的秩，$f$ 是无穷位数。记 $C_B=\prod_v |I_v|$ 为 Bessel 坐标数，$\nu$ 为幺幂共体积，$\tau=b^{kf/4}$。用 $A_T$ 和 $A_T^\flat$ 分别表示完整和截断 Bessel 函数得到的振幅和。下文把换函数的误差、顶层开胞腔的质量与 Schur 积分分别估计。 [数学证明 · 振幅和的绝对收敛与截断误差](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le)

体积比的可积上界来自框架行列式与 Hua 积分。 [数学证明 · 实位框架体积的可积上界](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l164-exists_kernel_framevolume_le)

将这些权推广到一个双陪集时，按格同余分组并平移参数，可以控制绝对振幅和。 [数学证明 · 薄双陪集的 Schur 估计](/proof/notes?file=src%2FNew%2FFilling%2FThinClasses.lean)

## 平方和与截断误差

### L20 Filling.energy

对类 $c,c'$ 与有限约化 $s$ 上的向量族 $A$，能量为

$$
\mathcal E_\Omega(A)=\nu^{-2}\sum_{c,c'}\sum_{s\in\Omega}\|A(c,s,c')\|^2.
$$

这里 $s$ 实际遍历有限约化群中落入 $\Omega$ 的元素。 [Lean 源码 · 定义归一化平方和](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=20#L17)

### L24 Filling.linkEnergy

记 $\operatorname{link}(\gamma)$ 为项的链接。对链接集合 $\mathcal R$，先在每个链接内把振幅相加，再对 $(c,c',s,\Lambda)$ 求平方和

$$
\sum_{c,c'}\sum_{s\in\Omega'}\sum_{\Lambda\in\mathcal R}
\bigl\|A_{T\cap\operatorname{link}^{-1}(\{\Lambda\})}(c,s,c')\bigr\|_{\mathrm e}^{\,2},
$$

其中下标集合指所有链接等于该 $\Lambda$ 的项，范数取值于 $[0,\infty]$，此定义中保留未除以 $\nu^2$ 的总和。 [Lean 源码 · 按链接分别求和与取范数](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=25#L22)

### L30 Filling.amplitudeSum_split

固定 $(c,s,c')$。$T$ 中对应的项被是否落在 $U$ 中分成两个互不相交的子族。两族振幅均绝对可和，所以拆开级数得到 $A_T=A_{T\cap U^{\mathrm c}}+A_{T\cap U}$。逐坐标成立即为向量族等式。 [数学证明 · 有理振幅绝对可和](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l110-summable_amplitude) · [Lean 源码 · 用不交并拆开振幅和](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=32#L30)

### L35 Filling.energy_add_le

给定 $\varepsilon>0$。三角不等式与 $(\sqrt{\varepsilon}\|A\|-\|B\|/\sqrt{\varepsilon})^2\ge0$ 给出

$$
\|A+B\|^2\le(1+\varepsilon)\|A\|^2+(1+\varepsilon^{-1})\|B\|^2.
$$

逐项乘 $\nu^{-2}$ 后求和，即得同样系数下的能量界。 [Lean 源码 · 对范数的交叉项使用 Young 不等式](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=38#L35)

### L43 Filling.energy_sub_cut_le

由可和性，$A_U-A_U^\flat$ 可写成核差的加权积分之和。先用三角不等式，把各 $c'$ 上振幅差的范数用相应核差的非负积分和控制。固定 $c,s$，对 $c'$ 求和时，已有截断引理将此总和控制在 $\nu b^{-k^3 f}/2$。因为非负量的平方和至多为和的平方，

$$
\mathcal E_\Omega(A_U-A_U^\flat)
\le \#\{\text{类}\}\,|G_{\rm res}|\,b^{-2k^3 f}/4.
$$

每个剩余域上的 $\mathrm{GL}_r$ 包含于所有 $r$ 阶矩阵。两个层素数各有 $f$ 个选定的位，因此 $|G_{\rm res}|\le g^{fr^2}\le b^{23fr^2}$。由 $r\le2k$ 与 $k\ge1000(2n)^9$，有 $2k^3-23r^2\ge 2k^2(k-46)\ge30$。类数又至多为 $D_1=|\overline{\mathcal S}|\#\{\text{类}\}C_B$，因为两个额外因子均至少为 $1$。所以能量至多 $b^{-30}D_1$。 [数学证明 · 固定两项指标后的核差总和](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le) · [Lean 源码 · 合并类求和、有限群大小和衰减幂次](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=58#L43)

## 项类大小与顶层质量

### L65 Filling.classSize

记 $M_0=|\overline{\mathcal S}|\#\{\text{类}\}/N^{kf}$，$D$ 为主能量，$D_1$ 为 Bessel 能量。层 $j$ 上用于控制项类的大小为

$$
a_j(x)=\tau^2\sqrt{\frac{D_j}{M_0g^{2\min(o,j)kf}x^{k+1}}},
\qquad
D_j=\begin{cases} D,&j=n,\\ \tau^{13-32j}D_1,&j\le o.\end{cases}
$$

后续把 $x$ 取为顶层判别量的各位范数之积，或低层非零主子式的范数。 [Lean 源码 · 定义项类的显式上界](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=67#L63)

### L72 Filling.IsNear.le_classSize_and_cellMass_le

设 $\gamma$ 为近项，$z_v=|\Phi_v(\mathfrak g(\gamma))|$，$x=\prod_v z_v\ge1$。各 $z_v$ 严格为正。令 $a=a_n(x)$。近项的最高主子式平方至多 $b^{11n^3}$，而 $0\le z_v\le |\Phi_v(D_n(\gamma))|^2$，所以 $x\le b^{11n^3 f}$。可容许性给出 $D\ge\tau^{44} D_1$，且 $D_1/M_0=C_B N^{kf}\ge1$。于是

$$
a\ge b^{-f(46ok+11n^3(k+1))/2}\ge b^{-k^3 f}.
$$

最后一步可用 $k\ge46o$、$k\ge22n^3$，它们使括号内两项各至多 $k^2$。 [数学证明 · 近项的主子式估计](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l302-fillingisnearnorm_map_leadingminor_le) · [Lean 源码 · 将能量下界和子式上界代入根号](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=87#L72)

接着求各位开胞腔质量 $\mathcal M_v$ 之积。记 $H=10^5n^4$，$u_{va}=|\kappa_v|^{2(o-a)}/N$，$P=\prod_{v,a}u_{va}^{k+2(o-a)}$。实位框架的判别量为 $G_v=(\prod_a u_{va})^2 z_v$。写 $c_G$ 为开胞腔常数，$d_B=\prod_v\deg_v$，则代入实位质量公式得到

$$
\prod_v\mathcal M_v=
\frac{C_B^2\,2^{(k-1)f}b^{18n^3 H f}}
     {d_B c_G^f x^{H+k-1}}
\prod_{v,a}u_{va}^{-2(H+k-1)} .
$$

[数学证明 · 实位框架的判别量换算](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l233-fillinggramdiscreal_realframegram_rattoinf) · [开胞腔质量的局部公式](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l44-cellmass)

设 $p_*=\mathrm{packetConst}$，$V_f=\operatorname{vol}(\widehat{\mathcal O})$，$\delta=\mathrm{rd}_E$。可容许性给出 $p_*\le(1+b^{-9})D d_B c_G^f V_f^{-n}(\nu P/C_B)^2$。将质量乘积除以目标值 $(\nu a/2)^2$ 后，用这个不等式消去 $D d_B c_G^f\nu^2/C_B^2$ 的倒数。所得比值至多

$$
\frac{4(1+b^{-9})\,2^{(k-1)f}b^{18n^3Hf}}{\tau^4}
\frac{M_0g^{2okf}}{p_* V_f^n}\,
x^{2-H}\prod_{v,a}u_{va}^{\,2(2(o-a)+1-H)}.
$$

利用 $p_*=|\overline{\mathcal S}|\#\{\text{类}\}g^{fo(2k+2o+1)}c_*$、$V_f=(\delta/2)^{-f}$，以及
$c_*=\bigl((2\pi)^k\delta^{1/2-k}/((k-1)! N^k)\bigr)^f$，有

$$
2^{(k-1)f}\frac{M_0g^{2okf}}{p_* V_f^n}
=\left(\frac{(k-1)!\,\delta^{k+n-1/2}}
{2^{n+1}\pi^k\,g^{o(2o+1)}}\right)^{\! f}.
$$

[数据的质量条件与包常数](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l271-fillingbesseldegree "从这组定义或引理的第一条中文小节开始") · [局部 Siegel 常数](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l161-fillingsiegelconst) · [引用引理 · 有限整数阿代尔的体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq)

现在 $x^{2-H}\le1$，$u_{va}\ge 1/N$，且 $2(2(o-a)+1-H)$ 介于 $-2H$ 与 $0$ 之间。因此所有框架尺度因子的乘积至多 $N^{2Hnf}\le b^{120Hn^2 f}$。由 $\delta\ge1$、$k\ge n$ 和数据的大小条件 $k\delta\le b^{1/1000}$，阶乘和根判别式因子满足

$$
(k-1)!\delta^{k+n-1/2}\le (k\delta)^{k+n}\le b^{k/500}.
$$

分母中的 $2^{n+1}\pi^kg^{o(2o+1)}$ 至少为 $1$。又 $H(18n^3+120n^2)\le 3\cdot10^6n^7\le k/2$，这里用 $n\ge10$ 与 $k\ge1000(2n)^9$。最后 $\tau^4=b^{kf}$，故该比值至多 $8b^{-kf/3}\le1$。这就证明 $\prod_v\mathcal M_v\le(\nu a/2)^2$。 [Lean 源码 · 展开质量公式并对数比较各因子](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=99#L88)

[Lean 源码](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=99#L72)

## 配对权与平均

### L103 Filling.boxCutoff

记 $\mathcal B$ 为装入框架盒且满足截断条件的点集。盒截断 $\beta_c^0=1_{\mathcal B}\beta_c$ 把类截断限制在 $\mathcal B$ 上。 [Lean 源码 · 取框架盒的指示函数](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=103#L101) · [盒内点的条件](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l106-fillingboxedpoints)

### L107 Filling.schurWeight

记 $\Delta_v(y_v)$ 为实位的框架体积。令 $z=\gamma_\infty^{-1}y$，Schur 权为

$$
w_{c,\gamma}(y)=\beta_c^0(z)\prod_v
\left(\frac{\Delta_v(y_v)}{\Delta_v(z_v)}\right)^{k+n}.
$$

正性保证每个比值都有定义。 [Lean 源码 · 用逆移点的截断乘以体积比](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=108#L105) · [引用引理 · 框架体积严格为正](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l138-framevolume_pos)

### L114 Filling.schurIntegral

设 $K(y)=\prod_v\|W_v^\flat(y_v)\|^2$。Schur 积分为

$$
J(c,c',\gamma)=\int_{G_\infty}\beta_c^0(y)K(y)w_{c',\gamma}(y)\,dy.
$$

其中第一个端点保留 Bessel 范数的平方，第二个端点贡献截断和体积比。 [Lean 源码 · 定义带权的非负积分](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=115#L112)

### L121 Filling.inCut_of_besselKernel_ne_zero

截断核是 $y$ 端和 $\gamma_\infty^{-1}y$ 端的张量，范数等于这两端所有实位 Bessel 范数相乘。核非零，故每个因子非零。对每个因子使用截断 Bessel 向量的支撑条件，即知两个端点在每个无穷位均处于截断区域。 [Lean 源码 · 由乘积非零得到各位的支撑条件](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=123#L120)

### L125 Filling.measurable_boxCutoff

框架向量范数给出的盒、以及 Bessel 大小给出的截断集均可测。类截断 $\beta_c$ 可测，所以乘盒内点的指示函数仍可测。 [Lean 源码 · 展开盒及厚度限制后组合可测性](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=126#L125)

### L128 Filling.measurable_schurWeight

逆移 $y\mapsto\gamma_\infty^{-1}y$ 连续，框架体积由连续矩阵运算和取范数得到且严格为正。两端体积的比值及其幂都可测。再乘逆移点处的盒截断，得到 Schur 权可测。 [Lean 源码 · 由逆移、体积比与截断的可测性推出](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=129#L128)

### L131 Filling.amplitudeAbs_sq_le

将 $J(c',c,\gamma^{-1})$ 的积分变量换成 $z=\gamma_\infty^{-1}y$。左 Haar 测度不变，使这个积分与 $J(c,c',\gamma)$ 现在共享变量 $y$。两个被积函数的体积比互为倒数。若绝对振幅的被积函数非零，则两端的核均满足截断条件，两端的类截断也非零。盒分割的支撑条件因而使两端都在盒内。在这些点上两个 Schur 被积函数的乘积恰为绝对振幅被积函数的平方。若绝对振幅被积函数为零，所需的逐点不等式直接成立。由非负积分的 Cauchy–Schwarz，

$$
\mathrm{amplitudeAbs}(c,c',\gamma)^2\le
J(c,c',\gamma)J(c',c,\gamma^{-1}).
$$

[引用引理 · 非负积分的 Cauchy–Schwarz](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l46-sq_lintegral_le) · [Lean 源码 · 在非零支撑上消去两个体积权](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=140#L131)

### L145 Filling.lintegral_boxCutoff_le_of_average

令 $U=\prod_v\mathcal U_v^0$，$\Gamma$ 为 $\mathcal U_c^0(g)$ 在这里的像。设非负可测函数 $F$ 左 $\Gamma$ 不变。设 $s:X\to U$ 可测，$m(B)\ge1$，且对每个 $u\in U$、$y$ 在盒内，

$$
\int_B F(u s(x)y)\,dm(x)\le C.
$$

类截断可写为 $p\omega$，其中 $\sum_{\lambda\in\Gamma}p(\lambda y)=1$，$\omega$ 左 $U$ 不变。盒内点集也左 $U$ 不变，$K=\prod_v\|W_v^\flat\|^2$ 因 Bessel 相位的模为 $1$ 而左 $U$ 不变。按 $U$ 的轨道展开 Haar 测度，外层固定代表 $y$，内层只需估计 $I(y)=\int_U p(uy)F(uy)\,du$，再乘 $\omega(y)1_{\mathcal B}(y)K(y)$。 [Lean 源码 · 选离散子群截断并展开轨道测度](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=160#L145)

固定 $t\in U$。因 $U$ 幺模，$I(y)=\int_U p(ut y)F(ut y)\,du$。插入 $\sum_\lambda p(\lambda u y)=1$，在第 $\lambda$ 项换元 $u\mapsto\lambda u$。$F$ 的左 $\Gamma$ 不变性让 $F(\lambda^{-1}ut y)=F(ut y)$，而 $\sum_\lambda p(\lambda^{-1}ut y)=1$。于是

$$
I(y)=\int_U p(uy)F(ut y)\,du .
$$

取 $t=s(x)$，对 $B$ 积分并交换两次非负积分。对盒内的 $y$，由 $m(B)\ge1$ 与平均假设得到 $I(y)\le C\int_U p(uy)\,du$。代回外层积分，得到

$$
\int \beta_c^0 K F\le C\int\beta_c^0 K\le C\int\beta_c K\le C\,\nu C_B .
$$

最后一式把类截断的轨道积分换成共体积，并使用每个无穷位截断 Bessel 向量的商空间平方积分至多 $|I_v|$。 [Lean 源码 · 移动截断、交换积分并使用平均界](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=169#L160) · [数学证明 · 类截断提出共体积](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l54-lintegral_classcutoff_mul_prod)

[Lean 源码](/?file=src%2FNew%2FFilling%2FSchurTest.lean&view=source&end=169#L145)
