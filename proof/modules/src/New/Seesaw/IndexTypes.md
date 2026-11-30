# 层素数、局部特征标与提升空间的指标

固定一组可容许数据。写 $X=\log x$、$W=\log x_1$、$B=\log b$、$M=M_\omega$、$g=g_0g_1$。域 $E$ 有 $f$ 个无穷位点，记它们的集合为 $\Phi$。辅助素数 $g_0,g_1$ 决定局部特征标的支撑，而层素数 $N$ 的对数按名义权专门选取，用来抵消行高中的主项。 [数据的尺度与素数条件](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [数学证明 · 尺度的统一估计](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean)

名义权与提升的整数权之间的差来自逐位点取整和提升间隙。 [数学证明 · 权差的加性界及取对数后的误差](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l51-datalog_w_le)

从剩余域特征标构造全局特征标时，需要核对整范数一元上的相容性。 [数学证明 · 为什么相容性足以延拓](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l82-autcharexists_hasweight_of_prod_eq_one)

## 不同理想与根判别式

### L19 Data.hasLogBound_varpi

写 $A=3^{\lfloor\log_3 s\rfloor+5}2^s$，于是 $N_1=AN_0$。由于 $A$ 的素因子已经整除 $N_0$，圆分多项式满足 $\Phi_{N_1}(Z)=\Phi_{N_0}(Z^A)$。给定无穷位 $v$，取 $\xi=\Phi_v(\zeta)$，则 $\xi$ 是本原 $N_1$ 次单位根，$\xi^A$ 是本原 $N_0$ 次单位根。链式法则和 $|\xi|=1$ 给出

$$
v(\varpi)=\sqrt d\,|\Phi_{N_1}'(\xi)|
=\sqrt d\,A\,|\Phi_{N_0}'(\xi^A)|.
$$

这里第一步用绝对不同的生成元与相对不同的生成元之间的关系。圆分多项式在本原根处的导数非零。由常数 $C=P.c$ 的定义，$|\log|\Phi_{N_0}'(\xi^A)||\le C$，且 $\frac12\log d\le C$。倍率的界给出 $11X\le\log A\le11X+\frac15\log B$。用 $100\log B\le X$ 及 $10^{12}C\le\log B$ 便有 $10X\le\log v(\varpi)\le12X$。 [数学证明 · 不同生成元绝对值的比较](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l364-parametersinfiniteplace_apply_varpi) · [数学证明 · 倍率估计](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l151-位点倍率的界) · [Lean 源码 · 展开圆分多项式并估计其导数](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=27#L19)

### L30 Data.hasLogBound_rootDisc

令 $\Delta=\operatorname{rd}(E)$。不同理想的范数恒等式给出 $\Delta^f=\prod_{v\in\Phi}v(\varpi)$。上一条把右侧的每个因子夹在 $x^{10}$ 与 $x^{12}$ 之间，于是 $x^{10f}\le\Delta^f\le x^{12f}$。由于 $f>0$，取正实 $f$ 次根便得 $x^{10}\le\Delta\le x^{12}$。 [数学证明 · 不同生成元的范数恒等式](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l358-parametersprod_varpi_eq_rootdiscr_pow) · [Lean 源码 · 将逐位点估计传给根判别式](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=33#L29)

## 确定剩余域与局部特征标

### L37 Data.piGBar

将 $\pi_G\in\mathcal O_K$ 嵌入 $\mathcal O_E$ 再取 CM 共轭，所得整数记为 $\bar\pi_G$。它的素因子用来指定辅助素数处的局部层。 [Lean 源码 · 整数环的嵌入与共轭](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=37#L35)

### L41 Data.IsChosen

有限位点 $w$ 被选定，当且仅当其素理想含有 $\bar\pi_G$，也就是该位点除尽这个整数。 [Lean 源码 · 以整元是否落在素理想中定义](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=41#L39)

### L45 Data.ChosenPlace

对 $i\in\{0,1\}$，在选定位点中再要求素理想含 $g_i$，得到第 $i$ 个辅助素数上方的选定位点类型。 [Lean 源码 · 同时筛选 $\bar\pi_G$ 与 $g_i$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=45#L43)

### L47 Data.piGBar_mul_star

将 $\pi_G\overline{\pi_G}=g_0g_1$ 从 $\mathcal O_K$ 送入 $\mathcal O_E$。嵌入与 CM 共轭可交换，而选定位点的定义用的是 $p_G=\overline{\pi_G}$ 在 $\mathcal O_E$ 中的像，因此 $p_G\overline{p_G}=g$。 [Lean 源码 · 选定位点及范数恒等式](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=48#L35)

### L50 Data.piG_ne_zero

$g_0,g_1$ 都是正素数。若 $\pi_G=0$，则 $\pi_G\overline{\pi_G}=g_0g_1$ 的左侧为零，右侧严格为正。因此 $\pi_G\ne0$。 [Lean 源码 · 由范数的非零性推出](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L50)

### L52 Data.piGBar_ne_zero

共轭是自同构，且 $\mathcal O_K\hookrightarrow\mathcal O_E$ 单射。两者都保持非零性，因此 $p_G\ne0$。 [Lean 源码 · 嵌入与共轭保非零](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L52)

### L54 Data.exists_cofactor

给定 $i\in\{0,1\}$，取 $c=g_{1-i}$。由 $p_G\overline{p_G}=g_0g_1$ 得 $p_G\overline{p_G}=g_ic$。两颗素数互异，所以 $\gcd(g_i,c)=1$。 [Lean 源码 · 取另一颗素数作余因子](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=55#L54)

### L57 Data.isChosen_iff

若有限位点 $w$ 的素理想含 $p_G$，也含 $p_G\overline{p_G}=g_0g_1$。由素理想性质，它至少含一颗 $g_i$。反过来，存在同时含 $p_G$ 和某个 $g_i$ 的条件直接包含 $p_G\in w$，即选定位点的定义。 [Lean 源码 · 在素理想中分解乘积](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=58#L57)

### L62 Data.q_eq_g

假设 $w\mid g_i$。数据给出 $g_i\equiv1\bmod N_1d$，所以 Frobenius 元的圆分分量和二次域分量都为 $1$。由剩余次数等于 Frobenius 的阶，得到剩余次数为 $1$，即 $q_w=|\kappa(w)|=g_i$。 [数学证明 · Frobenius 的阶给出剩余域大小](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l158-parametersq_eq_of_modeq_one) · [Lean 源码 · 将该结果用于 $g_i$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=63#L60)

### L65 Data.finite_isChosen

选定位点正是包含非零主理想 $(p_G)$ 的非零素理想。Dedekind 整环中非零理想只有有限多个素理想因子，因此这些位点组成有限集。 [Lean 源码 · 将位点条件改写为主理想的有限因子集合](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=66#L65)

### L70 Data.exists_residue_char_of_order

若 $w$ 是选定位点，取满足 $w\mid g_i$ 的 $i$。有限域乘法群 $\kappa(w)^\times$ 是 $g_i-1$ 阶循环群，而 $M^2\mid g_i-1$。任选生成元，把它映到一个本原 $M^2$ 次复单位根。该赋值延拓为整个乘法群的特征标 $T_w$，其阶为 $M^2$。在零处取值为零，可视为 Lean 的剩余域乘法特征标。 [Lean 源码 · 用剩余域大小和整除条件构造特征标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=72#L68)

### L76 Data.ω

在每个选定位点选取上一步的 $T_w$，定义 $\omega_w=T_w^M$。在其余位点取平凡特征标。 [Lean 源码 · 选定一个阶为 $M^2$ 的特征标并取 $M$ 次幂](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=76#L74)

### L79 Data.orderOf_ω

在选定位点，$\operatorname{ord}(T_w)=M^2$。由幂的阶公式，

$$
\operatorname{ord}(\omega_w)=\operatorname{ord}(T_w^M)
=\frac{M^2}{\gcd(M^2,M)}=M.
$$

[Lean 源码 · 从阶的公式得到恰为 $M$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=80#L78)

### L82 Data.omega_eq_one_of_not_isChosen

若 $w$ 不在选定位点集合中，定义 $\omega$ 时所取的分支为 $\omega_w=1$。 [Lean 源码 · 代入平凡分支](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L82)

### L84 Data.omega_zpow_mul_pow_eq_one

设 $\psi_w=1$，且 $n\in\mathbb Z$。若 $w$ 被选定，则 $\omega_w$ 的阶为 $M$，故 $(\omega_w^n\psi_w)^M=(\omega_w^M)^n=1$。其余位点上 $\omega_w=1$，等式同样成立。 [Lean 源码 · 分选定与平凡两种情况](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=85#L84)

## 从局部数据得到范数一环面的自守特征标

### L89 Data.exists_char_hasWeight

给定自然数 $a,n$，要构造权 $v\mapsto-a w_0(v)$、驯部分为 $\omega^n$ 的自守特征标。驯部分只支撑在有限个选定位点。自守特征标延拓引理还要求对每个 $u\in\mathcal O_E$ 且 $u\bar u=1$，无穷权与有限驯部分的乘积为 $1$。 [引用引理 · 整范数一元上的兼容条件](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l82-autcharexists_hasweight_of_prod_eq_one)

这样的 $u$ 是单位根，因为各复嵌入下的模都为 $1$。所以 $u=\zeta^k$，特别地 $u^{N_1}=1$。在任一选定位点，$\omega_w$ 的值是在另一特征标的值上取 $M$ 次幂。又 $N_1\mid M$，故 $\omega_w(u\bmod w)=T_w((u\bmod w)^M)=1$。于是有限部分的乘积为 $1$。 [引用引理 · 整范数一元是单位根](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l28-pow_torsionorder_eq_one) · [数学证明 · 单位根都是 $\zeta$ 的幂](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l239-parametersexists_zeta_pow_eq) · [数学证明 · 模数的整除关系](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l71-parametersn₁_mul_d_dvd_m_omega)

权 $w_0(v)$ 形如 $b_i+h_2$，其中两个 $b_i$ 都是 $N_1$ 的倍数。因 $\Phi_v(u)^{N_1}=1$，无穷部分化为

$$
\prod_{v\in\Phi}\Phi_v(u)^{-a w_0(v)}
=\left(\prod_{v\in\Phi}\Phi_v(u)\right)^{-a h_2}
=\operatorname{Nm}_{E/K}(u)^{-a h_2},
$$

最后的范数按 $K\hookrightarrow\mathbb C$ 取像。$\zeta$ 在 $K$ 上的极小多项式是圆分多项式 $\Phi_{N_1}$，而 $N_1>2$，故它次数为偶数、常数项为 $1$。因此 $\operatorname{Nm}_{E/K}(\zeta)=1$，从而 $\operatorname{Nm}_{E/K}(u)=1$。两部分相乘满足延拓条件，所求特征标存在。 [权与取整的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l88-dataroundup "从这组定义或引理的第一条中文小节开始") · [数学证明 · CM 型上的乘积是相对范数](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l249-parametersprod_phi_eq_norm) · [Lean 源码 · 验证有限与无穷两部分并延拓](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=97#L87)

### L101 Data.muFlat

在自守特征标的存在性引理中取 $(a,n)=(1,0)$，选一个权 $-w_0$、驯部分平凡的范数一环面特征标，记为 $\mu^\flat$。 [Lean 源码 · 从存在性选择固定特征标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=101#L99)

### L105 Data.χ

取 $(a,n)=(0,1)$，选一个无穷权为零且驯部分为 $\omega$ 的自守特征标，记为 $\chi$。 [Lean 源码 · 选择指定驯部分的自守特征标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=105#L103)

### L108 Data.muFlat_hasWeight

取兼容性定理中的 $(a,n)=(1,0)$，得到权 $-w_0$、驯部分 $\omega^0=1$ 的自守特征标。选择其中一个，即 $\mu^\flat$。 [Lean 源码 · 定义 $\mu^\flat$ 并取出其权与驯部分](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=108#L99)

### L111 Data.chi_hasWeight

取 $(a,n)=(0,1)$，得到权 $0$、驯部分 $\omega^1=\omega$ 的自守特征标，选择其中一个作 $\chi$。 [Lean 源码 · 定义 $\chi$ 并取出其权与驯部分](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=111#L103)

### L115 Data.Pair

一份配对参数包含整数 $1\le z\le t$、自守特征标 $\nu$ 及无穷权 $-c(v)$。要求每个 $c(v)$ 在 $z$ 与 $4b$ 之间，且驯部分在每个非选定位点取平凡特征标。 [Lean 源码 · 配对参数的权、范围和驯支集](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=122#L113)

### L126 Data.rowParameter

以 $i=0$ 起编号。若 $i<k-1$，第 $i$ 项为 $\lfloor k/2\rfloor-1-i$。其余项为 $h_2-w_{i+2-k}(v)$，即该级去掉半间隙后的权的相反数。 [Lean 源码 · 两段定义行参数的各项](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=126#L124)

## 选取层素数

### L128 周期常数的界

记 $c_K=\mathrm{chowlaSelbergConst}(d)$。由于 $\Omega=e^{c_K}(2\pi/\Delta)$，

$$
\log\Omega=c_K+\log(2\pi)-\log\Delta .
$$

$|c_K|\le C$、$10X\le\log\Delta\le12X$，且 $0\le\log(2\pi)\le\log 8$。故 $-C-12X\le\log\Omega\le C+\log8-10X$。由尺度条件可得 $C\le X$ 且 $C+\log8\le10X$，所以 $e^{-13X}\le\Omega\le1$。 [周期常数的定义](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l87-parametersbigomega) · [Lean 源码 · 用 $C$ 和根判别式的界](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=129#L128)

### L133 Data.logLevelTarget

层素数所用的对数目标为
$\lambda=m f^{-1}\sum_{v\in\Phi}\log w_{\rm nom}(v)+(m-1)\log(g\,\operatorname{rd}(E)/(2\pi))-\frac{15}{2}\log b$。
前一项用各位点名义权的平均对数，第二项用辅助素数乘积与根判别式，末项给出下调余量。 [Lean 源码 · 从名义权、范数及尺度定义对数目标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=134#L131)

### L137 Data.logLevelTarget_mem_Icc

设 $G_0=\log(g\Delta/(2\pi))$，$\bar w=f^{-1}\sum_{v\in\Phi}\log w(v)$，其中 $w$ 是实际用于素数和的名义权。由 $e^{20B}\le g\le e^{22B}$、$10X\le\log\Delta\le12X$ 及 $B\ge10^{12}X$，得到 $2B\le G_0\le27B$。名义权为 $a/x$ 或 $a/x_1$。由 $xb\le a\le xb+N_1$ 和 $N_1\le xb$，以及 $x_1\ge x$、$B\ge10^6 W$，可得 $1\le w(v)\le 2b\le b^2$，所以 $0\le\bar w\le2B$。 [数学证明 · 辅助素数的乘积界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l165-辅助素数乘积的界) · [名义权的公式及其上下界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l14-datanominalweight_mem_icc "从这组定义或引理的第一条中文小节开始")

将这两个区间代入目标

$$
\lambda=m\bar w+(m-1)G_0-\tfrac{15}{2}B.
$$

下界为 $(2m-\frac{19}{2})B\ge mB$，因为 $m\ge10000$。上界为 $2mB+27(m-1)B-\frac{15}{2}B\le29mB$。 [Lean 源码 · 目标公式和区间证明](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=141#L131)

### L145 Data.N

可容许数据保证对每个 $U\in[100B,2^s]$，有一颗 $N\equiv1\bmod M^2$ 的素数，其对数在 $[U,U+\sqrt B]$。取 $U=\lambda$。下端满足 $100B\le mB\le\lambda$。上端用 $2^s=m^{22}$，而 $B\le e^{X/100}$、$m\ge e^{X/2}$，故 $29B\le m^{21}$，从而 $\lambda\le29mB\le2^s$。所以可以选取上述素数。 [数学证明 · 二幂与 $m$ 的关系](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l148-二次幂与-m-的关系) · [数学证明 · 短窗口内存在同余素数](/proof/notes?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean#l69-exists_prime_modeq_one_log_mem) · [Lean 源码 · 把 $\lambda$ 送入窗口并选取 $N$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=146#L143)

### L149 Data.N_prime

选取 $N$ 时的存在命题把素性作为首项条件。取出这一项，得到 $N$ 是素数。 [Lean 源码 · 取出选取结论中的素性](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=149#L143)

### L151 Data.N_modEq_one

选出的 $N$ 满足 $M^2\mid N-1$，而 $N_1d\mid M$，所以 $N_1d\mid N-1$，即 $N\equiv1\bmod N_1d$。 [数学证明 · 导子整除 $M$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l71-parametersn₁_mul_d_dvd_m_omega) · [Lean 源码 · 将同余降到导子](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=152#L151)

### L157 Data.log_N_mem_window

由选取 $N$ 的最后一项条件直接得到 $\lambda\le\log N\le\lambda+\sqrt B$。行高中 $mA(\bar w+G_0)$ 的消去用的是这里的下界。 [Lean 源码 · 提取短窗口上下界](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=158#L154) · [数学证明 · 层贡献如何抵消行高的主项](/proof/grh#行高与层素数的选取)

### L161 Data.log_N_mem_Icc

由 $\log N\ge\lambda$ 得 $\log N\ge mB$。另一边，$B\ge1$、$m\ge1$ 给出 $\sqrt B\le mB$，于是 $\log N\le29mB+\sqrt B\le30mB$。 [Lean 源码 · 把短窗口装入统一尺度区间](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=162#L160)

### L164 层素数对数的指数界

把区间 $mB\le\log N\le30mB$ 与 $e^{X/2}\le m\le2e^{X/2}$ 合并，得到

$$
e^{X/2+\log B}\le\log N\le60e^{X/2+\log B}\le e^{X/2+\log B+32}.
$$

这是对 $\log N$ 本身的指数界。 [Lean 源码 · 将区间包装成对数尺度实例](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=165#L164)

### L167 层素数的素性实例

将已经得到的命题 $N$ 是素数登记为实例，使后续的有限域和分裂构造可直接使用。 [Lean 源码 · 素性实例](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L167)

### L169 层素数的指数下界

由 $m\ge10000$ 及 $B>0$，有 $\log N\ge mB\ge101B$。对两边取指数即得 $N\ge e^{101B}$。 [Lean 源码 · 由 $\log N$ 的下界得到 $N$ 的下界](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=170#L169)

### L173 Data.exists_pi_mul_star

由于 $4\mid N_1d$，有 $N\equiv1\bmod4$。费马两平方和定理给出自然数 $a,b$，使 $N=a^2+b^2$。此外 $E$ 含本原 $5040$ 次单位根，整环中有 $\mathbf i$ 满足 $\mathbf i^2=-1$、$\bar{\mathbf i}=-\mathbf i$。取 $\pi=a+b\mathbf i$，则

$$
\pi\bar\pi=(a+b\mathbf i)(a-b\mathbf i)=a^2+b^2=N.
$$

[Mathlib 源码 · 费马两平方和定理](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/SumTwoSquares.lean#L29-L35) · [引用引理 · 整数环中的 $\mathbf i$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lean 源码 · 构造 $\pi$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=175#L172)

### L178 Data.π

从范数存在性引理中固定一个满足 $\pi\bar\pi=N$ 的整数 $\pi\in\mathcal O_E$。其素分解确定列层用的分裂位点。 [Lean 源码 · 选择范数为 $N$ 的整数](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=178#L177)

### L182 Data.π_mul_star

固定上述构造给出的一个 $\pi$。其选取条件正是 $\pi\bar\pi=N$。 [Lean 源码 · 选择整元并取出范数恒等式](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=182#L177)

## 提升特征标及基的指标集

### L186 Data.TameChar

驯特征标数据给出一个无穷权为零的自守特征标及其驯部分 $\psi_w$，并指定有限位点集 $Q$。$\psi_w$ 在 $Q$ 外平凡，$Q$ 与其共轭不交，且各位点范数之积与 $g_0g_1N$ 互素。 [Lean 源码 · 权、驯支集、共轭不交和互素条件](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=192#L184)

### L195 Data.TameChar.levelNorm

将 $Q$ 中每个位点的剩余域基数 $q_w$ 相乘，所得正整数称为此驯特征标的层范数。空集给出乘积 $1$。 [Lean 源码 · 对附加位点的剩余域基数取积](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=195#L194)

### L199 Data.Twist

扭转在驯特征标数据上再要求每个 $w\in Q$ 的驯分量 $\psi_w$ 都非平凡。于是 $Q$ 恰好记录非平凡驯分量的支集。 [Lean 源码 · 附加支集内逐点非平凡的条件](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=199#L197)

### L201 平凡扭转

取自守特征标 $1$、位点集合 $Q=\varnothing$、驯部分恒为 $1$。权为零，集合外平凡。集合内非平凡、集合与共轭不交两项条件对空集自动成立，且位点范数的空积为 $1$，与 $gN$ 互素。于是得到扭转的单位元。 [Lean 源码 · 驯特征标与扭转的条件及平凡例](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=201#L184)

### L203 从扭转取得驯特征标

扭转在驯特征标数据上附加了驯部分在 $Q$ 内逐点非平凡的条件。取底层数据即得到同一自守特征标及同一支撑，满足所有驯特征标条件。 [Lean 源码 · 取扭转的底层驯特征标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=206#L197)

### L206 Data.TameChar.one

将扭转的单位元视作驯特征标，得到处处平凡的自守特征标、空位点集和驯部分恒等元。 [Lean 源码 · 取单位扭转的底层数据](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=206#L205)

### L210 Data.μ₀

令 $\upsilon$ 为分裂特征标在范数一环面上的限制，$h$ 为权间隙。平凡扭转时第 $j$ 级的特征标定义为 $\mu_j^0=\mu^\flat(\upsilon^{-h}\chi)^j$。 [Lean 源码 · 用两份特征标和间隙组成基准特征标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=210#L208)

### L213 Data.mu₀_hasWeight

分裂特征标在 $U(1)$ 上的限制 $\upsilon$ 具有常权 $1$ 和平凡驯部分。因此 $\upsilon^{-h}\chi$ 的权为 $-h$，驯部分为 $\omega$。取 $j$ 次幂，再乘以 $\mu^\flat$，得到

$$
\mu_j^0=\mu^\flat(\upsilon^{-h}\chi)^j,\qquad
\operatorname{wt}(\mu_j^0)(v)=-w_0(v)-jh=-w_j(v),
\qquad \operatorname{tame}(\mu_j^0)=\omega^j.
$$

这里用乘法时权相加、驯部分相乘，以及 $w_j(v)=w_0(v)+jh$。 [引用引理 · 权与驯部分的乘法](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l54-autcharhasweightmul) · [引用引理 · 权与驯部分的取幂](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l61-autcharhasweightzpow) · [引用引理 · 分裂特征标在 $U(1)$ 上的权](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l43-weildataupsilonu1_hasweight) · [Lean 源码 · 计算 $\mu_j^0$ 的权和驯部分](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=215#L208)

### L218 Data.liftChar

给定驯特征标 $\vartheta$，在第 $j$ 级将基准特征标乘 $\vartheta$，即使用 $\mu_j^0\vartheta$。 [Lean 源码 · 在该级引入共同扭转](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=218#L217)

### L222 Data.liftTamePart

第 $j$ 级每处的驯分量是 $\omega_w^j$ 与扭转的驯分量 $\psi_w$ 的乘积。 [Lean 源码 · 在各位点逐项相乘](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=222#L220)

### L224 Data.hasWeight_liftChar

驯特征标 $\vartheta$ 的无穷权为零，驯部分记为 $\psi$。提升特征标定义为 $\mu_j^0\vartheta$，故乘积的权仍为 $-w_j$，驯部分为 $(\omega_w^j\psi_w)_w$。 [Lean 源码 · 定义提升特征标并应用乘法公式](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=225#L217)

### L228 Data.LiftIndex

提升的指标是 $1\le j\le m$ 的自然数，其中 $m$ 为提升次数。 [Lean 源码 · 取有界自然数区间](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=228#L227)

### L231 BlockIndex

对初始类型 $S$ 与增量类型 $T$，从 $B_0=S$ 出发，每次取 $B_{j+1}=B_j\sqcup T$。因此第 $j$ 项表示原块与 $j$ 个彼此区分的新增块。 [Lean 源码 · 用不交并递归追加一个块](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=231#L230)

### L234 BlockIndex.firstBlock

递归定义 $B_0=S$、$B_{j+1}=B_j\sqcup T$。当 $j=0$ 时，第一个块的嵌入是 $S$ 上的恒等映射。若已得到 $S\hookrightarrow B_j$，与左侧包含映射 $B_j\hookrightarrow B_j\sqcup T$ 复合便得下一层的嵌入。 [Lean 源码 · 按新添的块递归构造嵌入](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=235#L230)

### L239 BlockIndex.equivSum

给定双射 $S\simeq\alpha$，断言 $B_j\simeq\alpha\sqcup(\{0,\ldots,j-1\}\times T)$。当 $j=0$，右侧第二项为空集，原双射即给出所需的双射。归纳时，旧块的编号为 $0,\ldots,j-1$，新添的 $T$ 块可编号为 $j$，所以

$$
|B_{j+1}|=|B_j|+|T|
=|\alpha|+j|T|+|T|
=|\alpha|+(j+1)|T|.
$$

Lean 用的是类型的基数恒等式，这一计算也适用于 $S,T$ 为任意类型的情形。由基数相等选取双射。 [Lean 源码 · 保留零层的指定双射，并用基数恒等式完成递归](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=241#L237)

### L245 instFintypeYT

$S,T$ 为有限类型时，$B_0=S$ 有限。若 $B_j$ 有限，则它与 $T$ 的不交并 $B_{j+1}$ 有限。对 $j$ 递归即为每个指标类型提供有限枚举。 [Lean 源码 · 递归给出有限指标类型](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=246#L245)

### L248 BlockIndex.card

在 $S$ 上用恒等双射应用上面的块分解。因为不交并的基数相加、笛卡尔积的基数相乘，得到 $|B_j|=|S|+j|T|$。 [Lean 源码 · 经双射计算不交并与乘积的基数](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=249#L248)

### L252 Data.ϱ

设 $\varrho=\lfloor m/2\rfloor-1$，自然数减法在零处截断。它给出初始 Bessel 标架的双曲平面数。 [Lean 源码 · 从提升次数取双曲平面数](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=252#L251)

### L255 Data.InitIndex

$X_j$ 除末坐标以外的指标取 $\mathrm{Fin}(n_j-1)$，有 $n_j-1$ 个元素。 [Lean 源码 · 初始坐标的有限指标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=255#L254)

### L259 Data.X

将第 $j$ 级的初始指标与一个单点不交并。新增单点是专门区分的末基向量。 [Lean 源码 · 在初始指标后补一个末指标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=259#L257)

### L263 Data.shape

第零级 Bessel 形状记录 $\varrho$ 个双曲平面、次数零块 $X_0$ 的指标，以及所区分的 $X_0$ 末坐标。 [Lean 源码 · 组装初始 Bessel 标架的形状](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=263#L261)

### L267 Data.RowIndex

取初始形状的 Bessel 指标，含双曲对 $e_i,e_i^*$、次数零块 $X_0$ 的指标和中间向量 $z$。 [Lean 源码 · 从初始形状读取行指标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=267#L265)

### L270 Data.Y

第 $j$ 级 $Y_j$ 的指标从初始行指标开始，再追加 $j$ 个各有 $t$ 个元素的块。 [Lean 源码 · 将通用块递归应用到 $Y_j$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=270#L269)

### L274 Data.card_rowIndex

$Y_0$ 的行指标由 $\varrho$ 对双曲指标、$X_0$ 的 $n_0=k$ 个指标及一个中间指标组成。其基数是 $2\varrho+k+1$。由于 $m=2^{e+1}\ge2$，有 $2\varrho=2(m/2-1)=m-2$。代回得到 $2\varrho+k+1=m+k-1=r$。 [双曲部分与中间块的指标](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l51-shapebesselindex) · [Lean 源码 · 枚举行指标并代入 $k+m=r+1$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=274#L251)

### L276 行指标数的尺度界

上一条得到 $|\operatorname{RowIndex}|=r$。用这个等式替换尺度界中的 $r$，便得到行指标数的同一个上界或下界。 [Lean 源码 · 传递行指标数的上下界](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=277#L276)

### L281 Data.basisNumber

由 $|\operatorname{RowIndex}|=r$ 可选取到 $\{0,\ldots,r-1\}$ 的双射。这一编号把逐坐标的无穷参数和符号落实到行指标上。 [Lean 源码 · 定义编号及双倍行参数](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=285#L279)

### L285 Data.paramW

将行指标 $i$ 送到所选的编号，再取 $\tau$ 处该行参数项的两倍。用整数的双倍参数记录 $W_j$ 和 $Y_0$ 的无穷型。 [Lean 源码 · 在选定行编号处取双倍参数](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=285#L283)

### L289 Data.entrySign

给定自然数 $o,j,a$，符号为 $(-1)^{o+a+\min(a-o,j)}$，其中 $a-o$ 截断在零。$j=0$ 时的递归形式按每次增加 $o$ 翻转符号，也给出 $(-1)^{o+a}$。 [Lean 源码 · 递归及一般情形的符号公式](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=289#L287)

### L291 Data.ite_odd_eq_sub_emod

自然数 $j$ 除以 $2$ 的余数是 $0$ 或 $1$。为 $0$ 时两边都等于 $y$，为 $1$ 时两边都等于 $y-1$。因此可将按奇偶性写的分段式统一写为 $y-(j\bmod 2)$。 [Lean 源码 · 余数的两种情形](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L291)

### L295 Data.signsW

对 $W_j$，在行编号小于 $\mathrm{posRank}(j)=k+j-1$ 的坐标取正号，其余坐标取负号。 [Lean 源码 · 以正秩作为符号切分点](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=295#L293)

### L299 Data.chosen

输入是辅助素数的编号 $i$ 及该素数上方的一个选定位点。映射只保留底层的有限位点 $w$。 [Lean 源码 · 从带编号的位点取底层位点](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=299#L297)

### L302 Data.G

对每个选定位点 $w$，在其剩余域上取按 $\operatorname{RowIndex}$ 编号的一般线性群。它们的直积为有限群 $\mathcal G$，每个矩阵的秩为 $r$。 [Lean 源码 · 在两颗辅助素数的选定位点上取群直积](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=302#L301)

### L304 每颗辅助素数上方的选定位点有限

在全体选定位点的有限集合中过滤条件 $w\mid g_i$，所得子集恰好是 $\operatorname{ChosenPlace}(i)$，所以仍为有限集。这使 $\prod_{i,w}\mathrm{GL}_r(\kappa(w))$ 及其多项式族可以按这些指标取积。 [Lean 源码 · 取有限子集并定义有限群的指标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=310#L297)

### L308 Data.goodTupleFamilies

对每个 $g_i$，用 $\operatorname{goodTuples}$ 选取该素数上方各剩余域中的良首一多项式族，次数为 $r$，模数参数为 $M_\omega$。对两个 $i$ 取积，再将两层指标改写为单一的 $(i,w)$ 指标，得到 $\mathcal G$ 的良标签族。 [良多项式族的条件](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l55-goodtuples) · [Lean 源码 · 取各辅助素数的标签并改写指标](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=310#L306)

### L314 Data.e₀

对每个良标签族 $c$，取其在群代数 $\mathbb C[\mathcal G]$ 中的标签幂等元。将它们相加，所得算子就是 $e_0$，用于取良形式空间。 [标签族的张量幂等元](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l108-tupleidem) · [Lean 源码 · 对所有良标签求和](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=314#L312)
