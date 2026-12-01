# 权重积分与分片 Plancherel 界

记 $g_0$ 为层的尺度单位元，$n=\varrho+1$，$D=|\iota|$，$s$ 为权重中的体积指数。用 $\eta_{<j}$ 表示前 $j$ 层的 Heisenberg 测度卷积，用 $\mathcal P_j(g,gx)$ 表示前 $j$ 层的体积权。 [层数据和体积权的定义](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l76-levelfloorvalues)

## 层质量与体积权

### L20 Gauge.floorMassLe_of_chart

设 $f$ 在 $Q_{b+1}$ 左不变。要对任意 $g$ 估计 $f(\sigma g)$ 在 $\sigma g$ 为第 $b+1$ 层近点时的 $\theta_b$ 积分。若 $g$ 在第 $b$ 层不近，积分域在 $H_b$ 上为空。否则选 $\xi\in Q_b$ 使 $\xi g$ 落在盒中。对于乘有近点指示函数的被积函数，仍有 $Q_{b+1}$ 左不变性，所以用 $\theta_b$ 的右移公式，将 $g$ 换成 $\xi g$。 [近点沿层下降](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l31-levelisnearof_floorgroup_mul) · [层测度的右移公式](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l159-levellintegral_floormeasure_mul_right) · [Lean 源码 · 归约到盒内的基点](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=30#L20)

盒内的 $g$ 有大小 $1$。若 $\sigma g$ 在第 $b+1$ 层近，轨道点 $v=\sigma^{-1}f_{b+1}$ 有大小 $7$。假设每个盒内 $g$ 都有相应的非负可测函数 $\Psi$，在 $H_b$ 上满足 $f(\sigma g)\le\Psi(v)$，且 $\Psi$ 在大小 $7$ 的截集上对二次曲面测度的积分至多 $K$。沿轨道点推前 $\theta_b$ 得二次曲面测度，故所求积分至多 $K$。 [轨道点的大小](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l196-gaugeorbitpoint_mem_vecsofsize) · [轨道点推前的测度](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l95-levelmeasurepreserving_orbitpoint) · [Lean 源码 · 轨道截集上的积分](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=31#L27)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=31#L20)

### L35 Gauge.floorMassLe_floorWeight_div

固定位置 $x$。相邻层权之比恰为 $\operatorname{vol}(\mathfrak g_a(g,gx))^{-s}$，在 $Q_{a+1}$ 左移下保持。对盒内的 $g$ 使用尺度中给出的正交归一坐标 majorant $\phi$，在其定义中取附加线性约束为零。令 $v=\sigma^{-1}f_{a+1}$，并令 $u$ 是 $v$ 的正交归一坐标。对 gauge 中的容许坐标 $w$，取见证向量 $\sigma F_{\mathrm{orth}}w$。它前面的对偶坐标为零，两个局部球条件在去掉公共的 $\sigma$ 后就是 $w$ 的容许条件。第 $a$ 个对偶坐标为 $\langle u,w\rangle$，所以这些内积全落在 $\mathfrak g_a(\sigma g,\sigma gx)$ 内。由 $\phi$ 的第一条上界，逆体积的 $s$ 次幂至多 $\phi(u)^s$。 [相邻层的权重公式](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l68-levelfloorweight_succ) · [Lean 源码 · 将正交归一坐标的内积作为可取值](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=45#L35)

将上一条用于 $\Psi(v)=\phi(F_{\mathrm{orth}}^*Jv)^s$。大小 $7$ 的轨道截集用二次曲面的纤维界，代价为 $\Lambda^{99n(7+6)}$。留下大小至多 $11$ 的正交归一坐标积分，尺度条件给 $\int\phi^s\le\Lambda^{99n(11+1)}$。两因子相乘至多 $\Lambda^{10^4n}$。 [正交归一坐标的纤维积分](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l175-gaugesetlintegral_orthonormalpart_le) · [Lean 源码 · 合并两个幂界](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=41#L33)

### L49 Gauge.floorMassLe_one

在轨道积分比较中取 $f=\Psi=1$。题设的纤维界把大小 $7$ 的二次曲面质量限在 $M$ 乘正交归一坐标的大小 $11$ 盒的体积内。这个盒是 $D$ 个标量集合的积，故层质量至多 $M\operatorname{vol}(B_{11})^D$。 [Lean 源码 · 常值函数与坐标积盒的体积](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=52#L47)

### L56 Gauge.floorConst

第 $l$ 层的常数为 $\operatorname{floorModulus}(l,g_0)c^D\Lambda^{4600n}$。三项分别来自 Heisenberg 换元、Plancherel 和该层的大小及纤维估计。 [Lean 源码 · 第 $l$ 层的常数](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=56#L54)

### L62 Gauge.lintegral_floorWeight_le

设 $j\le\varrho$，且 $g$ 在第 $j$ 层近。要证在 $g^{-1}\nu y$ 为大小受限的位置时，$\mathcal P_j(g,\nu y)$ 对 $\eta_{<j}$ 的积分至多 $\prod_{l<j}K_l$。将近点见证分解为 $\gamma u$，其中 $\gamma\in H_j$、$u\in\mathcal N_{<j}$。换成盒内的基点 $\gamma ug$，同时把第二个基点换成 $\gamma y$。较早的幺幂卷积与 $\gamma$ 的点质量交换，且在幺幂平移下不变。结合权在共同左移下不变及相对位置条件不变，原积分等于换元后的积分。 [Heisenberg 卷积与较高层群元交换](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l447-ascconv_heisenbergmeasure_dirac_comm) · [早层幺幂平移保持卷积测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l455-ascconv_heisenbergmeasure_invariant) · [Lean 源码 · 把基点送进盒中](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=70#L58)

对层数归纳。第零层的权为 $1$，测度为单位点质量。对第 $a+1$ 层，若积分非零，则有某个 $\tau\in\mathcal N_{<a+1}$ 使 $g^{-1}\tau y$ 是大小受限的位置。用右平移将 $y$ 换成 $\tau y$。再将卷积展开，先固定 $h=\nu_a(v,\beta)$，对较早的幺幂元 $\nu$ 积分。若 $g^{-1}\nu h y$ 仍是大小受限的位置，它和 $g^{-1}y$ 的差满足近单位元估计，故 $(h^{-1}\nu^{-1}-I)/g_0$ 的大小至多 $14$。因为 $h$ 归一化较早的幺幂群，这正给 Heisenberg 积分界需要的列大小条件。 [近单位元估计](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l188-gaugeconj_mul_inv_close_to_one) · [Lean 源码 · 平移支撑并拆开卷积](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=80#L71)

展开 $\mathcal P_{a+1}=\mathcal P_a\operatorname{vol}(\mathfrak g_a)^s$。若 $c\in\mathfrak g_a(g,\nu h y)$ 由 $w_0$ 见证，则 $w_0$ 在较早的对偶坐标为零，当前对偶坐标为 $c$。对 gauge 中的容许正交归一向量 $w$，取 $w_0$ 和 $F_{\mathrm{orth}}w$ 产生的两组近向量对，分别使用位置 $g^{-1}\nu h y$ 和 $g^{-1}y$。两次 Hermitian 配对之差除以 $g_0$，只剩下 $\langle c v/g_0,F_{\mathrm{orth}}w\rangle$。这把 $\mathfrak g_a$ 包含在 gauge 的第二条体积控制集合内，因而新权因子至多 $\phi(F_{\mathrm{orth}}^*J(v/g_0))^s$。这项与 $\nu$ 无关，旧权积分用归纳假设。剩余 $h$ 积分使用大小 $14$ 的 Heisenberg 积分界，再对层体积用纤维界。合计的 $\Lambda$ 指数至多 $16+99n(14+6)+99n(18+1)\le4600n$，另有 $\operatorname{floorModulus}(a,g_0)$，并可乘上 $c^D\ge1$。于是归纳的上界多出一因子 $K_a$。 [Heisenberg 积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l153-gaugelintegral_heisenbergmeasure_le) · [Lean 源码 · 新因子的体积控制及归纳](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=90#L81)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=90#L62)

### L93 Gauge.globalConst

一次全层的权重比较使用常数 $C_\Gamma=\Lambda^{10^6n^3}$。每一步的 $\Lambda^{10^6n^2}$ 误差在至多 $n$ 层相乘，仍受这个数控制。 [Lean 源码 · 全层常数](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=93#L92)

### L98 Gauge.lintegral_mul_invWeight_le

设 $p$ 为长度 $j\le\varrho$ 的头，$x$ 为一个位置，$\rho$ 是 $s$ 有限测度。假设 $\Phi\ge0$ 可测、在 $Q_b$ 左不变且在第 $b$ 层近点以外为零，其中 $j\le b$。展开 $\eta_{<j}*\rho$。因为 $\eta_{<j}$ 集中在 $\mathcal N_{<j}\subseteq Q_b$，可移出 $\Phi(\nu y)=\Phi(y)$。只需在 $\Phi(y)\ne0$ 时控制 $I_j(y)=\int \operatorname{invWeight}_j(x,w_p\nu y)\,d\eta_{<j}(\nu)$。此时 $y$ 在第 $j$ 层近。将近点见证分解为 $H_j$ 因子和较早幺幂因子。前者与 $w_p$ 交换且保持逆权，后者保持 Heisenberg 卷积，故可换到盒内的 $y$。 [逆权的左不变性](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l80-levelinvweight_mul) · [Lean 源码 · 移出 $\Phi$ 与归约到盒内](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=111#L95)

按 $j$ 归纳，第零层的逆权至多 $1$。递推中展开 $\eta_{<a+1}=\eta_a*\eta_{<a}$，先固定较早层乘子 $\nu$。当新逆权非零时，$w_{p,a+1}h\nu y$ 在第 $a+1$ 层近。对 $\bar p$ 头应用对偶列大小界，取 Heisenberg 尺度 $u=(-\bar p_a)^{-1}$，可读出所需的除以 $u$ 的列差大小。具体地，$\bar p_a$ 和该列有大小 $10n$，与单位列相减再乘 $\bar p_a$ 给大小至多 $20n+1$。另一方面分解相邻层的逆权。Weyl 分解与 $h$ 的层位置给较早的逆权只依赖 $\nu$，可在积分 $\eta_a$ 后交给归纳假设。 [头部对偶列大小](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l158-sizehead_entries_mem_ofsize) · [Lean 源码 · 展开新层及提取列差大小](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=128#L112)

为估计新逆体积，以 $\operatorname{pr}_A$ 表示取原各向同性坐标的投影，对 gauge 中的容许向量加上 $\operatorname{pr}_A\nu F_{\mathrm{orth}}w=0$。向量 $w_{p,a+1}h\nu F_{\mathrm{orth}}w$ 随后见证可取值。较早的对偶坐标由约束和低层幺幂结构为零，新的对偶坐标是尺度归一后的内积。因此内积像的体积给出 $\mathfrak g_a$ 的体积下界，gauge 第一条条件以 $\phi$ 控制倒数。再用 Heisenberg 积分界与层体积的纤维界，新层模数为 $\operatorname{floorModulus}(a,u)=\operatorname{floorModulus}(a,p_a^{-1})$，其余因子至多 $\Lambda^{10^6n^2}$。逐层相乘并用 $j\le n$，得 $I_j(y)\le C_\Gamma\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})$，再乘回 $\int\Phi\,d\rho$。 [层体积纤维界](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l141-gaugehasfibrebound_floorvolume) · [Lean 源码 · 为可取值构造见证并合并上界](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=135#L124)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=135#L98)

## 分片 Fourier 积分

### L141 Gauge.amplitude_support_and_plancherel

设 $t\in H_b$、$t^{-1}q\in\mathcal N_{<b}$，$qx$ 有大小 $j$，并令 $f(\sigma)=k_{b+1}(\sigma x,\sigma y)$。层测度 $\theta_b$ 几乎处处落在 $H_b$。在其中 $f(\sigma)\ne0$ 时，$\sigma x$ 在第 $b+1$ 层近。用 $\sigma$ 共轭 $t^{-1}q$，得到仍在较早幺幂群中的左移元，故 $(\sigma t^{-1})qx$ 也在第 $b+1$ 层近。由轨道大小界，$z=t\sigma^{-1}f_{b+1}$ 有大小 $j+6$。 [轨道大小引理](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l196-gaugeorbitpoint_mem_vecsofsize) · [Lean 源码 · 推出被积核的轨道支撑](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=152#L137)

平均核在轨道稳定子下不变，故 $f$ 经轨道点分解。改用 $z$ 的坐标后，$\theta_b$ 推为二次曲面测度 $\delta_b$，核变成 $\widetilde f(z)$，可在大小 $j+6$ 的截集外置零。对任意单位频率 $\xi$ 和固定平移向量 $y'$，振幅是 $\int\psi(\xi h(v+y',z))\widetilde f(z)\,d\delta_b(z)$。将二次曲面图中的 $z$ 写为 $(p',w',z')$，依次为固定坐标、正交归一坐标及纤维坐标。将输出 $v$ 类似写为 $(p,w,\zeta)$。配对中涉及 $w$ 的项是 $\bar w\cdot w'$，涉及 $\zeta$ 的项只与 $p'$ 配对，贡献一个单位模因子。因此振幅的模可由下式控制 [沿轨道点分解不变函数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l434-exists_factor_orbitpoint)

$$
\int \bigl|\mathcal F_\xi H_{p,p'}(w)\bigr|\,dp'
$$

作界，其中 $H_{p,p'}(w')$ 是将 $\widetilde f$ 乘剩余字符后对输入纤维积分所得的函数。可积性来自核的卷积积分及字符的单位模。 [核按轨道分解的理由](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l53-levelispairingkernelupperpairing_invariant) · [Lean 源码 · 推前和分离正交归一坐标的字符](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=169#L153) · [Lean 源码 · Gram 分块给剩余相位](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=188#L182)

先在输入纤维用 Cauchy–Schwarz。支撑所占纤维质量至多 $\mu(p')$，故 $\int |H_{p,p'}|^2dw'$ 至多 $\mu(p')$ 乘该片的 $\widetilde f$ 平方积分。对 $w$ 用 Plancherel，因子为 $(c/\operatorname{md}\xi)^D$。把 $p'$ 积分的平方展开成两份副本，对 $w$ 用 Cauchy–Schwarz，再用 $\int\mu\le\Lambda^{99n(j+12)}$，将两份平方根积分合并。得到对每个固定 $p$ 一致的上界

$$
\int\left(\int |\mathcal F_\xi H_{p,p'}(w)|\,dp'\right)^2dw
\le \Lambda^{99n(j+12)}(c/\operatorname{md}\xi)^D\int |f|^2\,d\theta_b .
$$

最后在输出测度上应用大小 $i$ 的纤维界，多出其总常数 $M$。 [局部 Plancherel 不等式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l466-placeplancherel_inequality) · [纤维积分比较](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l108-gaugesetlintegral_le_of_hasfibrebound) · [Lean 源码 · 两次平方积分与纤维质量](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=181#L170)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=188#L141)

### L194 Gauge.parseval_heisenbergMeasure_of_box

设在 Heisenberg 层上，$\Phi$ 的非零值只出现在 $S$，并有 $\Phi(n)\le C|k_{a+1}(n^\varepsilon x,ny)|^2$。若积分非零，取 $m\in S\cap\mathcal N_a$ 为中心。假设中心有校正元 $s\in Q_{a+1}\cap H_a$ 和 $q\in\mathcal N_{<a+1}$，使 $sqx$ 有大小 $i$。对每个 $n\in S$，还假设有 $\nu\in\mathcal N_{<a}$ 使 $u^{-1}(\nu\,sm(sn)^{-1}-I)e_a^*$ 有大小 $j$。将 $s$ 分解为 $tr$，其中 $t\in H_{a+1}$、$r\in\mathcal N_a$。Heisenberg 测度在该群左右平移下不变，且与 $t$ 的点质量交换，故可作保测换元 $n=s^{-1}hsm$。此时 $sm(sn)^{-1}=h^{-1}$，该列的假设正给出对 $h$ 应用积分界的支撑大小 $j$。 [Heisenberg 测度的平移与交换](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l356-heisenbergmeasure_mconv_dirac "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 选中心并换元](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=212#L194)

将 $k_{a+1}(n^\varepsilon x,ny)$ 写成对 $\sigma\in H_{a+1}$ 的上一层积分。记 $d$ 为核的扭转元，$\operatorname{sr}$ 为简单根和。假设每个 $h_0\in\mathcal N_a$ 满足 $(\operatorname{sr}(dh_0d^{-1})-\operatorname{sr}(h_0^\varepsilon))/g_0=\xi\operatorname{sr}(h_0)$。对 $h_0=\sigma n\sigma^{-1}$ 应用核的变换律与这个等式，留下 $k_{a+2}(\sigma x,\sigma y)$ 乘 $\psi(\xi\operatorname{sr}(\sigma n\sigma^{-1}))$。设 $v_h,v_m$ 是 $h,m$ 的向量坐标，则 $n$ 的向量坐标为 $t^{-1}v_h+v_m$。根坐标公式将字符写成

$$
\psi\!\left(-\xi\bar u\,
h_{\!J}(u^{-1}v_h+u^{-1}t v_m,\ t\,\sigma^{-1}f_{a+2})\right),
$$

其中 $h_{\!J}$ 是 Hermitian 配对，第一变量共轭线性。这就是上一条振幅的形状，频率为 $-\xi\bar u$，其模数为 $\operatorname{md}(\xi u)$。先用大小 $j$ 的 Heisenberg 积分界，再用层体积纤维界及上一条 Plancherel 界，得到常数

$$
C\,\operatorname{floorModulus}(a,u)
\left(\frac{c}{\operatorname{md}(\xi u)}\right)^D
\Lambda^{j+2+99n(j+6)+99n(i+12)} .
$$

它乘在 $k_{a+2}$ 的 $\theta_{a+1}$ 平方积分前。指数至多 $100n(i+j+31)$，即所求估计。 [字符的根坐标公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l217-simplerootsum_conj_heisenbergelem) · [Lean 源码 · 把核相位改写为振幅并代入常数](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=220#L210)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean&view=source&end=220#L194)
