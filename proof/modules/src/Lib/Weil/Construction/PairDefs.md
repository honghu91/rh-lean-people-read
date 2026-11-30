# Weil 表示的数据空间与双对偶 theta 核

记 $X_V$ 为 Hermitian 空间 $V$ 的阿代尔标架。其有理格在标准坐标中为 $\Lambda_V=X_V^{-1}E^n$。模型向量有两种求值方式。记 $c_f(x)$ 为真空再生模型的函数值，记 $\widetilde f(x)=\theta_V(\varrho(x)f)$ 为 theta 求值。两个函数的平移公式分别见下文。 [数学证明 · 阿代尔双字符及真空](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean) · [数学证明 · 有理不变泛函的构造](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l253-spaceexists_isthetafunctional)

### L23 𝒮

$\mathcal S(V)$ 是阿代尔 Heisenberg 真空 $e$ 的 $L^1$ 再生空间。其向量 $c$ 满足 $c(x)=\int c(y)\beta(y,x)e(x-y)\,dy$。阿代尔双字符只用到坐标签名，故模型本身只依赖签名。闭性和完备性来自一般真空模型。 [数学证明 · 真空模型的完备性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l162-模型完备性) · [Lean 源码 · 定义数据空间并继承其 Banach 结构](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=24#L21)

### L28 realVec

记 $\kappa_v=(2\pi\Im\Phi_v(j))^{-1/2}$。实坐标 $y_{v,i}$ 嵌入阿代尔向量时，无穷分量为 $\kappa_vy_{v,i}$，有限分量为零。域上的分配律保证这是加法映射。 [Lean 源码 · 将实 Fock 坐标嵌入阿代尔空间](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=29#L26)

### L33 realCoord

取 $x$ 在 $(v,i)$ 的无穷分量 $x_{i,v}$，除以非零尺度 $\kappa_v$，得到实 Fock 坐标。 [Lean 源码 · 提取归一化无穷分量](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=33#L31)

### L37 finCoord

有限坐标为 $\alpha^{-1}x_f$，其中 $\alpha$ 是 Weil 数据的有限 idèle。 [Lean 源码 · 提取归一化有限分量](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=37#L35)

### L40 finVec

将有限坐标 $z$ 嵌入为 $(0,\alpha z)$。乘以 $\alpha$ 恢复原有限尺度。 [Lean 源码 · 定义有限向量的阿代尔嵌入](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=40#L39)

### L45 realVec_realCoord_add

$\kappa_v$ 非零，所以先除以 $\kappa_v$ 再乘回它可还原 $x_{i,v}$。实向量嵌入的有限部分为零，加回 $(0,x_f)$ 后有限坐标也还原，结果为 $x$。 [数学证明 · 无穷尺度的归一化](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l239-weildataconj_scaleidele_mul) · [Lean 源码 · 按无穷及有限坐标还原原向量](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=46#L44)

### L48 adelicSum_real_eq_realVec

阿代尔正交和同构将坐标对逐项乘归一化尺度。令有限坐标为零，所得无穷坐标和有限坐标恰为 $\operatorname{realVec}(y)$ 的定义。 [数学证明 · 阿代尔正交和同构](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l254-adelicsum) · [Lean 源码 · 比较正交和同构与实嵌入](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=49#L48)

### L51 adelicHeis_beta_eq_prod

标准型对角化，其第 $i$ 项 $\varepsilon_{s,i}$ 在无穷位为 $s_i$，在有限位为 $1$。故字符参数 $(j/2)y^*\varepsilon_s x$ 是各坐标参数 $(j/2)\bar y_i\varepsilon_{s,i}x_i$ 的和。加性字符把和变成积，给出 $\beta_s(x,y)=\prod_i\beta_{s_i}(x_i,y_i)$。 [数学证明 · 阿代尔双字符和标准型](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean#l20-adelicheis) · [Lean 源码 · 展开对角型并分解双字符](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=53#L51)

### L55 vacuumFn_eq_prod

全真空的 Gaussian 指数和有限相位参数都按坐标相加。标准格条件也逐坐标成立，故格指标为各个指标的积。指数函数与加性字符将各自的和变成积，得到 $e(x)=\prod_i e_i(x_i)$。 [Lean 源码 · 分解 Gaussian、整格指标和有限相位](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=57#L55)

### L61 lineTheta

对符号 $c$ 的标准 Hermitian 直线，选定一个归一化 theta 泛函 $\theta_c$，定义 $\operatorname{lineTheta}(c,a)=\theta_c(\varrho(a)e_c)$，其中 $e_c$ 是该直线的真空。 [数学证明 · theta 泛函的存在性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l253-spaceexists_isthetafunctional) · [Lean 源码 · 定义直线的真空 theta 值](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=62#L59)

### L66 exists_isThetaFunctional_signedSpace

在标准签名空间上先取任意归一化 $\theta$，写 $A(x)=\theta(\varrho(x)e)$、$B(x)=\prod_i\theta_{s_i}(\varrho(x_i)e_i)$。有理格为 $E^n$。归一化 theta 的求和公式给出

$$
A(x)\overline{A(y)}
=\sum_{\gamma\in E^n}\left\langle\varrho(y)e,\varrho(\gamma)\varrho(x)e\right\rangle .
$$

Heisenberg 乘法与再生公式将被加项写成 $\beta(\gamma,x)\beta(\gamma+x,y)e(y-\gamma-x)$。这三个因子都按坐标分解。先在有限乘积集 $\prod_i F_i\subset E^n$ 求和，得到一维有限和的乘积。这样的乘积集包含任意给定的有限子集，而各和绝对收敛，故通过极限仍有乘积公式。对每个一维和使用同一个 theta 求和公式，得 $A(x)\overline{A(y)}=B(x)\overline{B(y)}$。 [数学证明 · 归一化 theta 的有理系数求和](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l240-spaceisratinvarianthassum_modelinner) · [Lean 源码 · 比较全空间矩阵系数和直线乘积](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=76#L66)

因 $|A|^2$ 的商平均为 $1$，可取 $y$ 使 $A(y)\ne0$。取 $x=y$ 得 $|B(y)/A(y)|=1$，再用任意 $x$ 的恒等式得 $B(x)=(B(y)/A(y))A(x)$。以该单位模标量乘 $\theta$，保持有理不变性与归一化，同时使真空位移值恰等于 $B(x)$。 [Lean 源码 · 选取一个非零值并校准全空间的相位](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=79#L77)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=79#L66)

### L83 Space.IsThetaFunctional.comp

设 $\theta$ 是 $V$ 上的归一化泛函，$T$ 从 $V_1$ 的模型到 $V$ 的模型，为连续 $\sigma$-半线性映射，其中 $\sigma$ 是满足 $\sigma^2=1$ 的等距环同态。设加法同胚 $\phi$ 把 $\Lambda_{V_1}$ 映入 $\Lambda_V$，并有 $T\varrho_1(x)=\varrho(\phi x)T$。则 $\theta_1=\sigma\circ\theta\circ T$ 线性，并由这一等变式在 $\Lambda_{V_1}$ 下不变。

等距性给出 $|\theta_1(\varrho_1(x)e_1)|^2=|\theta(\varrho(\phi x)Te_1)|^2$。$\phi$ 在两个紧商之间诱导满射，故推送的 Haar 概率测度等于目标 Haar 概率测度。右侧的平均因此等于 $\langle Te_1,Te_1\rangle$，这里使用 $\theta$ 的归一化商平均公式。按假设该内积为 $1$，故 $\theta_1$ 归一化。 [数学证明 · 商平均在满射下的换元](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l70-quotmean_comp) · [数学证明 · theta 矩阵系数的商平均](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l235-spaceisratinvariantquotmean_eq) · [Lean 源码 · 拉回有理不变性和真空平均](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=89#L83)

### L92 Space.heisRep

将阿代尔双字符和真空代入一般再生模型的 Heisenberg 作用，便得到 $\mathcal S(V)$ 上的表示。 [数学证明 · 再生模型上的等距作用](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l82-heisenbergisvacuumheisrep) · [Lean 源码 · 定义数据空间的 Heisenberg 表示](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=92#L91)

### L96 Space.ϱ

位移 $y$ 的算子 $\varrho(y)$ 把再生模型的系数函数 $c_f(x)$ 送到 $\beta(y,x)c_f(x-y)$。 [Lean 源码 · 取 Heisenberg 表示在位移 $y$ 处的算子](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=96#L94)

### L100 Space.ω

将阿代尔酉群作用和乘子 $\Delta$ 代入 Weil 构造，得

$$
\omega(g)f=\Delta(g)\int c_f(y)\varrho(gy)e\,dy.
$$

阿代尔乘子的余循环为 $1$，故这些算子给出群表示。 [数学证明 · 阿代尔乘子与作用](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l158-adelicaction) · [数学证明 · Weil 表示的构造](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l68-heisenbergisvacuumweilrep) · [Lean 源码 · 定义 Weil 表示](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=100#L98)

### L104 Space.dataInner

模型内积为 $\langle f,f'\rangle=\int\overline{c_f(x)}c_{f'}(x)\,dx$，第一变量共轭线性，第二变量线性。其有界性来自再生模型的点值界。 [数学证明 · 模型半双线性形式的有界性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l120-heisenbergisvacuummodelinner) · [Lean 源码 · 定义数据内积](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=104#L102)

### L107 Space.vacElem

真空向量是阿代尔 Gaussian 与有限带相位格指标的乘积，以再生空间元素读入。 [Lean 源码 · 取模型中的真空向量](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=107#L106)

### L111 Space.rawTheta

若存在阿代尔酉元 $g$ 将 $\Lambda_V$ 映入标准空间的有理格，就取一个这样的 $g$，定义 $\theta_{\rm raw}=\theta_s\circ\omega(g)$，其中 $\theta_s$ 按 L66 取为直线真空值乘积的归一化泛函。其余情形用 $V$ 上的一般存在性挑选归一化泛函。 [Lean 源码 · 定义经酉变换拉回的 theta 泛函](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=113#L109)

### L117 Space.θ

$\theta_V$ 定义为 $\theta_{\rm raw}\circ\varrho(0)$。 [Lean 源码 · 引入数据空间的 theta 泛函](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=117#L115)

### L121 Space.theta_eq_rawTheta

由于 $\varrho(0)$ 是恒等映射，对每个 $f$ 都有 $\theta_{\rm raw}(\varrho(0)f)=\theta_{\rm raw}(f)$，故两个泛函相等。 [Lean 源码 · 消去零位移算子](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=121#L119)

### L126 Space.isThetaFunctional_rawTheta

在 L111 的第一种情形，取 $T=\omega(g)$、$\phi(x)=gx$、$\sigma=1$ 应用 L83。Weil 的协变公式给出 Heisenberg 等变，且 $g$ 将有理格映入标准格。Weil 算子保持内积，从而 $\langle Te,Te\rangle=\langle e,e\rangle=1$。第二种情形直接用所选泛函的性质。于是 $\theta_{\rm raw}$ 始终有理不变并满足真空平均归一化。 [数学证明 · Weil 的协变公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l75-heisenbergisvacuumweilrep_heisop) · [Lean 源码 · 分别验证两种构造的归一化](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=129#L123)

### L131 数据空间的 theta 求值

将 $f$ 看成函数 $x\mapsto\widetilde f(x)=\theta_{\rm raw}(\varrho(x)f)$。若两个函数相等，对它们的差使用 theta 的归一化商平均，得到差的自内积为零，故差为零。这使函数求值成为数据空间的忠实表示。 [数学证明 · theta 求值的单射性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l280-spaceisthetafunctionalinjective_apply_heisop) · [Lean 源码 · 由 theta 泛函构造函数求值](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=132#L131)

### L136 Space.integrated

将实 Fock 位移 $y$ 经 $\operatorname{realVec}$ 嵌入，取 Heisenberg 表示的积分算子。对实模型向量 $v$ 和数据 $f$，其值是 $\int c_v(y)\varrho(\operatorname{realVec}y)f\,dy$，为有界双线性映射。 [数学证明 · Heisenberg 表示的积分构造](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l176-heisenbergrepintegrated) · [Lean 源码 · 定义无穷部分的积分作用](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=137#L134)

### L140 Space.finHeisOp

有限归一化坐标 $z$ 的算子为 $R_f(z)=\operatorname{semichar}(z)\varrho(\operatorname{finVec}z)$。其中 $\operatorname{semichar}(z)=\psi_0((c_0/2)z^*z)$，$\psi_0$ 已吸收 $j\alpha\bar\alpha$。此相位使整格上的有限位移满足普通加法群乘法。 [数学证明 · 有限整格上的算子乘法](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l115-spacefinheisop_add) · [Lean 源码 · 以半特征标修正有限位移](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=140#L139)

### L144 Space.projOn

对有限位置集合 $S$，令 $e_{S\cup\bar S}$ 为对应的坐标幂等元。在标准有限整格 $K=\widehat{\mathcal O}_E^n$ 上以 Haar 概率测度平均 $R_f(e_{S\cup\bar S}y)$，得到 $P^S$。 [Lean 源码 · 在有限整格上定义平均算子](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=145#L142)

### L149 Space.projReal

在 L136 的积分作用中取 $v$ 为实模型的 Gaussian 真空，得 $P^\infty f=\int e^{-\|y\|^2/2}\varrho(\operatorname{realVec}y)f\,dy$，测度为实模型的归一化测度。 [Lean 源码 · 以实真空定义无穷投影](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=149#L147)

### L152 Space.ratMap

有理矩阵 $i$ 表示从 $V'$ 到 $V$ 的线性映射。在阿代尔标准坐标中，先乘 $X_{V'}$ 回到原坐标，再乘对角嵌入的 $i$，最后乘 $X_V^{-1}$。因此矩阵为 $X_V^{-1}i X_{V'}$。 [Lean 源码 · 在两套阿代尔标架之间改写有理矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=152#L151)

### L159 Space.ϱ_apply

按 theta 求值，

$$
\widetilde{\varrho(y)f}(x)
=\theta_{\rm raw}(\varrho(x)\varrho(y)f)
=\beta(x,y)\widetilde f(x+y),
$$

其中第二个等号用 Heisenberg 乘法与泛函的线性。 [Lean 源码 · 在 theta 求值模型中展开位移](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=159#L159)

### L161 Space.θ_apply

取 $\widetilde f$ 在 $0$ 处的值，得 $\theta_{\rm raw}(\varrho(0)f)=\theta_V(f)$，这是定义。 [Lean 源码 · 识别 theta 泛函与零点求值](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=161#L161)

### L163 Space.add_apply

$f\mapsto\theta_{\rm raw}(\varrho(x)f)$ 是两个线性映射的复合，因此 $\widetilde{f+f'}(x)=\widetilde f(x)+\widetilde{f'}(x)$。 [Lean 源码 · 用求值映射的线性展开和](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=163#L163)

### L165 Space.smul_apply

同一个线性求值映射把标量 $c$ 移出，给出 $\widetilde{cf}(x)=c\widetilde f(x)$。 [Lean 源码 · 用求值映射的线性展开标量乘法](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=165#L165)

### L167 Space.zero_apply

线性求值把零向量送到零，即 $\widetilde 0(x)=0$。 [Lean 源码 · 零向量的求值](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=167#L167)

### L169 Space.data_ext

若任意 $x$ 都有 $\widetilde f(x)=\widetilde{f'}(x)$，函数外延性给出两个求值函数相等。由 L131 的单射性得 $f=f'$。 [Lean 源码 · 用逐点相等识别数据向量](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=169#L169)

### L171 theta 求值的联合连续性

Heisenberg 作用 $(f,x)\mapsto\varrho(x)f$ 联合连续，再与连续 $\theta_{\rm raw}$ 复合，得到 $(f,x)\mapsto\widetilde f(x)$ 联合连续。 [Lean 源码 · 复合 Heisenberg 作用和 theta 泛函](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=171#L171)

### L175 Space.apply_vecAtPoint_add

令 $\gamma'=X_V^{-1}\gamma\in\Lambda_V$。在 $\theta_{\rm raw}(\varrho(\gamma')\varrho(x)f)$ 中，有理不变性将 $\varrho(\gamma')$ 去掉，得 $\widetilde f(x)$。直接展开两个 Heisenberg 算子的乘积，得到

$$
\beta(\gamma',x)\widetilde f(\gamma'+x)=\widetilde f(x).
$$

这就是 theta 求值的准周期条件。 [Lean 源码 · 使用有理位移不变性与 Heisenberg 乘法](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=176#L173)

### L180 Space.continuous_ω

阿代尔酉群对向量的作用及其乘子连续，满足一般 Weil 算子的联合连续性定理。因此 $(g,f)\mapsto\omega(g)f$ 连续。 [数学证明 · Weil 算子的联合连续性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l84-heisenbergisvacuumcontinuous_weilrep) · [Lean 源码 · 将联合连续性用于阿代尔表示](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=180#L178)

### L184 Space.ω_ϱ

阿代尔酉元 $g$ 保持 Heisenberg 双字符及模型的 Haar 测度，适用一般 Weil 协变公式。因此 $\omega(g)\varrho(x)f=\varrho(gx)\omega(g)f$。 [数学证明 · Weil 算子与 Heisenberg 位移的交换公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l75-heisenbergisvacuumweilrep_heisop) · [Lean 源码 · 阿代尔 Weil 协变式](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=184#L182)

### L188 Space.dataInner_eq_quotMean

由 L175，$\overline{\widetilde f(x)}\widetilde{f'}(x)$ 的有理位移相位抵消，可在紧商上取平均。theta 商平均定理将其写为 $\langle f,f'\rangle$ 乘真空的平方平均。L126 给出该平均为 $1$，故

$$
\langle f,f'\rangle
=\int_{\mathbb A_E^n/\Lambda_V}\overline{\widetilde f(x)}\,\widetilde{f'}(x)\,d\bar x.
$$

[数学证明 · 由商平均恢复模型内积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l235-spaceisratinvariantquotmean_eq) · [Lean 源码 · 代入归一化真空平均](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=189#L186)

### L191 Space.dataInner_rho

对两个再生系数同时施加 $\varrho(x)$，公共的单位模因子在共轭积中消去。以 $\xi\mapsto\xi-x$ 作 Haar 换元，故内积不变。 [数学证明 · Heisenberg 位移保持内积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l144-heisenbergisvacuummodelinner_heisop) · [Lean 源码 · 数据内积的 Heisenberg 不变性](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=191#L191)

### L195 Space.dataInner_omega

一般 Weil 内积公式中，同时施加 $\omega(g)$ 会乘上余循环在 $(g^{-1},g)$ 处的值。阿代尔余循环为 $1$，因此 $\langle\omega(g)f,\omega(g)f'\rangle=\langle f,f'\rangle$。 [数学证明 · Weil 算子的内积公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l70-heisenbergisvacuummodelinner_weilrep) · [Lean 源码 · 数据内积的 Weil 不变性](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=195#L193)

### L197 Space.eq_zero_of_dataInner_self

自内积是 $\int|c_f(x)|^2\,dx$。若为零，则 $c_f=0$ 几乎处处。由连续性和 Haar 测度对非空开集的正性得处处为零，于是 $f=0$。 [数学证明 · 再生内积的正定性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l156-heisenbergisvacuumeq_zero_of_modelinner_self) · [Lean 源码 · 数据内积为零时向量消失](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=197#L197)

### L199 Space.dataInner_vacElem_vacElem

再生公式在 $0$ 处给出 $\langle e,e\rangle=e(0)$。Gaussian 和单位特征标在零点取值 $1$，零向量也在标准整格内，故内积为 $1$。 [Lean 源码 · 由真空零点值求自内积](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=200#L199)

### L203 Space.dataInner_rho_of_vacElem

再生公式给出 $\langle\varrho(y)e,e\rangle=e(y)$。交换内积两端后取复共轭，真空值实，故 $\langle e,\varrho(y)e\rangle=e(y)$。 [数学证明 · 真空位移的再生公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l149-heisenbergisvacuummodelinner_heisop_vacelem) · [Lean 源码 · 真空位移矩阵系数](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=204#L202)

### L208 Space.dataInner_omega_of_vacElem

$\langle e,\omega(g)e\rangle$ 等于再生模型中 $\omega(g)e$ 在零点的值。乘子公式给出 $\overline{\Delta(g)}$ 乘此值等于 $1$。因此内积为 $\overline{\Delta(g)}^{-1}$。 [数学证明 · 乘子的真空归一化](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem) · [Lean 源码 · Weil 算子的真空矩阵系数](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=210#L206)

### L218 Space.θ_ϱ

$\theta_V=\theta_{\rm raw}$，故 $\theta_V(\varrho(y)f)=\widetilde f(y)$。 [Lean 源码 · 用零位移恒等式识别 theta 求值](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=218#L216)

### L220 Space.norm_apply_le

泛函算子范数给出 $|\widetilde f(x)|\le\|\theta_V\|\,\|\varrho(x)f\|_1$。Heisenberg 作用是 $L^1$ 等距，因而右侧等于 $\|\theta_V\|\,\|f\|_1$。 [Lean 源码 · 用算子范数和位移等距性控制点值](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=220#L220)

### L224 Space.hasSum_dataInner

用 $\theta_V$ 同时作为有理求和公式的两个泛函。其真空系数的平方平均为 $1$，因此求和不带额外常数。对任意 $f,f'$，有理位移的矩阵系数绝对可和，并且

$$
\sum_{\gamma\in E^n}\langle f',\varrho(X_V^{-1}\gamma)f\rangle
=\theta_V(f)\overline{\theta_V(f')}.
$$

[数学证明 · 有理矩阵系数的 Fourier 求和](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l240-spaceisratinvarianthassum_modelinner) · [Lean 源码 · 将归一化 theta 代入求和公式](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=225#L222)

### L227 Space.ext_of_vacElem

若 $T,T'$ 在每个 $\omega(g)\varrho(y)e$ 上相等，则 $T\circ\omega(g)$ 与 $T'\circ\omega(g)$ 在每个真空位移上相等。真空位移决定连续线性算子，故这两个复合相等。再右复合逆算子 $\omega(g^{-1})$，得 $T=T'$。 [数学证明 · 真空位移决定算子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l208-heisenbergisvacuumhom_ext) · [Lean 源码 · 以 Weil 逆元还原算子外延性](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=229#L227)

### L238 homSigns

源空间签名为 $s$，目标空间签名为 $s'$。矩阵坐标 $(i,j)$ 的符号定义为 $s'_i s_j$。 [Lean 源码 · 定义 Hom 空间的签名](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=238#L236)

### L241 matToVec

把矩阵 $Y$ 读成函数 $(i,j)\mapsto Y_{ij}$，行指标在前。 [Lean 源码 · 将矩阵转成积指标向量](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=241#L240)

### L244 vecToMat

若 $v$ 以 $(i,j)$ 为指标，就把 $v(i,j)$ 放在矩阵的第 $i$ 行、第 $j$ 列。 [Lean 源码 · 将积指标向量还原为矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=244#L243)

### L247 stdForm_homSigns

Kronecker 积 $\varepsilon_{s'}\otimes\varepsilon_s^{\mathsf T}$ 只有当两个指标分别相等时才有非零项。其 $(i,j)$ 对角值在无穷位为 $s'_i s_j$，在有限位为 $1$。这正是 Hom 签名的阿代尔标准型。 [Lean 源码 · 按矩阵项核对标准型](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=248#L246)

### L257 G.onHom

源、目标酉元 $g,h$ 通过 $Y\mapsto hYg^{-1}$ 作用于 Hom 空间。在积指标上，这是 $h\otimes (g^{-1})^{\mathsf T}$。第二因子保持源型的逆转置，而标准源型 $\varepsilon_s$ 等于自身的逆，故这两个因子的积保持 $\varepsilon_{s'}\otimes\varepsilon_s^{\mathsf T}$。左乘和右乘交换，且 $(g_1g_2)^{-1}=g_2^{-1}g_1^{-1}$，因此所得是群同态。 [数学证明 · 双对偶作用的矩阵式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l100-gmat_onhom) · [Lean 源码 · 用酉矩阵的 Kronecker 积定义作用](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=258#L255)

### L262 G.det

酉等式 $g^*\varepsilon_s g=\varepsilon_s$ 两侧取行列式。因 $\det\varepsilon_s$ 可逆，约去后有 $\overline{\det g}\det g=1$。行列式的乘法性给出到范数一 idèle 群的同态。 [Lean 源码 · 定义酉群的范数一行列式](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=262#L260)

### L266 detFin

对有限酉元 $g$，先嵌入全阿代尔群为 $(1,g)$，再取范数一行列式。 [Lean 源码 · 定义有限酉元的阿代尔行列式](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=266#L264)

### L272 Space.hom

源、目标空间的有理 Gram 矩阵分别为 $J_S,J_T$，标架为 $X_S,X_T$。给 Hom 空间取

$$
J_{\rm Hom}=J_T\otimes(J_S^{-1})^{\mathsf T},
\qquad X_{\rm Hom}=X_T\otimes(X_S^{-1})^{\mathsf T}.
$$

标架的逆是 $X_T^{-1}\otimes X_S^{\mathsf T}$，由 Kronecker 乘法直接验证。目标因子满足 $X_T^*J_TX_T=\varepsilon_{s'}$。将源因子等式 $X_S^*J_SX_S=\varepsilon_s$ 取逆再取转置，给出对偶标架对 $(J_S^{-1})^{\mathsf T}$ 的标准型 $(\varepsilon_s^{-1})^{\mathsf T}=\varepsilon_s^{\mathsf T}$。将两个恒等式相乘即得 L247 的标准型。 [Lean 源码 · 构造 Hom 的有理 Gram 矩阵和标架](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=274#L270)

### L278 WeilData.upsilonU1

把 Weil 分裂角色 $\upsilon$ 沿范数一 idèle 群嵌入限制到 $U(1)(\mathbb A)$。连续性来自复合，角色在有理范数一点上取 $1$。 [Lean 源码 · 将 $\upsilon$ 限制到范数一群](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=279#L276)

### L283 AutChar.spaceChar

给定 $U(1)$ 的自守角色 $a$ 与非负整数 $k$，将 $t$ 送至 $t/\bar t$ 再取 $a$，然后乘 $\upsilon(t)^{-k}$。这定义 Hecke 角色 $t\mapsto a(t/\bar t)\upsilon(t)^{-k}$。 [Lean 源码 · 基变换角色与分裂角色的幂相乘](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=283#L281)

### L287 rankTwist

设坐标集的基数是 $n$。在范数一群上，把 $a$ 乘以限制角色 $\upsilon|_{U(1)}$ 的 $\lfloor n/2\rfloor$ 次幂。 [Lean 源码 · 定义秩相关的角色扭转](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=287#L285)

### L291 pairChar

源群和目标群各取行列式。源行列式施加 $b^{-1}$，目标行列式施加 $a$，相乘得到 $(g,h)\mapsto a(\det h)b(\det g)^{-1}$。 [Lean 源码 · 用两个行列式角色定义乘积群角色](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=292#L289)

### L296 pairWeil

将 Hom 空间的 Weil 作用沿 L257 的群同态拉回，再乘 L291 的标量角色。标量与线性算子交换，群元相乘时角色与 Weil 算子各自满足乘法，因此扭转后仍是群表示。 [Lean 源码 · 定义并验证带角色扭转的双群表示](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=297#L294)

### L301 pairTheta

给定 $f\in\mathcal S(\operatorname{Hom}(S,T))$，在双群的点 $(g,h)$ 先施加带扭转的 Weil 表示，再应用 Hom 空间的 theta 泛函。所得

$$
\theta_{a,b}^{S,T}(f)(g,h)=\theta_{\operatorname{Hom}(S,T)}\!\left(\omega_{a,b}(g,h)f\right)
$$

是后续取周期积分的 theta 核。 [数学证明 · theta 核的连续性与群作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l184-continuous_pairtheta) · [Lean 源码 · 定义双对偶 theta 核](/?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean&view=source&end=301#L299)
