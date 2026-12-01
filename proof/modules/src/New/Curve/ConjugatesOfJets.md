# CM theta jet 的整性、缩放与复共轭

有限平移真空生成局部标准数据。用 CM 曲线的 theta 乘积控制这些数据的 Taylor 级数，从而估计 Schur 提升的分母。另一条支链用 CM 互反律构造 Galois 共轭后的有限数据。[标准真空的构造](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean) · [清分母用于末端周期](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l120-dataexists_mul_endperiod_mem_embvalring)

### L25 Parameters.integralAfter.of_integral

若有限向量已经逐处整，则每个坐标乘二次基域中的代数整数 $\delta$ 后仍整。在所需位点限制，即得标准格包含于 $\mathrm{integralAfter}(\delta,S)$。[Lean 源码 · 坐标逐位乘整数](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=26#L25)

### L31 Parameters.finHeisOp_mem_standardData

标准数据由 $\delta y$ 在 $p$ 上方整的平移真空生成。再施加满足同样条件的 $x$，Heisenberg 乘法得到平移 $x+y$，乘一个半特征角色值。角色在 $p$ 进嵌入下范数为一，而允许的平移参数对加法封闭，所以生成元仍在标准模内。对系数和加法延拓即得稳定性。[Lean 源码 · 对生成元和整线性组合验证](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=36#L28)

### L40 Parameters.omega_mem_standardData

设 $g$ 在 $p$ 上方的局部最大紧群中。$g$ 将允许的平移向量 $x$ 送到 $gx$，仍满足 $\delta gx$ 在这些位点整。有限 Weil 作用将真空送到若干整平移真空的和，外面的 Weil 乘子在 $p$ 进嵌入下模为一。将该式代入每个平移生成元，用 Weil 与 Heisenberg 的等变性移动 $g$，再用 L31，得到 $\omega(1,g)$ 保持标准数据模。[Lean 源码 · 真空展开与 Weil 等变](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=50#L38)

### L55 Parameters.norm_jetSeries_le

设 $L$ 是 Taylor 级数上的复线性泛函。假设对每个 $p$ 进像属于尺度 $|\iota_p(c\,\mathrm{periodFactor})|$ 的 theta 乘积族的级数 $\Theta$，有 $|\iota_p L(\Theta)|\le r$。要把这个界传到尺度 $c\,\mathrm{per}$ 的标准数据。由超度量三角不等式及赋值环系数的范数至多一，满足界的所有数据构成子模，故只需处理一个允许的平移真空。 [Lean 源码 · 先按标准模的生成元归约](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=67#L52)

取 $M=p(dN_1)^6+1$，它与 $p$ 互素，且 $M^2$ 达到构造紧框架的大小要求。以 $M$ 作框架公式的曲线尺度，得到有限数据 $F$，其有理平移的 Taylor 级数是 CM theta 乘积，且未平移时的常数项为一。真空展开把归一化真空写为平移后的 $F$ 之和。分母是平移集合的基数 $|K|=(M^2)^{2fn}$，其中 $f$ 为无穷位点数、$n$ 为秩。由 $|M|_p=1$、真空取值的整性及整重数，展开系数的模至多为一。再施加所给平移 $x$。Heisenberg 相位模一，且对各个所得平移可选保持 $F$ 的平移像不变的有理近似。 [任意充分大长度的紧框架](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l90-parametersexists_istightframe) · [平移和真空展开](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean#l30-spacevacuumexpansion) · [框架的有限数据](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l89-parametersexists_finitepart_of_istightframe) · [Lean 源码 · 用展开反换归一化真空](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=72#L59)

对展开中的移量 $x-y_j$，取有理近似 $\gamma$，使差为整向量，同时保持其对 $F$ 的作用。因 $My_j$ 整且 $\delta x$ 在 $p$ 上方整，$M\delta\gamma$ 在 $p$ 上方整。可用与 $p$ 互素的整数 $m$ 清掉其余位点的分母。用 Hermitian 和的整性，将 $mM\delta\gamma$ 代入框架公式，得各曲线移量 $y_{ik}$ 满足 $mM^2\delta y_{ik}$ 在曲线格中。Taylor 代入的共同系数为 $c\,\mathrm{periodFactor}/M$，其范数仍为所需尺度。因此每一项属于假设的 theta 乘积族，应用 $H$ 和超度量三角不等式即得界。 [保持有限向量的有理近似](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean#l32-exists_finiteimage_approx) · [Hermitian 和的整性](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l15-parametersherm_mem_quadint) · [Lean 源码 · 清除其他位点分母并检查乘积族条件](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=84#L72)

[Lean 源码](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=84#L55)

### L89 Parameters.norm_jet_jetSeries_le_one

设 $\delta\ne0$，测试多项式 $Q'$ 在 $\iota_p$ 下的系数整。取 $c=\bar\delta\,d$。应用标准数据的估计，把问题归约到 theta 乘积。对该族有与 $p$ 互素的整数 $m$，使各移量乘 $m\delta$ 后属于曲线格。归一化的框架坐标范数至多一，而 $|m|_p=1$，所以除以 $\iota_p(\overline{m\delta}d)$ 后的线性系数仍整。jet 与系数环映射交换，故可对已映入赋值环的测试多项式使用 theta 整性引理，得到 [从 theta 乘积传到标准数据](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l55-parametersnorm_jetseries_le) · [周期归一化的坐标界](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l45-parametersnorm_periodfactor_mul_conj_le_one)

$$
\left|\iota_p\,\operatorname{jet}\!\left(Q',
T_{\bar\delta d\,\mathrm{per}}f\right)\right|_p\le1 .
$$

[CM theta 乘积的 jet 整性](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l27-cmlatticejet_theta_prod_integral) · [Lean 源码 · 检查局部因子和测试多项式](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=96#L86)

### L100 Kernel.raises

对固定的源、目标平移 $d,d'$，$\Phi$ 属于 $\mathrm{raises}(d,d',c)$ 表示其核在任何点 $g,h$ 及向量 $\xi$ 上，将 Weyl 规范至多乘 $\max(c,0)$。源规范在 $gd$ 读取，目标规范在 $hd'$ 读取。零 datum 满足此界；对两个 datum 相加，超度量范数至多取两项范数的最大值，所以该集合对加法封闭。[Lean 源码 · 核的规范界及加法闭性](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=102#L98)

### L106 Kernel.smul_mem_raises

将 datum 乘 $z$，其 jet 矩阵作用和输出向量同乘 $z$，规范按 $|\iota_p(z)|$ 缩放。因此原界为 $c$ 时，只要 $|\iota_p(z)|c\le c'$，就得到 $c'$ 的界。若原 $c<0$，用定义中的最大值，原输出规范为零，结论同样成立。[Lean 源码 · 规范的齐次性](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=108#L104)

### L112 Parameters.pairWeil_mem_standardData

若 $g,h$ 都在 $p$ 上方整，它们在 Hom 上的有限作用也在这些位点整。双 Weil 作用就是这一作用乘两个行列式角色；角色范数为一。L40 控制 Hom 的 Weil 部分，再乘赋值环单位，仍落在标准模内。[Lean 源码 · Hom 整性和角色范数](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=116#L110)

### L121 Parameters.mem_raises_of_jet_bound

考虑由 $xdy$ 给出的额外目标位移，其中 $x,y$ 在 $p$ 上方整，$d$ 在各权嵌入下为对角矩阵 $\operatorname{diag}(u_\tau)$。假设标准 datum 的每个 Schur jet 矩阵元乘相应行列式权及表权的对角因子后，范数至多 $B$。要证带这个位移的核将规范至多乘 $\max(B,0)$。

用有理左乘，将源点 $g$ 移到局部紧群，并将目标侧 $hxd$ 移到同时属于该紧群与其 $d$ 共轭的交中。若目标左乘为 $\epsilon$，则 $\epsilon hxd$ 及 $d(\epsilon hxd)d^{-1}$ 均整，故 $\epsilon hxd y$ 与 $d\epsilon h$ 均整。核的有理等变与规范的变换公式允许在这些新点计算。去掉规范中右侧的整因子后，源规范在单位处读取，目标规范在 $d^{-1}$ 处读取，因此在输出端施加 $d$ 的权表示。剩余的 Weil 作用来自整点，标准数据模对它稳定。Schur 对角公式给出表权，并乘以行列式权，故每个矩阵元范数至多为 $B$。对最大坐标范数，用超度量不等式作用于任意 $\xi$，即得所求界。 [有理左平移与局部整性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l21-exists_mul_mem_integralabove) · [双 Weil 作用保持标准数据](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l112-parameterspairweil_mem_standarddata) · [Lean 源码 · 移点、核等变及对角系数](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=133#L118)

### L137 Parameters.mem_raises_of_standardData

在 L121 取额外位移为单位，所以只需估计 Schur jet 项。其测试多项式有整数系数，故尺度 $\bar\delta d\,\mathrm{per}$ 上由 L89 得范数至多一。令 $L$ 为所用权在目标秩以下的列所含盒数。Schur jet 在变量缩放下齐次次数为 $L$，因此将尺度改为 $c\,\mathrm{per}$，矩阵元的界乘 $(|\iota_p(c)|/|\iota_p(\bar\delta d)|)^L$。代入 L121 得相同的规范增长界。[Lean 源码 · 整 Schur 多项式和尺度齐次性](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=143#L135)

### L148 Parameters.mem_raises_of_dvd

设 $d_0 f$ 是 $N$ 的标准 datum，$|\iota_p(c)|\le1$，并且 $d_0(Nd)^L\mid M$。把 $M$ 写成 $d_0(Nd)^L$ 乘整数。先对 $d_0 f$ 用 L137；因 $N$ 为有理整数，$\bar N=N$。再乘 $(Nd)^L$ 消去规范界的分母，剩余整数和 $c$ 的幂在 $p$ 进处模至多一。用 L106 得以 $Mf$ 为 datum 的 theta 核保持单位格。[Lean 源码 · 将整除分解代入规范界](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=153#L145)

### L164 Parameters.exists_semilinear_isJetConjugate

设 $V$ 标准，$R$ 与其共轭不交，且 $\sigma$ 固定虚二次基域 $K$。CM 互反律给有限生成向量 $F$ 及其共轭数据 $F'$，两者的 jet 常数项均为一。记 $\pi_\sigma$ 为诱导的位点置换。生成元 $\rho(x)F$ 的 jet 取 $\sigma$ 后，等于 $\rho(B_\sigma x)F'$ 在新尺度 $t$ 的 jet 按 $\pi_\sigma^{-1}$ 重排所得，其中 $|t|^2=\Omega^{-1}$。因 $t\ne0$，新尺度的 Taylor jet 加重排在有限部分单射。对取共轭后的原 jet 应用该复合映射的线性左逆，得到 $\sigma$ 半线性映射 $L$，其在生成元上由上述对应确定。

为确定中心相位，先在秩一上用平移的局部常值性，选正整数 $a$，使 $\rho(a)F=F$、$\rho(B_\sigma a)F'=F'$。给定有限阿代尔 $z$，写 $z=ax$。比较先平移 $a$ 再平移 $2x$ 的乘法公式与共轭侧对应的公式，提出非零生成向量，得到 $\sigma\psi_0(z)=\psi_0(B_\sigma\overline{B_\sigma}z)$。故在任意秩上，Heisenberg 乘法公式的相位也相容。在生成元验证后用张成，得到 jet 共轭及平移恒等式 [非零尺度下的 jet 单射性](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l42-spaceeq_zero_of_jetseries_eq_zero)

$$
L\rho(x)=\rho(B_\sigma x)L .
$$

[CM 共轭生成元](/proof/notes?file=src%2FNew%2FCurve%2FConjugateGenerator.lean#l26-parametersexists_isjetconjugate_generator) · [Lean 源码 · 构造左逆并核对 Heisenberg 作用](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=195#L157)

由中心相位恒等式及平移交织，可以应用有限 Weil 的半线性交织定理。它给出 $B_\sigma$ 可逆，并将 $L\omega(g)$ 化为 $\omega(g)L$ 乘比值 $\sigma(\Delta(g))/\Delta(g)$。同时存在酉标量阿代尔 $z$，即 $z\bar z=1$，使真空和支撑于 $R$ 的命名数据在共轭后由 $\omega(z)$ 作用，再乘固定标量 $c_0$。若 $c_0=0$，则由真空公式及平移交织，归一化真空所有有限平移经 $L$ 后均为零。jet 共轭恒等式把其常数项识别为原真空值的共轭，和真空有非零有限取值矛盾。因此 $c_0\ne0$。 [缩放真空有非零有限取值](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l97-parametersexists_intvacuum_ne_zero) · [有限 Weil 的半线性交织](/proof/notes?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean#l37-spacesemilinear_intertwines_weil) · [Lean 源码 · 用真空层的常数项排除零标量](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=193#L179)

最后估计 $L\rho(x)\omega(g)\theta^\circ$ 的点值。平移交织只移求值点，Weil 乘子比值的模由其平方公式为一。因 $B_\sigma$ 可逆，常数项恒等式把 $L\theta^\circ$ 在全部有限向量的取值控制为原真空的共轭界 $e^{C_1N_1^2 n}$，其中 $C_1$ 是生成元定理的常数。由内积估计，其 Hilbert 范数也在同一界内。用真空的 Weil 平移公式，这控制了剩余标量的范数。

对单位真空的 Weil 平移，用 theta 内积求和公式写点值的模平方，有理位移的矩阵系数在有限支撑外为零，支撑内的模为 $\exp(-\pi r_\gamma^2/\sqrt d)$，其中 $r_\gamma$ 是移过空间中有理位移的无穷坐标范数。支撑上两点之差乘 $N_1$ 后落入基格，第一极小值至少为一。因此放大 $N_1$ 倍的无穷坐标两两相距至少一。设实维数 $m=2fn$，取 $A=m+1$，用平方配方将每项控制为 $\exp(\sqrt d\,A^2)\exp(-A r_\gamma)$。分离点求和引理取 $u_\gamma=e^{r_\gamma}$，给衰减因子的总和至多 $(1+2N_1)^m e^m$。

开平方，并用 $f\le N_1$，有 $A\le 2(N_1n+1)$。再用 $\log(1+2N_1)\le2N_1$，把点值界与前述标量界合并，得到 $\exp(C(N_1n+1)^2)$，其中数据常数 $C\ge C_1+2d+6$。 [Weil 乘子比值的平方](/proof/notes?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean#l28-multiplierratio_sq) · [theta 内积的有理位移求和](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l224-spacehassum_datainner) · [分离点的求和界](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l130-tsum_le_of_separated) · [Lean 源码 · 真空内积、分离点与高斯估计](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=225#L196)

[Lean 源码](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=225#L164)
