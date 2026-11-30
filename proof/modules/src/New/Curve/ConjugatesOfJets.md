# CM theta jet 的整性、缩放与复共轭

有限平移真空生成局部标准数据。用 CM 曲线的 theta 乘积控制这些数据的 Taylor 级数，从而估计 Schur 提升的分母。另一条支链用 CM 互反律构造 Galois 共轭后的有限数据。[标准真空的构造](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean) · [清分母用于末端周期](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l120-dataexists_mul_endperiod_mem_embvalring)

### L25 Parameters.integralAfter.of_integral

若有限向量已经逐处整，则每个坐标乘二次基域中的代数整数 $\delta$ 后仍整。在所需位点限制，即得标准格包含于 $\mathrm{integralAfter}(\delta,S)$。[Lean 源码 · 坐标逐位乘整数](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=26#L25)

### L31 Parameters.finHeisOp_mem_standardData

标准数据由 $\delta y$ 在 $p$ 上方整的平移真空生成。再施加满足同样条件的 $x$，Heisenberg 乘法得到平移 $x+y$，乘一个半特征角色值。角色在 $p$ 进嵌入下范数为一，而允许的平移参数对加法封闭，所以生成元仍在标准模内。对系数和加法延拓即得稳定性。[Lean 源码 · 对生成元和整线性组合验证](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=36#L28)

### L40 Parameters.omega_mem_standardData

设 $g$ 在 $p$ 上方的局部最大紧群中。$g$ 将允许的平移向量 $x$ 送到 $gx$，仍满足 $\delta gx$ 在这些位点整。有限 Weil 作用将真空送到若干整平移真空的和，外面的 Weil 乘子在 $p$ 进嵌入下模为一。将该式代入每个平移生成元，用 Weil 与 Heisenberg 的等变性移动 $g$，再用 L31，得到 $\omega(1,g)$ 保持标准数据模。[Lean 源码 · 真空展开与 Weil 等变](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=50#L38)

### L55 Parameters.norm_jetSeries_le

设线性泛函 $L$ 在尺度绝对值为 $|\iota_p(c\,\mathrm{periodFactor})|$ 的全部 theta 乘积上都满足 $|\iota_p L|\le r$。要将界传到以 $c\,\mathrm{per}$ 缩放的标准 datum 的 jet。由于赋值环系数的范数至多一，满足界的集合是子模，故只需处理一个允许的平移真空。[Lean 源码 · 先按标准模的生成元归约](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=67#L52)

取 $M=p(dN_1)^6+1$，它与 $p$ 互素，且 $M^2$ 达到紧框架所需大小。紧框架构造给数据 $F$，其平移后的 Taylor 级数是 CM 曲线的 theta 乘积，并有有限真空展开。将此展开反向用于归一化真空，系数的 $p$ 进界由真空整性及 $|M|_p=1$ 控制。再平移到给定的 $x$，即可用保持有限数据值的有理点近似各个平移参数。[框架的有限数据](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l89-parametersexists_finitepart_of_istightframe) · [Lean 源码 · 用展开反换归一化真空](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=72#L59)

在 $p$ 上方，有理近似保留 $\delta x$ 的整性；其余位点可乘一个与 $p$ 互素的整数清除分母。因此各项由与 $p$ 互素的尺度、满足格条件的平移参数给出，恰落在所假设的 theta 乘积族中。逐项应用 $H$ 并用非阿基米德三角不等式，得标准数据的 jet 界。[Lean 源码 · 清除其他位点分母并检查乘积族条件](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=84#L72)

[Lean 源码](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=84#L55)

### L89 Parameters.norm_jet_jetSeries_le_one

设 $\delta\ne0$，测试多项式 $Q'$ 在 $\iota_p$ 下系数整。取尺度 $c=\bar\delta\,d$。L55 将估计化为 theta 乘积族上的估计。对该族，平移参数的倍数进入 CM 格，框架的系数乘 $\bar\delta\,d$ 后满足 theta 乘积整性引理所需的局部界。jet 与系数环映射交换，故可对映到赋值环的测试多项式直接应用整性引理。于是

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

先用有理左平移把两点放进 $p$ 进整数紧群或相应的对角陪集。核有理等变，Weyl 规范定义把有理作用移到向量中；紧群移位保持规范。剩下的 Weil 作用由整点给出，L112 保证 datum 仍属标准模。此时只需估计对角矩阵作用后的 jet 矩阵。Schur 对角公式逐坐标给出假设中的表权乘积，另乘行列式权，故矩阵每项的范数至多 $B$。最大坐标范数下，对任意 $\xi$ 用非阿基米德三角不等式即可得到所求规范界。[Lean 源码 · 移点、核等变及对角系数](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=133#L118)

### L137 Parameters.mem_raises_of_standardData

在 L121 取额外位移为单位，所以只需估计 Schur jet 项。其测试多项式有整数系数，故尺度 $\bar\delta d\,\mathrm{per}$ 上由 L89 得范数至多一。令 $L$ 为所用权在目标秩以下的列所含盒数。Schur jet 在变量缩放下齐次次数为 $L$，因此将尺度改为 $c\,\mathrm{per}$，矩阵元的界乘 $(|\iota_p(c)|/|\iota_p(\bar\delta d)|)^L$。代入 L121 得相同的规范增长界。[Lean 源码 · 整 Schur 多项式和尺度齐次性](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=143#L135)

### L148 Parameters.mem_raises_of_dvd

设 $d_0 f$ 是 $N$ 的标准 datum，$|\iota_p(c)|\le1$，并且 $d_0(Nd)^L\mid M$。把 $M$ 写成 $d_0(Nd)^L$ 乘整数。先对 $d_0 f$ 用 L137；因 $N$ 为有理整数，$\bar N=N$。再乘 $(Nd)^L$ 消去规范界的分母，剩余整数和 $c$ 的幂在 $p$ 进处模至多一。用 L106 得以 $Mf$ 为 datum 的 theta 核保持单位格。[Lean 源码 · 将整除分解代入规范界](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=153#L145)

### L164 Parameters.exists_semilinear_isJetConjugate

设 $V$ 为标准空间，$R$ 与共轭支撑不交，$\sigma$ 固定虚二次基域 $K$。CM 互反律给一个有限向量 $F$，其 Heisenberg 平移生成有限部分，在共轭下对应 $F'$ 的平移，平移参数乘固定有限阿代尔 $B_\sigma$。复端新尺度为 $t$，满足 $|t|^2=\Omega^{-1}$。Taylor jet 映射在有限部分上单射。因而将原 jet 取 $\sigma$、重排无穷位，并在新尺度用该单射的左逆，得到唯一的半线性映射 $L$。先在生成元上验证，再线性扩张，得到所有有限数据的 jet 共轭恒等式及

$$
L\rho(x)=\rho(B_\sigma x)L .
$$

[CM 共轭生成元](/proof/notes?file=src%2FNew%2FCurve%2FConjugateGenerator.lean#l26-parametersexists_isjetconjugate_generator) · [Lean 源码 · 构造左逆并核对 Heisenberg 作用](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=195#L157)

在 Heisenberg 乘法的中心角色上比较上述等式，得到 $\sigma\psi_0(z)=\psi_0(B_\sigma\overline{B_\sigma}z)$。由此可用有限 Weil 的半线性交织定理。它将 $L\omega(g)$ 化为 $\omega(g)L$ 乘乘子比值 $\sigma(\Delta(g))/\Delta(g)$，并给出一个范数一的标量阿代尔 $z$，使支撑于 $R$ 的命名数据变为 $\sigma$ 作用后的数据，再施加 $\omega(z)$ 及固定标量 $c_0$。若 $c_0=0$，归一化真空的所有有限平移经 $L$ 后的常数 Taylor 项都为零。jet 共轭恒等式把这些常数项识别为原真空值的共轭，与真空有非零取值矛盾。因此 $c_0\ne0$。[有限 Weil 的半线性交织](/proof/notes?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean#l37-spacesemilinear_intertwines_weil) · [Lean 源码 · 用真空层的常数项排除零标量](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=193#L179)

最后估计共轭后 $\rho(x)\omega(g)$ 作用于归一化真空的值。Heisenberg 平移只改变求值点和单位模因子，有限 Weil 乘子比值的模平方也是一。用 $L$ 的真空内积恒等式，先将归一化常数用已有真空的共轭估计控制。对单位真空的 Weil 平移，将范数平方写成 theta 内积的格点和。有限真空条件保证支撑格点之差乘 $N_1$ 后属于标准格，故在适当尺度下彼此至少距离一。实部的高斯函数由可求和的指数衰减控制。用分离点计数再开平方，并以无穷位数界合并常数，得到统一上界 $\exp(C(N_1 n+1)^2)$，其中 $C$ 取数据中的常数。[Lean 源码 · 真空内积、分离点与高斯估计](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=225#L196)

[Lean 源码](/?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean&view=source&end=225#L164)
