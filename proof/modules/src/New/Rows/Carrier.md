# theta 核交换与共同载体

先把一个方阵块的角色从周期中移出，再用互补秩交换把类和化为两个 Hecke $L$ 值积控制的比例。应用到指定秩和行列式后，各扭转的类和都落在同一个载体形式所张成的直线上。[载体的定义](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l289-carrierform) · [互补秩交换](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem)

### L42 isRapid_modKernel

设模数有非空支撑，并且有限数据 $\Psi(y)\ne0$ 的每个矩阵 $y$ 都有左逆。对任意所需的衰减幂，将 $\Psi$ 代入 theta 的模数数据衰减定理。多项式产生的 Fock 向量的加权范数有限，故定理为固定目标点 $h$ 给出关于源变量 $g$ 的同一高度幂衰减。对每个幂均成立，即得到快速衰减。[Lean 源码 · 使用数据支撑和 Fock 向量的加权范数](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=45#L42)

### L52 explicit_matching_of_sum

设驯角色的约化为 $\chi$，辅助核的模数 $\mathfrak n$ 整除 $\mathfrak m$。记 $H=\mathrm{GL}_b(\mathcal O/\mathfrak n)$。先把模 $\mathfrak n$ 的 $f$ 拉回到模 $\mathfrak m$。在直接和的核中取行块数据

$$
\Psi_0(y)=\chi(\det y_1)\,f(y_2\bmod\mathfrak n).
$$

当这一值非零时 $y_1$ 可逆，拼上零块即得 $y$ 的左逆。由 L42 保证积分收敛。对 $H$ 中每个元素取紧群提升，把右平移后的 $\Psi_0$ 乘该提升行列式角色的逆并求和，得到 $\Psi_{\mathrm{av}}$。有限 Weil 平移公式把每个角色因子消去，商积分换元表明各项积分相同，故总和为 $|H|$ 倍。[Lean 源码 · 快速衰减与陪集平移](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=70#L60)

与 $\Psi_{\mathrm{av}}$ 相配的另一侧数据是

$$
\Phi(x_1,x_2)
=\chi(\det x_2)
\sum_{k\in H}f\bigl((x_2^{-1}x_1\bmod\mathfrak n)k\bigr).
$$

这是方块相配关系，因 $x_2$ 可逆时可对有限群的指标作平移换元，不可逆时角色让该项为零。用假设的相配核恒等式把积分化成 $\kappa'\sum_u K(\Phi,h,u)$。另一方面，直接和上的原核由两块数据的乘积公式分解。将第一核乘 $\kappa\,\Xi(h)$ 并取 $h$ 的类和，按假设得到 $F$。将有限类和交换并移到积分外，获得

$$
\frac{\kappa\kappa'}{|H|}
\sum_u\sum_h\Xi(h)K(\Phi,h,u)
=\int F(x)\theta[f,P](x,g)\,dx .
$$

[方块相配公式](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l94-partner_block) · [Lean 源码 · 合并两个类和与周期](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=75#L66)

[Lean 源码](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=75#L52)

### L80 stdClassSum_rowStabilizer_eq

令 $H$ 为补列固定且 $w$ 稳定的剩余矩阵子群。$F$ 在 $H$ 下左不变。先把 $H$ 层的类和写成类积分，再在最大紧层上对剩余群模 $H$ 的陪集代表求和。层指数改变积分归一化，恰由陪集数补足。无穷位向量在正定酉群下固定，所以有理右侧点引起的无穷位变换不影响这个类积分。[Lean 源码 · 层指数换算、有理不变性与陪集展开](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=95#L77)

用有限右平移公式，在一个陪集 $\bar k H$ 上把输入方块变为 $\bar k^{-1}(x_1,x_2)$，外乘 $\chi(\det\bar k)$。列数据和补列指示函数的乘积只在 $\bar k^{-1}x_2\in H$ 时非零。若 $x_2$ 可逆，恰有一个陪集符合。该项的角色合为 $\chi(\det x_2)$，$F$ 的参数为 $(\bar k^{-1}x_2)^{-1}\bar k^{-1}x_1=x_2^{-1}x_1$。若 $x_2$ 不可逆，所有项为零且 $\chi(\det x_2)=0$。所以陪集和给出最大紧层上的数据 $\chi(\det x_2)F(x_2^{-1}x_1)$。[列数据如何截取稳定子](/proof/notes?file=src%2FNew%2FRows%2FPartnerCut.lean#l33-columndatum_mul_ite_eq) · [Lean 源码 · 比较各个剩余矩阵的值](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=103#L96)

[Lean 源码](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=103#L80)

### L112 explicit_matching

设 $W,V'$ 的负号数均为 $|l|$，正定另一侧的秩为 $\operatorname{rk}V'+2d$，两侧秩之和等于 $\operatorname{rk}W$，且 $\operatorname{rk}W\ge2|l|+2$。设驯角色 $\alpha$ 的权为 $\gamma_\tau=|l|-|\iota(\tau)|$。令 $\nu=\alpha^{-1}\upsilon^{\operatorname{rk}V'+d}$，其权为 $\operatorname{rk}W/2-\gamma_\tau$，满足互补秩交换的权不等式。由无穷位匹配先选 $Q_0$，再用交换定理取得正定端的快速衰减向量 $v$。该向量与 $\alpha$ 无关。对每个 $\alpha$，交换定理给出非零 $c_{\rm ex}$，其平方模是固定常数乘 $\mathrm{lValueProd}(\nu,d)$。 [互补秩的交换定理](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem) · [无穷位匹配](/proof/notes?file=src%2FNew%2FRows%2FRealMatching.lean#l61-real_matching) · [Lean 源码 · 秩和权的检查及交换常数](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=126#L105)

将正定端的 theta 积分及无穷位右平移作为连续泛函 $\ell_x$，将另一端的积分乘 $c_{\rm ex}$ 作为多项式泛函 $\ell'$。相配数据给出两套泛函的兼容性，另一侧的数据非零处有左逆，保证多项式向量的积分收敛。无穷位匹配用任意 $\eta$ 的堆叠向量替代 $v$，比例为 $\kappa(v)$，同时把另一侧改成匹配多项式。除以 $c_{\rm ex}$，得到 $c=\kappa(v)/c_{\rm ex}$，其平方模为 $C/\mathrm{lValueProd}(\nu,d)$。因 $v$ 固定，$C$ 与驯角色的选择无关，且允许 $C=0$。 [Lean 源码 · 泛函的定义、收敛与匹配条件](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=137#L127)

最后，正定端的堆叠向量在该侧无穷位群下固定。相配数据在有限端的行列式角色与 Weil 平移因子相消，因而积分可写成最大紧层的类和。再以核的角色扭转恒等式把平凡角色改为任意 $\beta$，使另一侧的角色变成 $\alpha/\beta,\alpha$。这给出定理的两端表达。[Lean 源码 · 正定类和及角色替换](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=146#L138)

[Lean 源码](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=146#L112)

### L159 stdClassSum_det_modKernel_eq

设 $m>0$ 为偶数。在 L112 取 $W=I_m$、$V'=0$、$d=m/2$，负块为空且 $|\iota(\tau)|=c_\tau$。正定端的堆叠多项式化为各位完整行列式的 $c_\tau$ 次幂。选方块相配数据，使其有限端为 $\chi\circ\det$。另一侧的矩阵空间和变量均空，theta 核为常数 $1$，所以积分只是零空间商的正体积。将该体积除入交换常数，并在平方模公式中作同样的正规化，即得 $\gamma\sum_h\theta(g,h)=1$，其中

$$
|\gamma|^2=C/\mathrm{lValueProd}(\alpha^{-1}\upsilon^{m/2},m/2).
$$

等式也给类和及 $\gamma$ 非零。[Lean 源码 · 退化到零空间并除以体积](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=171#L154)

### L178 stdClassSum_carrierXi_eq_carrierForm

设 $m>0$ 偶且 $c$ 为权零驯角色。把 L159 应用于 $c^{-1}$ 和零次数，得到归一化常数 $\gamma_1$，其平方模的分母为 $\mathrm{lValueProd}(c\upsilon^{m/2},m/2)$。对这条常数恒等式取共轭，并把一侧换成负定 $I_m^-$。核取负时除 $\overline{\gamma_1}$ 外只引入模一常数和 $\chi(\mathrm{normNegOne})$ 的幂。这样得到 L52 所需的负定一侧常数周期。[核取负与数据共轭](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l105-exists_modkernel_neg_left) · [Lean 源码 · 选取第一归一化常数](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=195#L182)

接着在 L112 取 $W=I_m\oplus$ 载体空间、$V'=I_m^-$、$d=m$、$\alpha=c\upsilon^m$，堆叠因子的指标集为空。匹配多项式只剩负负块行列式的 $2m$ 次幂。所得第二归一化常数 $\gamma_2$ 的平方模的分母为 $\mathrm{lValueProd}(c^{-1}\upsilon^m,m)$。在 L52 取 $\mathfrak n$ 为单位模数、$f=1$，其平均的群阶为一。按核在源端直和上的分解，一块的类和是 $\mathrm{carrierXi}$，另一块的有限数据正为 $\chi\circ\det$。合成两条归一化恒等式，得到

$$
\gamma\sum_h\mathrm{carrierXi}(h)\,
\theta_{\upsilon^m,c}[\chi\circ\det,1](x,h)
=\mathrm{carrierForm}(x).
$$

$\gamma=\gamma_2\overline{\gamma_1}$ 乘模一的取负修正。平方模的两个 $L$ 值积因子相乘，即为声明的比例。[Lean 源码 · 合成两次匹配与源端直和分解](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=199#L187)

[Lean 源码](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=199#L178)
