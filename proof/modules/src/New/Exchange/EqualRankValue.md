# 双曲平面的下降与等秩 theta 常数

互补秩的 theta 交换先在较大空间用标准数据建立，再沿适配分裂逐个去掉双曲平面。比例中的等秩值用正定空间和秩零空间两次交换求出。[互补秩交换的最终形式](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem)

[较大空间的实数据构造](/proof/notes?file=src%2FNew%2FExchange%2FRealPair.lean#l59-exists_stdexchange_top) · [周期与中心系数的比较](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l111-stdexchange_of_periods) · [从标准数据推广到所有相配数据](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l29-partner_mem_of_stdcoldatum) · [锥积分的行列式向量原像](/proof/notes?file=src%2FNew%2FExchange%2FDeterminantVectors.lean#l88-surjon_cone_integral_detvectors)

### L24 exists_isBaseAdapted

设目标符号向量的长度比 $W$ 多 $2|p|$，负号数多 $|p|$。在 $W$ 上加 $|p|$ 个双曲平面后，正、负号数分别符合目标。用保持符号的坐标双射重编号。双曲直和的分裂在重编号后仍有相同的 Gram 关系，有限框架的正交与整性也保持，所以得到所需符号的空间及适配分裂。[Lean 源码 · 重编号与整适配](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=29#L22)

### L31 slice_zero_congr

两分裂的各向同性框架 $k$ 只差指标重编号，且剩余空间的嵌入 $i$ 相同。混合模型取零项的公式只依赖这部分框架和嵌入。重编号保持相关 Gram 关系，所以两个零切片相同。[Lean 源码 · 比较混合模型零项](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=33#L31)

### L35 slice_zero_comp

复合分裂的混合模型零项可分两次取得。先取外层分裂的零项，再取内层零项，与一次取复合分裂的零项相等。应用积分向量的零项公式，并用第一阶段在真空向量上的取值核对归一化，得到 $\operatorname{slice}_{A\circ B}(0)=\operatorname{slice}_B(0)\circ\operatorname{slice}_A(0)$。 [复合分裂的零项公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean#l44-spacesplittingzeroterm_comp) · [Lean 源码 · 两阶段零项和真空归一化](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=39#L35)

### L44 exists_stdExchange_removing_planes

设 $W'$ 适配地分裂为 $W$ 加 $|p|\ge1$ 个双曲平面，$W$ 偶秩；比较空间 $V'$ 相对于 $V$ 同样多 $|p|$ 个正号和 $|p|$ 个负号。要找到无穷位数据变换 $f$，使较大空间的标准数据交换关系传到较小空间。右侧数据取沿分裂的零切片，等秩归一化函数 $\ell$ 保持。

**先去掉一个平面。** 将分裂的指标重编号为一个坐标，并为比较空间选同样增加一个平面的适配模型。从大侧常数项公式取得锥积分算子 $f$ 和比例 $\gamma$。若 $e=\operatorname{rk}V-\operatorname{rk}W/2$，则 $|\gamma|^2\Pi(e)=C\Pi(e+1)$。将较大比较空间移到已有模型只乘一个模为 $1$ 的数 $a$。[大侧常数项的推导](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l63-exists_constant_term_thetalarge) · [Lean 源码 · 构造并比较较大模型](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=63#L49)

对右侧也取源常数项。快速衰减和标准列数据的界许可交换目标积分与常数项展开。非零索引若能贡献，须在比较空间中给出非零各向同性列，可将它放入一个分裂。该分裂的零项公式将常数项化为目标侧零项。沿框架的平移一方面固定相关局部标准数据，另一方面对其零项取值乘一个非平凡相位，因此该项为零。只剩索引零的项，即较小一侧的标准列数据配对乘真空因子 $v_{\mathrm{vac}}$。若原交换因子为 $c$，新因子为 $c\,v_{\mathrm{vac}}a/\gamma$。以 $D$ 记原交换式的归一化常数，由 $\gamma$ 的模平方公式可取新常数 $DC/|v_{\mathrm{vac}}|^2$，使乘积由 $\Pi(e+1)$ 换为 $\Pi(e)$。锥积分在指定的参数、秩和权重下将行列式向量族满射到下降后的相应族。 [目标积分与源常数项的交换](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l64-integral_thetaintegral_lineradical) · [非零各向同性列的常数项](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l51-consttermat_smul_k) · [局部不变性与非平凡相位推出消失](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l60-name_eq_zero_of_invariant) · [Lean 源码 · 交换积分、消去非零索引并读出零项](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=82#L61) · [锥积分的行列式向量满射](/proof/notes?file=src%2FNew%2FExchange%2FDeterminantVectors.lean#l88-surjon_cone_integral_detvectors)

**再按平面数归纳。** 若至少有两个平面，取适配中间分裂，将原空间和比较空间都分成两段下降。将两次数据变换复合。L31、L35 保证右侧零切片在重编号与复合下相容，两次满射复合给出行列式向量的满射。[Lean 源码 · 取中间分裂并复合](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=87#L83)

[Lean 源码](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=87#L44)

### L97 exchange_of_partners

设 $W$ 偶秩，$W$ 的秩和符号由比较空间 $U,V$ 的秩和符号相加而来。给定一条适配的高秩分裂、等秩数据 $z$ 和 $U$ 一侧的快速衰减数据 $y$。先反转 $U$ 的符号与对应 Weil 坐标。坐标变换保真空与范数，由加权范数公式，变换后的数据仍快速衰减。用一个非负光滑紧支撑函数把这个向量延展到高秩模型，使指定的反向零切片回到该向量。高秩的标准交换命题产生一对数据，比例由 $z$ 的等秩比值控制。再用 L44 沿适配分裂下降。由 L35，下降后的右侧数据正是最初反转所得数据。[Lean 源码 · 高秩延展、标准交换和下降](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=119#L106)

这先给出标准相配数据的等式。对固定角色，两个 theta 项之差可写成只依赖第二份数据的等变线性映射。其核在相应局部群作用下稳定。标准列数据在核中，局部相配数据的生成引理便将消失推广到所有局部常值的相配列数据。最后将右路线的翻转坐标和商积分换回 $U$。数据转置与支撑共轭引入 $\chi(t)^{\operatorname{rk}U}$ 及一个核翻转常数，其模都为 $1$。因此新比例满足

$$
C|c|^2=\Pi\!\left(\operatorname{rk}V-\tfrac12\operatorname{rk}W\right)
\operatorname{equalRankThetaRatio}(z),
$$

并且对所有局部相配数据给出比较等式。[等变差及标准数据的生成](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l29-partner_mem_of_stdcoldatum) · [Lean 源码 · 推广相配数据并换回右路线](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=141#L120)

[Lean 源码](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=141#L97)

### L146 name_vacElem_of_isEmpty

在秩零空间，有限矩阵参数只有 $0$，盒指示函数在此取 $1$。因此任意 $\Phi$ 是盒指示函数的 $\Phi(0)$ 倍。由盒数据对真空向量的作用和线性性，得到 $\operatorname{name}(\Phi)\operatorname{vac}=\Phi(0)\operatorname{vac}$。[Lean 源码 · 化为盒指示函数](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=149#L146)

### L160 exists_equalRankThetaRatio_value

设 $W$ 有 $q$ 个负号，秩为 $2k+2q$，且每个无穷位的权至少为 $k$。取秩 $2k$ 的标准正定空间 $J$，用 L24 选择一个与 $W$ 同符号的空间 $X$，使 $X$ 适配分裂到 $J$。再令 $Y$ 为 $X$ 加一个双曲平面，$Y$ 因而也适配分裂到 $J$。设

$$
R_Y(\nu,v)=\frac{|\theta_{\mathrm{large}}(Y,Y;\nu,v)(1)|^2}{\Pi(\operatorname{rk}Y/2)}
$$

这个等秩归一化值采用标准行列式有限数据。这里的 $\Pi$ 是由所取驯角色确定的整数指标 Hecke $L$ 值积。 [整数指标的乘积](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l29-lvalueprodint) · [等秩值的定义](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l90-equalrankthetaratio) · [Lean 源码 · 正定模型与适配分裂](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=170#L157)

**取得一个非零值。** 假设所有驯角色和快速衰减数据的 $R_Y$ 都为零。因为 $\Pi$ 为正，等秩积分在单位处为零。偶秩等秩积分的常值性使它处处为零。用乘积数据的核分解，将这个消失代入高秩的周期交换关系，取右侧数据为零。L44 的行列式向量满射允许选择高秩数据，使下降到 $J$ 时得到真空向量。下降后的关系会令秩零比较空间上的真空值为零；而唯一参数为零且标准数据值为 $1$，直接计算为 $1$。所以只要取定一个这样的驯角色，全体归一化值便不能同时消失。如果角色族为空，对该族的断言直接成立。[等秩积分常值性](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l75-thetalarge_eq_apply_one_of_even_rank) · [Lean 源码 · 真空下降与非零性](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=192#L169)

**消去随角色变化的乘积。** 固定在某个角色处取得非零值的快速衰减数据 $v_1$。以同一个 $v_1$ 为等秩数据，在 $J$ 和秩零空间之间分别作两个方向的 L97 交换。两条关系的模平方分别含 $\Pi(k)R_Y(\nu,v_1)$ 与 $\Pi(-k)R_Y(\nu,v_1)$。将标准数据代入，用提升与下降的积分伴随把两比例的乘积识别成固定的秩零积分向量的值。由于 $\Pi(k)\Pi(-k)=1$，可得

$$
R_Y(\nu,v_1)^2=B C\,|\operatorname{ev}_0(x)|^2,
$$

右侧与 $\nu$ 无关。该比值非负，因此它本身为常数，选定的非零值说明常数非零。最后将 $X$ 换为同符号的 $W$。空间移动只乘单位模因子，等秩积分与评价点无关，故归一化值不变。这给出 $W$ 加一个双曲平面后的所需数据和常数。 [theta 提升与下降的积分伴随](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l117-thetakernelintegral_lift_eq_integral_descent) · [移动空间时的单位模因子](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l45-thetalarge_move) · [Lean 源码 · 两次交换、乘积相消和模型移动](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=209#L193)

[Lean 源码](/?file=src%2FNew%2FExchange%2FEqualRankValue.lean&view=source&end=209#L160)
