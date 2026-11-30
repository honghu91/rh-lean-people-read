# 抛物子群在混合模型零项上的作用

以下 $Z$ 表示分解 $D$ 的零项算子，$f[x]=Z\varrho(lx)f$ 是混合系数。记 $\upsilon$ 为分裂角色，$\chi_{\mathbb A}(t)=\upsilon(t)|t|_{\mathbb A}^{-1/2}$。 [抛物零项的精确陈述](#l100-spacesplittingzeroterm_omega)

零项的商平均构造，以及计算其缩放所用的真空值，可分别沿两个证明继续读。 [数学证明 · 零项算子的构造](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l535-spacesplittingexists_zeroterm) · [数学证明 · 适配真空的混合系数](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem)

内积的唯一性和真空矩阵系数分别控制模长与相位。 [数学证明 · 平移不变内积的唯一性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [数学证明 · Weil 真空系数的乘子公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem)

### L29 Space.Splitting.exists_hyp_levi_multiplier_nonneg

在 $p$ 个双曲平面的空间中，给定 $a\in\operatorname{GL}_p(\mathbb A_E)$。标架内的 $\operatorname{diag}(a^{-*},a)$ 保持双曲型。把它搬回标准坐标，得到 $g_1$。要证 Weil 乘子 $\Delta(g_1)$ 乘 $\upsilon(\det a)$ 后为非负实数。将乘子和角色拆成无穷及有限因子。 [Lean 源码 · 构造双曲 Levi 元并拆分乘子](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=34#L26)

在无穷位，乘子为负号坐标主块行列式的共轭。把双曲坐标换成标准正负坐标，所需的共轭行列式是 $2^{-p}\det(a_v^{-1}+a_v^*)$。乘上 $\upsilon$ 的无穷相位 $\det a_v/|\det a_v|$，结果为

$$
2^{-p}\frac{\det(1+a_va_v^*)}{|\det a_v|}\ge0 .
$$

有限位的双曲坐标变换整可逆，因此可用有限乘子的整换基公式，再按两个块分解。对 $b=a_f$，乘积为 $\Delta_f(b^{-*})\Delta_f(b)=|\Delta_f(b)|^2\overline{\chi_f(\det b)}$。乘上 $\upsilon$ 的有限因子后，只剩非负实数。各因子相乘得到结论。 [引用引理 · 分裂角色的无穷与有限分解](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq) · [引用引理 · 有限乘子的逆共轭公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l140-glmultiplier_star_inv_mul) · [Lean 源码 · 计算负块的行列式并化简有限乘子](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=45#L35)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=45#L29)

### L47 Space.Splitting.integrable_dataInner_mixedTerm

余空间的数据内积是有界半双线性形式。一个混合系数的范数由 $\|Z\|\|f\|$ 统一控制，因为 $\varrho(lx)$ 保范。另一个混合系数的范数在 $x$ 上可积。因此二者内积的模长被常数乘可积函数控制，连续性给出可测性，从而内积可积。 [数学证明 · 混合系数的可积性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean#l20-spacesplittingintegrable_mixedterm) · [Lean 源码 · 用内积的算子界控制被积函数](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=49#L47)

### L51 Space.Splitting.integral_dataInner_mixedTerm

考虑从混合系数构成的半双线性形式

$$
B(f,f')=\int\langle f[x],f'[x]\rangle_0\,dx .
$$

当同时对 $f,f'$ 作同一个 Heisenberg 平移时，混合模型作用律对两个系数施加同一个单位模字符、同一个余空间 Heisenberg 操作，并把 $x$ 平移同一个量。字符在内积中相消，余空间操作保持内积，最后用 Haar 平移换元得 $B$ 不变。Heisenberg 模型内积的唯一性说明存在常数 $C$，使 $B(f,f')=C\langle f,f'\rangle$。源码的唯一性引理直接允许对一族可积的半双线性形式求积分。 [引用引理 · 积分形式的 Heisenberg 不变性与唯一性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Lean 源码 · 用混合模型作用律检查同向平移](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=55#L51)

### L58 Space.Splitting.exists_zeroTerm_omega_eq_smul

设 $g$ 保持 $k$ 方向，并在余空间上的作用为 $g_0$。令 $R=\omega_0(g_0^{-1})Z\omega(g)$。检查 $R$ 在 $k$ 方向取零项所需的不变性，以及在余空间方向的 Heisenberg 等变性。前者用 $gk=ka$，后者用 $g\iota=\iota g_0+kc$ 及零项消去 $k$ 分量。因而 $R\varrho(lx)$ 也满足混合模型作用律。

选一个适配标架 $\kappa$。作用在适配真空 $u=\omega(\kappa)v$ 上时，$Z\varrho(lx)u$ 和 $R\varrho(lx)u$ 都是相同的真空函数乘余空间真空，系数分别为常数 $c'\ne0$ 和 $c$。混合模型作用律把比例 $c/c'$ 延伸到 $u$ 的任意 Heisenberg 平移。此类平移分离连续线性算子，所以 $R=(c/c')Z$。乘回 $\omega_0(g_0)$ 即得所需的零项变换，尺度待下条计算。 [引用引理 · 适配真空的混合系数](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [引用引理 · 由真空平移比较连续算子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l227-spaceext_of_vacelem) · [Lean 源码 · 扭回余空间作用后比较两个混合模型](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=65#L57)

### L70 Space.Splitting.zeroTerm_omega_levi

令 $g=\operatorname{levi}(a,g_0)$，用上一条写 $Z\omega(g)=c\,\omega_0(g_0)Z$。由于 $g^{-1}$ 在 $l$ 标架上按 $a^*$ 作用，Heisenberg 协变性给出

$$
(\omega(g)f)[x]=c\,\omega_0(g_0) f[a^*x].
$$

取适配真空 $u=\omega(\kappa)v$，其混合系数为 $c_0 W(x)v_0$，其中 $W$ 连续非负且 $W(0)>0$、$c_0\ne0$。因此 $B(u,u)>0$。由 $B=C\langle\cdot,\cdot\rangle$ 及 Weil 作用保内积，$B(\omega(g)u,\omega(g)u)=B(u,u)$。另一方面，以 $a^*x$ 换元得到 $B(\omega(g)u,\omega(g)u)=|c|^2|\det a|_{\mathbb A}^{-1}B(u,u)$，故 $|c|=|\det a|_{\mathbb A}^{1/2}$。 [数学证明 · 阿代尔矩阵换元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l73-volume_map_mulvec_adele) · [Lean 源码 · 用混合内积和换元确定模长](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=91#L70)

再比较 $B(u,\omega(g)u)$。混合系数一侧等于

$$
|c_0|^2 c\,\langle v_0,\omega_0(g_0)v_0\rangle_0
\int W(x)W(a^*x)\,dx .
$$

最后一个积分严格为正，因为被积函数在零点为正且连续。全数据一侧等于 $C\langle v,\omega(\kappa^{-1}g\kappa)v\rangle=C\,\overline{\Delta(\kappa^{-1}g\kappa)}^{-1}$，且 $C>0$。适配标架把 $\kappa^{-1}g\kappa$ 的乘子分成双曲 Levi 乘子 $\Delta(g_1)$ 和余空间乘子 $\Delta(g_0)$。因此消去非零的余空间真空矩阵系数后，$c$ 与 $\overline{\Delta(g_1)}^{-1}$ 相位相同。由第一条的正性，后者的相位为 $\upsilon(\det a)^{-1}$。结合模长，得到 $c=\chi_{\mathbb A}(\det a)^{-1}$。 [引用引理 · 真空矩阵系数由 Weil 乘子给出](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l208-spacedatainner_omega_of_vacelem) · [Lean 源码 · 按双曲部分与余空间分解乘子并确定相位](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=93#L76)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=93#L70)

### L100 Space.Splitting.zeroTerm_omega

设 $g$ 保持 $k$，在其上按 $a$ 作用，并诱导余空间等距变换 $g_0$。抛物分解写 $g=u\,\operatorname{levi}(a,g_0)$。对任意幺幂元 $u$，由于它在 $k$ 和余空间上的对角作用均恒等，零项变换先给出 $Z\omega(u)=c_u Z$。

幺幂与 Levi 坐标的公式提供一个 $b$ 和幺幂元 $u'$，满足 $b u'=u' u b$，其中 $b$ 是余空间作用恒等的 Levi 元。沿 $k$ 取零项后，等式两侧给出 $c_b c_{u'} Z=c_{u'}c_u c_b Z$。零项算子非零，因为适配真空在零处有非零系数。各群作用可逆，所以 $c_{u'}$ 非零，$c_b$ 也由 Levi 公式非零。消去即得 $c_u=1$。于是 $g$ 的零项只留下 Levi 的因子 $\upsilon(\det a)^{-1}|\det a|_{\mathbb A}^{1/2}$ 及 $\omega_0(g_0)$。 [引用引理 · Levi 与幺幂元的交换关系](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l230-spacesplittingexists_levi_mul_radicalelt_eq) · [Lean 源码 · 分解抛物元并用交换关系消去幺幂因子](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean&view=source&end=106#L95)
