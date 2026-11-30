# Hecke 值的逆比与方向代价

固定可用数据 $D$。记 $B_0=\mathcal B/(mk)$，$F_\ell=D.\mathrm{forcedPart}(\ell)$，并以 $\rho_p(\vartheta)$ 表示特征标对 $p$ 的扭转比。秩一比较的目标是把逆比的高度写成某个误差减去方向代价 $\mathscr U$。

## 选取局部绝对值大的项

### L28 exists_twisted_classSum_ge

在秩一群上，双陪集空间是有限交换群商 $Q=G/(\Gamma K)$。稳定子平凡，因此类和是对类代表的普通和，且常量 $1$ 的类和为 $|Q|$。选 $z$ 为单位类所用代表的逆，使这个代表右乘 $z$ 后成为 $1$。

有限群商的每个复特征标都能经行列式写成允许的 tame 特征标。对这些特征标取 Fourier 系数

$$
a_\chi=\frac{1}{|Q|}\sum_{g\in Q}\chi(gz)s(gz),
$$

其中 $g$ 取上述代表。由正交性，$\sum_\chi a_\chi=s(1)$，因为对每个其他类求特征标之和为零。在指定的 $\ell$ 进嵌入下，超度量三角不等式给出 $|\iota(s(1))|_\ell\le\max_\chi|\iota(a_\chi)|_\ell$。取达到最大值的一个，得到所求。 [Lean 源码 · 识别商、实现特征标及 Fourier 求和](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=45#L24) · [引用引理 · 用 tame 特征标实现商群特征标](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l97-autcharexists_mem_tamechars)

### L52 Data.exists_factorisation_le

设 $V^{|G|}=\prod_{\chi\in G}a(\chi)b(\chi)$。固定 $\psi\in G$。令 $\phi=\psi\chi^{-1}$，则 $\chi\mapsto\phi$ 是置换，且 $\phi\chi=\psi$。因此对所有 $\chi$ 的替换后因子 $a(\psi\chi^{-1})b(\chi)$ 求积，仍得 $V^{|G|}$。将各项映入带范数域并取绝对值，最大项的 $|G|$ 次幂至少为 $|\iota(V)|^{|G|}$。取该最大项，便得到所需分解。 [Lean 源码 · 置换乘积并比较最大因子](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=56#L49)

## 用平坦比较线构造测试形式

### L60 Data.Pair.xiSum

设 $\Xi_\vartheta$ 是平坦对的平凡提升，$\mathrm{den}$ 是该对的公共去分母整数。按其大侧层取有限类和，每项给 $F(h)$ 乘

$$
\frac{\mathrm{den}}{\mathrm{levelNorm}(\vartheta)^{m-1}}\,
\langle 1,\mathrm{den}\,\Xi_\vartheta(h)\rangle_{\mathrm{Gram}} .
$$

这里 $m$ 为该次平坦提升的目标秩。类和外再乘 $\mathrm{chosenGroupOrder}$。[Lean 源码 · 加权类和的定义](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=62#L58)

### L64 Data.Pair.xiSum_mem

`xiSum` 将 $F(h)$ 按秩一平坦提升的取值加权作类和。若所有 $F(h)$ 都在同一个局部整系数子模中，证明只需验证权重为整。类稳定子的阶整除 $\mathrm{chosenGroupOrder}$，所以类和前的因子消去这些分母。权重的第一部分为 $\mathrm{denomBound}/\mathrm{levelNorm}(\vartheta)^{m-1}$，其分子是整数，分母在 $\ell$ 处是单位。第二部分为 $\langle 1,\mathrm{denomBound}\cdot u_\vartheta(h)\rangle$，其中 $u_\vartheta$ 是平坦提升。把这个提升展开成点核，逐点核的 Weyl gauge 界给出右侧整性，而平坦权下的向量 $1$ 在共轭嵌入处为整。整性配对使内积属于局部整环。由子模对这些整系数乘法及加法封闭，结论成立。 [Lean 源码 · 权重定义和消去分母](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=69#L58) · [引用引理 · 点核整性](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l80-datapairweylgauge_pointkernel_le_one)

### L71 Data.Pair.smul_apply_xiSum

假设共轭线性泛函 $L$ 在各 $F(h)$ 上给出公共标量 $BA$ 乘以对应的秩一 kernel 取值。将 $L$ 移入 `xiSum`，权重取共轭，因此权重中的 $\langle1,u_\vartheta(h)\rangle$ 变成 $\langle u_\vartheta(h),1\rangle$。结合 $L(F(h))$ 的假设，内部类和正是用提升 $u_\vartheta$ 与核配对。由中心作用移位核，且 $u_\vartheta$ 在该作用下固定，这个配对的标量与 $g$ 无关。再对 $g$ 取类和并按真空尺度归一化，就得到 $\mathrm{intAlgPart}(\vartheta)$。因此乘上源码所列的常量类和与 $\kappa_0^m$，结果是 $B\,\mathrm{intAlgPart}(\vartheta)\,A$。 [Lean 源码 · 用中心作用改写配对并展开归一化](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=80#L71) · [中心作用的伴随与不变性](/proof/notes?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean)

[Lean 源码](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=82#L71)

### L87 Data.exists_test_form_inner_kernelForm

设 $p$ 是第 $j$ 步的秩一对，写 $z=p.z$。三个平坦对 $q_2,q_3,q$ 的块秩分别为 $4,4,2z-20$，其中 $q_2$ 用扭转 $\vartheta$，其余用平凡扭转。剩下一块的秩为 $12$。给定次数符合每处 jet 阶的单项式 $\alpha$ 及剩余矩阵 $x_0$。剩余块的特征标 $b$ 与另外三块的特征标相乘后等于整个秩一 datum 的特征标。假定 $\ell$ 与扭转层范数互素。 [Lean 源码 · 需要的秩、次数及字符条件](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=95#L84)

**构造。** 取读取这个单项式系数的整数调和向量。将 $x_0$、两块秩四的标准列嵌入、以及最后一块的对应列嵌入作块直和。用其定义点形式 $F(h_1,h_2,h_3)$，其中 $h_i$ 分别是三个平坦块的有限变量。对三者依次施加 `xiSum` 得到 $\Xi$。每个点形式逐嵌入整，因为调和向量的坐标是整数且选取的平移在相应局部格内。三次应用整性引理，得到 $\Xi$ 逐嵌入整。 [引用引理 · 整数调和向量读取单项式](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l80-exists_int_vector_harmonicpoly_eq) · [Lean 源码 · 拼接各块、定义点形式并证明整性](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=111#L96)

**配对。** 固定 $g$ 后，用点形式的配对式将 $\langle F(h_1,h_2,h_3),K_g\rangle$ 写成四块 theta 核的乘积。读取单项式时出现系数 $\prod_\tau J_\tau!/\prod_u\alpha_u!$，其中 $J_\tau$ 为 jet 阶。各平坦块的次数为零，剩余矩阵的指示条件逐位点分解，因此三个平坦核恰好符合 `smul_apply_xiSum` 的前提。逐块应用它，将核换成 $q_2,q_3,q$ 各自的 $\mathrm{intAlgPart}$。若 $N$ 为 $U(1)$ 的类数，$\kappa_0$ 为真空尺度，所得公式是

$$
N^3\kappa_0^{\,2z-20+8}\langle\Xi,K_g\rangle
=\frac{\prod_\tau J_\tau!}{\prod_u\alpha_u!}\,
\mathrm{intAlgPart}_q(1)\,\mathrm{intAlgPart}_{q_3}(1)
\,\mathrm{intAlgPart}_{q_2}(\vartheta)\,k_{\alpha,x_0}(g),
$$

其中 $k_{\alpha,x_0}$ 是秩十二的单项式核。 [Lean 源码 · 块核分解和剩余矩阵条件](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=124#L112) · [Lean 源码 · 三个加权类和](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=108#L106)

**测试条件。** 对每个允许的 Hecke 位点，与非提升测试空间中的向量配对。展开三个类和，把一个秩一的类和送入周期消失引理。该引理所需的剩余数据固定性来自块矩阵的最后一组行。标签相容性用每个反射和作用在所给标签幂等元上的公式核对，扭转位点的非平凡性给出消失所需的字符条件。于是对其余变量逐项的秩一周期为零，全部配对也为零。因此 $\Xi$ 还满足 `IsTestForm` 的正交条件。 [引用引理 · 秩一周期消失](/proof/notes?file=src%2FNew%2FRows%2FMemberOrthogonality.lean#l62-stdclasssum_period_eq_zero) · [Lean 源码 · 消失条件及剩余矩阵检查](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=146#L125)

[Lean 源码](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=148#L87)

## 单个逆比的高度

### L154 Data.heightLe_inv_ratio

**命题。** 对合适扭转族、固定的提升步 $j$ 和该步的秩一对 $p$，族 $\rho_p(\vartheta_\iota^j)^{-1}$ 的高度至多为 $6B_0-\mathscr U$。

**公共辅助数及其复端界。** 对秩 $2p.z-20$ 和秩 $4$ 的平坦块，为每个 tame 特征标选一对；另取固定的秩四分歧对 $q_2$。对目标 jet 的次数用深度引理，得到非零归一化数 $t$，使每个局部嵌入处都存在有足够大局部绝对值的归一化系数。令 $V$ 的 $|G|$ 次幂等于对所有 tame 特征标的乘积，每个因子是相应平坦对的两个平凡扭转值乘 $t\,\mathrm{intAlgPart}_{q_2}(1)$。这些数非零。对任意复自同构，用最大因子引理与平坦值的上界 $e^{x^{34}}$，再用 $|\sigma(t)|\le e^{fmb/k}$ 及尺度界，得 $|\sigma(V)|\le e^{B_0}$。故 $V\bar V$ 可作复端预算 $2B_0$ 的共同辅助数。 [Lean 源码 · 深度引理与根的选择](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=170#L156) · [引用引理 · jet 归一化数](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l33-datadepth_indicator_jet) · [Lean 源码 · 公共辅助数的复端界](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=174#L171)

**在每个局部嵌入处得到测试配对下界。** 固定 $\iota=(\ell,\jmath)$，简写 $\vartheta=\vartheta_\iota^j$、$u_\vartheta=p.\mathrm{trivialLift}(\vartheta)$。深度引理给出的单项式核表达式至少有一项达到 $\ell^{-F_\ell}$ 的下界。应用有限 Fourier 求和，在秩一类和中选出平移和一个 tame 字符 $\psi$，保住该下界。再把 $\psi$ 分解成两个平坦块的字符，使其平坦值乘积连同上面的公共常数具有局部绝对值至少 $|\jmath(V)|_\ell$。用测试形式引理把相应单项式核替换为与秩一提升的配对，并用 $\mathrm{intAlgPart}_{q_2}(\vartheta)/\mathrm{intAlgPart}_{q_2}(1)=\rho_{q_2}(\vartheta)$。消去相同的真空尺度、阶乘和类数因子后，得到某个测试形式 $\Xi$ 满足

$$
|\jmath(V)|_\ell\,\ell^{-F_\ell}\le
\left|\jmath\!\left(N^2
\frac{\langle\Xi,u_\vartheta\rangle}{\rho_{q_2}(\vartheta)}
\right)\right|_\ell.
$$

[Lean 源码 · 用深度、Fourier 字符、因子分解和配对式保留下界](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=216#L197)

**用秩一分母界组合两个嵌入。** 分别对 $\jmath$ 和 $\jmath\circ\mathrm{conj}$ 应用刚才的下界，得到两个测试形式。将不等式相乘。把它们的配对乘积除以 $\|u_\vartheta\|^2$，这正是将一侧投影到 $\mathbb C u_\vartheta$ 后的内积。秩一分母界在乘以 $N$ 后给出局部绝对值至多 $e^{\gamma_\ell}$。用 $\rho_{q_2}(\vartheta)$ 为实数，整理得到

$$
\left|\jmath\!\left(
V\overline V\,\frac{\rho_{q_2}(\vartheta)^2}{N^3\|u_\vartheta\|^2}
\right)\right|_\ell\le e^{\gamma_\ell+2F_\ell\log\ell}.
$$

合适扭转的预算给出任意有限素数集上的 $\sum_\ell\gamma_\ell\le B_0$，所以分式族的高度至多为 $3B_0+2\sum_\ell F_\ell\log\ell$。此处 $F_\ell$ 只在有限支集有贡献。 [秩一分母界的证明](/proof/notes?file=src%2FNew%2FSelmer%2FRankOneDenominator.lean#l43-denominatorlerank_one_bound) · [Lean 源码 · 两个嵌入相乘并提取局部预算](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=191#L175)

**恢复目标逆比。** 乘回 $q_2$ 的逆平方比，其高度至多为 $2x^{999}\le2B_0$。再乘平凡提升的平方范数，它的高度至多为 $B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau))$。从而得到 $\|u_1\|^2/(N^3\|u_\vartheta\|^2)$ 的高度，至多为

$$
6B_0-\sum_\tau\operatorname{jetSize}(w_0(\tau))
+2\sum_\ell F_\ell\log\ell=6B_0-\mathscr U.
$$

最后用秩一范数的归一化公式恢复 $\rho_p(\vartheta)^{-1}$。所差的层范数幂在所选素数处是单位，乘回的整数 $N^3$ 的局部绝对值至多为 $1$。由高度单调性，目标逆比沿用同一上界。 [平凡提升的高度证明](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l83-dataheightle_norm_triviallift_sq) · [Lean 源码 · 恢复逆比并识别方向代价](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=196#L188)

[Lean 源码](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=216#L154)

## 合成完整 Hecke 值乘积

### L223 Data.heightLe_inv_heckeValueProd_div

**命题。** 对每一步 $j$，令 $\Gamma(\vartheta)$ 为 `heckeValueProd`。合适扭转下的反向比 $\Gamma(1)/\Gamma(\vartheta_\iota^j)$ 的高度至多为 $10mx^{999}+k(6B_0-\mathscr U)$。

对 `linePair` 的三个对分别应用 $L$ 值乘积分解。得到各低点逆比的平方，外加扭转层范数的整数次幂，后者在该有限位点为单位。无符号对中，较高的 $z$ 区间长 $k/2$，满足秩一条件，每个逆比用上一条。其余三段的长度为 $7m/2,m,m/2$，总共 $5m$ 个分歧逆比，每个用合适扭转给的 $x^{999}$。先加上全部高度，再因这些逆比取了平方而乘以 $2$，得到 $k(6B_0-\mathscr U)+10mx^{999}$。 [低点比的分解证明](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l166-datapairlvalueprod_eq) · [Lean 源码 · 按秩一和分歧计数，再取平方](/?file=src%2FNew%2FRows%2FHeckeValueHeight.lean&view=source&end=237#L218)
