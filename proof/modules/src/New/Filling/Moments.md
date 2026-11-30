# Poincaré 二阶矩怎样给出平移后的维数界

记 $D_c$ 为列空间维数，$\nu$ 为幺幂共体积，$\mathcal G$ 为有限约化群，$\bar{\mathcal S}$ 为 Bessel 子群的约化像。若 $A_T(c,s,c')$ 是某个有理项集 $T$ 的振幅和，能量是按所选 $s$ 及两个列类求和的 $\|A_T(c,s,c')\|^2/\nu^2$。记 $D=D_c^2/(\mathrm{Deg}\,\mathrm{mass})$、$D_1=|\bar{\mathcal S}|D_c$。证明先控制主项和两个误差项，再用 Hilbert–Schmidt 内积把能量转为维数界。 [能量定义](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l20-fillingenergy) · [数学证明 · 填充数据和尺度](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean)

二阶矩中的退化项通过字符相容性分层，不同链接的配对再用子格判别式与权重和控制。 [数学证明 · 退化项与截断误差的控制](/proof/notes?file=src%2FNew%2FFilling%2FCrudeEnergy.lean#l180-fillingenergy_le_of_linkenergy_le)

## 中心投影在 Bessel 子群上的迹

### L40 Filling.re_trace_besselS_le

设 $x$ 是第 $i$ 个有限约化因子群代数中的中心投影，$(x(1))_{\Re}\le b^{-8}/2$。把所有选定位点及其共轭合为 $T$。这组位点之外 $g^{-1}$ 整，由有限约化判据可在其补集的整幂等元上验证。取相应标准格层，令 $C=K_T(g)$、$K$ 为整酉群。对每个 $s$ 选全局整提升 $k_s$，其约化仅在第 $i$ 个因子取 $s$。由于约化等价于局部主层陪集相同，局部陪集 $(k_s)_T C$ 两两不交。记

$$
I_s=\int_K \chi_g(y(k_s)_Ty^{-1})\,dM(y).
$$

当外层变量从 $(k_s)_T$ 换成同一个 $C$ 陪集里的点时，正规性和相位的右不变性保持该内层积分。故 $M(C)\sum_s|I_s|^2\le Q(K)$。底层相位主项上界取指数零，并使用 $M(K)\ge2^{-n}$ 和非单位体积至多一，得到 $\sum_s|I_s/M(K)|^2\le2$。 [数学证明 · 底层相位积分的主项](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l387-integralplaceisstdlevelfloorzeroform_le_main_term) · [Lean 源码 · 用互异主层陪集取得相位的平方和界](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=61#L39)

现在将振幅迹识别为相位和。对 $y\in K$ 取其全局整提升 $h$，令 $\ell=h k_s h^{-1}$。中心系数在共轭下不变，故可把加权剩余矩阵重编为 $\bar\ell$。若 $\chi_g(\ell_T)\ne0$，有局部幺幂元 $u_T$ 使 $u_T^{-1}\ell_T\in C$。将其在 $T$ 外以一延拓，得到整有限幺幂元 $u$，它与 $\ell$ 的约化相同。幺幂变换律与单位剩余矩阵的对角振幅公式给出

$$
\nu^{-1}\sum_c\operatorname{tr}A_{\mathcal S}(c,\bar\ell^{-1},c)
=D_c\,\chi_g(\ell_T).
$$

[数学证明 · 幺幂相位变换](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l181-amplitudesum_besselu_mul) · [数学证明 · 单位剩余矩阵的对角振幅](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l201-amplitudesum_bessels_one) · [Lean 源码 · 重编剩余类并处理非零相位](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=87#L75)

若相位为零，假设有一个 Bessel 项给出该剩余矩阵。在 Bessel 分解中取出其中间酉因子。因为整个相对位置整，中间因子也整。在另一辅助素数的全部选定位点，整个相对位置约化为一。中间因子的矩阵项要么读自相对位置，要么取自一，所以它也约化为一。正定酉群的自由层引理迫使中间有理元为一。这样原相对位置就是幺幂元，给出了使 $\chi_g(\ell_T)$ 非零的分解，矛盾。因此此时振幅迹也为零。 [数学证明 · 大素数层上的有理稳定子平凡](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l170-fillingeq_one_of_reduceat_eq_one) · [Lean 源码 · 零相位时排除有理 Bessel 项](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=100#L88)

上述恒等式对 $K$ 积分并除以 $M(K)$，加权迹成为 $D_c\sum_s x(s)I_s/M(K)$。中心投影自伴且幂等，所以 $\sum_s|x(s)|^2=(x(1))_{\Re}$。Cauchy–Schwarz 给出其模至多 $D_c\sqrt{2\,b^{-8}/2}=b^{-4}D_c$，实部也满足此界。 [Lean 源码 · 用投影系数恒等式和相位平方和作 Cauchy–Schwarz](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=74#L62)

[Lean 源码](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=100#L40)

## 固定向量条件下的主能量

### L105 Filling.energy_fixingSet_le

设 $S_g$ 是第零辅助素数上的指定位置集，$m=|S_g|$。令 $Y=b^{-6km}$、$x=b^{-4}$、$\tau=b^{kf/4}$。对于满足 $\mathrm{fixingSet}(S_g,D_0)$ 的 $s$，所给局部非零固定向量使它达到范数乘积 $X=q_0^m$。当 $S_g$ 不是全集，保留全部链接。当 $S_g$ 为全集，保留集取空，此时 $\tau^{12}D/X^k\le b^{-7kf}D\le YD$。又 $\tau^{44}D_1\le D$，而 $Y\ge b^{-6kf}=\tau^{-24}$，所以 $\tau^{20}D_1\le YD$。因此可将粗能量估计中的误差容量取为 $YD$。它只剩下需要估计的截断链接能量。 [引用引理 · 由截断链接能量控制全能量](/proof/notes?file=src%2FNew%2FFilling%2FCrudeEnergy.lean#l180-fillingenergy_le_of_linkenergy_le) · [Lean 源码 · 验证固定范数与误差容量](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=120#L105)

对需要保留的链接，剩余条件保证在某个选定位点所有前导子式都非零。这些子式来自整相对位置，约化非零推出原有理子式非零。因此可用大胞分解，把指定链接的振幅和按 Weyl 参数 $p$ 展开为有限位截断的振幅和的绝对收敛极限。对任意有限个 $(c,s,c',\Lambda)$，可先取有限 Weyl 参数集逼近各和，再增大 $T$ 使每个有限位截断振幅趋于对应振幅。 [数学证明 · 按 Weyl 参数重新编排全局振幅并取局部极限](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean) · [Lean 源码 · 从约化子式取得大胞分解并对两个截断取极限](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=142#L121)

记 $\ell_{v,a}$ 为框架缩放的平方、$P=\prod_{v,a}\ell_{v,a}^{k+2(o-a)}$、$I$ 为 Bessel 坐标数、$c_G$ 为大胞常数。实位相关张量中，对所有 Weyl 参数共同的缩放系数为

$$
r_*=\frac{c_G^{f/2}}{I}\prod_{v,a}\ell_{v,a}^{k-1+2(o-a)}
=\frac{c_G^{f/2}P}{I\prod_{v,a}\ell_{v,a}} .
$$

对固定的末配对 $t$，实位频带顶层形式是归一化相关张量的 Gram 矩阵。乘积向量的相关积分按无穷位因式分解。规范化末配对为 $\Phi_v(t)/N$，给出公共因子 $\sqrt{G}=(\prod_v(|\Phi_v(t)|^2-N^2))^{(k-1)/2}$。其余 Weyl 参数在实位产生绝对值幂，有限位头密度由乘积公式正好给出这些幂的倒数。因此合在一起的系数满足 $\rho_p\kappa_o(p,1)=r_*\sqrt G$，且同一 $t$ 的块具有共同 Gram 矩阵。 [Lean 源码 · 逐位点的相关张量分解与头密度抵消](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=181#L165)

按 $t$ 分组，对有限多个块选共同的足够小的紧开加法子群 $L$。每组用局部顶层核控制平方和，所有 $t$ 与 Weyl 参数求和后可用阿代尔筛。它的测度因子是

$$
C_{\mathrm{pois}}=\operatorname{vol}(\widehat{\mathcal O})^n\big/\prod_{v,a}\ell_{v,a}^2,
\qquad
\frac{C_{\mathrm{pois}}}{r_*^2}
=\frac{\operatorname{vol}(\widehat{\mathcal O})^n}{c_G^f}\left(\frac{I}{P}\right)^2.
$$

因此有限平方和除以 $\nu^2$ 后，至多

$$
\frac{(1+b^{-6})\,\mathrm{packetConst}\,C_{\mathrm{pois}}}{r_*^2\nu^2\,\mathrm{Deg}}
\left((1+b^{-6})Y(1+b^{-10})^f+b^{-6kf-10}\right).
$$

[数学证明 · 顶层核控制固定末配对的振幅块](/proof/notes?file=src%2FNew%2FFilling%2FFiniteSystem.lean#l156-fillingisfillinglevelsum_blocks_le_topkernel) · [数学证明 · 阿代尔筛的测度与底层项](/proof/notes?file=src%2FNew%2FFilling%2FGlobalSieve.lean#l172-fillingsieve) · [Lean 源码 · 选共同的局部邻域并按末配对求和](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=155#L142)

包常数的可容许性条件给出 $\mathrm{packetConst}\,C_{\mathrm{pois}}/(r_*^2\nu^2\mathrm{Deg})\le(1+b^{-9})D$。又 $f\le b/1000$，所以 $(1+b^{-10})^f\le\exp(f b^{-10})\le1+b^{-9}$。由 $b^{-6kf}\le Y$，上式至多 $(1+b^{-4})YD$。这对所有有限部分求和成立，故可取全链接能量的同一上界。将 $w=(1+x)YD$ 与误差容量 $YD$ 代入粗能量估计，得到 $\big((1+x)^3+x^3\big)YD$。由 $b\ge1000$，该值至多 $(1-x)(1+9x)YD$。 [Lean 源码 · 合并包常数、无穷位损失与最终误差](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=164#L156)

[Lean 源码](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=182#L105)

### L189 Filling.energy_compl_besselS_le

现在取 Bessel 子群补集中的项，剩余矩阵 $s$ 的第 $i$ 个分量要求来自 $\bar{\mathcal S}$。Bessel 子群逐个固定首个框架向量 $e_0$。在这一个辅助素数上，给定的 $f$ 个选定位点及其共轭都如此，因为共轭矩阵仍具有同一旗形状。所以固定向量的范数积可取 $X=q_i^{2f}$。 [Lean 源码 · 两个约化方向都固定首个框架向量](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=218#L192)

若有样本项满足正常形 $0$，首个共有向量要求 $\gamma e_0=\zeta e_0$，其中 $\zeta\bar\zeta=1$。其有限相对位置仍读出 $\zeta$，所以它整且在第 $i$ 个素数的所有选定位点约化为一。将自由层引理用于秩一酉群，得 $\zeta=1$。随后按框架指标从小到大使用共有向量的等式。较早框架向量已被 $\gamma$ 送入各自之前的空间加自身，可从第 $a$ 个等式得 $\gamma f_a-f_a\in\langle f_b:b<a\rangle$。于是 $\gamma$ 在 Bessel 子群中，矛盾。因此补集没有需要 $\tau^{20}D_1$ 容量的正常形零项。 [Lean 源码 · 用秩一自由性和旗归纳排除正常形零项](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=215#L200)

取不保留任何链接，令 $w=0$、误差容量为 $D_1$。由可容许性，$\tau^{18}(2\tau^2(b/g)^{kf})D\le D_1$。用 $q_i\ge b^{10}$、$g\le b^{23}$、$\tau^4=b^{kf}$，可得

$$
\frac{\tau^{12}/q_i^{2kf}}{2\tau^{20}(b/g)^{kf}}
=\frac{b^{-2kf}(g/b)^{kf}}{2q_i^{2kf}}\le1 .
$$

因此粗能量估计的漏链接条件成立，得到补集能量至多 $b^{-12}D_1$。 [Lean 源码 · 以主能量和 Bessel 能量的关系吸收漏链接项](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=199#L189)

[Lean 源码](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=218#L189)

## 正型与坏 Bessel 项的控制

### L226 Filling.sum_le_of_positive_type

设 $\Theta\ge0$ 为有限约化群的正型函数，有 Gram 表示 $\Theta(a^{-1}b)=\langle u(a),u(b)\rangle$。假设它在任意子集上的质量至多相应振幅能量，且支撑满足一组 $A$ 上的指定固定向量条件。令 $\theta=\sum_s\Theta(s)$、$B_A=(1+9b^{-4})D b^{-6k|A|}$。对 $A$ 按反包含归纳。若 $\theta>B_A$，主能量估计已经将 $\mathrm{fixingSet}(A,D_0)$ 上的质量界为 $(1-b^{-4})B_A$。只需证明外部质量至多 $b^{-4}\theta$，即可推出矛盾。$A$ 是全集时，外部质量为零。 [Lean 源码 · 反包含归纳，将问题化为补集质量](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=238#L226)

若还有 $w\notin A$，每个在补集中且有正权的 $s$ 在 $w$ 至少有一个前导子式为零。固定一个大小 $l$。零子式是有限域上两组框架列之间的交叉配对行列式为零。使用原表示或逆转置表示，对该前 $l$ 列中的任意非零向量加固定条件。限制到稳定子后的函数仍为正型，因为可用置换表示的基向量与 $u(a)$ 的张量，产生该稳定子的指标乘上 $\Theta$。在逆转置表示下再用 Gram 矩阵换回共轭方向的框架。这样就增加了位置 $w$ 的固定条件，可用归纳假设，得到新稳定子的质量至多 $B_A b^{-6k}<\theta b^{-6k}$。 [数学证明 · 正型函数的有限域零行列式估计](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l28-card_mul_sum_det_le) · [Lean 源码 · 张量正型表示并增加一个固定位点](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=251#L239)

若剩余域阶为 $q=q_0$、全空间维数为 $r=2o+k+1$，零行列式估计给出固定 $l$ 的坏质量乘 $q$ 至多 $2\theta+q^{l+r/2}\theta b^{-6k}$。由 $l\le n$、$q\le b^{11}$ 和 $k\ge1000(2o+2)$，有 $q^{l+r/2}\le b^{6k}$。故每个大小的坏质量至多 $3\theta b^{-10}$。至多有 $n+1$ 种大小，且 $3(n+1)b^{-10}\le b^{-4}$，补集质量界成立。于是 $\theta\le(1-b^{-4})B_A+b^{-4}\theta$，与反设矛盾。 [Lean 源码 · 核对有限域阶、维数及补集质量](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=257#L252)

[Lean 源码](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=257#L226)

### L262 Filling.sum_norm_amplitudeSum_le

记 $B(s)$ 为 Bessel 补集振幅矩阵除以 $\nu$，$\phi$ 为第 $i$ 个因子到 $\mathcal G$ 的嵌入。对中心投影 $x$ 定义

$$
Y(s)=\left\|\sum_t x(t) B(\phi(t)^{-1}s)\right\|_{\mathrm{HS}}^2 .
$$

若 $s\in\bar{\mathcal S}$，对每个类可取约化为 $s$ 的有理 Bessel 项。它将右类作置换。单射性来自比较两个项后应用列层自由性，有限性使它成为双射。Bessel 元的幺幂部分只产生单位模字符，中间部分在各 Bessel 坐标上按酉表示作用。通过振幅搬移公式，右乘 $s$ 只改变右类的顺序并施加酉变换，故 $Y(s)=Y(1)$。 [数学证明 · 约化 Bessel 元可取有理项](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l158-fillingexists_bessels_mem_termsover) · [Lean 源码 · 类置换与坐标酉变换保持范数](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=291#L274)

令 $\Omega$ 为在另一因子的分量可来自 $\bar{\mathcal S}$ 的所有 $s$。它包含 $\bar{\mathcal S}$，且在 $\phi$ 的左乘下稳定。投影卷积在 $\ell^2$ 上是压缩算子，因此 $\sum_{s\in\bar{\mathcal S}}Y(s)$ 至多未卷积矩阵在 $\Omega$ 上的能量。上一补集估计将它界为 $b^{-12}|\bar{\mathcal S}|D_c$。所以 $Y(1)\le b^{-12}D_c$。对 $D_c$ 个行范数用 Cauchy–Schwarz，得到行范数和至多 $\sqrt{D_cY(1)}\le b^{-6}D_c\le b^{-4}D_c$。 [引用引理 · 中心投影的卷积不增加平方和](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean#l22-iscentralprojsum_norm_conv_le) · [Lean 源码 · 卷积后的能量与逐行范数](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=296#L266)

[Lean 源码](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=296#L262)

## 由二阶矩选择一个平移

### L301 Filling.Fits.exists_translate_finrank_comap_le

设列映射为 $Q$，其酉平移的内积等于正系数 $c$ 乘振幅和。用 $P=Q/\sqrt{c\nu}$ 归一化，于是矩阵系数是振幅和除以 $\nu$。令 $R=\rho(\bigotimes_i g_i)$ 为好分量的正交投影，$F\subseteq\operatorname{im}R$，$\varphi=\dim F/\operatorname{rank}R$。对每个 $s$，令 $P_s=\rho(s)P$，$U_s=(R\rho(s)Q)^{-1}(F)$。归一化标量非零，所以 $RP_s U_s\subseteq F$。即使 $\operatorname{rank}R=0$，$F=0$，维数比按零处理，以下同一不等式仍适用。 [Lean 源码 · 归一化矩阵系数并定义原像空间](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=316#L298)

使用维数与投影范数引理。$\sum_y\|(P^*P-I)e_y\|$ 至多 $b^{-4}D_c$，因为单位剩余矩阵的 Bessel 项精确为单位矩阵，补集的逐行范数和由上一结论控制。另对每个因子，坏投影 $1-g_i$ 的迹损失由 Bessel 项与补集各贡献至多 $b^{-4}D_c$。两个因子的坏投影交换，整体坏投影至多它们之和，故 $\sum_y\|(1-R)P_s e_y\|^2\le4b^{-4}D_c$。这些估计给出

$$
\dim U_s\le5b^{-4}D_c+\|p_F P_s\|_{\mathrm{HS}}^2 ,
$$

其中 $p_F$ 是到 $F$ 的正交投影。 [数学证明 · 用两个 Hilbert–Schmidt 范数控制原像维数](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l67-finrank_sub_le_re_inner_dyadsum) · [Lean 源码 · 近正交误差与两个坏投影的损失](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=345#L317)

写 $H_s$ 为由 $P_s e_y$ 构造的秩一张量和，$H_F$ 为 $F$ 的一组标准正交基的相应张量和。则 $\|p_F P_s\|_{\mathrm{HS}}^2=\langle H_s,H_F\rangle$，$\|H_F\|^2=\dim F$。而 $\langle H_a,H_b\rangle$ 等于剩余矩阵 $a^{-1}b$ 上的振幅能量，给出正型。用正型能量界取空的固定位置集，再按群元素重编，

$$
\left\|\sum_s H_s\right\|^2
\le|\mathcal G|(1+9b^{-4})D .
$$

于是平均投影范数平方至多 $\sqrt{(1+9b^{-4})D\,\dim F/|\mathcal G|}$。由 $\operatorname{rank}R\le|\mathcal G|\mathrm{Deg}\,\mathrm{mass}$，代入 $D$ 的定义，这至多 $D_c\sqrt{(1+9b^{-4})\varphi}$。算术几何平均值不等式再将其界为 $D_c(1+9b^{-4}+\varphi)/2$。 [数学证明 · 按群差元重编内积和](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l22-inner_sum_sum_eq_card_mul) · [Lean 源码 · 对全部平移取平均并代入秩上界](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=337#L328)

把平均投影界加到统一误差上，至少有一个 $s$ 满足

$$
\dim U_s\le\tfrac12(1+\varphi+19b^{-4})D_c .
$$

这正是填充定理所用的平移后原像维数上界。 [Lean 源码 · 从平均界取一个平移](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=324#L319)

[Lean 源码](/?file=src%2FNew%2FFilling%2FMoments.lean&view=source&end=345#L301)
