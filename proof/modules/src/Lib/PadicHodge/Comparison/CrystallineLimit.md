# 晶体周期的一致分母与迹极限

### L28 Lift.Chart.tau_mul_z_pow_dvd

将给定整除式依次施各正次 Frobenius，再取 $\theta$。$E$ 对应的 $\xi$ 在这些取值下非零，而 $\tau$ 的取值为零，因此每次都使 $a$ 的相应取值为零。tau_dvd_of_theta_frobEnd 推出 $\tau\mid a$。写 $a=\tau a_0$，原整除式消去非零的 $\tau$ 后，由 z_dvd_of_dvd_E_pow_mul 和 pow_dvd_of_map 反复去掉 $E^h$，得 $z^n\mid a_0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=35#L28)

### L37 Lift.Chart.frobEnd_pow_ainfToBPlus

图表 Frobenius 包含到 $A_{\inf}$ 后与其 Frobenius 交换，迭代后再用 iterate_frobEnd_algebraMap 将它传到 $B^+$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=38#L37)

### L40 Lift.Chart.frobEnd_pow_ainfToBPlus_z

图表参数 $z$ 是 Teichmüller 元，Frobenius 在其上等于取 $p$ 次幂。迭代 $l$ 次并保持环映射即可。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=41#L40)

### L45 Lift.Chart.tau_mul_z_dvd_smul_sub

由 z_dvd_sub 写 $t(y)-y=z b$。对每个正次 Frobenius，先乘适当 $p$ 幂将相应 $y$ 表示为 $A_{\max}$ 的元素，再用扩展坐标分解为系数项与 $E$ 的倍数之和。$t$ 固定相应的 $\theta$ 值，且与 Frobenius 交换；对分解取 $\theta$ 后相减，$E$ 项消失。利用 $\theta(z)\ne0$ 消去 $z$，推出各个正次 Frobenius 后的 $b$ 的 $\theta$ 值为零。由 dvd_of_thetaBPlus_frobEnd_eq_zero 和 tau_dvd_of_theta_frobEnd 得 $\tau\mid b$ 于 $B^+$，故 $\tau z$ 整除原差。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=53#L45)

### L60 Lift.Chart.radius_lemma

先用图表关系得 $e n\le N$ 时 $z^N$ 在 $B^+$ 中可写成 $p^n$ 乘一个 $A_{\max}$ 元。特别地，令形式变量 $X$ 在 $A_{\max}$ 中取 $z^{p^l}/p^2$，这可代入 $S\llbracket X\rrbracket$。用双交换子中元素的扩展坐标近似，将 $Z'$ 逐项按 $z$ 取系数。由 $Z'Z=E^h I$ 及 $E\equiv p\pmod z$ 得系数矩阵 $B$，使 $BZ=I+zW$。$B$ 的系数为图表固定元，故 $t(BZ)=BZG$；对 $Z$ 本身用 L45，再乘 $Z'$ 并用 L28 消去 $E^h$，得 $G-I$ 的每项被 $\tau z$ 整除。

对 $BZ$ 逐行作逐次逼近。第 $n$ 步把某个整数倍的该行写成 $A_{\inf}$ 系数行加 $z^{n+1}$ 倍的双交换子余量。用 $t(z)=[\varepsilon]z$、$t(BZ)=BZG$ 及 $\tau z$ 整除 $G-I$，从余量求 $S$ 中的校正项：将 $([\varepsilon]^{n+1}-1)$ 的分解乘入差式，再用 L28 消去 $\tau z^{n+1}$，扩展坐标给
$p^{v_p(n+1)+1}W_j=s_j+zW'_j$，其中 $s_j\in S$。应用 $\varphi^l$ 并用 $z^{p^l}=p^2X$，这是以 $X$ 将误差提高一级的校正，归一化用 $n-v_p(n!)$。由 mem_range_of_approx 和 $z$ 进分离性，$\varphi^l(BZ)$ 等于某个常项为 $I$ 的可逆幂级数矩阵在 $X$ 的取值。又 $\varphi^l(E)/p$ 来自常项为 $1$ 的幂级数单位。把它的 $b$ 次幂移到标量，取 $C=(p^b\varphi^l B)^{-1}$，便有 $\varphi^l Z=\varphi^l(E)^bCV$。按构造，固定 $\Lambda$ 的 Galois 元素固定 $C$。

最后验证生成界。每个幂级数乘 $p^{2\delta}$ 后可逐项截断到 $S$，余项被 $z^{p^l\delta}$ 整除。由 $e A\le p^l\delta$ 和扩展坐标的模 $E^A$ 近似，可将该余项再以 $S$ 中的元素替代模 $E^A$ 的值。对表示 $V$ 及其逆的幂级数矩阵各取这样一个近似 $N_+,N_-$，于是模 $E^A$ 有 $N_+=p^{2\delta}V$ 和 $N_-=p^{2\delta}V^{-1}$。矩阵 $p^{4\delta}I-N_-N_+$ 和 $N_-$ 的每列经 $V$ 后模 $E^A$ 分别为零列与 $p^{2\delta}I$ 的列，皆合定义中的自然数余量条件。将 $p^{4\delta}x$ 写成这两个矩阵作用在 $x$ 与 $N_+x$ 上所得的和，即得张成结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=155#L60)

### L168 Lift.uniform_period_bound

选 $\Gamma$ 的 Kummer 图表及 $l=\lceil\log_p(3e)\rceil$。令 $\alpha$ 为施 $l$ 次 Frobenius 后映入 $A_{\max}$ 的映射，取 $a=\alpha(E\tau)^h$。由 $E\tau$ 与 $\mu$ 的伴随关系及周期环的单位引理，$a$ 在 $B_{\rm cris}$ 中可逆。对任一给定晶体格及其基，由 exists_isPeriodMatrix 及其标架数据取 $Q,L,U,Z$。L60 在 $b=0$ 给 $\varphi^l Z=C V$，$C$ 被相应 Galois 作用固定。将 $E^hQ$ 施以 $\alpha$ 后乘 $V^{-1}$，得到积分矩阵；其在 $B^+$ 中为 Frobenius 后的周期矩阵乘 $C$，故由周期矩阵等变式知其列固定，借 $A_{\max}\hookrightarrow B^+$ 的单射性降回积分环。对标架数据的矩阵乘积等式施 $\alpha$，将另一因子乘 $V$，得到乘积 $aI$。因而每个 $a\otimes t$ 都是这些固定列的 $A_{\max}$ 线性组合。$a$ 只由图表和 $h$ 决定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=198#L168)

### L211 groupRingHom

利用群环的泛性质，把群元送到表示矩阵，再对有限群环和作 $\mathbb Z_p$ 线性延拓。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source#L211)

### L215 viaGroupRing

先用 $w$ 送入群环，再取 groupRingHom 的矩阵像。群元的逆仍映到对应的逆矩阵，因此这给到一般线性群的表示。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source#L215)

### L221 exists_finite_groupRing_quotient

将各 groupRingHom 合成到有限乘积的映射 $\Phi$，令 $T$ 为其像环。紧性及表示连续性为各分量选到稳定格，使其矩阵条目在某个有限扩张的整数环中。相应共轭后的整数矩阵模有限生成，故有限乘积中的像子模在 Noether 环 $\mathbb Z_p$ 上有限生成；它又无挠，所以有限自由。到 $T$ 的映射满射，分量映射就是限制投影，核由全部分量同时为零刻画。为比较晶体性，将 $T$ 映到各表示的列向量：取矩阵作用在各标准基向量上的值。所有列联合单射，并与 $\Delta$ 的左乘作用相容。晶体性由 IsAdmissible.of_jointly_injective 传入；exists_jump_of_linearIndependent 将 $T$ 的任一跳跃传给某个分量，故仍在所给界内。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=239#L221)

### L247 isCrystalline_of_trace_limit

记 $A=A_{\max}$。先用 L221 给 $R$ 的有限自由像代数 $T$ 及商映射 $q$。在 $T$ 上，若 $x$ 的所有 $\operatorname{tr}(xR(g))$ 为零，则 IsTraceNondeg 给 $x=0$。以有限自由基将 $T$ 认作紧空间，迹测试的连续性及零纤维单点性说明，对每个 $k$，所有这些迹一致足够小就有 $x\in p^kT$。按此精度取逼近族，并在第 $k$ 步合并所有前序逼近族。用 L221 得有限自由商 $\pi_k$，沿 $w$ 为权有界的晶体表示。若群环元素被 $\pi_k$ 杀死，右乘任意群元后仍如此，迹假设给其 $q$ 像在 $p^kT$，而它也被所有较早的 $\pi_i$ 杀死。张量的右正合性将这个核比较传到 $A$ 张量积。

从同一个 Kummer 图表取被作用固定的 Witt 环 $\Lambda$。对各商，记 $D$ 为 $A$ 张量积中的固定周期。$D$ 在 $\Lambda$ 上有限自由，并且 $A\otimes_\Lambda D$ 注入原张量积。证明是：若 $\Lambda$ 线性无关的固定向量在 $B_{\rm cris}$ 上有关系，关系模饱和且稳定，由 le_of_fixed_mem_of_saturated 可取固定系数关系。各固定系数据 exists_witt_coeff_of_isChartOf 可经统一乘 $p$ 幂移入 $\Lambda$，与线性无关矛盾。于是秩有界；从环境自由模得到 $p$ 进分离及无挠性，由 free_finite_of_rank_le 得有限自由和所述注入。

取 L168 的一致分母 $a$。在每个 $\pi_k$ 商上，将 $a\otimes1$ 写成固定向量的 $A$ 线性组合，并选择群环张量中的提升。用 $A$ 对 $\Lambda$ 的进基坐标展开系数。在较早的 $\pi_i$ 上，两种分解给同一 $a\otimes1$，由固定模的张量单射性，逐坐标的差也落在 $\pi_i$ 的核。因此每个坐标的 $q$ 像按上面的核比较构成 Cauchy 列，极限 $z_s$ 在 $T$ 的张量积中固定。对每个精度选共同有限坐标截断，级次可取递增；进基的逼近性质保证截断外系数均被相应 $p$ 幂整除。故 $\sum_s b_s\otimes z_s$ 的有限部分和在 $A\otimes_\Lambda D$ 收敛。用各精度的坐标等式及分离性，它的像恰为 $a\otimes1$。最后将 $T$ 的元素映为其作用在任意向量 $v$ 上的值，固定周期仍固定，得到 $a\otimes v$ 落在固定周期的张成内。$a$ 在 $B_{\rm cris}$ 中可逆，消去它，便得到晶体性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean&view=source&end=336#L247)
