# 晶体图表的求值、标量环和延拓坐标

### L16 Lift.thetaPhiInv

由 frobEnd_bijective，$A_{\inf}$ 的 Frobenius $\varphi$ 是环自同构。先取其逆的 $n$ 次迭代，再与 Fontaine 映射 $\theta$ 复合，得到环同态 $\theta_n=\theta\circ\varphi^{-n}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source#L16)

### L18 Lift.thetaPhiInv_succ

逆 Frobenius 与 Frobenius 抵消一次，$\varphi^{-(n+1)}(\varphi(a))=\varphi^{-n}(a)$。再施加 $\theta$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=19#L18)

### L21 Lift.mk_thetaPhiInv_eq_coeff

$n=0$ 时，mk_fontaineTheta 将 $\theta(a)$ 模 $p$ 的值写成常数 Witt 分量的第零坐标。由 Frobenius 满射，只需在 $a=\varphi(b)$ 上检验归纳步。L18 将左边化为 $\theta_n(b)$，而 constantCoeff_frobEnd 给出移位公式，使右边等于 $b$ 的常数 Witt 分量的第 $n$ 个坐标。应用归纳假设。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=22#L21)

### L24 Lift.thetaPhiInv_smul

$n=0$ 时用 theta_smul。归纳步因 Frobenius 满射可写 $a=\varphi(b)$。Galois 作用与 Frobenius 相交换，L18 同时降下两边的指标，得到归纳假设。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=25#L24)

### L27 Lift.frobE_dvd_iff

应用 $\varphi^{-n}$ 保持整除关系。图表的 $E_n$ 被送到 $E$，而 $E$ 与 $\xi$ 相伴。由 theta_eq_zero_iff_xi_dvd，整除正好等价于 $\theta(\varphi^{-n}a)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=29#L27)

### L35 Lift.Chart.exists_frobE_dvd_sub_of_dvd

由整除假设及 $\theta_n$ 满射，取 $a\in A_{\inf}$ 使 $\theta_n(r)=\theta_n(\alpha)\theta_n(a)$。L27 给出 $r-\alpha a=E_n b$。对等式施加 $S$ 线性映射 $f$，得 $f(r)-\alpha f(a)=E_n f(b)$，故可取 $x=f(a)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=38#L35)

### L42 Lift.Chart.thetaPhiInvS

将 $\theta_n$ 限制到 $S$，再经整数环 $O_C$ 嵌入 $\mathbb C_p$。toPadicIntAlgHom 赋予所得复合相应的 $\mathbb Z_p$ 代数同态结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=43#L42)

### L47 Lift.Chart.mem_of_fixed_thetaPhiInvS

先说明 $\theta_n(S)$ 的元素落在 $\overline{\mathbb Q}_p$ 的像里。exists_dvd_sub_sum_z_pow 将 $S$ 中每个元素模 $E_n$ 写成系数在 $\Lambda=W(\mathbb F_{p^f})$、次数低于 $p^ne$ 的多项式。L27 使其 $\theta_n$ 像由有限个 $z$ 幂的像在 $\Lambda$ 的作用下张成。这个模在 $\mathbb Z_p$ 上有限，因此像代数中的元素整，并可由 IsAIC.mem_range_of_isIntegralElem 提升到代数闭包。现取固定 $K$ 在 $\overline{\mathbb Q}_p$ 中原像中间域的 $g$。对 $\theta_n(S)\cap K$ 中的每个元素，上述提升属于该中间域，故由作用与嵌入相容，$g$ 固定该元素。由题设 $g$ 固定 $y$，再用 InfiniteGalois.fixedField_fixingSubgroup，$y$ 落入此中间域，从而其像属于 $K$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=55#L47)

### L59 Lift.Chart.eventually_exists_coeff_eq_of_fixed

令 $t=[y]$ 为 Teichmüller 元，并用 L24 将题设的固定性传给 $\theta_N(t)$。ax_exists_near_fixed 给出一个被 $S$ 的逐点稳定子固定的代数元素 $x$，满足 $\|x-\theta_N(t)\|<\|p\|$。令 $K$ 为所有 $\theta_i(S)$ 所生成的 $\mathbb Q_p$ 子代数。若 $g$ 固定这些值，则由 L24，$g(s)-s$ 落入所有 $\ker\theta_i$ 的交。该交在除去一个 $p$ 因子时稳定，因为 $\theta_i(p)=p\ne0$。其中元素的常数 Witt 分量由 L21 和 Perfection.ext 为零。对生成元候选 $0$ 用 dvd_of_mem_of_constantCoeff_dvd，得这个交理想为零。故这样的 $g$ 逐点固定 $S$，从而固定 $x$。由 L47，$x$ 的像属于 $K$。

环 $\theta_i(S)$ 随 $i$ 递增，因为 $\varphi(S)\subseteq S$ 且 $\theta_{i+1}\varphi=\theta_i$。在生成 $K$ 时清去 $\mathbb Z_p$ 的分母，得到非零 $a\in\mathbb Z_p$，使 $ax\in\theta_i(S)$ 对充分大的 $i$ 成立。固定这种 $i$，取 $s,\alpha\in S$ 使 $\theta_i(s)=ax$、$\theta_i(\alpha)=a$。$x$ 在 $O_C$ 中，因为它与 $O_C$ 中的 $\theta_N(t)$ 相差范数小于 $\|p\|$。故 $\theta_i(\alpha)$ 在 $O_C$ 中整除 $\theta_i(s)$。对恒等于 $S$ 上的坐标映射 $\lambda_0$ 用 L35，得某个 $s'\in S$ 满足 $\theta_i(s)=a\theta_i(s')$。约去 $a$，有 $\theta_i(s')=x$。将 $\theta_N(t)$ 与 $x$ 模 $p$ 比较，再用 L21，得到题设所需的第 $N$ 个与第 $i$ 个倾斜坐标相等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=77#L59)

### L83 Lift.eq_zero_of_p_pow_amaxImage

从 $n=0$ 选 $b\in A$，其在 $B^+$ 中的像为 $y$。对任意 $n$，题设和 $A\to B^+$ 的单射性给出 $b\in p^n A$。由 eq_of_forall_pow_dvd_sub 的 $p$ 进分离性，$b=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=86#L83)

### L88 Lift.map_p_pow_mul

乘 $p^n$ 与作自然数 $p^n$ 倍的加法相同。对加性映射 $G$ 应用 map_nsmul。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=89#L88)

### L91 Lift.smul_mem_amaxImage

写 $y$ 为 $A$ 中某元素的像。Frobenius 和 Galois 作用在 $A\to B^+$ 下相容，因此 $m\cdot y$ 仍是 $A$ 中相应作用结果的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source#L91)

### L94 Lift.Chart.ainfToBPlus

取 $A_{\inf}\to B^+$ 的结构环同态，也就是经 $A$ 到其局部化的结构映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source#L94)

### L96 Lift.Chart.theta_z_dvd_p

由 z_dvd_E_sub_p，$z$ 在 $A_{\inf}$ 中整除 $E-p$。施加 $\theta$ 并用 $\theta(E)=0$，得 $\theta(z)\mid -p$，等价于 $\theta(z)\mid p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source#L96)

### L98 Lift.Chart.theta_z_ne_zero

L96 给出 $\theta(z)\mid p$，而 $O_C$ 中的 $p$ 非零，故 $\theta(z)$ 非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source#L98)

### L102 Lift.Chart.bicommutant

用左乘把 $B^+$ 映入其 $S$ 线性自同态代数。在该代数中取保持 $A$ 之像的全部线性映射的中心化子，沿左乘映射取其原像，得到 $S$ 子代数 $S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=103#L102)

### L105 Lift.Chart.ainfToBPlus_mem_bicommutant

由 $S_B$ 是 $S$ 子代数，$S$ 的结构映射的值在 $S_B$ 中。等价地，$S$ 的标量乘法与所有 $S$ 线性映射交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=106#L105)

### L112 Lift.Chart.exists_extendToBPlus

记 $i:A_{\inf}\to A$。若 $p^n\mid i(a)$，则 mem_span_pow_of_p_pow_dvd 给出 $a\in(p,\xi)^n=(p,E)^n$。由于 $f$ 是 $S$ 线性的且 $p,E\in S$，$f(a)$ 仍在该理想幂中，所以 $p^n\mid i(f(a))$。记这个蕴涵为整除估计。

在 $A\times A$ 取图像 $\{(i(a),i(f(a)))\}$ 的 $p$ 饱和子模 $F$。其中的 $(x,z)$ 满足某个 $m$ 下 $p^m x=i(a)$、$p^m z=i(f(a))$。第一投影对 $A/pA$ 满射。实则可将任意 $x$ 模 $p$ 近似为 $x'$，使 $p^m x'=i(a)$，这是 exists_algebraMap_eq_p_pow_mul_sub。整除估计给 $p^m\mid i(f(a))$，故可配成 $F$ 的元素。再若 $(x,z)\in F$ 且 $p^{2n}\mid x$，则 $i(a)$ 被 $p^{m+n}$ 整除，整除估计给 $p^{m+n}\mid p^m z$，由 $p$ 正则消去 $p^m$ 后有 $p^n\mid z$。于是对 $F$ 的两投影应用 exists_adic_extension，在 $p$ 进完备的 $A$ 上延拓成 $G_0$。在原图像上有 $G_0(i(a))=i(f(a))$。以 IsLocalizedModule.map_apply 将 $G_0$ 局部化到 $B^+=A[1/p]$。局部化映射在 $A$ 的像上仍按 $G_0$ 作用，故满足延拓和保持 $A$ 的两个条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=129#L112)

### L133 Lift.Chart.extendToBPlus

用 L112 的存在性，选择一个满足延拓条件及保持 $A$ 之像条件的 $S$ 线性映射，记为 $\widehat f$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source#L133)

### L135 Lift.Chart.extendToBPlus_ainfToBPlus

这是 L133 所选映射的第一个性质，在 $A_{\inf}$ 的像上与 $f$ 一致。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=136#L135)

### L138 Lift.Chart.extendToBPlus_mem_amaxImage

这是 L133 所选映射的第二个性质，$\widehat f$ 保持 $A$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=139#L138)

### L143 Lift.Chart.extendToBPlus_mul

$y\in S_B$ 意味着左乘 $y$ 与每个保持 $A$ 之像的 $S$ 线性映射交换。将此条件用于 L138 的 $\widehat f$，并在 $x$ 处求值。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=144#L143)

### L148 Lift.Chart.extendedCoord

先取拓扑基的第 $i$ 个坐标 $\lambda_i:A_{\inf}\to S$，再通过结构映射视为 $A_{\inf}$ 的自映射。用 L133 延拓为 $\widehat\lambda_i$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=149#L148)

### L154 Lift.Chart.eq_zero_of_ainfToBPlus

给定 $n$，用 exists_Ainf_approx，使 $p^k y=a+p^{k+n}w$，其中 $a$ 来自 $A_{\inf}$、$w$ 来自 $A$。施加加性映射 $G$，用 $G(a)=0$ 并因 $p$ 在 $B^+$ 中可逆而约去 $p^k$，得 $G(y)=p^nG(w)$。$G(w)$ 属于 $A$ 的像，对所有 $n$ 用 L83，得到 $G(y)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=156#L154)

### L158 Lift.Chart.smul_extendToBPlus_mem_bicommutant

写 $\sigma(y)=m\cdot\widehat f(y)$。对任意保持 $A$ 的 $S$ 线性映射 $G$ 及 $w$ 在 $A$ 的像中，考虑加性映射 $x\mapsto G(\sigma(x)w)-\sigma(x)G(w)$。它保持 $A$ 的像。由延拓性质及题设，$x$ 从 $A_{\inf}$ 来时 $\sigma(x)\in S$，故该差由 $G$ 的 $S$ 线性性为零。L154 令此差对全体 $x$ 为零。对任意 $B^+$ 元素可以乘 $p$ 的幂化为这样的 $w$，再由 $G$ 的 $S$ 线性性和 $p$ 可逆消去该幂。于是左乘 $\sigma(y)$ 与任一此类 $G$ 交换，故 $\sigma(y)\in S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=162#L158)

### L166 Lift.Chart.extendedCoord_mem_bicommutant

在 L158 取群作用的恒等元和 $f=\lambda_i$ 经包含映射得到的自映射。原坐标取值在 $S$，所以其延拓取值在 $S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=167#L166)

### L169 Lift.Chart.mem_bicommutant_of_mul

对任意保持 $A$ 的 $S$ 线性映射 $G$，由 $vu\in S_B$ 得 $G(vux)=vuG(x)$。由 $v\in S_B$，左边等于 $vG(ux)$。在整环 $B^+$ 中约去 $v\ne0$，得左乘 $u$ 与 $G$ 交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=170#L169)

### L172 Lift.Chart.exists_bicommutant_mul_p_eq_one

$B^+$ 中 $p$ 可逆且非零，且 $p\in S_B$。取其逆 $u$，则 $pu=1\in S_B$。由 L169，$u\in S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=173#L172)

### L177 Lift.Chart.extendedCoord_oneIndex_eq_self

在 L143 取 $x=1$，得 $\widehat\lambda_0(y)=y\widehat\lambda_0(1)$。由 L135 和 $\lambda_0$ 在 $S$ 上为恒等，$\widehat\lambda_0(1)=1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=179#L177)

### L184 Lift.Chart.eventually_approx_sum_extendedCoord

由 exists_Ainf_approx 取 $p^k y=a+p^{k+m}w$，其中 $a\in A_{\inf}$、$w$ 在 $A$ 的像中。取充分大的有限指标集 $F$，使 $a-\sum_{i\in F}b_i\lambda_i(a)$ 落在足够高的图表极大理想幂中。exists_maxIdeal_pow_le 将该幂包含于 $(p,\xi)^{k+m}A_{\inf}$，故完成到 $A$ 后余项被 $p^{k+m}$ 整除。对近似式施加扩张坐标及其有限和，利用 L135 和 L138，可将 $p^k(y-\sum_{i\in F}b_i\widehat\lambda_i(y))$ 写为 $p^{k+m}$ 乘以 $A$ 的像中的元素。消去 $p^k$ 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=190#L184)

### L193 Lift.Chart.frobEnd_mem_bicommutant

$\varphi$ 将 $S$ 送到自身。对 $\widehat\lambda_0$ 与 Frobenius 作用用 L158，得 $\varphi(\widehat\lambda_0(y))\in S_B$。由 L177，若 $y\in S_B$，则 $\widehat\lambda_0(y)=y$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=194#L193)

### L196 Lift.Chart.exists_bicommutant_mul_phi_E_eq_one

因 $E$ 与 $\xi$ 相伴，$\varphi(E)$ 与 $\varphi(\xi)$ 相伴，而 associated_p_frobEnd_xi 表明 $\varphi(\xi)$ 与 $p$ 相伴。故 $\varphi(E)$ 的像在 $B^+$ 中为单位。它来自 $S$，所以其像在 $S_B$ 中。取其逆，用 L169 和积为 $1$ 得该逆仍在 $S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=199#L196)

### L203 Lift.Chart.exists_pow_mul_extendedCoord_eq_add

由 $A$ 上的 exists_p_pow_mul_eq_add，写 $p^M b=a+\nu^M w_0$，其中 $a\in A_{\inf}$、$w_0\in A$。施加 $\widehat\lambda_0$，由 $S$ 线性性将 $p^M$ 和 $\nu^M$ 提出。对 $a$ 用 L135 取 $s=\lambda_0(a)$，对 $w_0$ 用 L166 得 $w=\widehat\lambda_0(w_0)\in S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=207#L203)

### L211 Lift.Chart.eventually_exists_pow_mul_eq_add_z_mul

先取 $k,b$ 使 $p^ky=b$ 来自 $A$。对 $m>k$，在 L203 用 $\nu=z$、$M=1$，并输入 $p^{m-k-1}b$。xi_mem_span_p_z 给出所需整除条件，L177 将左边化为 $p^my$。将所得 $s\in S$ 写为常数 $a\in\Lambda$ 加 $zr$，这是 exists_z_dvd_sub_const。把 $r$ 加到 L203 的余项系数中，由 L105 及 $S_B$ 对加法封闭，所得系数仍在 $S_B$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=217#L211)

### L221 Lift.Chart.z_dvd_sub

从 L211 取一次 $p^my=a+zx$。题设让 $g$ 固定常数 $a$。又 $z$ 是 Teichmüller 元，Galois 作用保持其倾斜元素复原后的范数，由 untilt_dvd_iff 和 OC.dvd_iff_norm_le 得 $z\mid g(z)$。故 $z$ 整除 $p^m(g(y)-y)=g(z)g(x)-zx$。在 $B^+$ 中消去单位 $p^m$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=226#L221)

### L228 Lift.Chart.eq_zero_of_z_pow_dvd

图表的相伴关系给出某个 $a$，使 $\xi-pa$ 是 $z^e$ 的单位倍。若 $y$ 被每个 $z^n$ 整除，就被每个 $(\xi-pa)^n$ 整除。用 BPlus.eq_zero_of_forall_pow_dvd。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=230#L228)

### L233 Lift.Chart.z_dvd_of_dvd_E_pow_mul

考虑 $I=\{r\in A_{\inf}:z\mid r\text{ 在 }B^+\text{ 中成立}\}$。它包含 $z$，且因为 $p$ 在 $B^+$ 中可逆，$pr\in I$ 蕴含 $r\in I$。对 $r\in I$，各扩张坐标是 $S$ 线性的，故 $\lambda_i(r)$ 的像在 $B^+$ 中被 $z$ 整除。若某个 $\lambda_i(r)$ 在 $S$ 中可逆，则 $z$ 在 $B^+$ 中可逆。那样 $1$ 被所有 $z^n$ 整除，与 L228 矛盾。因此各坐标均在 $S$ 的极大理想 $(p,z)$ 中。由 adicBasis.mem_of_coord，$r\in(p,z)A_{\inf}$，于是其常数 Witt 分量被 $z$ 的常数分量整除。dvd_of_mem_of_constantCoeff_dvd 遂给出 $I\subseteq zA_{\inf}$。最后在 $B^+$ 模 $z$ 计算，$E\equiv p$，所以题设 $E^k a\in I$ 意味着 $p^k a\in I$，消去 $p^k$ 得 $a\in I\subseteq zA_{\inf}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean&view=source&end=241#L233)
